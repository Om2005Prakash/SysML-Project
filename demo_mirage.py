import itertools
import copy
from collections import deque
import sys

# ==================================================================================
# 1. Abstract Syntax Tree (AST) Structure
# ==================================================================================

class Expr:
    def flatten(self):
        """Helper to flatten associative operators (e.g. Add(Add(A, B), C) -> [A, B, C])."""
        return [self]

    def __repr__(self):
        return self.__str__()

class Var(Expr):
    def __init__(self, name):
        self.name = name

    def __str__(self):
        return self.name

    def __eq__(self, other):
        return isinstance(other, Var) and self.name == other.name

    def __hash__(self):
        return hash(self.name)

class Add(Expr):
    def __init__(self, left, right):
        self.left = left
        self.right = right

    def flatten(self):
        # Recursively flatten nested Adds
        ops = []
        for child in [self.left, self.right]:
            if isinstance(child, Add):
                ops.extend(child.flatten())
            else:
                ops.append(child)
        return ops

    def __str__(self):
        return f"({self.left} + {self.right})"

class Mul(Expr):
    def __init__(self, left, right):
        self.left = left
        self.right = right

    def flatten(self):
        # Recursively flatten nested Muls
        ops = []
        for child in [self.left, self.right]:
            if isinstance(child, Mul):
                ops.extend(child.flatten())
            else:
                ops.append(child)
        return ops

    def __str__(self):
        return f"({self.left} * {self.right})"

# ==================================================================================
# 2. The "Solver" (Equivalence Checker)
# ==================================================================================

def is_equivalent(expr1, expr2):
    """
    Checks if expr1 and expr2 are mathematically equivalent, 
    accounting for Commutativity and Associativity of Add/Mul.
    """
    if type(expr1) != type(expr2):
        return False

    if isinstance(expr1, Var):
        return expr1.name == expr2.name

    if isinstance(expr1, (Add, Mul)):
        # AC Matching: Flatten and compare multisets of operands
        ops1 = expr1.flatten()
        ops2 = expr2.flatten()

        if len(ops1) != len(ops2):
            return False

        # We need to check if we can pair up all elements in ops1 with ops2 
        # such that they are equivalent.
        # Since the operands can be complex expressions, we can't just sort or use Counter directly 
        # without a canonical form.
        # We'll use a backtracking approach to find a valid permutation mapping.
        
        # Optimization: Filter out strict matches first (optional but speeds up)
        
        # We need to find a bijection f: indices(ops1) -> indices(ops2) such that is_equivalent(ops1[i], ops2[f(i)])
        used_indices = set()
        
        def match_recursive(idx1):
            if idx1 == len(ops1):
                return True # All matched
            
            for idx2 in range(len(ops2)):
                if idx2 not in used_indices:
                    # Check if sub-structures are equivalent
                    if is_equivalent(ops1[idx1], ops2[idx2]):
                        used_indices.add(idx2)
                        if match_recursive(idx1 + 1):
                            return True
                        used_indices.remove(idx2)
            return False

        return match_recursive(0)

    return False

    return False

def get_equivalent_forms(expr, depth=2):
    """
    Generates a set of structurally different but mathematically equivalent ASTs
    by applying algebraic axioms (Distributivity).
    """
    forms = {expr}
    
    # 1. Factoring (Distributivity): A*B + A*C -> A*(B+C)
    # Applied primarily on Add nodes
    if isinstance(expr, Add):
        # Flatten to see all terms: A*B + C*B + ...
        terms = expr.flatten()
        # Look for common factors
        # Naive approach: take every pair, check for common operand
        import itertools
        from collections import Counter
        
        # Represent terms as lists of factors
        term_factors = []
        for term in terms:
            if isinstance(term, Mul):
                term_factors.append(term.flatten())
            else:
                term_factors.append([term])
        
        # Find a common factor K that appears in at least 2 terms
        # Flatten all factors to count
        all_factors = []
        for factors in term_factors:
            all_factors.extend(factors)
            
        common_candidates = [k for k, v in Counter(all_factors).items() if v >= 2]
        
        for k in common_candidates:
            # Try to factor out k
            # New structure: k * (sum of remainders) + (unfactored terms)
            
            factored_terms_indices = []
            remainders = []
            
            for i, factors in enumerate(term_factors):
                # Check if k is in this term (using is_equivalent)
                found = False
                remainder = []
                
                # We need to remove exactly one instance of k
                # factors is a list of operands
                temp_factors = list(factors)
                for f_idx, f in enumerate(temp_factors):
                    if is_equivalent(f, k):
                        found = True
                        temp_factors.pop(f_idx)
                        break
                
                if found:
                    factored_terms_indices.append(i)
                    if len(temp_factors) == 0:
                        # Term was just k? No, wait, if term was K, remainder is 1? 
                        # Our AST doesn't have Const(1). 
                        # Let's assume term was k -> remainder is ? (Not handled in this simple AST)
                        # But valid terms are usually Vars or Muls.
                        pass 
                    elif len(temp_factors) == 1:
                        remainders.append(temp_factors[0])
                    else:
                        # Rebuild Mul
                        # Naively left-associative reconstruction or reduce
                        def rebuild_mul(ops):
                            res = ops[0]
                            for x in ops[1:]:
                                res = Mul(res, x)
                            return res
                        remainders.append(rebuild_mul(temp_factors))
            
            if len(factored_terms_indices) >= 2:
                # Construct the new factored form
                
                # Sum of remainders
                def rebuild_add(ops):
                    if not ops: return None # Should not happen
                    res = ops[0]
                    for x in ops[1:]:
                        res = Add(res, x)
                    return res
                
                sum_remainders = rebuild_add(remainders)
                factored_part = Mul(k, sum_remainders)
                
                # Unfactored terms
                other_terms = [terms[i] for i in range(len(terms)) if i not in factored_terms_indices]
                
                if other_terms:
                    new_expr = Add(factored_part, rebuild_add(other_terms))
                else:
                    new_expr = factored_part
                
                if not any(is_equivalent(new_expr, existing) for existing in forms):
                    forms.add(new_expr)

    # 2. Expansion: A*(B+C) -> A*B + A*C
    if isinstance(expr, Mul):
        # recursive expansion check...
        pass
        
    # Recursively apply to children
    if isinstance(expr, (Add, Mul)):
        # Generate variants for left and right
        left_variants = get_equivalent_forms(expr.left, depth-1) if depth > 0 else {expr.left}
        right_variants = get_equivalent_forms(expr.right, depth-1) if depth > 0 else {expr.right}
        
        # Combine
        for l in left_variants:
            for r in right_variants:
                new_node = type(expr)(l, r)
                # Check if it's new
                is_known = False
                for existing in forms:
                    if is_equivalent(new_node, existing):
                        is_known = True
                        break
                if not is_known:
                    forms.add(new_node)
                    
    return forms

def is_subexpression(partial_ast, target_ast):
    """
    Returns True if partial_ast is equivalent to any subtree within target_ast
    OR any of its algebraically equivalent forms (e.g. via Distributivity).
    """
    # Generate equivalent forms of the target (e.g. factored forms)
    # In a real solver, we might do this lazily or cache it.
    target_variants = get_equivalent_forms(target_ast)
    
    # Check if partial_ast is a subexpression of ANY variant
    for variant in target_variants:
        if _check_structural_subexpression(partial_ast, variant):
            return True
            
    return False

def is_algebraically_equivalent(expr1, expr2):
    """
    Checks if expr1 and expr2 are equivalent modulo AC + Distributivity.
    """
    # Check strict AC first
    if is_equivalent(expr1, expr2):
        return True
        
    # Check variants
    # Note: This is asymmetric if only expanding one side, but for solution check
    # we can check if expr1 is in variants(expr2)
    variants = get_equivalent_forms(expr2)
    for v in variants:
        if is_equivalent(expr1, v):
            return True
    return False

def _check_structural_subexpression(partial, target):
    if is_equivalent(partial, target):
        return True
    
    if isinstance(target, (Add, Mul)):
        if _check_structural_subexpression(partial, target.left):
            return True
        if _check_structural_subexpression(partial, target.right):
            return True
    
    return False


# ==================================================================================
# 3. Generator (BFS Search)
# ==================================================================================

def bfs_search(target_ast):
    """
    Simulates the superoptimizer search.
    """
    print(f"Target Expression: {target_ast}")
    
    # Extract leaf variables from target to start the search
    # (In a real scenario, inputs are given)
    leaves = []
    def get_leaves(node):
        if isinstance(node, Var):
            if node.name not in [l.name for l in leaves]:
                leaves.append(node)
        elif isinstance(node, (Add, Mul)):
            get_leaves(node.left)
            get_leaves(node.right)
    get_leaves(target_ast)
    
    # BFS Queue: stores (current_expr, depth)
    queue = deque([l for l in leaves])
    
    seen_exprs = [] # To avoid exact duplicates, though logic pruning handles semantics
    
    # Limit to avoid infinite loop in this demo if solution not found
    MAX_STEPS = 100
    steps = 0
    
    print("\n--- Starting Search ---\n")
    
    # We need a pool of expressions found/kept so far to combine them
    kept_expressions = list(leaves)
    
    # Refined BFS: 
    # In a synthesizer, we iteratively build larger expressions from the pool of valid small ones.
    # We'll use a simple loop that tries to combine any two expressions from `kept_expressions`.
    
    # To simulate BFS structure generation properly:
    # Level 0: Vars
    # Level 1: Vars op Vars
    # Level 2: Level1 op Vars, etc.
    
    # Let's use a queue of "Exploration Tasks": trying to combine existing valid exprs
    
    # Optimization: Sort of an exhaustive search on the `kept_expressions` pool.
    # We'll iteratively try to add operations.
    
    # Let's simplify: Queue contains valid Partial Programs.
    # We pop one, try to combine it with ALL other known valid programs.
    
    queue = deque(leaves)
    
    while steps < MAX_STEPS:
        if not queue:
            print("Queue empty, no more paths to explore.")
            break
            
        current = queue.popleft()
        
        # Try to combine `current` with all `kept_expressions` using Add and Mul
        # This simulates expanding the search frontier.
        
        # We copy list to avoid issues while iterating
        current_pool = list(kept_expressions)
        
        for other in current_pool:
            if steps >= MAX_STEPS: break
            
            # Try both orders for non-commutative (irrelevant here as Add/Mul are commutative, but good practice)
            # Since Add/Mul are commutative in our Solver, we only need one combination really, 
            # but let's generate one to test the pruning.
            
            candidates = [
                Add(current, other),
                Mul(current, other),
                # If we want to test pruning extensively, we can add more invalid candidates logic
            ]
            
            for candidate in candidates:
                steps += 1
                
                # Check for redundancy (exact match)
                # If we already have an equivalent expression in kept_expressions with lower/equal cost, skip
                # For this demo, simple check if we printed it
                
                print(f"Generating: {candidate} ...", end=" ")
                
                # Check 1: Is it the solution?
                if is_algebraically_equivalent(candidate, target_ast):
                    print(f"🎉 SOLUTION FOUND")
                    print(f"\nFinal Program: {candidate}")
                    return candidate
                
                # Check 2: Pruning (Is it a valid subexpression?)
                if is_subexpression(candidate, target_ast):
                    # Check if we already have this equivalent expression (Memoization)
                    is_new = True
                    for k in kept_expressions:
                        if is_equivalent(candidate, k):
                            is_new = False
                            print("❌ PRUNED: Redundant (Equivalent expr already exists)")
                            break
                    
                    if is_new:
                        print("✅ KEPT: Valid sub-expression")
                        kept_expressions.append(candidate)
                        queue.append(candidate)
                else:
                    print("❌ PRUNED: Abstract expression not found in target")

    print("\nSearch ended.")


# ==================================================================================
# 4. Main Execution
# ==================================================================================

if __name__ == "__main__":
    # Target: (A * B) + (C * D)
    # Note: Structurally, `Add(Mul(A,B), Mul(C,D))`
    
    # target = Add(
    #     Mul(Var("A"), Var("B")),
    #     Mul(Var("C"), Var("D"))
    # )
    
    target = Add(
        Mul(Var("A"), Var("B")),
        Mul(Var("C"), Var("B"))
    )

    # Run Simulation
    bfs_search(target)