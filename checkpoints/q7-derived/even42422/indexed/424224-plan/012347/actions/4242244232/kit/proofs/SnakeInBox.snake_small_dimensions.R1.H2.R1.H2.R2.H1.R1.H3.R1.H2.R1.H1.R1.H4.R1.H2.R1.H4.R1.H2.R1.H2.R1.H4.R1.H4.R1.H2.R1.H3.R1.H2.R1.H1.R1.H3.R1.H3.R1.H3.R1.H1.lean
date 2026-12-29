import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30449 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 222127) (lf 3589) (lf 3589)) (node (lf 30241275545) (lf 34124359708) (lf 30241275545) (lf 30241275545)) (node (lf 49637019) (lf 58540088) (lf 49637019) (lf 49637019)) (node (lf 58987) (lf 8385582761268244) (lf 58987) (lf 58987))) (node (node (lf 4758337233298133510) (lf 210303) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14105727525) (lf 25813876776) (lf 14105727525) (lf 14105727525)) (node (lf 101059) (lf 14526165583932) (lf 101059) (lf 101059)) (node (lf 33481396905) (lf 15966851354674) (lf 33481396905) (lf 33481396905))) (node (node (lf 6581132813) (lf 65111672) (lf 6581132813) (lf 6581132813)) (node (lf 25413638797) (lf 50364462) (lf 25413638797) (lf 25413638797)) (node (lf 6020121941324106766) (lf 8177086256685064) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33353271) (lf 8597928093448228) (lf 33353271) (lf 33353271))) (node (node (lf 14430743) (lf 7048714587756568) (lf 14430743) (lf 14430743)) (node (lf 48064147) (lf 30117249096) (lf 48064147) (lf 48064147)) (node (lf 114327) (lf 16236615331852) (lf 114327) (lf 114327)) (node (lf 208137) (lf 8600953629495346) (lf 208137) (lf 208137)))) (node (node (node (lf 83603) (lf 201041) (lf 83603) (lf 83603)) (node (lf 22051) (lf 17070915889180) (lf 22051) (lf 22051)) (node (lf 21723960600620) (lf 15349719267364) (lf 21723960600620) (lf 21723960600620)) (node (lf 8530729332999330) (lf 8386819711858708) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 7048439726935172) (lf 30115938332) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31317117577) (lf 15416273427500) (lf 31317117577) (lf 31317117577)) (node (lf 60658375) (lf 8313150821636104) (lf 60658375) (lf 60658375)) (node (lf 61707947) (lf 14319999819844) (lf 61707947) (lf 61707947))) (node (node (lf 28089589389) (lf 6415394811697168) (lf 28089589389) (lf 28089589389)) (node (lf 6589009423) (lf 14594320924724) (lf 6589009423) (lf 6589009423)) (node (lf 10892382737) (lf 6695219986180108) (lf 10892382737) (lf 10892382737)) (node (lf 31773241) (lf 6697972254930982) (lf 31773241) (lf 31773241))) (node (node (lf 9857674860046344) (lf 6767926803721240) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 7664323093) (lf 15346490689544) (lf 7664323093) (lf 7664323093)) (node (lf 59093717) (lf 21512089614) (lf 59093717) (lf 59093717)) (lf 212253))) (node (node (node (lf 43324037) (lf 217441) (lf 43324037) (lf 43324037)) (node (lf 15691170269858) (lf 13215362738206) (lf 15691170269858) (lf 15691170269858)) (node (lf 17062190623) (lf 14525087119402) (lf 17062190623) (lf 17062190623)) (node (lf 64346853) (lf 16239850215460) (lf 64346853) (lf 64346853))) (node (node (lf 53302923) (lf 17480964701228) (lf 53302923) (lf 53302923)) (node (lf 16103487915146) (lf 8738254339730476) (lf 16103487915146) (lf 16103487915146)) (node (lf 5911824443228325896) (lf 16789062871048) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12886153764588590) (lf 11704337454116) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 28097987217) (lf 8949356815739920) (lf 28097987217) (lf 28097987217)) (node (lf 5444222897855679502) (lf 66649140) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 42515) (lf 6203738284902412) (lf 42515) (lf 42515)) (node (lf 64084156) (lf 12942094397482) (lf 64084156) (lf 64084156))) (node (node (lf 79387) (lf 8740313239693336) (lf 79387) (lf 79387)) (node (lf 25683650215) (lf 15348102357004) (lf 25683650215) (lf 25683650215)) (node (lf 42523) (lf 6909075267811342) (lf 42523) (lf 42523)) (lf 200999))) (node (node (node (lf 52240007) (lf 209263) (lf 52240007) (lf 52240007)) (node (lf 15828072088710) (lf 8951420279105566) (lf 15828072088710) (lf 15828072088710)) (node (lf 8740696625) (lf 16795918460976) (lf 8740696625) (lf 8740696625)) (node (lf 62770855) (lf 13491876431914) (lf 62770855) (lf 62770855))) (node (node (lf 10615537167) (lf 47744566) (lf 10615537167) (lf 10615537167)) (node (lf 14645748269) (lf 8951422158153772) (lf 14645748269) (lf 14645748269)) (node (lf 54892173) (lf 6626774849970184) (lf 54892173) (lf 54892173)) (node (lf 125557) (lf 7330603494040612) (lf 125557) (lf 125557))) (node (node (lf 7121154581) (lf 14176633763864) (lf 7121154581) (lf 7121154581)) (node (lf 10700453749739536) (lf 26893914176) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 16796195850388) (lf 8174475453420556) (lf 16796195850388) (lf 16796195850388)) (node (lf 31769153) (lf 15966568214576) (lf 31769153) (lf 31769153))) (node (node (lf 10069194215795726) (lf 44060700) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8739121705) (lf 28361959444) (lf 8739121705) (lf 8739121705)) (node (lf 48671) (lf 16789066016788) (lf 48671) (lf 48671)) (lf 212277)))) (node (node (node (node (lf 69253) (lf 204101) (lf 69253) (lf 69253)) (node (lf 25946305169) (lf 17066889341980) (lf 25946305169) (lf 25946305169)) (node (lf 47011483) (lf 31730778220) (lf 47011483) (lf 47011483)) (node (lf 124645) (lf 6626776460582932) (lf 124645) (lf 124645))) (node (node (lf 27022135943) (lf 51191824) (lf 27022135943) (lf 27022135943)) (node (lf 7663276553) (lf 27692932136) (lf 7663276553) (lf 7663276553)) (node (lf 13578310213) (lf 16383604743228) (lf 13578310213) (lf 13578310213)) (node (lf 17073763356840) (lf 25543343160) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 10884489743) (lf 20438855696) (lf 10884489743) (lf 10884489743)) (node (lf 31855037069) (lf 17070915889198) (lf 31855037069) (lf 31855037069)) (node (lf 28105873039) (lf 11014211902476) (lf 28105873039) (lf 28105873039)) (node (lf 65400551) (lf 8601226628356132) (lf 65400551) (lf 65400551))) (node (node (lf 40185479) (lf 8737564460603416) (lf 40185479) (lf 40185479)) (node (lf 7664330277) (lf 30118821966) (lf 7664330277) (lf 7664330277)) (node (lf 8670640303869078) (lf 7331287467587596) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 211217) (lf 15968178829368) (lf 211217) (lf 211217)))) (node (node (node (lf 3412485) (lf 217429) (lf 3412485) (lf 3412485)) (node (lf 87715) (lf 17484844941340) (lf 87715) (lf 87715)) (node (lf 96941) (lf 16795915315236) (lf 96941) (lf 96941)) (node (lf 27576901) (lf 8388194101403668) (lf 27576901) (lf 27576901))) (node (node (lf 3938827) (lf 13422887981086) (lf 3938827) (lf 3938827)) (node (lf 8174891678910600) (lf 12530044397612) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 60657287) (lf 11015016163336) (lf 60657287) (lf 60657287)) (node (lf 25028547102764) (lf 15970877886544) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 23798817423) (lf 23123220496) (lf 23798817423) (lf 23798817423)) (node (lf 14911036943) (lf 17480549957684) (lf 14911036943) (lf 14911036943)) (node (lf 54894281) (lf 11428944694284) (lf 54894281) (lf 54894281)) (node (lf 17144231350488) (lf 6274935689863210) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9857679021582344) (lf 7261195211407384) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 15719492133) (lf 14525078206472) (lf 15719492133) (lf 15719492133)) (node (lf 59093705) (lf 15964430716942) (lf 59093705) (lf 59093705)) (lf 213279))) (node (node (node (lf 51714693) (lf 197987) (lf 51714693) (lf 51714693)) (node (lf 85543) (lf 24469072926) (lf 85543) (lf 85543)) (node (lf 25954184863) (lf 14527771484202) (lf 25954184863) (lf 25954184863)) (node (lf 64342693) (lf 12116950016038) (lf 64342693) (lf 64342693))) (node (node (lf 6047408653) (lf 99886) (lf 6047408653) (lf 6047408653)) (node (lf 6588487181) (lf 8738941534502956) (lf 6588487181) (lf 6588487181)) (node (lf 31325522569) (lf 6625950216243208) (lf 31325522569) (lf 31325522569)) (node (lf 34288293583) (lf 8315216164049956) (lf 34288293583) (lf 34288293583))) (node (node (lf 7330465535302796) (lf 27686640656) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 6589012497) (lf 25817546806) (lf 6589012497) (lf 6589012497)) (node (lf 108179) (lf 6696319497816076) (lf 108179) (lf 108179)) (node (lf 33349183) (lf 6909079025907754) (lf 33349183) (lf 33349183))) (node (node (lf 41760403) (lf 34131213336) (lf 41760403) (lf 41760403)) (node (lf 16930540709014) (lf 15349712975884) (lf 16930540709014) (lf 16930540709014)) (node (lf 6237280849675981850) (lf 8386956345506830) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 197931))) (node (node (node (lf 70153) (lf 202101) (lf 70153) (lf 70153)) (node (lf 6587436581) (lf 34132786206) (lf 6587436581) (lf 6587436581)) (node (lf 17070649) (lf 16246163167282) (lf 17070649) (lf 17070649)) (node (lf 119401) (lf 16790411339818) (lf 119401) (lf 119401))) (node (node (lf 27821153927) (lf 50415168) (lf 27821153927) (lf 27821153927)) (node (lf 14641547789) (lf 33331146796) (lf 14641547789) (lf 14641547789)) (node (lf 62235333) (lf 7330599735944200) (lf 62235333) (lf 62235333)) (node (lf 6705586425683814452) (lf 13078728568868) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 28628560531) (lf 17475181230104) (lf 28628560531) (lf 28628560531)) (node (lf 25950507665) (lf 7895893671979072) (lf 25950507665) (lf 25950507665)) (node (lf 45591) (lf 12113433092108) (lf 45591) (lf 45591)) (node (lf 201607) (lf 6697973597108272) (lf 201607) (lf 201607))) (node (node (lf 5155429569463331854) (lf 23099103260) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255314473) (lf 28358766612) (lf 16255314473) (lf 16255314473)) (node (lf 114335) (lf 11289873106964) (lf 114335) (lf 114335)) (lf 214327)))) (node (node (node (node (lf 99973) (lf 213321) (lf 99973) (lf 99973)) (node (lf 13215790084240) (lf 50364444) (lf 13215790084240) (lf 13215790084240)) (node (lf 25279681690) (lf 15347303339044) (lf 25279681690) (lf 25279681690)) (node (lf 124647) (lf 8597101312237588) (lf 124647) (lf 124647))) (node (node (lf 27017941637) (lf 14594741413912) (lf 27017941637) (lf 27017941637)) (node (lf 23800925861) (lf 30108860456) (lf 23800925861) (lf 23800925861)) (node (lf 5840189336398889988) (lf 16248990390376) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 32300651) (lf 32791128120) (lf 32300651) (lf 32300651))) (node (node (lf 10884489737) (lf 37763088) (lf 10884489737) (lf 10884489737)) (node (lf 8316454742348940) (lf 65073198) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 32132402831) (lf 11015017211916) (lf 32132402831) (lf 32132402831)) (node (lf 66973415) (lf 6697147621204006) (lf 66973415) (lf 66973415))) (node (node (lf 41758343) (lf 17062862806040) (lf 41758343) (lf 41758343)) (node (lf 8201201173) (lf 33341632596) (lf 8201201173) (lf 8201201173)) (node (lf 31765077) (lf 11015017736206) (lf 31765077) (lf 31765077)) (node (lf 220433) (lf 16799258171448) (lf 220433) (lf 220433)))) (node (node (node (lf 5511685) (lf 213335) (lf 5511685) (lf 5511685)) (node (lf 5262036981152760836) (lf 22590017566) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8740695583) (lf 29974097958) (lf 8740695583) (lf 8740695583)) (node (lf 28625445) (lf 12116681580580) (lf 28625445) (lf 28625445))) (node (node (lf 37558923) (lf 42810398) (lf 37558923) (lf 37558923)) (node (lf 87595) (lf 15416273430572) (lf 87595) (lf 87595)) (node (lf 14112034373) (lf 11703821554696) (lf 14112034373) (lf 14112034373)) (node (lf 62248621) (lf 5992772710976548) (lf 62248621) (lf 62248621))) (node (node (lf 23794621065) (lf 15412515331088) (lf 23794621065) (lf 23794621065)) (node (lf 8468059663) (lf 15421642156084) (lf 8468059663) (lf 8468059663)) (node (lf 28105872017) (lf 12940773193740) (lf 28105872017) (lf 28105872017)) (node (lf 33484820696) (lf 6908254392180778) (lf 33484820696) (lf 33484820696))) (node (node (lf 21649238665) (lf 8738938850148376) (lf 21649238665) (lf 21649238665)) (node (lf 5552520258781464596) (lf 16246152157192) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 56988313) (lf 6626088460504078) (lf 56988313) (lf 56988313)) (lf 220447))) (node (node (node (lf 3936775) (lf 207209) (lf 3936775) (lf 3936775)) (node (lf 5299825684777029154) (lf 7472302250819614) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 66944695) (lf 16795916888106) (lf 66944695) (lf 66944695)) (node (lf 31252071) (lf 13491339560998) (lf 31252071) (lf 31252071))) (node (node (lf 45423243) (lf 26659) (lf 45423243) (lf 45423243)) (node (lf 14641550885) (lf 26888671276) (lf 14641550885) (lf 14641550885)) (node (lf 8177095005538440) (lf 8314937528044552) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32139496654) (lf 6626778608066596) (lf 32139496654) (lf 32139496654))) (node (node (lf 13380115) (lf 33323806736) (lf 13380115) (lf 13380115)) (node (lf 8737020457) (lf 28501911606) (lf 8737020457) (lf 8737020457)) (node (lf 6128138514200037396) (lf 6626088192068620) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34290130142) (lf 8386822664648746) (lf 34290130142) (lf 34290130142))) (node (node (lf 79499) (lf 13765120637980) (lf 79499) (lf 79499)) (node (lf 7664855593) (lf 29972569102) (lf 7664855593) (lf 7664855593)) (node (lf 104091) (lf 12116141563924) (lf 104091) (lf 104091)) (lf 210223))) (node (node (node (lf 5509489161) (lf 211321) (lf 5509489161) (lf 5509489161)) (node (lf 7663276583) (lf 13216704912424) (lf 7663276583) (lf 7663276583)) (node (lf 25954187953) (lf 28369254456) (lf 25954187953) (lf 25954187953)) (node (lf 6489412817325690920) (lf 13080364874800) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10877042234502) (lf 54101582) (lf 10877042234502) (lf 10877042234502)) (node (lf 31856089771) (lf 30089963566) (lf 31856089771) (lf 31856089771)) (node (lf 31730013380) (lf 6697968228399112) (lf 31730013380) (lf 31730013380)) (node (lf 64349909) (lf 16239836557348) (lf 64349909) (lf 64349909))) (node (node (lf 28494080658) (lf 11565286838296) (lf 28494080658) (lf 28494080658)) (node (lf 25816291472) (lf 30115151936) (lf 25816291472) (lf 25816291472)) (node (lf 114393) (lf 8174887770284044) (lf 114393) (lf 114393)) (node (lf 206083) (lf 8316454725253168) (lf 206083) (lf 206083))) (node (node (lf 25677344399) (lf 28476202012) (lf 25677344399) (lf 25677344399)) (node (lf 16257413657) (lf 16247765915668) (lf 16257413657) (lf 16257413657)) (node (lf 30257295568) (lf 8596276678510612) (lf 30257295568) (lf 30257295568)) (lf 203069)))) (node (node (node (node (lf 99975) (lf 210255) (lf 99975) (lf 99975)) (node (lf 7894515137982608) (lf 14596199980060) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8740170269) (lf 15348377084964) (lf 8740170269) (lf 8740170269)) (node (lf 120515) (lf 12939141607444) (lf 120515) (lf 120515))) (node (node (lf 27022144137) (lf 26220194844) (lf 27022144137) (lf 27022144137)) (node (lf 31319216807) (lf 23099104300) (lf 31319216807) (lf 31319216807)) (node (lf 60140229) (lf 5990982246471688) (lf 60140229) (lf 60140229)) (node (lf 62248651) (lf 15968193531964) (lf 62248651) (lf 62248651))) (node (node (lf 9575653213214728) (lf 7048438636105744) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8468586027) (lf 13768341875764) (lf 8468586027) (lf 8468586027)) (node (lf 8389164252630158) (lf 6202638773266444) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16271600185) (lf 12941557526566) (lf 16271600185) (lf 16271600185))) (node (node (lf 78361) (lf 14588952209432) (lf 78361) (lf 78361)) (node (lf 15717393941) (lf 34150087776) (lf 15717393941) (lf 15717393941)) (node (lf 25473561) (lf 11291506264078) (lf 25473561) (lf 25473561)) (node (lf 214297) (lf 8176268602279996) (lf 214297) (lf 214297)))) (node (node (node (lf 18098693) (lf 207763) (lf 18098693) (lf 18098693)) (node (lf 23264053893) (lf 13215362735134) (lf 23264053893) (lf 23264053893)) (node (lf 17062723103) (lf 14523476500522) (lf 17062723103) (lf 17062723103)) (node (lf 62247653) (lf 13078754262052) (lf 62247653) (lf 62247653))) (node (node (lf 40705675) (lf 51204136) (lf 40705675) (lf 40705675)) (node (lf 10492233063875594) (lf 6767929488075820) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 14114132549) (lf 13490527963144) (lf 14114132549) (lf 14114132549)) (node (lf 122479) (lf 8174203796737060) (lf 122479) (lf 122479))) (node (node (lf 28097979021) (lf 17474107500560) (lf 28097979021) (lf 28097979021)) (node (lf 14914706983) (lf 58769460) (lf 14914706983) (lf 14914706983)) (node (lf 59089553) (lf 16239308101644) (lf 59089553) (lf 59089553)) (node (lf 64346813) (lf 12254898578474) (lf 64346813) (lf 64346813))) (node (node (lf 14864921996436) (lf 26883428376) (lf 14864921996436) (lf 14864921996436)) (node (lf 8470687271) (lf 15346491738124) (lf 8470687271) (lf 8470687271)) (node (lf 47691) (lf 6626775655276558) (lf 47691) (lf 47691)) (lf 204069))) (node (node (node (lf 39654023) (lf 207213) (lf 39654023) (lf 39654023)) (node (lf 31052354215) (lf 26885001246) (lf 31052354215) (lf 31052354215)) (node (lf 98881) (lf 15349722413104) (lf 98881) (lf 98881)) (node (lf 61198023) (lf 12117486886954) (lf 61198023) (lf 61198023))) (node (node (lf 73231) (lf 34142485556) (lf 73231) (lf 73231)) (node (lf 8200149541) (lf 27693980716) (lf 8200149541) (lf 8200149541)) (node (lf 106187) (lf 6696731277808648) (lf 106187) (lf 106187)) (node (lf 32303731) (lf 8597103459721252) (lf 32303731) (lf 32303731))) (node (node (lf 40708755) (lf 20413167640) (lf 40708755) (lf 40708755)) (node (lf 5478632320136138768) (lf 8741141899952182) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 16796599297220) (lf 6626363069977612) (lf 16796599297220) (lf 16796599297220)) (node (lf 17556546632894) (lf 8597242509288496) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 9998691925767188) (lf 17475986537500) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8739122713) (lf 29967806478) (lf 8739122713) (lf 8739122713)) (node (lf 24422941) (lf 13490531108884) (lf 24422941) (lf 24422941)) (lf 203057))) (node (node (node (lf 4757210232804084740) (lf 199555) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14107824679) (lf 6767928951204904) (lf 14107824679) (lf 14107824679)) (node (lf 25953925296) (lf 31733897272) (lf 25953925296) (lf 25953925296)) (node (lf 33481412265) (lf 16241460828208) (lf 33481412265) (lf 33481412265))) (node (node (lf 14177456430726) (lf 17483244043348) (lf 14177456430726) (lf 14177456430726)) (node (lf 31855040141) (lf 47737902) (lf 31855040141) (lf 31855040141)) (node (lf 31730010252) (lf 8386818101245960) (lf 31730010252) (lf 31730010252)) (node (lf 17075377129684) (lf 7331290688813092) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 77335) (lf 22588444696) (lf 77335) (lf 77335)) (node (lf 10770135703634962) (lf 8953898743689280) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 108231) (lf 6626912825795596) (lf 108231) (lf 108231)) (node (lf 222127) (lf 15966836650034) (lf 222127) (lf 222127))) (node (node (lf 7824008820894862) (lf 25786607644) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 50166451) (lf 29975199786) (lf 50166451) (lf 50166451)) (node (lf 15491735330976) (lf 6274520420209684) (lf 15491735330976) (lf 15491735330976)) (lf 213313))))) (node (node (node (node (node (lf 5639) (lf 198981) (lf 5639) (lf 5639)) (node (lf 25946308241) (lf 13218583964700) (lf 25946308241) (lf 25946308241)) (node (lf 49632923) (lf 28369305660) (lf 49632923) (lf 49632923)) (node (lf 6381115388755739682) (lf 8596688995374100) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 4758337233298133508) (lf 211867) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 7661177353) (lf 8738940997632040) (lf 7661177353) (lf 7661177353)) (node (lf 102083) (lf 15971287879740) (lf 102083) (lf 102083)) (node (lf 17073763371208) (lf 16241729263666) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 10876100109) (lf 66668158) (lf 10876100109) (lf 10876100109)) (node (lf 31856089741) (lf 17068231524398) (lf 31856089741) (lf 31856089741)) (node (lf 6020685853485732878) (lf 8317823746088968) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6741826535768509494) (lf 8316590553594916) (lf 6741826535768509494) (lf 6741826535768509494))) (node (node (lf 14433815) (lf 7470927055968280) (lf 14433815) (lf 14433815)) (node (lf 63794867) (lf 33338486856) (lf 63794867) (lf 63794867)) (node (lf 126663) (lf 16786373242892) (lf 126663) (lf 126663)) (node (lf 198925) (lf 8601228507404338) (lf 198925) (lf 198925)))) (node (node (node (lf 99987) (lf 211285) (lf 99987) (lf 99987)) (node (lf 26147) (lf 17483234322460) (lf 26147) (lf 26147)) (node (lf 11122667827517468) (lf 15972892200996) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 117349) (lf 8597925945964564) (lf 117349) (lf 117349))) (node (node (lf 7048439728771718) (lf 83484) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31319216777) (lf 45112364) (lf 31319216777) (lf 31319216777)) (node (lf 52792967) (lf 11014210853896) (lf 52792967) (lf 52792967)) (node (lf 16386972554410) (lf 15969267273796) (lf 16386972554410) (lf 16386972554410))) (node (node (lf 21647138441) (lf 6767238535206928) (lf 21647138441) (lf 21647138441)) (node (lf 14911036967) (lf 15418957791284) (lf 14911036967) (lf 14911036967)) (node (lf 13040393745) (lf 8313701114325004) (lf 13040393745) (lf 13040393745)) (node (lf 6777679273082794040) (lf 7331290957248550) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 9857679021583380) (lf 7049401782529048) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 15718443557) (lf 14522662278152) (lf 15718443557) (lf 15718443557)) (node (lf 56994505) (lf 12940773718030) (lf 56994505) (lf 56994505)) (lf 215325))) (node (node (node (lf 51712645) (lf 218465) (lf 51712645) (lf 51712645)) (node (lf 8033879178167428) (lf 41445406) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 50691767) (lf 15349720840234) (lf 50691767) (lf 50691767)) (node (lf 62245573) (lf 16377289169956) (lf 62245573) (lf 62245573))) (node (node (lf 72205) (lf 51144750) (lf 72205) (lf 72205)) (node (lf 88621) (lf 8949360573836332) (lf 88621) (lf 88621)) (node (lf 5912387943877872648) (lf 5992631513925640) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12885122300288046) (lf 6626366291203108) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 6203464102779016) (lf 7261194137665552) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 90673) (lf 17488066179124) (lf 90673) (lf 90673)) (node (lf 109267) (lf 6274107029604364) (lf 109267) (lf 109267)) (node (lf 64084156) (lf 16240641863722) (lf 64084156) (lf 64084156))) (node (node (lf 8141339) (lf 8951419473799192) (lf 8141339) (lf 8141339)) (node (lf 24608853655) (lf 28356669452) (lf 24608853655) (lf 24608853655)) (node (lf 63051) (lf 7331287736023054) (lf 63051) (lf 63051)) (lf 202023))) (node (node (node (lf 43855495) (lf 218023) (lf 43855495) (lf 43855495)) (node (lf 8104935117636742) (lf 30106239006) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17071673) (lf 28366630962) (lf 17071673) (lf 17071673)) (node (lf 64868007) (lf 14316510158890) (lf 64868007) (lf 64868007))) (node (node (lf 4865508142411944966) (lf 51211318) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14642600461) (lf 30109909036) (lf 14642600461) (lf 14642600461)) (node (lf 62232261) (lf 6697143594672136) (lf 62232261) (lf 62232261)) (node (lf 16271074901) (lf 8315765919867940) (lf 16271074901) (lf 16271074901))) (node (node (lf 11416121877) (lf 14588952197144) (lf 11416121877) (lf 11416121877)) (node (lf 25950509737) (lf 8739493974675520) (lf 25950509737) (lf 25950509737)) (node (lf 48729) (lf 8315212942824460) (lf 48729) (lf 48729)) (node (lf 51572699200) (lf 16241447170096) (lf 51572699200) (lf 51572699200))) (node (node (lf 10069198377858070) (lf 17065010286620) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8739121689) (lf 14521860114452) (lf 8739121689) (lf 8739121689)) (node (lf 115423) (lf 5992633124538388) (lf 115423) (lf 115423)) (lf 219445)))) (node (node (node (node (lf 71301) (lf 206149) (lf 71301) (lf 71301)) (node (lf 30241272465) (lf 13769684058140) (lf 30241272465) (lf 30241272465)) (node (lf 25550742698) (lf 32804520052) (lf 25550742698) (lf 25550742698)) (node (lf 117443) (lf 6697145205284884) (lf 117443) (lf 117443))) (node (node (lf 20573393541) (lf 26212317208) (lf 20573393541) (lf 20573393541)) (node (lf 14107828777) (lf 28498241576) (lf 14107828777) (lf 14107828777)) (node (lf 11427678725) (lf 16385215355964) (lf 11427678725) (lf 11427678725)) (node (lf 17073762832552) (lf 26348652600) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 6581131785) (lf 8947295231422480) (lf 6581131785) (lf 6581131785)) (node (lf 6626779844921484) (lf 58769454) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 32132931215) (lf 5991120222297100) (lf 32132931215) (lf 32132931215)) (node (lf 65400503) (lf 6626366559638566) (lf 65400503) (lf 65400503))) (node (node (lf 48050839) (lf 8948670694709272) (lf 48050839) (lf 48050839)) (node (lf 7664330261) (lf 33340059726) (lf 7664330261) (lf 7664330261)) (node (lf 111193) (lf 8175712404011020) (lf 111193) (lf 111193)) (node (lf 213265) (lf 16243057784888) (lf 213265) (lf 213265)))) (node (node (node (lf 5509637) (lf 218453) (lf 5509637) (lf 5509637)) (node (lf 91811) (lf 65073180) (lf 91811) (lf 91811)) (node (lf 50690733) (lf 16797525927972) (lf 50690733) (lf 50690733)) (node (lf 27576869) (lf 8601224480872468) (lf 27576869) (lf 27576869))) (node (node (lf 11278859) (lf 26213899294) (lf 11278859) (lf 11278859)) (node (lf 15965644998792) (lf 13217241786412) (lf 15965644998792) (lf 15965644998792)) (node (lf 8106588688450694) (lf 7328538151626760) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 25028547102764) (lf 16248977021032) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 28093784719) (lf 8737563386861584) (lf 28093784719) (lf 28093784719)) (node (lf 8468059687) (lf 52465716) (lf 8468059687) (lf 8468059687)) (node (lf 59089615) (lf 11703822603276) (lf 59089615) (lf 59089615)) (node (lf 33484826856) (lf 12117459623978) (lf 33484826856) (lf 33484826856))) (node (node (lf 21649239701) (lf 7472301445513240) (lf 21649239701) (lf 21649239701)) (node (lf 15719492117) (lf 15349711927304) (lf 15719492117) (lf 15719492117)) (node (lf 65389273) (lf 16376747580430) (lf 65389273) (lf 65389273)) (lf 215327))) (node (node (node (lf 43330181) (lf 207203) (lf 43330181) (lf 43330181)) (node (lf 7394316839) (lf 8738252460682270) (lf 7394316839) (lf 7394316839)) (node (lf 34276212407) (lf 15971283161130) (lf 34276212407) (lf 34276212407)) (node (lf 60132005) (lf 12254388970534) (lf 60132005) (lf 60132005))) (node (node (lf 9432437527680004) (lf 34142485550) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14642600491) (lf 8950047768608812) (lf 14642600491) (lf 14642600491)) (node (lf 31327621769) (lf 8314800089090056) (lf 31327621769) (lf 31327621769)) (node (lf 34288291535) (lf 8596691142857764) (lf 34288291535) (lf 34288291535))) (node (node (lf 7330465535302792) (lf 28491950096) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 8737021481) (lf 8738942876680246) (lf 8737021481) (lf 8737021481)) (node (lf 109141) (lf 7329638200133644) (lf 109141) (lf 109141)) (node (lf 17077956207) (lf 7331291494119466) (lf 17077956207) (lf 17077956207))) (node (node (lf 41760395) (lf 21220047900) (lf 41760395) (lf 41760395)) (node (lf 16929599868054) (lf 14526153000972) (lf 16929599868054) (lf 16929599868054)) (node (lf 114379) (lf 11291507836948) (lf 114379) (lf 114379)) (lf 199979))) (node (node (node (lf 3359904263) (lf 205173) (lf 3359904263) (lf 3359904263)) (node (lf 7661178405) (lf 8953894180286494) (lf 7661178405) (lf 7661178405)) (node (lf 17070641) (lf 16247773780018) (lf 17070641) (lf 17070641)) (node (lf 16267907625) (lf 12255731147824) (lf 16267907625) (lf 16267907625))) (node (node (lf 27824824975) (lf 51216448) (lf 27824824975) (lf 27824824975)) (node (lf 14645746189) (lf 34136456236) (lf 14645746189) (lf 14645746189)) (node (lf 54889101) (lf 12937530994696) (lf 54889101) (lf 54889101)) (node (lf 13096848483985460) (lf 13491047002148) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 28628560517) (lf 6766277536267288) (lf 28628560517) (lf 28628560517)) (node (lf 13217941246096) (lf 28504533056) (lf 13217941246096) (lf 13217941246096)) (node (lf 36375) (lf 6626775386841100) (lf 36375) (lf 36375)) (node (lf 201987) (lf 6909079831214128) (lf 201987) (lf 201987))) (node (node (lf 21650814607) (lf 14591636559900) (lf 21650814607) (lf 21650814607)) (node (lf 16255314457) (lf 14525081352212) (lf 16255314457) (lf 16255314457)) (node (lf 115297) (lf 6625951826855956) (lf 115297) (lf 115297)) (lf 198969)))) (node (node (node (node (lf 71303) (lf 214345) (lf 71303) (lf 71303)) (node (lf 15414813339792) (lf 17068231524380) (lf 15414813339792) (lf 15414813339792)) (node (lf 25548117146) (lf 14523474927652) (lf 25548117146) (lf 25548117146)) (node (lf 118467) (lf 12251945788436) (lf 118467) (lf 118467))) (node (node (lf 22722978441) (lf 51195928) (lf 22722978441) (lf 22722978441)) (node (lf 22726658697) (lf 33330098216) (lf 22726658697) (lf 22726658697)) (node (lf 11406619796866052) (lf 16799283079276) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 29152843) (lf 13081975487548) (lf 29152843) (lf 29152843))) (node (node (lf 9575649051678728) (lf 6766276462525456) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8316454338906252) (lf 66649134) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8389164252632262) (lf 5780426305054732) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 66973367) (lf 8174891259944998) (lf 66973367) (lf 66973367))) (node (node (lf 48053911) (lf 12527360043032) (lf 48053911) (lf 48053911)) (node (lf 15719492147) (lf 34146942036) (lf 15719492147) (lf 15719492147)) (node (lf 23374361) (lf 5991532807596046) (lf 23374361) (lf 23374361)) (node (lf 214291) (lf 7331431348993084) (lf 214291) (lf 214291)))) (node (node (node (lf 9705989) (lf 214359) (lf 9705989) (lf 9705989)) (node (lf 5263726381306497570) (lf 7259821627168798) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 17062723127) (lf 14525086070822) (lf 17062723127) (lf 17062723127)) (node (lf 30722629) (lf 12254120535076) (lf 30722629) (lf 30722629))) (node (node (lf 40704651) (lf 51199006) (lf 40704651) (lf 40704651)) (node (lf 10488109895271434) (lf 45115436) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 9816541705) (lf 12116138418184) (lf 9816541705) (lf 9816541705)) (node (lf 121573) (lf 6203878945082404) (lf 121573) (lf 121573))) (node (node (lf 28089588361) (lf 37772304) (lf 28089588361) (lf 28089588361)) (node (lf 14914706987) (lf 55617588) (lf 14914706987) (lf 14914706987)) (node (lf 30253883025) (lf 13078212148236) (lf 30253883025) (lf 30253883025)) (node (lf 33484296408) (lf 8174891796815914) (lf 33484296408) (lf 33484296408))) (node (node (lf 29165431433) (lf 8950045084254232) (lf 29165431433) (lf 29165431433)) (node (lf 93751) (lf 14519710525452) (lf 93751) (lf 93751)) (node (lf 65385113) (lf 6204150870201358) (lf 65385113) (lf 65385113)) (lf 198949))) (node (node (node (lf 10228231) (lf 209257) (lf 10228231) (lf 10228231)) (node (lf 5299825134215644166) (lf 25811255326) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 66944671) (lf 28366106672) (lf 66944671) (lf 66944671)) (node (lf 29150759) (lf 15965240741926) (lf 29150759) (lf 29150759))) (node (node (lf 38083205) (lf 83508) (lf 38083205) (lf 38083205)) (node (lf 8199099917) (lf 8950597524426796) (lf 8199099917) (lf 8199099917)) (node (lf 8177644761352328) (lf 6204150064894984) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34154075342) (lf 6697147352768548) (lf 34154075342) (lf 34154075342))) (node (node (lf 13383187) (lf 34129116176) (lf 13383187) (lf 13383187)) (node (lf 6588486161) (lf 8740317266225206) (lf 6588486161) (lf 6588486161)) (node (lf 6128983214411523092) (lf 6204150601765900) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34290121918) (lf 8316591358901290) (lf 34290121918) (lf 34290121918))) (node (node (lf 8194894349) (lf 14177439071260) (lf 8194894349) (lf 8194894349)) (node (lf 7664855577) (lf 15346492262414) (lf 7664855577) (lf 7664855577)) (node (lf 29851489434) (lf 12253580518420) (lf 29851489434) (lf 29851489434)) (lf 216367))) (node (node (node (lf 9804456457) (lf 213369) (lf 9804456457) (lf 9804456457)) (node (lf 6587436553) (lf 44063784) (lf 6587436553) (lf 6587436553)) (node (lf 25954187937) (lf 29979867192) (lf 25954187937) (lf 25954187937)) (node (lf 12674634408824872) (lf 13492681738288) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 7258857692533894) (lf 15421668114516) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25412589221) (lf 26670) (lf 25412589221) (lf 25412589221)) (node (lf 27970341004) (lf 6909074462504968) (lf 27970341004) (lf 27970341004)) (node (lf 65399525) (lf 16789594468388) (lf 65399525) (lf 65399525))) (node (node (lf 14588969297028) (lf 6415121007530008) (lf 14588969297028) (lf 14588969297028)) (node (lf 25816289424) (lf 8741143242129472) (lf 25816289424) (lf 25816289424)) (node (lf 111303) (lf 8315625259687948) (lf 111303) (lf 111303)) (node (lf 207763) (lf 8386823469955120) (lf 207763) (lf 207763))) (node (node (lf 7821947101064334) (lf 23580) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5622748059043647512) (lf 28363014180) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 15491735330976) (lf 11427312061460) (lf 15491735330976) (lf 15491735330976)) (lf 205117)))) (node (node (node (node (lf 75403) (lf 215375) (lf 75403) (lf 75403)) (node (lf 15418974875792) (lf 54041628) (lf 15418974875792) (lf 15418974875792)) (node (lf 8740166173) (lf 28362960932) (lf 8740166173) (lf 8740166173)) (node (lf 120483) (lf 13076581085204) (lf 120483) (lf 120483))) (node (node (lf 5921439234722948) (lf 26222821404) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31317118601) (lf 12530044394540) (lf 31317118601) (lf 31317118601)) (node (lf 8036632260609156) (lf 6202088480577544) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62248619) (lf 16243071440956) (lf 62248619) (lf 62248619))) (node (node (lf 19499129481) (lf 22586347536) (lf 19499129481) (lf 19499129481)) (node (lf 6589011471) (lf 15417615608884) (lf 6589011471) (lf 6589011471)) (node (lf 8389164117101710) (lf 6273007517968396) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31779433) (lf 13078997004326) (lf 31779433) (lf 31779433))) (node (node (lf 7656975881) (lf 39872536) (lf 7656975881) (lf 7656975881)) (node (lf 8202250789) (lf 34156379256) (lf 8202250789) (lf 8202250789)) (node (lf 31765065) (lf 11428945218574) (lf 31765065) (lf 31765065)) (node (lf 217369) (lf 8387374836385852) (lf 217369) (lf 217369)))) (node (node (node (lf 18106885) (lf 211297) (lf 18106885) (lf 18106885)) (node (lf 30781297317) (lf 15414394379294) (lf 30781297317) (lf 30781297317)) (node (lf 8470158879) (lf 15348110221354) (lf 8470158879) (lf 8470158879)) (node (lf 64344805) (lf 13491071125540) (lf 64344805) (lf 64344805))) (node (node (lf 44899979) (lf 45172268) (lf 44899979) (lf 44899979)) (node (lf 10492233332311050) (lf 7260510700989484) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 10890807817) (lf 14315161690120) (lf 10890807817) (lf 10890807817)) (node (lf 14926257711) (lf 8314941286140964) (lf 14926257711) (lf 14926257711))) (node (node (lf 23798817417) (lf 7893825645210640) (lf 23798817417) (lf 23798817417)) (node (lf 14910508559) (lf 17072526508084) (lf 14910508559) (lf 14910508559)) (node (lf 30253879953) (lf 16376747056140) (lf 30253879953) (lf 30253879953)) (node (lf 125164) (lf 6626916852327466) (lf 125164) (lf 125164))) (node (node (lf 14863981684872) (lf 27688737816) (lf 14863981684872) (lf 14863981684872)) (node (lf 5588619561984091158) (lf 14522663326732) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 63069) (lf 8385994272825358) (lf 63069) (lf 63069)) (lf 207141))) (node (node (node (lf 43848327) (lf 209261) (lf 43848327) (lf 43848327)) (node (lf 31052353159) (lf 27690310686) (lf 31052353159) (lf 31052353159)) (node (lf 8740698681) (lf 14526162438192) (lf 8740698681) (lf 8740698681)) (node (lf 61197991) (lf 12254925841450) (lf 61197991) (lf 61197991))) (node (node (lf 6316368399) (lf 13426115510326) (lf 6316368399) (lf 6316368399)) (node (lf 6588484109) (lf 8951009841290284) (lf 6588484109) (lf 6588484109)) (node (lf 120523) (lf 7330049980126216) (lf 120523) (lf 120523)) (node (lf 30729779) (lf 12254093272100) (lf 30729779) (lf 30729779))) (node (node (lf 47000211) (lf 20414740504) (lf 47000211) (lf 47000211)) (node (lf 10700453750265896) (lf 8952248134058038) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 14872050501780) (lf 6696731814679564) (lf 14872050501780) (lf 14872050501780)) (node (lf 33354337) (lf 12942899703856) (lf 33354337) (lf 33354337))) (node (node (lf 9998691925767180) (lf 22562230300) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 16257413687) (lf 14525079779342) (lf 16257413687) (lf 16257413687)) (node (lf 49759) (lf 15964432289812) (lf 49759) (lf 49759)) (lf 197939))) (node (node (node (lf 4758336132710927364) (lf 200059) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14103629321) (lf 24471694376) (lf 14103629321) (lf 14103629321)) (node (lf 25953925280) (lf 32804497464) (lf 25953925280) (lf 25953925280)) (node (lf 31333388969) (lf 16791216646192) (lf 31333388969) (lf 31333388969))) (node (node (lf 14177456166022) (lf 17483252431956) (lf 14177456166022) (lf 14177456166022)) (node (lf 25413638821) (lf 17066889341998) (lf 25413638821) (lf 25413638821)) (node (lf 106063) (lf 7331424369671176) (lf 106063) (lf 106063)) (node (lf 126583) (lf 8175715625236516) (lf 126583) (lf 126583))) (node (node (lf 6565395) (lf 11840164747288) (lf 6565395) (lf 6565395)) (node (lf 10774259140945442) (lf 27701320776) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 126675) (lf 8315762698642444) (lf 126675) (lf 126675)) (node (lf 198921) (lf 16241715605554) (lf 198921) (lf 198921))) (node (node (lf 7824008685366414) (lf 27669325852) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50166443) (lf 28366159920) (lf 50166443) (lf 50166443)) (node (lf 52837) (lf 11702189970452) (lf 52837) (lf 52837)) (lf 215361))))) (node (node (node (node (node (lf 9735) (lf 200005) (lf 9735) (lf 9735)) (node (lf 30241275537) (lf 14592978742300) (lf 30241275537) (lf 30241275537)) (node (lf 50161323) (lf 28371402820) (lf 50161323) (lf 50161323)) (node (lf 118501) (lf 6274932737073172) (lf 118501) (lf 118501))) (node (node (lf 20573393543) (lf 199041) (lf 20573393543) (lf 20573393543)) (node (lf 14107824677) (lf 26887622696) (lf 14107824677) (lf 14107824677)) (node (lf 104131) (lf 15972898492476) (lf 104131) (lf 104131)) (node (lf 17073763371176) (lf 16791485081650) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 6581132809) (lf 66684542) (lf 6581132809) (lf 6581132809)) (node (lf 25412586125) (lf 17480549957678) (lf 25412586125) (lf 25412586125)) (node (lf 6020685853485730830) (lf 8388192490790920) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65400563) (lf 8599302482993188) (lf 65400563) (lf 65400563))) (node (node (lf 40185491) (lf 7893139524179992) (lf 40185491) (lf 40185491)) (node (lf 16654588003474) (lf 34143796296) (lf 16654588003474) (lf 16654588003474)) (node (lf 102039) (lf 6697968765270028) (lf 102039) (lf 102039)) (node (lf 206093) (lf 13081949796408) (lf 206093) (lf 206093)))) (node (node (node (lf 6836920372497540) (lf 212309) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 84643) (lf 58769436) (lf 84643) (lf 84643)) (node (lf 50690733) (lf 16247770109988) (lf 50690733) (lf 50690733)) (node (lf 28627557) (lf 8386957150813204) (lf 28627557) (lf 28627557))) (node (node (lf 7048439728771716) (lf 99868) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 12117354301576) (lf 17065547160620) (lf 12117354301576) (lf 12117354301576)) (node (lf 60661447) (lf 6624438387743752) (lf 60661447) (lf 60661447)) (node (lf 121453) (lf 16244145182788) (lf 121453) (lf 121453))) (node (node (lf 23794622089) (lf 7048713514014736) (lf 23794622089) (lf 23794622089)) (node (lf 8468585999) (lf 50364468) (lf 8468585999) (lf 8468585999)) (node (lf 13040390673) (lf 8595176093132812) (lf 13040390673) (lf 13040390673)) (node (lf 33485089513) (lf 8175715893671974) (lf 33485089513) (lf 33485089513))) (node (node (lf 5047131659050690568) (lf 24467500056) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 15718443541) (lf 15348101308424) (lf 15718443541) (lf 15718443541)) (node (lf 65385173) (lf 13490529536014) (lf 65385173) (lf 65385173)) (lf 220445))) (node (node (node (lf 39131781) (lf 220075) (lf 39131781) (lf 39131781)) (node (lf 15690632610948) (lf 6767927609027614) (lf 15690632610948) (lf 15690632610948)) (node (lf 50691743) (lf 14525355555882) (lf 50691743) (lf 50691743)) (node (lf 62245541) (lf 16789606033444) (lf 62245541) (lf 62245541))) (node (node (lf 3896777227) (lf 28505319470) (lf 3896777227) (lf 3896777227)) (node (lf 6588487205) (lf 7894516598079532) (lf 6588487205) (lf 6588487205)) (node (lf 5912387943877871624) (lf 6274106492733448) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12886153764576302) (lf 6696735035905060) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 7329364009621640) (lf 25807585296) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 6589012521) (lf 7472305472045110) (lf 6589012521) (lf 6589012521)) (node (lf 108227) (lf 11288799365132) (lf 108227) (lf 108227)) (node (lf 130687) (lf 16790399774762) (lf 130687) (lf 130687))) (node (node (lf 7616019) (lf 30104666136) (lf 7616019) (lf 7616019)) (node (lf 33199842983) (lf 29967282188) (lf 33199842983) (lf 33199842983)) (node (lf 38427) (lf 8175712672446478) (lf 38427) (lf 38427)) (lf 207143))) (node (node (node (lf 52252295) (lf 199029) (lf 52252295) (lf 52252295)) (node (lf 15829951136902) (lf 8952244912832542) (lf 15829951136902) (lf 15829951136902)) (node (lf 17071665) (lf 29977243698) (lf 17071665) (lf 17071665)) (node (lf 60657319) (lf 15965777612842) (lf 60657319) (lf 60657319))) (node (node (lf 21378702987) (lf 17480967322678) (lf 21378702987) (lf 21378702987)) (node (lf 8199096845) (lf 8741140557774892) (lf 8199096845) (lf 8199096845)) (node (lf 53316237) (lf 7330462296989704) (lf 53316237) (lf 53316237)) (node (lf 16271059509) (lf 8597240898675748) (lf 16271059509) (lf 16271059509))) (node (node (lf 11422413333) (lf 39860248) (lf 11422413333) (lf 11422413333)) (node (lf 23801975441) (lf 27699223616) (lf 23801975441) (lf 23801975441)) (node (lf 45639) (lf 8596687921632268) (lf 45639) (lf 45639)) (node (lf 197891) (lf 16378886647856) (lf 197891) (lf 197891))) (node (node (lf 10069198377858062) (lf 17477328719900) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16257413685) (lf 14522665423892) (lf 16257413685) (lf 16257413685)) (node (lf 114383) (lf 6203739358644244) (lf 114383) (lf 114383)) (lf 220469)))) (node (node (node (node (lf 75397) (lf 209221) (lf 75397) (lf 75397)) (node (lf 30249665177) (lf 14594320924700) (lf 30249665177) (lf 30249665177)) (node (lf 25550742682) (lf 15346766466084) (lf 25550742682) (lf 25550742682)) (node (lf 117411) (lf 8315626333429780) (lf 117411) (lf 117411))) (node (node (lf 22720877189) (lf 13421544225816) (lf 22720877189) (lf 22720877189)) (node (lf 14105727497) (lf 8740315387177000) (lf 14105727497) (lf 14105727497)) (node (lf 11406619797654082) (lf 16795921606716) (lf 11406619797654082) (lf 11406619797654082)) (node (lf 120427) (lf 31180509240) (lf 120427) (lf 120427))) (node (node (lf 10876099081) (lf 19339425808) (lf 10876099081) (lf 10876099081)) (node (lf 8316454742348964) (lf 17072526508078) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 27836386959) (lf 6202226456402956) (lf 27836386959) (lf 27836386959)) (node (lf 66973427) (lf 12116922753062) (lf 66973427) (lf 66973427))) (node (node (lf 41758355) (lf 20414749720) (lf 41758355) (lf 41758355)) (node (lf 15718443571) (lf 34145369166) (lf 15718443571) (lf 15718443571)) (node (lf 25473621) (lf 8316449893414924) (lf 25473621) (lf 25473621)) (node (lf 215313) (lf 16380497262648) (lf 215313) (lf 215313)))) (node (node (node (lf 9703941) (lf 221525) (lf 9703941) (lf 9703941)) (node (lf 84517) (lf 66649116) (lf 84517) (lf 84517)) (node (lf 97855) (lf 14522670142502) (lf 97855) (lf 97855)) (node (lf 30726757) (lf 11429486808100) (lf 30726757) (lf 30726757))) (node (node (lf 7085579) (lf 12528863702046) (lf 7085579) (lf 7085579)) (node (lf 15966585310344) (lf 14179318130732) (lf 15966585310344) (lf 15966585310344)) (node (lf 102985) (lf 11291504691208) (lf 102985) (lf 102985)) (node (lf 25028547102764) (lf 16798732839016) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 28097979023) (lf 8948669620967440) (lf 28097979023) (lf 28097979023)) (node (lf 6319525391) (lf 17069305270324) (lf 6319525391) (lf 6319525391)) (node (lf 54894225) (lf 12116139466764) (lf 54894225) (lf 54894225)) (node (lf 33484826840) (lf 6626779413372970) (lf 33484826840) (lf 33484826840))) (node (node (lf 20574972553) (lf 7894513913724952) (lf 20574972553) (lf 20574972553)) (node (lf 15717386773) (lf 14527762571272) (lf 15717386773) (lf 15717386773)) (node (lf 59093657) (lf 6274107298039822) (lf 59093657) (lf 59093657)) (lf 217375))) (node (node (node (lf 51718789) (lf 199017) (lf 51718789) (lf 51718789)) (node (lf 13838868007) (lf 7050089782607902) (lf 13838868007) (lf 13838868007)) (node (lf 34276212383) (lf 16246161070122) (lf 34276212383) (lf 34276212383)) (node (lf 29151847) (lf 22322114598) (lf 29151847) (lf 29151847))) (node (node (lf 9432439138292740) (lf 24470383668) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 8199099941) (lf 7261747651579948) (lf 8199099941) (lf 8199099941)) (node (lf 8177645701663940) (lf 6626087655197704) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17486886587598) (lf 6274934884556836) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 7330465535301768) (lf 30102568976) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 6589010449) (lf 26891292726) (lf 6589010449) (lf 6589010449)) (node (lf 15725791765) (lf 8314800625960972) (lf 15725791765) (lf 15725791765)) (node (lf 6885977045520137278) (lf 8175716430542890) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 81563) (lf 12528165338140) (lf 81563) (lf 81563)) (node (lf 16930540702870) (lf 16385202773004) (lf 16930540702870) (lf 16930540702870)) (node (lf 108235) (lf 11428946791444) (lf 108235) (lf 108235)) (lf 203051))) (node (node (node (lf 3359904261) (lf 201079) (lf 3359904261) (lf 3359904261)) (node (lf 5513169417) (lf 11842312230952) (lf 5513169417) (lf 5513169417)) (node (lf 17068593) (lf 16795918985266) (lf 17068593) (lf 17068593)) (node (lf 12674634408839208) (lf 23664291888) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27824823947) (lf 17480969944128) (lf 27824823947) (lf 27824823947)) (node (lf 23801976485) (lf 8953896059334700) (lf 23801976485) (lf 23801976485)) (node (lf 62235277) (lf 14311925772296) (lf 62235277) (lf 62235277)) (node (lf 65399539) (lf 14315683868708) (lf 65399539) (lf 65399539))) (node (node (lf 20440228996) (lf 21246262296) (lf 20440228996) (lf 20440228996)) (node (lf 25816291496) (lf 8740318608402496) (lf 25816291496) (lf 25816291496)) (node (lf 6165082517612825622) (lf 6697144131543052) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 203659) (lf 7331292299425840) (lf 203659) (lf 203659))) (node (node (lf 25677872783) (lf 45111324) (lf 25677872783) (lf 25677872783)) (node (lf 8739115545) (lf 14525349788692) (lf 8739115545) (lf 8739115545)) (node (lf 12391577405141072) (lf 6696320571557908) (lf 12391577405141072) (lf 12391577405141072)) (lf 205113)))) (node (node (node (node (lf 75399) (lf 216393) (lf 75399) (lf 75399)) (node (lf 15418974878872) (lf 17480549957660) (lf 15418974878872) (lf 15418974878872)) (node (lf 96829) (lf 15348108648484) (lf 96829) (lf 96829)) (node (lf 118435) (lf 8315763772384276) (lf 118435) (lf 118435))) (node (node (lf 27017945737) (lf 51141660) (lf 27017945737) (lf 27017945737)) (node (lf 31317118629) (lf 34135407656) (lf 31317118629) (lf 31317118629)) (node (lf 55939781) (lf 11013942417416) (lf 55939781) (lf 55939781)) (node (lf 29152811) (lf 13494292351036) (lf 29152811) (lf 29152811))) (node (node (lf 9575653213215756) (lf 7892176377756688) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8316454742345868) (lf 17488066179118) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 7825252091006094) (lf 5850795049756684) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64868023) (lf 8385997494050854) (lf 64868023) (lf 64868023))) (node (node (lf 48049799) (lf 13214557431832) (lf 48049799) (lf 48049799)) (node (lf 7126927893) (lf 8953901428043860) (lf 7126927893) (lf 7126927893)) (node (lf 25473609) (lf 6624851509913614) (lf 25473609) (lf 25473609)) (node (lf 211225) (lf 8386962519522364) (lf 211225) (lf 211225)))) (node (node (node (lf 18094597) (lf 210267) (lf 18094597) (lf 18094597)) (node (lf 5263725831013024772) (lf 7893140329486366) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740691487) (lf 15349719791654) (lf 8740691487) (lf 8740691487)) (node (lf 30722597) (lf 22053679140) (lf 30722597) (lf 30722597))) (node (node (lf 44898955) (lf 17480961031198) (lf 44898955) (lf 44898955)) (node (lf 10492233332577826) (lf 17065547163692) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 10890808841) (lf 21510516744) (lf 10890808841) (lf 10890808841)) (node (lf 62245549) (lf 11429459545124) (lf 62245549) (lf 62245549))) (node (node (lf 23798817421) (lf 15412515334160) (lf 23798817421) (lf 23798817421)) (node (lf 14910510607) (lf 17070915889204) (lf 14910510607) (lf 14910510607)) (node (lf 59089609) (lf 13490529011724) (lf 59089609) (lf 59089609)) (node (lf 33355371) (lf 8315629286219818) (lf 33355371) (lf 33355371))) (node (node (lf 29167530633) (lf 7472851201331224) (lf 29167530633) (lf 29167530633)) (node (lf 8470687283) (lf 28361955340) (lf 8470687283) (lf 8470687283)) (node (lf 48733) (lf 6626363338413070) (lf 48733) (lf 48733)) (lf 199973))) (node (node (node (lf 10231303) (lf 199021) (lf 10231303) (lf 10231303)) (node (lf 5299825683971458054) (lf 8738939655454750) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275683999) (lf 29976719408) (lf 34275683999) (lf 34275683999)) (node (lf 62771943) (lf 16240118650918) (lf 62771943) (lf 62771943))) (node (node (lf 45425293) (lf 34356) (lf 45425293) (lf 45425293)) (node (lf 14645746219) (lf 7473266202549292) (lf 14645746219) (lf 14645746219)) (node (lf 8177645701663880) (lf 11700579357704) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34154073294) (lf 8174890991509540) (lf 34154073294) (lf 34154073294))) (node (node (lf 4938833749578622995) (lf 8953892301238288) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8737020433) (lf 8951423500331062) (lf 8737020433) (lf 8737020433)) (node (lf 6128982939130169364) (lf 6274519346467852) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 34288024766) (lf 12255703884848) (lf 34288024766) (lf 34288024766))) (node (node (lf 9996488740972556) (lf 14589757504540) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16255315509) (lf 14522663851022) (lf 16255315509) (lf 16255315509)) (node (lf 25475669) (lf 21513662484) (lf 25475669) (lf 25475669)) (lf 198961))) (node (node (node (lf 9808650761) (lf 215971) (lf 9808650761) (lf 9808650761)) (node (lf 14105727527) (lf 14591099693096) (lf 14105727527) (lf 14105727527)) (node (lf 25954181793) (lf 31197024312) (lf 25954181793) (lf 25954181793)) (node (lf 12674634408300584) (lf 14317315465264) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 14175577117830) (lf 55658068) (lf 14175577117830) (lf 14175577117830)) (node (lf 23264578189) (lf 34124359726) (lf 23264578189) (lf 23264578189)) (node (lf 31730013324) (lf 7331286930716680) (lf 31730013324) (lf 31730013324)) (node (lf 65399509) (lf 6697971986495524) (lf 65399509) (lf 65399509))) (node (node (lf 28493292676) (lf 6766964731039768) (lf 28493292676) (lf 28493292676)) (node (lf 13217941246096) (lf 33336389696) (lf 13217941246096) (lf 13217941246096)) (node (lf 126681) (lf 8597100238495756) (lf 126681) (lf 126681)) (node (lf 208131) (lf 8316592164207664) (lf 208131) (lf 208131))) (node (node (lf 7824008820896918) (lf 34124356636) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5624718383880622104) (lf 29973626916) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 30257295520) (lf 8385307883359252) (lf 30257295520) (lf 30257295520)) (lf 209815)))) (node (node (node (node (lf 83595) (lf 216399) (lf 83595) (lf 83595)) (node (lf 18979) (lf 15421642156060) (lf 18979) (lf 18979)) (node (lf 8201198109) (lf 29973573668) (lf 8201198109) (lf 8201198109)) (node (lf 124611) (lf 16237689073684) (lf 124611) (lf 124611))) (node (node (lf 7047339141565572) (lf 28496930844) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 23800924809) (lf 13217241783340) (lf 23800924809) (lf 23800924809)) (node (lf 20746823) (lf 6624300948789256) (lf 20746823) (lf 20746823)) (node (lf 62772939) (lf 16380510395452) (lf 62772939) (lf 62772939))) (node (node (lf 21647138445) (lf 11839089432592) (lf 21647138445) (lf 21647138445)) (node (lf 14911036971) (lf 47737908) (lf 14911036971) (lf 14911036971)) (node (lf 107089) (lf 10189287729164) (lf 107089) (lf 107089)) (node (lf 31779385) (lf 15965226037286) (lf 31779385) (lf 31779385))) (node (node (lf 7656974857) (lf 17062862809112) (lf 7656974857) (lf 7656974857)) (node (lf 8202250773) (lf 15343537888264) (lf 8202250773) (lf 8202250773)) (node (lf 23368217) (lf 11703823127566) (lf 23368217) (lf 23368217)) (node (lf 220441) (lf 8177093236006972) (lf 220441) (lf 220441)))) (node (node (node (lf 37032581) (lf 213345) (lf 37032581) (lf 37032581)) (node (lf 30780246661) (lf 41442334) (lf 30780246661) (lf 30780246661)) (node (lf 17062194735) (lf 14523744937002) (lf 17062194735) (lf 17062194735)) (node (lf 61196997) (lf 14315704852516) (lf 61196997) (lf 61196997))) (node (node (lf 53288587) (lf 51206188) (lf 53288587) (lf 53288587)) (node (lf 45438603) (lf 7893829403307052) (lf 45438603) (lf 45438603)) (node (lf 14112033289) (lf 15964429144072) (lf 14112033289) (lf 14112033289)) (node (lf 14925209135) (lf 6204153822991396) (lf 14925209135) (lf 14925209135))) (node (node (lf 28093784713) (lf 24465402896) (lf 28093784713) (lf 28093784713)) (node (lf 5442533085787212814) (lf 17484844941364) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 15421268398224) (lf 5851894561392652) (lf 15421268398224) (lf 15421268398224)) (node (lf 125116) (lf 8315766725174314) (lf 125116) (lf 125116))) (node (node (lf 14864921996424) (lf 7895888303269912) (lf 14864921996424) (lf 14864921996424)) (node (lf 5588619149531696150) (lf 15347297047564) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 47643) (lf 12938336301070) (lf 47643) (lf 47643)) (lf 208165))) (node (node (node (lf 39657095) (lf 197999) (lf 39657095) (lf 39657095)) (node (lf 12529537205382) (lf 7895889108576286) (lf 12529537205382) (lf 12529537205382)) (node (lf 8740698673) (lf 15972895346736) (lf 8740698673) (lf 8740698673)) (node (lf 64872167) (lf 22858985514) (lf 64872167) (lf 64872167))) (node (node (lf 10611335695) (lf 47737891) (lf 10611335695) (lf 10611335695)) (node (lf 14642600485) (lf 7895890987624492) (lf 14642600485) (lf 14642600485)) (node (lf 104075) (lf 8385581150655496) (lf 104075) (lf 104075)) (node (lf 64349875) (lf 6626916047021092) (lf 64349875) (lf 64349875))) (node (node (lf 47001235) (lf 12527360030744) (lf 47001235) (lf 47001235)) (node (lf 10699422554935312) (lf 33333768246) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 16796599297172) (lf 6907838048785420) (lf 16796599297172) (lf 16796599297172)) (node (lf 33354305) (lf 13080339181616) (lf 33354305) (lf 33354305))) (node (node (lf 9998691925764108) (lf 13216704909340) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 16255315497) (lf 15349713500174) (lf 16255315497) (lf 16255315497)) (node (lf 48719) (lf 16239310198804) (lf 48719) (lf 48719)) (lf 199987))) (node (node (node (lf 4758337232222555140) (lf 201607) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 7663276581) (lf 8738253802859560) (lf 7663276581) (lf 7663276581)) (node (lf 25953394848) (lf 32807643192) (lf 25953394848) (lf 25953394848)) (node (lf 33481411241) (lf 23932727346) (lf 33481411241) (lf 33481411241))) (node (node (lf 74257) (lf 58803808) (lf 74257) (lf 74257)) (node (lf 23801973389) (lf 14182002491438) (lf 23801973389) (lf 23801973389)) (node (lf 14919441935) (lf 8386955540200456) (lf 14919441935) (lf 14919441935)) (node (lf 33354359) (lf 8316453114640420) (lf 33354359) (lf 33354359))) (node (node (lf 8139287) (lf 6415395885439000) (lf 8139287) (lf 8139287)) (node (lf 5516420680164066322) (lf 28506630216) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 108183) (lf 8597237677450252) (lf 108183) (lf 108183)) (node (lf 201993) (lf 16791473516594) (lf 201993) (lf 201993))) (node (node (lf 21650813585) (lf 26652) (lf 21650813585) (lf 21650813585)) (node (lf 50166427) (lf 28366684210) (lf 50166427) (lf 50166427)) (node (lf 54887) (lf 6626364143719444) (lf 54887) (lf 54887)) (lf 219457))))) (node (node (node (node (node (lf 4650039322884967428) (lf 202053) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30249665183) (lf 47737884) (lf 30249665183) (lf 30249665183)) (node (lf 50157211) (lf 31197053032) (lf 50157211) (lf 50157211)) (node (lf 120549) (lf 12114506833940) (lf 120549) (lf 120549))) (node (node (lf 27017941639) (lf 13426105548816) (lf 27017941639) (lf 27017941639)) (node (lf 14103628297) (lf 8739490753450024) (lf 14103628297) (lf 14103628297)) (node (lf 100933) (lf 16247776401468) (lf 100933) (lf 100933)) (node (lf 16042568028328) (lf 25274906680) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10876100105) (lf 6062176698642448) (lf 10876100105) (lf 10876100105)) (node (lf 31859235493) (lf 55617582) (lf 31859235493) (lf 31859235493)) (node (lf 32132931275) (lf 8599298724896776) (lf 32132931275) (lf 32132931275)) (node (lf 66974455) (lf 8600951750447140) (lf 66974455) (lf 66974455))) (node (node (lf 41759383) (lf 23125317656) (lf 41759383) (lf 41759383)) (node (lf 8202250803) (lf 28508203086) (lf 8202250803) (lf 8202250803)) (node (lf 126615) (lf 6909074999375884) (lf 126615) (lf 126615)) (node (lf 203023) (lf 14318905096248) (lf 203023) (lf 203023)))) (node (node (node (lf 68101) (lf 214357) (lf 68101) (lf 68101)) (node (lf 85667) (lf 17072526508060) (lf 85667) (lf 85667)) (node (lf 99005) (lf 16385209064484) (lf 99005) (lf 99005)) (node (lf 30724709) (lf 8177087867297812) (lf 30724709) (lf 30724709))) (node (node (lf 71179) (lf 34142485532) (lf 71179) (lf 71179)) (node (lf 15966585310372) (lf 17477865593900) (lf 15966585310372) (lf 15966585310372)) (node (lf 54365831) (lf 7328125834763272) (lf 54365831) (lf 54365831)) (node (lf 48883881060) (lf 16793901000772) (lf 48883881060) (lf 48883881060))) (node (node (lf 28089589385) (lf 7893138450438160) (lf 28089589385) (lf 28089589385)) (node (lf 14914708015) (lf 17068231524404) (lf 14914708015) (lf 14914708015)) (node (lf 23100636303376) (lf 11291505739788) (lf 23100636303376) (lf 23100636303376)) (node (lf 33484559065) (lf 8386822127777830) (lf 33484559065) (lf 33484559065))) (node (node (lf 9857679021583368) (lf 8738251655375896) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8201194005) (lf 29966233608) (lf 8201194005) (lf 8201194005)) (node (lf 56994457) (lf 14315163262990) (lf 56994457) (lf 56994457)) (lf 210207))) (node (node (node (lf 43326085) (lf 221537) (lf 43326085) (lf 43326085)) (node (lf 15691169481860) (lf 7893827524258846) (lf 15691169481860) (lf 15691169481860)) (node (lf 66945727) (lf 14526160865322) (lf 66945727) (lf 66945727)) (node (lf 64342725) (lf 11704633152550) (lf 64342725) (lf 64342725))) (node (node (lf 3896777221) (lf 83502) (lf 3896777221) (lf 3896777221)) (node (lf 8200149547) (lf 25814925356) (lf 8200149547) (lf 8200149547)) (node (lf 28104297097) (lf 11288262494216) (lf 28104297097) (lf 28104297097)) (node (lf 12886153763527726) (lf 7330053738222628) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 7330463521249416) (lf 26881331216) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8737021485) (lf 7894517940256822) (lf 8737021485) (lf 8737021485)) (node (lf 124627) (lf 6625950753114124) (lf 124627) (lf 124627)) (node (lf 33353279) (lf 6697972791801898) (lf 33353279) (lf 33353279))) (node (node (lf 7616011) (lf 33325903896) (lf 7616011) (lf 7616011)) (node (lf 25683644055) (lf 14525079255052) (lf 25683644055) (lf 25683644055)) (node (lf 63003) (lf 8386818906552334) (lf 63003) (lf 63003)) (lf 208167))) (node (node (node (lf 6977933276680327) (lf 200053) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 86569) (lf 33327476766) (lf 86569) (lf 86569)) (node (lf 8740172337) (lf 14525089216562) (lf 8740172337) (lf 8740172337)) (node (lf 8671741968485542) (lf 16240655521834) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 21378702983) (lf 14594751899712) (lf 21378702983) (lf 21378702983)) (node (lf 14645746213) (lf 8952246791880748) (lf 14645746213) (lf 14645746213)) (node (lf 62232205) (lf 8385993467518984) (lf 62232205) (lf 62232205)) (node (lf 13096848487663668) (lf 12941289091108) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 11422415381) (lf 17062862796824) (lf 11422415381) (lf 11422415381)) (node (lf 25950509713) (lf 8739906291539008) (lf 25950509713) (lf 25950509713)) (node (lf 61017) (lf 6274931663331340) (lf 61017) (lf 61017)) (node (lf 199555) (lf 16791205081136) (lf 199555) (lf 199555))) (node (node (lf 10069198377856014) (lf 23097530396) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 7664325145) (lf 14523470733332) (lf 7664325145) (lf 7664325145)) (node (lf 130783) (lf 6274108103346196) (lf 130783) (lf 130783)) (lf 210231)))) (node (node (node (node (lf 83589) (lf 211273) (lf 83589) (lf 83589)) (node (lf 30249665169) (lf 15418957791260) (lf 30249665169) (lf 30249665169)) (node (lf 25550738586) (lf 14522669618212) (lf 25550738586) (lf 25550738586)) (node (lf 120551) (lf 8385995078131732) (lf 120551) (lf 120551))) (node (node (lf 22722974341) (lf 26212329496) (lf 22722974341) (lf 22722974341)) (node (lf 14107824649) (lf 8951421621282856) (lf 14107824649) (lf 14107824649)) (node (lf 11406618186253316) (lf 16246167885892) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 28628523) (lf 31717382200) (lf 28628523) (lf 28628523))) (node (node (lf 10884489741) (lf 13213483677712) (lf 10884489741) (lf 10884489741)) (node (lf 8315629705185420) (lf 17484844941358) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 32132404879) (lf 6624438924614668) (lf 32132404879) (lf 32132404879)) (node (lf 64874167) (lf 6626778876502054) (lf 64874167) (lf 64874167))) (node (node (lf 48049811) (lf 39869464) (lf 48049811) (lf 48049811)) (node (lf 8201201189) (lf 30120394836) (lf 8201201189) (lf 8201201189)) (node (lf 23374409) (lf 8386818638116876) (lf 23374409) (lf 23374409)) (node (lf 216337) (lf 16792815695928) (lf 216337) (lf 216337)))) (node (node (node (lf 18092549) (lf 210263) (lf 18092549) (lf 18092549)) (node (lf 7125357093) (lf 17488066179100) (lf 7125357093) (lf 7125357093)) (node (lf 8740695599) (lf 15348109172774) (lf 8740695599) (lf 8740695599)) (node (lf 28625477) (lf 11704364717092) (lf 28625477) (lf 28625477))) (node (node (lf 11279883) (lf 13424767036446) (lf 11279883) (lf 11279883)) (node (lf 15966585309320) (lf 14591636564012) (lf 15966585309320) (lf 15966585309320)) (node (lf 10890808901) (lf 11428943645704) (lf 10890808901) (lf 10890808901)) (node (lf 121579) (lf 16799269709932) (lf 121579) (lf 121579))) (node (node (lf 21647137417) (lf 13213483686928) (lf 21647137417) (lf 21647137417)) (node (lf 14910510631) (lf 54041652) (lf 14910510631) (lf 14910510631)) (node (lf 30253883081) (lf 21511565324) (lf 30253883081) (lf 30253883081)) (node (lf 17144231350488) (lf 6697148158074922) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 21649239689) (lf 25809682456) (lf 21649239689) (lf 21649239689)) (node (lf 5552520258781471764) (lf 15352396292104) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 65385161) (lf 6625951021549582) (lf 65385161) (lf 65385161)) (lf 218399))) (node (node (node (lf 51726981) (lf 201065) (lf 51726981) (lf 51726981)) (node (lf 5298136284355380230) (lf 7261196016713758) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50163359) (lf 16383600024618) (lf 50163359) (lf 50163359)) (node (lf 27577895) (lf 12941583743014) (lf 27577895) (lf 27577895))) (node (node (lf 38083211) (lf 26222821428) (lf 38083211) (lf 38083211)) (node (lf 6051088909) (lf 7895066353897516) (lf 6051088909) (lf 6051088909)) (node (lf 7614145052117128) (lf 7329775102217224) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34154075366) (lf 12116654317604) (lf 34154075366) (lf 34154075366))) (node (node (lf 75283) (lf 8741136799678480) (lf 75283) (lf 75283)) (node (lf 8737021457) (lf 27696602166) (lf 8737021457) (lf 8737021457)) (node (lf 6128983214411523140) (lf 8596275604768780) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34290392767) (lf 8316453919946794) (lf 34290392767) (lf 34290392767))) (node (node (lf 79507) (lf 13215362726940) (lf 79507) (lf 79507)) (node (lf 8739122741) (lf 16795909023756) (lf 8739122741) (lf 8739122741)) (node (lf 108187) (lf 11703824700436) (lf 108187) (lf 108187)) (lf 208171))) (node (node (node (lf 9804452357) (lf 203659) (lf 9804452357) (lf 9804452357)) (node (lf 14103629349) (lf 23129511976) (lf 14103629349) (lf 14103629349)) (node (lf 11263474171670576) (lf 16797529598002) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 12673603213496360) (lf 12942925920304) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27824823943) (lf 52528712) (lf 27824823943) (lf 27824823943)) (node (lf 23801976461) (lf 28476205102) (lf 23801976461) (lf 23801976461)) (node (lf 62229133) (lf 16236078460936) (lf 62229133) (lf 62229133)) (node (lf 33484564181) (lf 15964957601828) (lf 33484564181) (lf 33484564181))) (node (node (lf 14588969297028) (lf 8736602387921944) (lf 14588969297028) (lf 14588969297028)) (node (lf 23801712784) (lf 8951424842508352) (lf 23801712784) (lf 23801712784)) (node (lf 111315) (lf 6908250365648908) (lf 111315) (lf 111315)) (node (lf 205711) (lf 8175717235849264) (lf 205711) (lf 205711))) (node (node (lf 25677346447) (lf 13655068) (lf 25677346447) (lf 25677346447)) (node (lf 16257413673) (lf 16246155302932) (lf 16257413673) (lf 16257413673)) (node (lf 30255981217) (lf 8314801699702804) (lf 30255981217) (lf 30255981217)) (lf 198973)))) (node (node (node (node (lf 83591) (lf 221513) (lf 83591) (lf 83591)) (node (lf 15418974878864) (lf 52465692) (lf 15418974878864) (lf 15418974878864)) (node (lf 8740170285) (lf 14523743364132) (lf 8740170285) (lf 8740170285)) (node (lf 124651) (lf 8597238751192084) (lf 124651) (lf 124651))) (node (node (lf 27022140041) (lf 24470383644) (lf 27022140041) (lf 27022140041)) (node (lf 23800925833) (lf 8953895522463784) (lf 23800925833) (lf 23800925833)) (node (lf 52791941) (lf 5779876012365832) (lf 52791941) (lf 52791941)) (node (lf 62773995) (lf 14318926078012) (lf 62773995) (lf 62773995))) (node (node (lf 9575653213215752) (lf 21244165136) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 6589011495) (lf 13218583964724) (lf 6589011495) (lf 6589011495)) (node (lf 8389164252632206) (lf 5991532539160588) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 127609) (lf 12254361707558) (lf 127609) (lf 127609))) (node (node (lf 6414433838244998) (lf 13764315342872) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15717393957) (lf 33344778336) (lf 15717393957) (lf 15717393957)) (node (lf 31769177) (lf 6695220254615566) (lf 31769177) (lf 31769177)) (node (lf 213273) (lf 7331843665856572) (lf 213273) (lf 213273)))) (node (node (node (lf 9710085) (lf 215387) (lf 9710085) (lf 9710085)) (node (lf 5263726380768838660) (lf 23126890526) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17062723119) (lf 16246160021542) (lf 17062723119) (lf 17062723119)) (node (lf 26511909) (lf 12941315307556) (lf 26511909) (lf 26511909))) (node (node (lf 53287563) (lf 44123688) (lf 53287563) (lf 53287563)) (node (lf 5372023466279846922) (lf 17477865596972) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14112034313) (lf 12940772145160) (lf 14112034313) (lf 14112034313)) (node (lf 121517) (lf 6626091413294116) (lf 121517) (lf 121517))) (node (node (lf 28093784717) (lf 37775376) (lf 28093784717) (lf 28093784717)) (node (lf 8468057615) (lf 17483234322484) (lf 8468057615) (lf 8468057615)) (node (lf 54891153) (lf 15964430192652) (lf 54891153) (lf 54891153)) (node (lf 25992905942122) (lf 8597104265027626) (lf 25992905942122) (lf 25992905942122))) (node (node (lf 11015690987656) (lf 7895063669542936) (lf 11015690987656) (lf 11015690987656)) (node (lf 7664854567) (lf 14521858017292) (lf 7664854567) (lf 7664854567)) (node (lf 47699) (lf 12113701527566) (lf 47699) (lf 47699)) (lf 202021))) (node (node (node (lf 37556871) (lf 203117) (lf 37556871) (lf 37556871)) (node (lf 24606232199) (lf 8950045889560606) (lf 24606232199) (lf 24606232199)) (node (lf 17480567057566) (lf 14525088692272) (lf 17480567057566) (lf 17480567057566)) (node (lf 64869095) (lf 16789874468902) (lf 64869095) (lf 64869095))) (node (node (lf 11839114384516) (lf 99892) (lf 11839114384516) (lf 11839114384516)) (node (lf 14641550861) (lf 7895478670761004) (lf 14641550861) (lf 14641550861)) (node (lf 8177645701662856) (lf 6626362533106696) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17486886587598) (lf 8315628480913444) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 39660179) (lf 10878086297624) (lf 39660179) (lf 39660179)) (node (lf 8737018385) (lf 30112530486) (lf 8737018385) (lf 8737018385)) (node (lf 32939281045) (lf 11701116228620) (lf 32939281045) (lf 32939281045)) (node (lf 17556546632894) (lf 8315767530480688) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 9998687764228108) (lf 41434140) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8739122729) (lf 14523469160462) (lf 8739122729) (lf 8739122729)) (node (lf 25475613) (lf 12940775290900) (lf 25475613) (lf 25475613)) (lf 201009))) (node (node (node (lf 9808654857) (lf 221561) (lf 9808654857) (lf 9808654857)) (node (lf 7661178377) (lf 44066856) (lf 7661178377) (lf 7661178377)) (node (lf 25953657505) (lf 31730751544) (lf 25953657505) (lf 25953657505)) (node (lf 33481412297) (lf 15966582919216) (lf 33481412297) (lf 33481412297))) (node (node (lf 14177456430730) (lf 55674452) (lf 14177456430730) (lf 14177456430730)) (node (lf 31855040165) (lf 15417615608878) (lf 31855040165) (lf 31855040165)) (node (lf 31728437388) (lf 8175711867140104) (lf 31728437388) (lf 31728437388)) (node (lf 64342741) (lf 6909078220601380) (lf 64342741) (lf 64342741))) (node (node (lf 28494080644) (lf 7470652178059288) (lf 28494080644) (lf 28494080644)) (node (lf 91699) (lf 34141699136) (lf 91699) (lf 91699)) (node (lf 111255) (lf 12250872046604) (lf 111255) (lf 111255)) (node (lf 209815) (lf 12943168139314) (lf 209815) (lf 209815))) (node (node (lf 7824008820896910) (lf 24441808924) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 5624718865319612440) (lf 28364587050) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 30257291424) (lf 6204151675507732) (lf 30257291424) (lf 30257291424)) (lf 211265)))) (node (node (node (node (lf 99979) (lf 221519) (lf 99979) (lf 99979)) (node (lf 20003) (lf 55617564) (lf 20003) (lf 20003)) (node (lf 11122667827517468) (lf 14525085546532) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 124579) (lf 16787446984724) (lf 124579) (lf 124579))) (node (node (lf 7048438653193348) (lf 28505319452) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31319216805) (lf 14591636560940) (lf 31319216805) (lf 31319216805)) (node (lf 54366919) (lf 7327988395808776) (lf 54366919) (lf 54366919)) (node (lf 62772907) (lf 16792827258940) (lf 62772907) (lf 62772907))) (node (node (lf 23794622093) (lf 11839091005456) (lf 23794622093) (lf 23794622093)) (node (lf 8468586023) (lf 17066889342004) (lf 8468586023) (lf 8468586023)) (node (lf 13040393801) (lf 6624851241478156) (lf 13040393801) (lf 13040393801)) (node (lf 16271069753) (lf 16240104992806) (lf 16271069753) (lf 16271069753))) (node (node (lf 9855475836790792) (lf 17475181242392) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 15719494197) (lf 28361953288) (lf 15719494197) (lf 15719494197)) (node (lf 31765017) (lf 12116139991054) (lf 31765017) (lf 31765017)) (node (lf 211229) (lf 8389848737566780) (lf 211229) (lf 211229)))) (node (node (node (lf 39129733) (lf 215393) (lf 39129733) (lf 39129733)) (node (lf 11842341913732) (lf 17063668112414) (lf 11842341913732) (lf 11842341913732)) (node (lf 17062194719) (lf 28364533802) (lf 17062194719) (lf 17062194719)) (node (lf 61196965) (lf 15964972306468) (lf 61196965) (lf 61196965))) (node (node (lf 44906123) (lf 17477875334188) (lf 44906123) (lf 44906123)) (node (lf 61692587) (lf 24472742956) (lf 61692587) (lf 61692587)) (node (lf 14114132489) (lf 16239307053064) (lf 14114132489) (lf 14114132489)) (node (lf 17074789935) (lf 6274522567693348) (lf 17074789935) (lf 17074789935))) (node (node (lf 28097979017) (lf 8738250581634064) (lf 28097979017) (lf 28097979017)) (node (lf 5444222897855681550) (lf 65073204) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 43603) (lf 5992632050796556) (lf 43603) (lf 43603)) (node (lf 121020) (lf 8597241703982122) (lf 121020) (lf 121020))) (node (node (lf 14864921995400) (lf 28494047256) (lf 14864921995400) (lf 14864921995400)) (node (lf 5588619561984085014) (lf 14523468636172) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 42571) (lf 6697969033705486) (lf 42571) (lf 42571)) (lf 197927))) (node (node (node (lf 43851399) (lf 205711) (lf 43851399) (lf 43851399)) (node (lf 15829951401634) (lf 28495620126) (lf 15829951401634) (lf 15829951401634)) (node (lf 17071677) (lf 16247773255728) (lf 17071677) (lf 17071677)) (node (lf 62770887) (lf 12942120613930) (lf 62770887) (lf 62770887))) (node (node (lf 10615529999) (lf 47793718) (lf 10615529999) (lf 10615529999)) (node (lf 8200149517) (lf 28499290156) (lf 8200149517) (lf 8200149517)) (node (lf 62235339) (lf 12112896221192) (lf 62235339) (lf 62235339)) (node (lf 16937804211378) (lf 6908391025828900) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 76309) (lf 13214557419544) (lf 76309) (lf 76309)) (node (lf 10700453750263824) (lf 34139077686) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 8599858840176788) (lf 7330050516997132) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33342017) (lf 14317294481456) (lf 33342017) (lf 33342017))) (node (node (lf 81439) (lf 15415736553500) (lf 81439) (lf 81439)) (node (lf 16255315481) (lf 15972886433806) (lf 16255315481) (lf 16255315481)) (node (lf 65119) (lf 16376749153300) (lf 65119) (lf 65119)) (lf 202035))) (node (node (node (lf 4758337233296296964) (lf 213919) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6587435529) (lf 7261197358891048) (lf 6587435529) (lf 6587435529)) (node (lf 35395) (lf 14525360274492) (lf 35395) (lf 35395)) (node (lf 31332864681) (lf 12943194355762) (lf 31332864681) (lf 31332864681))) (node (node (lf 2285640201) (lf 58820192) (lf 2285640201) (lf 2285640201)) (node (lf 31856089765) (lf 15418957791278) (lf 31856089765) (lf 31856089765)) (node (lf 6020685853485732934) (lf 7331836686534664) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31780407) (lf 8386821859342372) (lf 31780407) (lf 31780407))) (node (node (lf 6565383) (lf 6767239608948760) (lf 6565383) (lf 6565383)) (node (lf 10774258872239122) (lf 8951425916250184) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 126687) (lf 12938067865612) (lf 126687) (lf 126687)) (node (lf 206089) (lf 8597929972496434) (lf 206089) (lf 206089))) (node (node (lf 25946308249) (lf 33317480476) (lf 25946308249) (lf 25946308249)) (node (lf 49637035) (lf 55394360) (lf 49637035) (lf 49637035)) (node (lf 58983) (lf 8315214016566292) (lf 58983) (lf 58983)) (lf 220481))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x655844a8109f4636e9a0e1cf885267a604f34c8ba5810e04266d8c4681285663e48ece3ea858613399ca81399ea1fc99f623086b5813c5861338c4667288ce1ad45671618c4615999c9812d9b66728d1618c878267d6043354995617999ea11d880a204857a15f84b636ea041811cf7e43c8fa9810da0e80fc73e67644b71129f460ad80965d6975e12da0332428ba512dcc4201284b6310804a38aa01b0ca8799354cd527fc99b57fdc5e667a9fe71ce99d94f3c08e64f8c4667285be7fe4fbb1d299d9356c44a3248dba123801a1c24d533568d526764567159856a64f8d1e1849a05354c5861588c461ce99ea182860e64f9a060558d1e15c8f923b38faa42a8fba14a9a023128d513eec4ce6728d1623686b5356d9da1ce874a67a8d5a683456705585921594d5b31199ca1128c92123808e64f87f216499f618c99da230884e54e4c471128d5a6768c466558fba1c59ff61ce874a4f399d266d99ea68384ce148853e36e8442324999e680848e327801a023870a64f87f21d999f67f984a280c8f82801d0fa3e54fbb3ee85224f35fef148844a7fb84863028c0e8065fef00480161308c1e16053cf356a00267f844a120a00611f4edf01c88fe3b750cf3ed8ece40189253efcd361604fbb311995635699da112999e10f90ce6838c923ef99f61dc93ce67a848212384ce14f808e680993e3279fe61288f823b48f963eea03266d9fee80ec2a21bc603305585763478e726815fe71959fe666d53cf356999e3efa03266d8c46655a03a64f83a64f38d5a4339a0e324844a005848d4f3c44a67d9fe61608d3668185d64f35fe719c866e7f9603b35690ce683a03732499c711299c580ccd5a6768fbe67d88b666790ce6838c9210f8c46655844a1959ffe20fc3a605585a620f856680be0223f7602b112848d3efd0ce6838fbe3248d5a112848e0239fcb02789f13efd0ce6838fbe39c99e93efd0ce6838c92356844a5d6975e3ef9fca66d85a67ffd93e671c08e1234fbf356882a671844a5d6975e3ef99b67f2cd361609f932039fc93efdffe6678d5a3ef994e1969539433d99e3119956356844a4339a0214f8c7e800848667f804e2a69f91433d9da38f8c4e13c8c9e4338cd9809c9020278c9624d50cf35699da38f8c4e3119956112909e3b490ce3758a9a67f809e325848d3efcfbe65d4abf2d28abd808d0f23e45f9331988fe6768e3a3b7cdd64358ede40489253efc2521b84c47356844a0258c466818c8a1234c473ef993e0258d5a676844a5d6848e11f8c4631f8c9632485226809a0e667a02266da0261c699d20ad82ea0b68b4e7e460276838e3e133a02606b826a65d60273278036058994e7f58f7e3b390ca0ba8a963756023356844a7d38fbe807d93e05a8581806c4c2802c0261604fbf0618d4a0258d5a112848e32589f13c1caee1e64d5b112858617f85f617e85da68199ea64f99b634781563c1a00a67f8c96122852214f999e6769a0280699563ef82ea3128a962ab9a0e1cf8e3e37590d23b690ae3564fbf110829e0ad99d21db85723e690de1c38fbe1bc601b6808c4a64f99ea01883a60558d1e1618d5a06690b2805d0723c26013437900d802c5fa17f9a0631785da66d8d1e161a00a3b390aa356600b681993e0558d1e110a0093c1c1563478442161804e02599560e9819a3c1a00f3b3a00b3e48571801c096655808e64f804e00588fe1128c0e3118c8a3249a066838a9a249900e3b690ae16099b634785ae3566003112809e32584857ffc8ea65d5ff77fd99567fcdff26765ffb1ff99e97fcc73a1c59ff17fdc0961238c926769a0e1cf871a7fcd9ea7fbc7fe6745feb3c1900606682ce2495fe76539a0a7f8c17634f85817f7cd563e490f242a5fdb2d08be57f5c44202a865a1295fd33c499fb4418f4d07ccada3d590ea41941ef07b802607c59cf36e8df1671d9ea23499d966ec0a632784a566cc97e5c1464f19399b2671866667359b318e863267e464f66999ba19399b17f3c55a1528c7e3415fcb0608ba57f1cae22b7817205e8ba540ad0c640a4d1766799ca18b99b5344cd163028d117f0c69e4c75fbf2f19fbb2d58be97edcbc629589b228a5fb305a85de06b5faf34f8da126bc39601249a326b8ae62685fab34e8ba57e9cb620dd5fa32d8837933ad0fe4124ce733a8bf63395f9f41390ea3d15f9b2eb83ae2f68f4243f90797e5c8321f288dd7e4c44a12382ea3248ab17e3cbca24f89b22948a2936acbc629a8be1369cdaa3078da57e2c34e7e1cf4e4418f297e0cb660de5f7f3508ba50dfc8062e9436f0df8aee0db504340290fa4105f7b3478d517ddc6d21219f7300585817dbc31a0e483f57dac85e1a79eb97d9cc763415f633578d663105f5f2f083862da5f5b3588d6a3105f570e683e92dac8627d44ac729f8ac62da8aa558fdf5658f96961e9964d7d5d3624d3879e4ce563f1f187b258f5f530c183c505bc16605b8ba57d3cc363039f4b025848d7d1c2b61c25f4310e8469) (ReplayFast.packedGroup 6 0x435cb5e2c450b72d98375405d55655487ae5364fe73308d3e80284c93f8cc7232d85323424fdf32d85323544fb723488413e5d0be3f94f9332a8d9d3b9c4561e084bd3b3cb5e3408e5d399c176160492723f8925272c9ca2e94c4741c9015300c9ce2e9464b0ad85e702282d915cc946012456b42f90d6373456723f8a9a248419b0268aae0ba406331199ca15a99da15999ea233819a01884ce3e4819a5d68fe1159c19a15a8fe2159852a68085e666d8442018860e1829a0664f8d1e3128649066ce6631185e642da04a67499b61d98fe2110806206685723008d1e1bd9a063ed860e3b38fde67a457339985e63f899b611080620668ee6183861267a993e0558f9615c4ee7399856a15990b612b8c46179a04a66d99ca18d994e18c99f63f88472066844a221919e3b9860a05893ce2084ee717999b615a856614a9a026818c4a11080623b9993d399cc4667288da6764e573958aea3994f933e48ece3ea86b542dc56617999b631199ca11290b55d7c3a24f3c39e01250b718e8636682994e3308d1702f84c9159d0b631185e634599b6110856631199da1798d164f3575b17999b6110856554ccc7e80a4fdf3f788414f3cf923b38faa31199ca236806215a84ce31186b667250d32258d9d433cc2e36750b71798c46345806206695313b2ceca00350af02f858230784c9179c5e63f8c0620669565179c5e617b8e7d123c43e1db86f50f8d0de3f8437f0f881e1018cc4667280623229a0616599b6303858611285c680740631618c46672844a01899ea16f858e170993e66d9a0605a8fbd018c58631199ca3bc9956123806201c993e67f89de681859666d975a5d7837d123c58631199ca112848e68185c67ff437f272837d3eed0de42b448f161844a1239ffd3dfe0461af448f1618ef2655848e39c9a0d3bcc44a7d2448f161844a3bc848d3cec9c62e94ef331199ca16499b6066809e4f399fe67488fe3198a9a1118db60a890ce1bf456b112856a161848215a8c466728c8a68185c6170993e3c299e93b6d0f23ed457b3bc8f3915ad9da15e9a0e15a8c663b499fd375c0c22c4456b3df8c8a112848a3ee993e31199ca15a99ea233857a683819a027809667f99560e98a9a2118fe23b690d238e8dd542ac0ca2c44f7f3b48c46672856a67a88ce15e9a0e6818f7e3ee993e066844a67f90aa655809612250b342f90d542ac06a23f8c5a0e98a9a21189268048fe13eec44a0238f7e1224f9780b88413dfc19a31199ca31f9a0214594ed374c7be374456b3b4856a32289f23c2c44a023860a11f4eef3478442192c156192456b15e9a0e3b499fe31988fe112848212285e6182860e013809666d856a64f9a0665584420558d1e2a6856e2498f9243c9005354c0be1304d1b43e8fad15ec57a20f85ea32485ee1129fca122483f324857f112848115ecc9211284823248c46112857a15f99b615e9a06347856a110860a3b4993e67f8156317864b7f7856d15fc622023848915ad9b631199ca345863615a80be653457b184993e18399ea66d8442324819a31199ca112848a0048096655856a235883d15ad9b631199ca1128d1618e84c23309a09066c19a15a44b73bb90b511dd0f23df419b110844666d99d206699da192847617999ea1ce873e6559a0e36e857a15f880a20484b5192d9da11199d211099b61129ff265580961238c9268387fe1cf99e9066c44266d844a192819a32285ee120464b11199d211099b611285864f3847d066c19a354864a683456b31199ca112856a3468586120847e322808e68185c664f4d1b15a844a3468c8a120848a183809667a9fe66554d1b15a8ed267f88fe1129a060669a0e3168d1a354864a66d8f0a122804e023809664f9956055a00e7fa4f0b15a819a6838d5219299b63469a063168c461128c123b9993e18299ea1c9875667499567de9f4642aa04a3b38f921594ee70559ff93b4c44a0278c961224d530669a0e112847e0258fba6554d1b0669a0e681844a3468d1e66d864a7dc847d192c5e680f419b681844a3248482122804e023809e025993e67f99560668d1e192419b6818c5e23f8d5642b90b23b68ee64038f0a24982ce0668156192dff666d456b31199ca133856a6749f4e676870e354864a67a99b6161860e1599a063e48f963478ece3b48faa42a8f821ad8d561e78bf631284a2680852a6674f873b68f857d3c56a6749f4e16199da192c44a1c5871a655864a6835f4f15a99d2311844a7d399b6345852a6769a021c387161c699ea6559a0e0258c92123860a183993e68181563128d1e7fedfde15c5f4f6768d53112870e1c5871a67a995668385e6192c096324848d15acc46672844a3549956025a0427d3848e3048c8a3249f466819a0e8149ffa15aa04a160880a05d99f6192994d7fec5961709ffa66d456b13386b63ea8ece3e4856a66d87fe80fe03e67a456b3478569814cd52655844a025a0421238c926838c46672a03e67a87f267d88c267660436768d52)) (q (ReplayFast.packedGroup 6 0x7afc2ce7f95e232d99a065595b6f3838e59681cbae0e18bc21f0883255f8b6a7d28f4e0af82ce4418aba3fb953a54f599f0b383b1558d4de1de8386563953657287de2f08eba5738bce803954255e886a1258b6a37f83063d58fd21df553754d95d13b8c00e41c8ee154dcec2563530331c8c41495c2fa0d1523b0e889ba2e9520f21a9535422cbc221f9f51415cbce80350332f088767d44dab3d08f151dec77a36a946d3efd08a4154f234008f2136acbc6537958e3ef9fba1008daa1f687c24bd4f1b0cfa0823c64fcf441903136acfbe2f18b567ee840a100958e53792521ab86ea36a93013efd58e5378fbe1f787c255a4fbf3cc8fbe5638fce102920e1b595622f192566679239558d4de1ab9a0548eceba496520f53792fe1b59eba681924221792393f3cbc67d58aee2fa4fbf537958e3cc839a21688a62278fbe10283da4bf86d66db956220a88de3fb91063f3920e681d30266fcb5236a5303537814666f80e203a9301493c07a06b520f4839256490923a4968dfa0c0924d558cbc66298ba639f89be3009ebe6b482064944fbf537a12e1b69cd90d4c4523ef433f0d48ad20cf524f21ea11d3cccbc6100a0dd1ded46e1de958e3cc924e5589a0681499d1681c8a6674cebe55b5597125953a1dfa0e23fb4b772e38b760ec524f571958e493889e81495873af95d5493d58e537882a49387c23af95968149585565c7c222995874c595865538b320b0830254e8346564e0823fd52ff1ab869648e4abb2a18ab9493c30e537839a2f48ebe493a05268183f684c83fa45f95868489595493cebe22995d53cccf322f4958e227924e4bf95c9562ca7e2c882ce3728bb22a955732a1a06d555ca86674554b3358b3603a893a29089854bfceba66795cd493c89e2f48ec23af999e5764f331de958e20a94de49392fe1f0954a55e95ca4c28b3e0b083020d18f3243a8ff654e9541552c7c23b095824c48b320b083020d18f3243a8ff6552953b1a5885e237524f563924e4bfd56a3b09561493d58e2f494de1f092fe55e95ca54e9a060fe924e55086d67da553b2298eba57352ff2f492fe68183fa3b0958249586d67da95494bfc8a63b08ebe57652472bb8b0e396477b788946e229839a206881e1159fe21de92fe537957a1eb8bce49195414bfc77a229839a20684567f8881e3b094de81495821eb8bce5529247217849678d8fe63aa477b229a05256295920e688a620684567f895721bb94de2cb92461ee8dfe4bf83025558f2a4418fce1de849654e5fe33899fe23ac52472298bce68183fa0e6881e0c383f605d881a11594de55c90ae1ee9246537953a1b5869a1259e19788e12a575559756594de55386d62179e2184cc696553612b84a958d2aecdea2ae612f1a59545788c496788612b3af95c5849cb26831612302f84b9555c3460b09555847c4961df4fa74318fa5846c2c60ec4ea738988aa3a95fe3228839a8459fe220761172f483260e683f5844c9b22e9610f3cf83b5842c2ce2ec8dca7f961070be9ffd840ce2681260ff0c58b4e0dc60132f4a01183ecbc629c8bed83dca1607b60f32f1a0dd83bc12a7e860eb045810a01260e72f38e262258ea5838d1063f360df2d68be9836c93a417d1064178ad9835ce1a3888c41834c71e71a4fff4008ffd40ed0c640e60cf039834d832cdc282960c70b18345830cbc62fa60bf2f488a67d560bb0759f8d82dca8e2e960b332d8d0d82bc16e01260ab3858e59829c84e39e60a30398341120cc7e12060972f4a095827c392012609b2ca8a4a2f660972229f5567fca8667f4f634008f61824dd0e74f874671b608f29c8be5822cf561dd8fd343a8fd1821d07e820d0ea3cc607f3848e0a310607b2b68f2a441905d80fe03e3d34dbf2a38dbd2afca862af607719a9ee53accbce2298eb181cca862ae606f24a8ab1744ca5a26c89e5738dd122339ce181aca862ac60670d1a0630ec9f873d08f2d683c3860be9a0e0f1414b7e18345051c1460048149817ccaa31c8d0d816ccd239860570b19fe729f9fe5814ce0e812cbce3a960432d9837180fd10641d5fdb2d99fd980bc39607283e5412c7c64125fff2c98a7e7ff50874218ffb4228ff9412ca7e2c982fa0b283463ca8f2e44190fe3d3904a0f18b7a2a951034419101807c1fe0eb601322783267d5600f228999d802d04a43f9021413d0ea4135fff2a983467fed04a43f8f2d7fdce0e7fccbce2238ea57fad04a43f8f517f9caa641390ea3d183b17f7ccaa3a85fdb0c583717f2cdda3798c417decffa2da908a3d74f4343f8f417dccf4e4418fed7d3c31638987917d2c3867d79a0f0ec9a0b3d391063cf5a070c39f55680cbc67f659ff2d28ab967dcb4a39659db2cc8bd911ac07611a59d324a8ab5672c7e22cf834d66dccca3318b11667ce263a959573138e36336594f30d8c1e02d84c164fcc72342575b08f81ad554cc727e38d05346cd1a3da4d1732d8d15536ce4233653cf3308d9d3dbc17e2e943e30f88f6d) (ReplayFast.packedGroup 6 0xb650373d59036431434f2b58e3e0d361378358ea184ccb4a2ae8dea0afa06a0d0890e2b5898184bc9ba279612b0c087be0d361233208e5d436c9b62e9432b0ca90d9847c2fa0e183c1845da0a0f060df2d0a0c1831c31a012609b0e683e52accb4a2ac52ff33a90268208aa60d08dc22b592fd7d0c9b22894d1b7d08d1a1b0608f2e28a01802e00a260606f33084c9815dfaa36850633528e853b8cee2418603b2d48be1806c3822e95fbb7fe834112bc4ae8065f9b2d08be1555cb465555f7738e8aa57afc09e325a029683c85a8405a072eba00d66ecfce27f55cf2c18e61567c9b228a52ff7ee8985441cb5e34089a62c18e5d43fc9be2e950fb2d58be143dcd0226850f301f80862ad50eb24ca069437cc823218e522c18999436c31e01250c72ee9a05430cb4e56750bf2ec9ebd42ecbc268350af2eca055429cbb67e650971b39f75412cbc24124eef16b8eed1d5c75657346a31a892fd424cbb6826446b31b846941cc45242b506f31789253f9c4523f94447111a039400c4f666e43cb2f083c9127c43e12746fb11186f91bdc4461bd46ff11186fd1bcc4461bc44a710f84a5128c43e128456f110856d15dc44215d491f23f891d248c8fe248491b23f89192aaca7e2aa446710e8465280cbba2804aa729f8aa52a7ca7e2a743d32f083d10f0cbc20f043cf2f083cd3a6cbbe3a64a0b2ee8a0927fcbba27f4a072ee8a0511bc43a11b446310e84613f2d0023f24ed74378ed53bed0de3be4e6f43e8e6d402d0fa4024f6b43e8f693c7d0c63c74adb43a8ad90aad0ea0aa4fc343f8fc13c9d1063c94fa34418fa13facfea430506b3fa90a5406cfea4064eff41c8efd3f6d0be3f64c0743c8c053b2d0f23b2506743c90b939bd0f639b4e074368e05301d09230150634258c052e4d06e2e44f2741a8b912b6d0662b64eeb4188ad90aacf260aa400f3ba800d3b5ced6003606732784ab10f84a980bc3060f1cbc20f1600f2cc8bdb2ed8bd955ccb4655c4b6b2f08b69630cbce6305fef2f1a08d4c4cb664c44beb2f38be9345c44e3454e671148e65354c44e35459cf32499cd122c44a12249372408935121c44a121447f112847d131c44e13144cb11384c92fbcbc62fb4be32f18be1130c44e13044bf11384bd12ec44e12e4ac32a18ac12adca862ad4a2b2f28a292fccbc62fc49572418955160c4521604a2f2f28a2d289cbca2894a332f28a3128dcbca28d4ea32f38ea13aacbce3aa470b11587097d1c4567d15fe70c59f810fccbd20fc43e72f483e57d5cbd27d543eb2f483e90fbcbd20fb4eaf2f38ead2f9cb522f95fe3227a1157f7ce1a36f4fdf1138fdd176c5da7fb5f6f2f49f6d7eeccd239543f72f483f57dec85a54f5e232508b11681c3c22e28a01676cb322ed834e82199d9630ce227f755db2f2893e2c455cf1d2875a773559f0dc837a0b4a0e9565cbd280b559322783261e455832a698c12f9cbc629a8be5403ce0e3984fbb3ee900d55ec3160dd557707281ce012554f0c3a0bd54fcbc20be83c5120c44a120553b0af833d483d20e575502743a90253fec8de564834d3d7cf5e3fe88dd3d2d0023d247af1eb95394c5cf46820833d4c4ce163984f4f24389e53a9c26e2784acf2f48ea52a8c1a601247df29f8aa11dec77a0ef8ace2f18f4e1f79fba2d5842229c8be11f7d5d22b3877a0ef958e3d393124c58b521b687dd4c5cbc62fa8be2108828229d95d21f7cd1253787de54f531384b94dd4bec2c22ec8dca7ff47df1f787da4c452432ec90170b19ffd3d3d58e2b3877a53792fa55e8f4e1f09016415956d3d3d4de3d3885a21aa0525534f4f2f19fba1058b5a2f892fe55d8bc649083862f08fee4418f4e7d783ca06e8a564c552430e18bc2496923e814a00e1f0883221692427de88dd55ed4de5638ace4be8bc67ee84161de92524bf957a1f0956555ec8720e18bc255d8fee4418f4e0f281b655155772378832559556b3d08ff1558cd2e83552fb2b38b5a2f18bea105877a56383862f094de4be92fe55895da80395821eb8b6a2188f4e4418fee237883255a55632b38b5a2f18bea10586ea56399be53787de4bf8d1254fd5a23359ec14c5d5b680395754bed58e483ceba5744b2b24e89852acca8637a8ab22c5c9d239d4acf1de94de558958e2ca8ace4c287da0be92fa3d391063ca920e2c58b3a2c9959e56595b94bec3862f09f5e0f1957a21c9056573520f831834656e82be2aecb4a2ae4acf1de958e2ca956253795663af920e2c58ad22b38b1a2cc953e4c5905655f520f3af88321f08bae0e1920e41593160be82c2819520f20c8bae6818b4a48382c20b39305483cbc27d292fa4839a0d2cacb2a57159d32ec9fe52cad5626748b1a537877a5638ad22b38b2a78895657d4cb663965e232d98ebe54f957e41595a6570959737a957154fc8321f08bae2189f4a56582be2ae953d674d5622d9877a56394de7888e164159f526745f6b3988cb22c45f532eb838620c8ebe3968dc237a95c2))) (q (q (ReplayFast.packedGroup 6 0x69362d71749d85877c08e11f5563213a04a2ba8eaa814a1de39f90ea55862d32138eaa20688160e8a2158b3e19e0f062cb16285961649db67bda20a6bb62c705ba14543acdee43a4fcb56282ce4168fca1d862c36a79e121719db18afc5a26ee62bb14e847d7c0df028ae85a21679af58aeddc616b9a857c0de7a75f85d26aa5c277099f027ab858a7715f0316585a27665c2f00d82e9709de7a79485ba75f43ef05b83ee06b5bcf7099c2e772874a6f35c2f1d1874270b5c277be9c261d69db57bce2ba7c08e3a7bc62bb3908e367be62b78ad9a861629acd842cb2284262b7167859276662b36aa9e5216d9d7d8abcc8a15f61a302282e90eeccc286843ab0ea8b7a0ee62ab2818b722f662a70258ac18a8c0960278ab58a7cc2630c8da18a6c4ca3888cc23ab6297046855202382998a4c45611488152dfcf5a40e8f562f081ba24e8ada2df8a0185be16e3d4628f2cf83450fce06a0fca07155dc39a10949af81ca06a0ad83f302682d90fbc08a0248ab50fac3ea55d83ea0fc83ee0c889ad882c08e882628b05881e9821e086849496729289658a1ccde41a8f798a0c39a0fb627f2bb8b0a269627b388a2773869f6189cd07e68141d325381d228a626f16e9d8989acc2e37c621b023a2190fac3920c683e9899c7261dd626320e9bad897cd6e39f625b1918e9988dc18e88d62573158d19894cefe428624f0e48ba5892c39e1c254970c09495877e04a3868e7a8778e7d831c32283162270b18b260e1814984acd7e6d561070c082fa4e660db2eea0d9405cbb20c0901579bc38654f5aeb2cf80e684a414b0c1814a80b4fbf24ea1651d7caa63ef875d6b2daea1679e6d439d0e68419aca79685ca6a9610716285b616c9ab16b2c59a1679ad5439d0e67689a821699d79439d0e669f85be76159db16285ba16c9e9d43bc59a1689ee1439c5921639a8d438c58a16d9ac90cbc2ae0cb4e473088df12b1c09625bcc9280a49632eaa1050d2ca7e25890464168cea417857a439834a25b8e452aac2fa052953d259c0e6676496329f8ac62aa89660d28f2a15e905e43b8961259c96625e905e4388e45859c0e6859622332c8cae2c4621f2ea8aa54dbcb1a2c98b1e4db621b8828e7d879e1e659f484731da2210f8c4660f88845882cc8a184a029880c1d60f961e759c8eb65a0601f0c08345801c01616054970be94953f1c5f20d44fbf3ef8fc57dee0063eb48e723995bd4c1c84e88952ff0b0a209239d30e56388e64f6840e1079252807946d4bdd9be56848e7239930d0bbe03e87c42e30bb801a0b848e723993da4c1958e571a202571a21a55f82c62ec8e167de840622483264bd92521e68bda4bf8a3a29195a256c8b5e26c893e7e38a2639881de32a8d021305f7b886957e0b18bb2109946e0bea21e3709f7a7ff95661b4a1e5886c3020b18bb28298dc27ff87a655948e74f6930656382c62ec95d6839957e0c088e657487be7ff8dca55948e7814a21a23988ea51b8dc27de52ff039909229292fd891ccb61325f7b0e182c62ec8aa642b904620a99fa7de88f1878c84e223a1e282962430058139807e0ca7eec2fa0e18b260b18bb27ee8aa6411905a67e8f4a80783c188fc5321b75feb0f19fea2a9623b3709b6d88dc18a88cc91e88bd01a003622b02381ad41cc17641c622722188f1888cc723a148e781488e639e52f72ec907a33aa2268888dc24bd8aa5888c326385889288887994bdc2ce4bd622741e8cea0c98e16224879a2ec82c62a98dc2888ce56224884e7f88fde23c621f3858e563968aee2d7884e2218e8623c879a31c86d282c621b226a051885cd3e160621382083414bfd07a4bf907d883c0e6568620b1e98345881c16a16062033ad95d187fc7768388f2987ec1c20f049632588e4587dc85a23c40eb03a822d87ccbaa2f661ef67e907642461eb21d81b60f361e71f394dd33fccf633f8c41878ce7e320a04a5588ea9877cc8237c61db320a1d734b8c4185dc1ba85d8a0556ecd02398530b06e83c14c1d30a4c18b3256e530b2c98b1a4c261d34068f79873cd963648c413d8cea28128d722168f6228261cb0e1908940fc3860f149572558b113d8d03e3d883c985ee17a0f061c767e83c9351c9b63515f572169f55870c0a200361bf05881ad86ec3160de61b724f8a2586cdf6239d61af0e183b10dccb0e0dc61ab3238935869c93632189e9868c0be132619f80f8bd9866d8c23436197049836d864ce0e3a8618f0498379862c70636f4cfb33e8c41861cb0e0de508340e908185fe17e2a961831f7a17f33a907a2f6617b2b58a0185dcb8a0f0617302d854d85bcf420eb60878219a0585ac3021efa125859c2fa06e8342858e08240d498b24e81ba26290357eedfba2a9498b40989850d3cb3a3708ac2243898a0d389817dddf760cf615f02b8139431c2fa06e90c5856c02a0b661578128ea22168d720f38a06854d03a3d6614f57389a5852c8a6812614702281ad850c9b6278613f0e683f584ec036) (ReplayFast.packedGroup 6 0x2848ba5921cc8a12249472ba8aee1e441132518112269647f91f9d1d920cc9217e98f191fdbba0ce997d91ec2fa4c264771c49c2991ccae22e9646f322a02991acc92122488f2238ea985ce17215764671c18df13c1caea3c1617385c8139918c1b61a48229917d1be471804989acc0e89a645b06d83c9915c01200581e190ec6a21aa94dd8e2c16a012628776b90ee79a618f50b8cd64f043732ba837144fe2ae15f8c9239d513b115844e1e551330c5a43a0de512f44e913e012410744c912e01241030408002041515f0c5a18d456d15a457804987ace26386870986bc44e8e2617f140a2854bfc3024bf50df31c90dd738cbaa85f58bb1d298b943bc58a43b593f0c1a1e92a0cbae86b42ab2a082a956bcbce7384c8f32395ad1e3ccaa64f432f031878d02cc0b20cb62bb020a2b911acb566db443b10e8469860cb1a2eaa181913c30e91364532d08ab58b8cb5a8b8644f0ffa095912ca3e24e89fd911c39a2f48ba5910c3fa0c3837a565a0e9738ca8a2418b663838b1122edce222d88ba736643f3ad920990ecaea1e564370498d0d90ccafe2e9642f2d0a06990ac90a30c89063098a6690a435b0d68b1190acd9e28964276f39c3e1c49be1908cb020de641f3678a35906c53a121627f24089062d889a56afe27e7e85a976a59abd215c8561b388f9905c45a8b585ce8c264132038ba5903e40a7a185ba795640b16285a27b15feb2ec9fe98ffce268ff64076b49b021659aad8eac53e8ea64032d98a8a2418e168ffc3162c463fb22688110bbc2ee0f15feb0b383867fa63f72b384298f9c8328f963f3240a3198fbc3261e663eb2d795b98f9c2ce2ec9f498f8cb666db63df17f8e858f6e02a1b184898f5c84e23e63d322388118f3c7e28a355af2ab893533eccf233e50af2c990ad550cb5a2fa546b2f28bc62f4946a56b81c255063b305da21562fd8e662f8fc6643d90e8ec988616c98218ecc58e8ec590f62c982a166987562fd90e8f385b217398bd8f3d82a17098498f2d6de5b48eb65b663c73248e818f0d07a87c579316797918efc01200581f58eec5461b7584f58996163ad96215e6ccb61488c7e121801213056cf5e685ca613509735f96cd400c4523228d364254fc705a8fc510fc43e40063b730785818ecc58a610590f64398b216e98418bcc08e8bc63af09a842d8eacc7e63cc08e12158ab62a85c663c63a709481ed642ccb612f58e763997825e485b25dc58e7639982a16f9841639c5b617298b1618cc7e150808212144c714d84c5617cf763bf80f11aec5921ae57bf265813d507d41e5098eb650a57b310b825e0dd4eef3178eed131ccb602d84c5582d45a5128eb651555ff57f960a3ad96055e9ccc212f573b13397b25e9850a14197be8e697395d5d8b25d5990a639581b02f84b95d3c24623e55fb57e81ba497574b61098b213498695d0d8465d0974e62a84d614197495d0d846133982a60e84e2144981a8e697415d3c4ce13484fa13f98628e6974d5d2c4ce611985e8e697498e8c0b6130639f02d84b9642c4e261a575713398b263985121459756642a39b02da37f32d84c1544cbca2f3952a5398d7e54458eb63a81768df85498e5c1fe02880f18e4cc6a36d8dcd8e3cbc62f4842d8e2c4c200c8c414f2d3be3af93c98d9c0a68d9638733084c11bdcdb61bd638302984a98dacbca2f4a3698dfcbca2f480ae07d637b2658a798ddcbca2f38da58dccd2a15b62873158c9a8a184658dbc0aa19da3658dac23607b636732984a58d8c1261575f7b34a863a0579f798d7c25e152635b0e18bae0eb635741da1f32c6a1f18d4d06a3e35f7b7de86b18d3ccc2354634b019846163acbca2f4817602f81f5611d84663a98aa14098398d1cb6639858bb1ce8742780584761198ba1429829611c4fa14598458d0cb5e2d981410cbc35a0cb633f03280be28a633b34d85e239946bb05586b98bbcd2e330a2ed1aecd2a18e86ba7dedf7a15b4d572fd8bfa355633703ea3334068f018cbcb5a1059fed8cac93a28f8a011e3cb0e3a8a04a330878e132632736e87098c8c7421c59d998c7e31e1d08716771631f778872a7bd631b2d28dea81a63172648c7a0218935848cc7284862eb02fa29980fcaca2b58bda80f83c58b4dad676885d27b85e77097827a2795563125887a78d48132138e7e2f39e76558890a8128af62e98d6e8ba88128b462eb79d95628128046386a0e61c2a2e98c4c9d22f8630f007803a06b5e77213a291763cd6639f5af37639af279d85ca6aa5af3166859e6bc5d8f75f9dba1699a856a5da9677c859e6c45a97169859a6a55abf7a59abe1729d8d8b5e30e8b59ab21689a8d8b5c5ae8b5630f6c69dfa1679e9d8c2e30a16985ca764630b6b1859a6a6630722c86ce10488e58c0c23e09c8a298bfc4de13a9da18bec3d605c81e18bdc02e00ca0d58bccc8a12162ef2858da185fcb1a85f42ef2c682ed8bac84e20562e72958be18b8c41a8304fcb3728fc98b7c84634262db695859a)) (q (ReplayFast.packedGroup 6 0x2d995b99aec8322eb9f498e9c3da8e949230158c4e25e8a9a248a57a33866b717da2b99acce161e466af7f69fe601f82e99aadfe20e6884e4c1881e8ce8e7d9a9c40e7ef66a30ba83759a7ccfa153669b4368c419a5c0ca1306693229a05199ac85e2379f7299a410f0c4810e7e8668f3578e7d9a2c85239f5d271e78f5e80b58032be8ade0dd48bb31c8e5512be292389881e12b975d22ddd2622e88b674341677438166736858e17085be60041670599c6a173859a17298037479cba3f19a5d059d8025ffa68e6ea83a6697808e9a284861b49fb206b9cba05985aa3009d1d9a3c09680aa68b3038c8a74785aa1759cba8819a5d9a1c9de2b0668331e893599fc97624766576cc9c721989c5d5cbd6ca5c48ebe5c65687995972d594d6865948ec259e413f009801604f630b73784d27274137009801604d62d78b5a30a17585aa69f667b098807a7ec667736d86f999ccc5611b666f1dba63915bc4d611b4007129800615b601f1eca01d99ac1c20c183cd999ca7680e60cf2cea0cd15ccb6215c804a043899d998c0ae8a2665f25089a51abd2661ab9601996c97e4a3572f5ba972e3af9735995e6525bb8eb65b866533ae8ec25cc664f112844e15262cf3688ea1845c386845a3592cbc3862cb8bae8b348571048855992d526991d5223ad9529990c55e15380b6132663f229839a8128eaa2c3a3b20fd663b11d8eda8e08bfe1be661b314897a040a3338cc891d8bac08231f84898b4ca922a182e9335d4ee33596558a6cc52986843d7c7c21665b5eff56282ce4168f4a0ea5a8f8b49a8d7bec39a3aca3b220743238a6a2ea0c883f50cdcb3a2b583362615e037809dca7bf87367be5e0398e9e021c49f1d98ec70e1c79de597cca4697c46831258681253ca2628b894e078663702a864212966337679dde13a9d696f4dbd21cc9de58b4e6328b485b216d9b198b4e6326b985ca8b4663317385d216e9ad56a3e6326a39a82175a2d16a3c5c26a3663376b9a9a16f9df9255d9b6255662f22ca4e658f662b380877d989c2c242e617b3f399fa85e66230ac82d9987c8a2814661b3e0a617402891d984c052312a60f25e891d982c5ee91b659f07ea59e5b8660770c9c3e1d49bd1980cdea8294d43350858197fc2c62aa65fb0b190b997dc31638591398aac79e23761773f399fa85d40eb1ab80e92b2cf5a8aa903a2b28a09437cb5e437621f2c6a21d2a7cb1a2a7618b387a1890d2cb3a0d243ef2a183ed2dfca422df65f329296f597bcb4a37aa0a9573cae657365eb2919715979d28a3af92a5420cbce42065e3218886a57d65db291a357976a355977e5be20665db291a08d2dec1c22de65771e9a575975c2ca7385a8f1719a8d974ce1239856cf5b39915973ccfa15765cb31f8ef1971c7f21e6493325b893280a65c31c0879196fca922a3870996eccfa15665b75a781c257c4c073018dcd957e55e5b065b3296828d823cfce67e81ba0f383ca2b5a08d96bc2fa0f3562f58b932a1ea9341936c1b693660332a2a031919e466206659f96796c196accbe36865a707f9b15968c9ee27c89b229e659f2929289966ca8e37c5fa70439fa5965cd6e3a04a9f2ea8a9d93ec9b293e8a35964c6aa55f658f291969d962cbca844658727689ce28965832708ba595fde561699ad195ed00a427617706ea1762b58a09420c9b2365a0b52decea28128d72216a2aa0f28b7a2e28bda4208a0582de0b63104eaf38988963ab617b06ea1798aacf5a67e903a41da2a995dc2ca25865732be831282b656f2528b1195ac09a26761872baa185959c2c62a952fb0be87d64be65630b19641010c01e01082d9957ca3e5b2655b1689cbd955c0960ba5f676308d067d98e75323c09a32365531749cf1953cdca412654b32589353e3cfea3e36547025847d950c1c284a653f0c188620f3653b16ca17d94dcbea2baa04994cc3860b08aa9230c4e68d948b722d88c2737652f06c9f8d749c8ba749652b025a469949c1d25d7652350a9056501651f02282dd946df86495559f296959d945cd4a90185ae1719e557e2c2fa7e283c1944c45e773650f02b8049942c05a11b61a786989e5941cb720ed5a0329c9a01301cc0643264cf93383c990ec69e08b493324c8ac11a8c6a290e9235940c1920ed64ff02f81e17f0dfc248464fb2bc8ba593dc7e22aa4bf32d68bf193cd75e2e961c78718fed93bcb22372838693ac2ce20c99d1939c7b61f287e24c964e35a487aa59264df43c8375936c69e08a64d72bd8ea1934cb4281c4573241857158bc7d61ef962d933dfd208a64cb3898ea1931c12e341cc7234156b721c88625ad64c3585868e57164bf585869654864bb21c886a587608b21a886257b414b0be814a80b872282264b704b89a992cdf1e1d39de592be22234164ab1528d16157641f309890630c890a90764a7058a49d920c53a92064a30c58799927c0ae078649b630a2dd925c09691b649305881e1923caea2bb8795922c55e1528cb67d94a13) (ReplayFast.packedGroup 6 0x3480e603894f65a68a3a67fa03a5ab59ff5a68a3a963893e1f696ba3b08eb65a4a3fa5af47db340a71d003c0d628e87da370927a003969267f96ae1038bed67fca3a292a58e5a689b286d839a222884e2078e821bdcd6e8ec400f22c80d6503a23a4d2800e5a882c61f6927a1bd96ae10da58e07681de26ca4462a497c25cf807e91746f728e90fa82640d7503a23a4d2800e5a882c61f681b2370927a03596ae1bda1325a4963a20ca74e503957e964819208b8b1736a83a91bdc0d65ab838f49ea23a9d59349035e23a4d2800e5a88b2650382c62ec87da06c927a47091ba87ca18241e907e4238c663d0a0823c880da063819255f838e5a48b1603980d6247a236401838a0bd82aa3b683b2849870e1bd4b1790e95f10e3cdc2212a595036c22642980da03980d60e2838e88c400f1f681b2370940e88e934a49e8b165ab8b320038ecf292a731003da0641f908e409a0823c88a96370940e88e934a47091ba55c834e5a682be03982260cf8342063818a2b582f60bf83360038982313901a249434f370a23a4d2957267f969a5ae80e60d34b1737095725a6a4d20af8b421f6a23a4d291065a48b163b387e25ae5107103a0c13b3d27a88e934a03981b20cf8f363c7927a57c910690e47db3708ece1f6a42e2d0a31239d4b1790b8b1643e675f35f8e99441ca3a7e647db3b396a284c9692370927a44196ba2d5a23a4d28bd246f91c69d787da3968e5653d8af63828cfa26d839a2e9675f2d58be228e940e88e934a0b199be5a680e60cf8f363c78a565a795f206fa439441d1065a86757039a3cf66f969984cc40e7efa09b5ae910737296393b3d27a5aba1325a8910649e96ae0ff940e88e934a0b18bae2cc8bda41fa08241e8cea5a4843682682f22c3a1268f387da5ae8ece53d51070ff96a2503a23a4d282c6860890e2eb8b322f6907e8208dc2222a13e0bca1260d080d203980e25a694f6441a74738e96b984cd6ae49e83fe503a23a4d28bae2cc8bda41fa0824098dc255c969a039834e84c96b90d3c34e0af833e0d08e3e0cd673355c9699936d6be3ada6025ae623b043a23a5afa4da3af8eba9d196ad936c10e88e96be9cc8402936674f214a5959ccc10e503a73249e963a20c88b288e96be524842e21c83862d68eba2f896ba28e8ab25a8999e3cfa08e8b9969d2accb5a2ac8be19ccc10e88e96be9cc8416936673f67e903d105c4167ef6733043a23a9cf96bd9cac30e0fea099936cebe5ab43ff0ff8a4a5a64bf31058bf1043d6929d3a7565a4a23a5af810e33aa732503a602829a7665a843e706da771043d40e2eba23a5af907a3ad96ba043927a424969a0ff83e62f643ff7e3a58d043e23a5af940e2eb907a3ad96ba2d9810e52484120f98bda28e83fe9caa0ee0de969a0498a3e5a789b228b8a2a2c18cbe8d18e5a3798d0d0ffc85a21388f50f9cb1a9db410f41ea23a5af91be471830e0ff83e60e48396043927a9cc8b66910410f5038bae46f91c6424a4da5a696ba2d8a0420de810e01f80499d5d6929d7a23a5af81b257ca76a3d4a7569dcc8820f2676b93696ba9daa76f98096a19dad40e33aa0a69d9cdc258e82ce887675f50383869d5e44e52467333ad96b99cad40e0bc92463708dea58e9fea5a864db9cca23b88ea4da8fe9691936e4da5aba23a8528e0e9ca64db88e9543100954188ed40e524a7565a4a23a5ab8b5a0e1a75e49e8be228ea76255f819257c9fd39169fd2936676335ba6899d7e23a5aba75b10595419d5e23a9d3e2e25ab623b9d39ff288e67532c690bd88ed4925a4a23a0afa72a2d995f221a940e2eb838646f91c6864963a20c83b23cf99fa0f2a5b63648d967f29b6d88ed69250394920e1a72a5038b662ae963a5a888322c6a23a42f674f38396ba3b0a3d25a4645b21aa4599d2c1b657c67477ef96b99d0cebe5af673f3ae96b93b3c3422a980e63708ece5a6673b2d78e619cdc30a81067333ad96bd9cbcb1a2eb8ec23af96ba5afa0522168aaa234a5f993acdc293a672b3b096b99c9e1867d467232e88a6e24b81a6279671f2d789a99c6ca16369660f314a60d9c5c39a229881d001cca634a865e00167137a69e4a1969b899c3c38606e9f899c2c92a278670704c9fa11a0c69a1a067032748e859bfc7127c166fb115845220966f7151836d0f4cb7e0f466f3588869e4a846a31a8958e54086a64a266ef05e81e99bad01a3c080f58ffcbce8ff66e716b9d79942cc6a94265ab2c49faa96a65730c2a5719b8cd7e56c4a130f78a119b7cb569b6ca722f866d7260890e8c6515f0c092fe0b088323ca8f2e4178f422e08b6e0ec50d72d684164574d0b3438d0a38590d577ec26a08f83e543bddfa67690ee7965dfb7689dfa1659d859b4cb260be83860b3a6262aa873e7fa660714184ee75b64b379184d677c4757981875692c66cf1d49db57bbc7267805dbb7bb871a1d19db97bbddce1cb9eed9b2c53e12066c72219f45667cbb2667554f0fe954d9b0c4022fc66bf)))) (q (q (q (ReplayFast.packedGroup 6 0x8a8f123c5a17a3d0a5052b5cb5e8534a0b2d78e1656e443b874843925ac09e8a9494310d842e0c3a13d24ac8621eca225212c0e629082251f7ce0e6dba1923768e6239f8d2e33e42871b481260a143d30c18e0221f83d10ffc93a2908a090e2cec259a434f3af8eba59d43473ad964d0bfc8361a388dd0bdc2c61f7415b2a18dea8c68f3a39d415388e934a503834e00381525ab815a5a482f3107a0f9056c1525ab800e05694920aac40a83e415b056886a57c415b503838688e934a05496ae003a6665a68b3a0d18aa9054c15a5a481525a88ebe5af8ec25ae81c737a8b4a6db415b05496a247191be878a4d9054e23a4d2940e0548f2e33aa21e37081c652483869cb8159071c1523cb8cea8878dc20718159054e23a4d2800e05482f20be949207182aa5a441c73b08ebe5aea6925af415388e934a503815284981c60bd9492212a23a5a7800e2a5a3fa10196be57c8da635f82e26ef42f75038f560e1a5b60f041c788e934a5038b320d0815241f9a063d58a7e2ed81c65a682f625a8cea3ba82fe52483860f1a72e2168e8e5a488125af42ff26ca23a4d2940e6818a3a00381d628a8af291141c7054800e071a0ba52441c75038f560e1a52e0f0415388e934a2cc940e2eb800e413a21e1f7890e054969e071a1260d080d20bd969a24f8a622678b5e9d142f75038bae88e934a2cc87de243800e46f91c625d9a0629689b241e81d22798f4206181a6067a35a01294922a4a445071cbca5038bae88e934a2cc87de243800e46f91c60be94920758a5a26c8a2a07489e62bc81a6067a09e2e9415388e934a00381c65a481520bc82fa52482ab101a095054c1525a6904e887940e2eba23a4d28b321f7890e370a1260d080d29d1800e2d78e5a2c18a6e26741c79d081525a6904e8878dc25038bae88e934a2cc87de24381c641e8f4250391be4718e7639e8d66357882a8358a828529491071c9f65038bae88e934a46f91c66818a3a39d8e7a3598d5e20aa0d63a8a04a216a5fa524a3fa368969225098c23b0899a2d796b9054d40e2eba23a4d2904e8878dc228f9a0641e8f420548b8a0ec882a965957e20d815b8299691054e23a4d2940e28f9a0641e8f4241d8fce24e8bae2cc904e1f789168878c6629f8bb6912a32a0bf8152071838a0bd82aa3c9a0862b68db63a58d2238c8ca239b8e05054c15205680d5071cd7229f940e2eb8bb600381fa88e934a47091ba3b58f0e0ff892a3b88db23718f265ae838686481c635f96bd24acbae2ed8d2235d8f260e181c50ffcb322ed8d7a32881c60be8ad90bfc0a20bf8341036c41e7ef400f49e80da28e800e7e696ae0ff8a4a963969a26c893e24a8b469c2899e27990f20cdcd6e86f400f036927a5a883365aba58e26c940e88e934a0039fba52482c60e6a4460b8898610d97c1261e446213888a977433788e934a003940e49e9fba52480da28e90fa0cd96ba2f896923ae8aea85296bd0e3cbb295943370368a3a0cd418f0b080e34c583a9036c0e25a480da003940e88e934a49e99be5a6838e5a88b428b9969e2b596ba58e87e224e80e62ce88320b0833e3cb8f363d08fc240a83aa1d88982261954a0638192315843a87489252b5c0da66f969a0e396a22d0a2e65a7893a49ea23a4d280e62ce940e2b5963a0b0833e3cd902a9b54ad788e934a038884b0d196910e3d27a88e934a03699be5a680e62ce80e25a4800e5038bb20b1a566416857a0cf83471f196390cdc00e49ea23a4d2940e7e68bee5a8840e7ee9491038c0da503a23a4d2833652482fa0d1838e0388f5682083420d3c2c258e434788e934a2cea3cd038d40e49ea23a03893490cdc0da062c40e8258aee44140db003940e88e934a49e91c246e96ae2eb8b32681907a3d08cea95996a20d3834658e82c20e6888a036969a55c95560cd83aa064957e21281890cdc82a062cde27d18819036da064238f2241fa0824098b3203983420cf82f22b582f60bf833684f898231481b2036818e0628eca40189250d1c34e88e96ae49e969210d963a88e934a5039a064238ffe41fa08241e8f422cc88320b083aa1f183460cf82160bc9f56237434f88e934a50396ae681907667e927a52480e30be838667f400f503a23a4d2927a370800e52482fa0e180e20d380e65a694f65ab8bae681907641e99fa3d083c207f80d60eb96a20af8b4681c54f749ea23a4d2a7560d3d27a003949203894f65a8a23a4d282fa370940e55c969a2cea03a0d082be934834e5ab902689c603b49e800e524940e0e1a23a4d282fa3ca99fa67fe74a0f054f7503838688e934a0be8bb20b18b260d08f2a3cba08267e8f4233a907e4c280d61f79a065a7818624396ae26c8ecf29589e5038d40e00394920e1a23a4d282fa370927a0388ece5a882c62c983423ca8f2e67e8f420f082060354ecf49e8dc228e8ece7e696ad038d40e0e1a23a4d282fa039821a083969a0f08f523d080d655c96a1035cbb20b183ad003d27a88e934a035800e) (ReplayFast.packedGroup 6 0x6cc878607e8262656805e028a60e4068f0203e851e71a478716180721b7456b08f86dd01ccc5e24c85ae3748586133856a013805e01c87865a88c9e3539a4e6569b9609881ae86f80366cc9fd63e0900a2468a960ba4d4f1e196a232784ce31785ae165858614e896e65a969a6609fd638f8ee11e1c4ce31785ae1658586718996625b852659d9cf67249cda38f8c9e3b89fd515ac93216b859637485863b58bfe3278d4e7189a5a724808e149896e736996673d856a1d2871a6719ba27358c120ad9f461e182ea0b68b4e0de4d4f3b58c9e2ff893216b8dd2161969e5a88d4e1489c9a694808e25b9cae15a874a1c699c66e69c9630482b67d182ea0b68b4e86e4d4f37489321658d1e16b8ed63538c9e5a880a205784ce31784426938f2224788fe401901a3b28f020a780fe0cc833a1799b95353cc9a3278c5e5ab96a256e9a4e6cc9c5a721823e02fa28a2859c7a353a67d56ecc9e161852269495ba6cd56af3278bfe1619c626969b3e59d9c92112808e05880be5a6896e7369cf615a874a1c699c66e89cd630582b601256a35a7995e14899595a7c52e14e9c5959dc5867189a5a6cf808259d4ed71338c5e3b58cdd5a6c586656996664a994656ec08e524509f317893216585aa3748d4a49e9cde42784ce14e853e1489d0e65b9d32727805e25e80a6327a60e4018c4640684764288f028e08ce21ef80fd4b8c97a017a299427cd4a374909e49e50630239013161847d15ace3e317805e247856a404493372e95ba24c8dd27178d4a16190623a59cd211f857e025808231f9b9e6589abe732874a147833a4b8509f161a1de38c50633749c5e3528e9641884ce56e9cc231789322568dd27178d4a161909e3a5a6ca9ad85227349cca6589c8e38f95333279531427cdd271795ba7308c5e24c895a1338d4a1618d76348808e25b9cd26718c7e7328e3e339909e40285666e7940e658813255c82e1159c07215955bb3749c5e39bc5867af4c4b0a8a66d24ccdd2717858624c9ebe73049333528dd271795ba24c8e6e133853e7328c4a1489c8e327996225e9cba3a59cd238f9533338909e402940d39bc9323749c5e1618e6e9b29cc939bcdd2717858695195ba6588dd271785868009cc225e883e7349b9e6589cba0db833a1d2932d24ccdd27178d4a1618d76348808e11f85863749c5e3528d76348808e25b9cd256e996213389323bc8c7e3259cca730897a5038c464288e6e339540f017a60d24cc5863749c5e3528d76348808e56e99626e7940e7308932952540f01584ce1618dd27178d4a35d8d2202395324068f0272e833a503897a732964f31f99c554cc0561618dd27178d4a35d8d22023896e7348c5a159897a54c9cc956ecdd27178d4a16180826189cca31295ba35d9cb2348896e734964e13385267239cba3278e3e336909a11da6366ce967708da1bd593c58658ec08211f55bb3749c5e555c5868ae54f700981ad4c5c26204fc07a04f81ad46fc1ae26e8d4a2784dd316e85a272c85d26958dd2658826201e97f235291be46ec58643cc16e06b4dd316885d269585ba72c8c62352845a16180d20168dd246e8f2214193166e7808a53d9cc625d90f206b89ba27854f7022827206b80360ba82da2a58b4e249837a81a8c460c58f768c9846e1c49cb5470c76e1f988b21b84fbb14ca0b1353cfba35350f307e823e09c9b3a73180a28cda67d374cd4a16895ba53d8dd243c833a72e4dd335285a21749a5656e94f6024805a0348c6211691c211b8f663dc90b23c88dd257c9cd1374ceda0cc82e20b68a960a782b672d8db6374a67553dc5a21749a56024805a03485ba72c8c6235285864c59b9e55591c211b8f763bf94f603c51c357c91c21d19cb957cc0922ab8c8e0ba82e20c29fa156ec50672e555707e809286f89d66ce820e73154f70289b3a524c1625d653171169315503c0fe04080a207ea1be6ce53173c8833a1d082be034836e4cd51bb46e9c753c8dc6a1689cb93a5c58620f8ac6324896e67184ce013809e020931635d8f229b285225039cce6ee9d4a3a59d5691f9caa110815623f8c9e02980fe3bd84763b2a3820a887663569d05503c5ae6e79cc27329cba723897a984833a029934b4068f0203f531713385866888d2269c9a6a64aa6ca1488c5e69b9a52697897a029833a8cc80fd38cce326989a5616a9a7149edc5e72085aa71b51c373485a275751bf5fb85a260451bb75285a273050f38af9b9d423cc6a25e850e9428f723de90b241a8dce2ff8ce1409d026173a559409dcce1669d353c9cbce5a14f2365f85ae6584f17020a4193c3cf0e71785ca72f4f0f169859e71b4eeb338a25203f4ee38d48ce13b5e6164274e97755897a7524e8f73285a674c4e6f38f9cb938cce3273385a674d4e3317585ae72f4e073819d223909d59381ce3a38d9d19371c59272f4db3698858e6954d7b95e8ce535dcd7617185ae72c4d77733859273c4d236969a721659a55328c1267e0422b06e838606486aa)) (q (ReplayFast.packedGroup 6 0x5718f9a0a8810e7d48e0a3848ebe563884e4218e85043cb7a575810e3e68dea37093da57182a23af958e49495be55982ce887904691399fa51b83860f99545043d5c62de909e41b8c260439181427d5c62de8c2a043917d41bcf9a41b9fca0a88e128d18cb232a8cee571909e5688a3a28f9f4256c509f4f68f9a37a8dc257195be55982ce73843c70e18a8268283c541bcc1e571909e043cebe563884e043471f2a4a24d043c2a25718ebe56384123e68dea4f688f623e95be55988861b482ce043954612f94de20f87a21c7849641b9be5427cb7a575508745d917a7d8506f9b18efa3829f51412df7e2094efb36e9f451c7c4961e8956275a9e2e238871e78c4c7b22187991dac2fa2a09f860d042a357182a25638b7a56142a32de88b23be88e69808769010ca868c68dea2ae8e5667d890231e809a0108afe3848e0a98882a23104efb2138efa23d8f9a4c395661e9885a980888a56f946e88993d940cc84e22288f5401dcfa8349d0d3f5c8929aa4f9b2de87693bec1523be8b7a1daa5ee56f4efb22c8a962398c5f213888623d4b7b3b895c63b095d22dea69251b4b7b5718efa45d95463b095d2814885a8648e0e45e88b22c68f9a3708de63769566873904a56c930e2de8a3e568a6be3174f9b5718efa3b095d23839f52415829d3c8cbae0e1a19e40c4efb3be95c68f495353bece0e3be99f656f4efb37a95bd3b8e3d25634edf7ae862e78d4ed70b68ab53b2de3a1409e193a5e6066664e330f090762b48bd9374c8de7dc9f5d347de1e6dc865a7964c5f1de93d9316d53a91447870e18b2697f44431e184424f44aab2cc92fd265cdea39e496b12f97a63888ea1253e2ae20f8e851e1c2c21e14933103946d24ae1c6237491b20f896a11f48ff2eca5f91e1c2c6557476b57495c63ad95d515dc3862aa456b237908687c44430b282c24f542a38138e750a7d30e55f892a4f642671fe8c01057c94e07b40f758096163b08ebe588a1925894073374893216b8266693807271d80921659c62352927a16180f6238949299580925fa97e605b8e7606b826257c93e65799b960db82c24c740f7374893216b8266693807271d8f221659c62352927a16180925fa97e6347949203d81fa09882726569c7a0a789ca6cc80a205788020e787fa7199c72995876a15d8f9a3e18efa1279c5a0a880fa04080560cc82da6e542a3256897e71f8c7a3ee429f13386d9099c07224c85ae165829e39b9ce669a82667509d16161808e25b9d4e09c82a26ec874a8ea9d4638fa6b665c836e0ce8e564ce42a3023896e3a54267161859673985ae69aa3aa751808e25b9d4e31694923c2a6b66d2852265c9ca225f82650a7c07224c85aa352858638c9d2a32599c5099cc9e13d8cde8d49fd503dc09243c40730998072427893216b8596374858615a9c626938f2271f80f66e5833a0a79c5a14c8fde6cc82a271e82721b742a3028805e317897699f820e9ba429f6e5833a16b9a4e1659c620178c5e23f80a613b829e71e89764d2a67d0a7db965fa97e609c829e71989c22008ba50a7c4ee0ce82a21c5829e3f58586470429f1109b323f79c5a13ba66d03dcdd215a893216b9a4e1659c62099858602294926cc80a20a797ea0178c5e1e183320ba8a962d3891a4068f020fb81fa09c80f625d9c79246c05e41b4443110815e0288ec90a7c05e31788fe11080360a781ae08f82726cc9c7a05780a288ba67d1e1c08a01788fe11082e20b68a9600d829e24981ae406823e6cc815e870456b099805e03480724278c5e24c85ae165858615a9cee69b9d1a023896e75687863bc8c123c284ce1489ca62469d021c6876e26582e20b68a960a7892698e9005265dca67469d021db9d5a1c680d22439abe44c963225d9d5209c81ae00d8d4e0ba491b0ad9f460b687f2861a4a11e1c586023896e7569d1a034890e6ed836e0ce874a2a68e06246456b24c85ae352858615aa6ca348456b161964d099c072427893216b8596161826615a996664aa3aa65e456b16198629ad9ced099cdd26568dd201c9c7e16189321659c6216b9a4e099899601e826224391bd099c5464c54073427890e24c85ae1658dd21618072256897a25c878609997e65fa9c62693856a8b142670258ac63b59a5a6599cea09981ae009803604e82ea0d9a0693b5cac6025a6b664a856a3a5c1ae00d82ea0b68d4f2d3a0691e1c07225e909e24c859637487866e599529ad9ba11e1cdd224c85ae1e19a4e01c897a656807a25c8596718856a5fa97e646e4abf0dca3451e1c07225e909e317890e24c85963528e961e18a9a2af9cda38f874a3b74abf1e18cd29ad996a38f874a2b08e5659a491b4ce8abe4cc478773da6b6660456b098827265d4073427893216b8596374807215a9c623c29a5915ac072427893215a85ae16187863c2847e9ad857e004992a30284c24b89a511e1c5ae1618f0a1e19a6623886d91e1c65619986626949a768d39a1115ac932374858601c85ae693856a) (ReplayFast.packedGroup 6 0x3098a4630c8aca0418dae84a91c9041cbd6008804600f80327fd91b644b810621a911d2b2ca4664f8aca35c8ea2446511f0e1a03e3d8511747892523b58032569803e0798c265e8a40230c95ae36b91166d5511b35f9209445ca46445916a472930e4658b1a3c8914d445cd7e4644ed706e91552f6d2022f692524788ed6448802201182de44595a62f5803e00c81e6446842606e9b220b3911d2f6c90a2a2920291191e24598b322918bd644b8bda41d99fa0be930a0e1914956cc1c29dc55a72f595a64d295b244b841249491924829166452912622093169b491ad56cd20a3af91d5569d25230c8c2656995ab368a191569cc323098dae482803e00c81f647891929509165568c2c6807559b0be838687e5587911842155fcd7e21e9b9138ccbae0e18a4606e8aca85d8e3155bcbae846515706f9155559c3fa0c3a0ed558d202557cec247f555b3ae9209551c40a680525b4969bce1c6872e6f4553b003a4168b555374839da676285926a4546f2bf8e59519de024f5a6ce76e53d7780873e76e53d304c8d0289f51e7867903d450c74273e512f44b91422ec91e544bcbae2ea912d4d2ce0e30c8c268b353331029fbd301c3fa3015317240a31a47b4ed724080220118b4a3b551df66f91dd4c3c9028c691f5479c9028c691e544bc902008804600f80328c6912d4bdc90200880460b6a45149ec386818925530ecb4e2ad4c1721389020088c3a0118c1639e82da9148df1496dbce90987161ca9de5494c90a2a2a445492c5428ba5027409927948fc40640c520f48385b61679e5d483dada1629ab5470cd3639951bf4a994d206e9719363da8a6ab85a26c04d8b01c9d1d2fecd8a2fe8d8d46ee51a0ea518317d883d1dec2fa1de517f0f5817293f517b23c88fa09191770f6a49d3b7cede1958632786515f02584853a3ce8e69b51336b49a8a1629aad431c0420b8502f1e982c26ea50230498ca1387d9921399d6d334e31e70e4ca3152a2461574c070c38ca1280e08242a498b7eaa0d51c1c4d67b0441b0e382f63198c050f4cba227842a338787061e4410f0b28dca0d2400f04392f60a88e2e003920e106833228083d256c8a5604349330398b360be898a390909d0f4c93a0a88b36334841a4088a42039898240799fa3f390c60a88e2e003810e4f683d256fa0de44c8932043502300395d60a88eba10683324088a01106c41a4c34cd3043890e334a4520af9f9a837800e57582a20438eba563840e1068a3a24e82a22cd930e408a16651b4cd31068cd24f6441b04382a238b800e40b841a44cd20e563502f83c810d334d30e56f8cd20399132239902240b51330a88e2e003920d334c2a238b800e3348a3a40b920e239502f2fb810d334ccd20a850230438a724944cd30b18bb22cd8cd22ca8e4238d833e7fea565334d02240b8cea15e9f750f4cbb22cea00a0bd42a30f495d20438b560a88cd2563a2e67ef840a4948f324c3800e55995461b88da61f1869e9b89ec9334e6a604343d3574946e0f482a22ef810e2d5930e0be99be8b98be256895b228e8a722ce893a4948b8303981ba26290363348e6237d8adb2df8ada2e093090f4c2a20438b5644ca2e256392524f68ab266fa2e60e195be56895b22c781ba0f4957e3858e5a93a956544cc41604350f31f182ca49550af1a1a1f542acb3a828509f06e8a4224e82fa858a0cd421caea3a84ee33909b51003c00e3b850478a8896d280c10e7e688e62fb477b2ce80e6262429f37f877a94f400f4f6810e003829e10288a694d429f3a282a2043800e8cb930e57487e251b829e56f878729c9f990a7d30e0a79a0e1e1400f3a282a257488b20438a024c387e2003946e108a0de94d95be2168785003c00e56c810e8b989b22b7a445003ce8a0a895d2280930e2cf87e222c810e2ee90462b3800e37f99be568893a4579565411d30e494810e51b84229c38be68834a033a282a249495d20438f322d6946e2f8838628e8a0256c92f62cd9045280ca02043504724e81ba3d88df638981521de8b6930dcbb28464a032d6a2e51dec3062df446b1e188d223f42a34f682a2563810e2d58bc611a918245f99be569877a3958e623708dea3798dda2bd8e12570956e3108b1e0b3883226da01a674477b11a810e2d58be229c925a0a8958e1de8a3a8b995b666f95a645f91823348cf22808e5a39d8e0a7d84a0324e8dc237a95c255b8bb22c782ce20c8aa66749046414905a2e28fce40a8f4a2808b2a07f83a911ac10e2d590fa30d8a7211a4c378b9810d11ac2a28648d720438b563838e621de8d0243e8a3a11a8dea370958e4218c36492929648f893a2ec8b1e0b388322a999d24118b8a66e5087563959a56a955a2c782ce20c99d29a483865194c3704382a22d58e0e398877a33ca192814958e2f1a692551a29e1b88da207b81be1a78c3626d97ae1f787fa2e9506f34b8da1405c3da07b495742a89553e6c7b24054b7b0e190ad0a8c10e22c9fbe8b88042239410f2de95d6))) (q (q (ReplayFast.packedGroup 6 0x5d697aa02aa0661279896190987223a85461b943e313580020138f663b6848e11185ca5eb97ca0e988d20f857af01fa2d1111d88211197ed5aece2e1fa444747697ca1fc987a1db8445476ca862a4807e5ae448f013809262380763dd8efe00084d62a19746029930e41080f25f283320b840933dd8efe02497764768f7a41a84d62a1848e5eb97468c5898e625a1aa327995662857af01980021358a862a480a64c3904203c97ca0cc82dd4c3c1fe4c351db00084d6021809a5d197ca029833a41091da4c3c2165ea97ee4d29871123c0925dd80661359892123808602697465f280a60869041123d8925dd8f7a41a8f763bf8b9a2a1848e6258c9e337895a869448f2a1a3169a0974625680a64c340933de906a3dd8efe1358a86024848e625a3169a09746256805a02980fe44b8bf70cc856f5a797c9123ca860248c9e3378cda2568e3e86a98a1013c04e135856d000c4d61248af62be879a5eb80023e08f6a123856f31b8c6231a988e62698a227797768d285ca39c9881123c0023e08f6a2bd8afa124879a5eb804f15b804e016806e5d197ca5af97ed000caf62be84921e697ae62287721358a861238eda3d9800281984aa6258bf615b8076016988e8c59745000c4d62a18002029856e99c974631b98968c5988d5ebc7125e8e5be61e448f5e88bfe5eb848e61e57af2bd8afa124879a96f57a362287722bd8afa124879a1358a8e2a484aa00297a21c298795e8d88a1dc86f15d6c07a2a28a92058a50d5afca862a496bb0d882dd5abcaf62be8456113913a61e985a466c76e46656a3173859a626569f2a18a92947569b5f5833a5d456772b7a471410c4da01687420ce985e15b4a4f24790422934d87329a36e3e38d85593c58e6c6563316185963bc9a2d57cd5f258c9aa616a9ad558cc5d616b9e5957cdae679a85a67b855d3945a4061649e85570e5167b155bb56e85b6171859276455bb56d9a9a1629ac556dc59616e9a7d56bc7469bf55ab3028c0e36755a700c803e078557f1d587f2496555f2c18e9e28953d34c58e61286cbca2bc8a1a2e947571d593d262e9bd61d19c45519d46676e9e01556caca10b54677bb94654f4c75662e87361cf9be14d2c3da09488ea108842e2d6a2e68e953173858e0e22b530f08680f944ac52e44a530b4a6869e585513344c930a7678592760530b16d859e79552f7873a191479cbb29b451e32299ef9477c05e98651db014a3950a1c4120a142f72c982f5473c72e8e4492731b8925472c236929438f2c9838d159cc6615951c790780d946de42a03651b317ea3a9350c6128bc41830608d41467c69e1a4958d399cd523078e65420cd92420414b1e98149465cb3e93d518b213a25d461cbca93e516b2cc9255249c076249515b3848cb68d151572eb91e5454c836940514f0c183c5450c07a86f51374cf82c6500462b6a3862a003512f0ce80fd44ac0b68e151272009fa9448ddde38d9de5443c5ba1719a4d3b2e0c229e47073b2870698c84e213c9da93b2d10e3b284fa1429e25443dd6a759851675c470713484de1c1508768e9a4a1c69a353efc72a4504ed71ada0461284eb382f8b0e3ac4e3304990b536bc2ea01283124304c339d8958d305da3e68c85b26894acb2fb8be22d68421036c0da2b28c168f48e3247f4c172b280da90f91fd2b2c0da2b28fbe38b91d68b88c152b2caca30c8c262fa8da24214acb4439056471914a2b280da443955e36b8ed61fea29e3aa4ed72b280da1ed8ed65578dae0e08b6a67e8fee218911e2378dfe0c18f563f4877e3b583be4788c3200f8c2600c81f64648da207086466e3511f20a8836446ce7e445cd6e003510f2b28fbf55680d92b2caca4754e333b091d52b2c0da2b28bdb3ada3d24824acb2138ed647fa2e21078e7a4bd912645291123709fba47b49432c3a149041c9428a040db49491662f681060368aca476410748081062d58be229c8bda03681064808b562f88a3a3ef91ce2f192524788022011803e00c81e644381ba36b8e3244d919e0ba83829008bb20b391b621f9b2e823880e1fe8f3e9d89b266ca83ae169800d3efe3f248040db041a2e24bd91ee452810648080da4448106480a2e22d58be228e91e204191262c982c63ef91dd2f6d2020418bc62f6a40222c925243e8a7238cc4227ef4daf2f1a0312f6c022011803e00c8bda91743cb0e183c908ac00e20d82292f6d2022f6912a240a31a462a3e64614bdb47881c222c920230c8c262f695aa00c8c2600f925207d91e230c8dae22b957e4534bdb47881c221888b200c8c2600f925207d920247889020088c32011a31a0ba8aca36b88ae55f9b2e4c382ce46c4acb4d29201041d1fe48095a644492025698bd62f692520418aca4828ed64788e322918e928d5931538cce324524ed749491652b2dff610b410700c95a600f925207991e22918bd600880463098ed65e89b4e90084ca6cd91162c39192041915a12591524f48a79041d1e24648ed600c95a600f81e6) (ReplayFast.packedGroup 6 0x121988e61f8c7e6258e5e2698e3e14780a9110d87e06897465f28056000981e2a18afa2b7833a0dd8442133852214f985a62580a63278c4e38f8922623a0262568ee9110c1a25d1833a000981e2a1a0026238a9a4bb84ee147985a5e69895068c002607853a068a546000981e14e81a294a85f68f741a3000981e020853a06885f617fa46a3a041a35f2987e000981e14e8a862bd8ade3c598628008c0a324989662398a23978a9a38f951a13ca3a2616419731584de3278cdd053c646230409332a846101bc2822f8405b4fe82c6599400b09a8435000d87e1168002616844e002806e620805a61c88ce16c84fa0248cb60538f723da8fda3eb81a21ac84425ea86526278196118ca8e2a28c72875444332d988261c88ce2a18d16354876614d87e65d183320ce97ca5fb969e18588e5068d87211097aa02f988223381a1110c1fa080820a08497765d1989201e80b614d97bd068ccb613084ca14d87665d187e608583320ce856e5dd414f016987213e806e62085b20028462119814e3189899024c05a61c806e62085b21168092065c61a003409305380925fb414f01d806662389de5dd4093000985a024974602d805a61c84fa002806e62085b26258c561198f7a41a84b63dda0161138a8a2a4844202181a226389de01298925dd814e0878195110c0925d1805a61c806e62085b2625845a6238442185800d110c00261680b6016987213e800a01b988216c8c561198f723f6807a09796be5f28442256813a0cc84a1110c05a61c84fa002806e62085b231584663dd8c46000985a1138a8e2a2a53a159989e6288cc28764093625805a61c84fa01b988216c845a034855e5378442185897a277988d016c00a000985a1138a8e2a280926278cc244a97460168d2e3108c723208c8662598a26238e3e423405b01b80026168092627912a5d1805a141846e62096a200284623dc8f9622c884111bc06e62088d2000985a024989e44a9746330844e2a38a8a2bc8af62b7846e34b8c4231c8c8232198966288e5e62389a638f897a5b1446f01b8e7d024c09211b8d72000985a2bd8ade3a8848e8e88cb66258e621428e4254b448f35c8af63a89746141952911bc00a000985a133852e14c9746625805a315849d024c46e123806e620800261688d2024861e32d85328e8974614194e235f94fd187caf62b798963988e424259605024cd722e68af20248a35123ce9262288ea5fb446f3a49889111c97a25f988e2759891110c05a00284fa1188f763bf8002616a17e028989e8d397a9028c0a208280f9068c0862a1a1aa24d98a23218e3e6268d5633640ab25e950d01bc00a000985a2a18af62b780aa5f284465d1806e123987213e846e62581a26288e5e38f966a0b193fd068c0aa5f2806e1239872116800261684465d180b61138a8a2a18a9239c989a16e861e01e804a0688441187ce72131c61e003446f2a1853653a82c64ed406f111974602a97ca01b800a000985a2a38a86123987213e86d614da31613194ea623876631b8a9a11b98a23dc8c763f696ba37c46d702a848e61c84fa5f2806e002989699c8f723f6987262584a339088da1fb448f111974602a97ca01b800a000985a44a989e1239896315850a127e6723268f7a41a94d9123c52e8e644470028ade02a8afa03483765f2833a4cd40ab2a18a9201382ea02683e239c80aa62843e32e689ed02ac00a2a182e20cc8a920ba807e5d18506026988e31b804e5dd806611b8f723f690b238e87ea47387665e8400b1cd87421d198825f298a2013800a5dd404f022a2d1002c85239c800e1749899000c00200287361c498821fc9879002c0021358a860138f763bf800a31b8c6231a8c56623989a6289896277a3165dd974601980a64c380fa03c895a0ce8c8e5f2400b00080aa00280934d297ed002c4d60138f763bf809262380760f89776002876e61e845602a975a5d180a61b580021fc9882124845a61c854a16c86f253789da18640ab0f8977602a844609797ed111d7ee0138002002876e61e87f26208f723e5844661c88ce16c8841111c04e000800a1db987a1fc98823dc8f9612740ab013809262380765ea80aa000800a1db987a1fc98820f897763dd8efe3dc8f965d18446123820a5fb9872127c8ea1b885863ed448f13590422fd80f1111c4d62a18a9207e904203c97ca0cca51d002c3e25dd804e024988e01d8f763bf8f663b6847600084d6124845a1119882123800a5d180a68e0849e329989e1b997aa190987223886021b881fa09c84a11b9d74662386d61b9987223886021b846e71a1854a1bc86e683d46f35d1988e2bc8ade624899e25d822248c46d707e8242128c0fa25d9891002c6d661c86f2128849e2ff800a02a86fa5ea987a11597591bcc6425ea91ca1b9c3da5fb46d7238860209885461b5448f6258c9e819a38200280aa5d197aa5d684561bc9879111d7ee0f897760138f723f68f6611d800213588d21f983325a797ca5ab833a5d1825e)) (q (ReplayFast.packedGroup 4 0x118833a03c8ef611d987a1c58c4911dca8e2a48af62bea5c61c2446f000981e31f8462119c08e182a029118c0026078a862a4a5566208a922a38b9e208870a1d9881e221878261684625dd805661c987e23397ca1ce83a64fc4463015987261f88ce1388002607844a882989a1708462492975a62597aa32786423b54463000981e023805661c987e2338a862a4974611082e65f2833a1ce9329110ca862a48afa2b7a6a1068caf22b789a627589a903fca862a4a555015c1a25d1800260780fe148985a029853e625805613385fa5dd805217f989a17d8b9e2a38a862a4881e208930e1c287668198f823e2900a3bfa61203e988e256a02503fc002607805617f85f63a0987e0689746000981e01585fa5dd85f66208afa2b7a52a5f2837602ac73a0e9833a4ad4057000981e02a883e0689746000981e02a8ac65f28056133852214f985a61f98960298c9e03f988e25e912e3bd847612a87661db8d5a61e40ff0009ebe60740ab06880026078af62b798a211080aa133852214f985a61f98963978c4e38f80fe3258ef103fd89632797460298af22b7988e269805e25e8ce242690a211d8efe12a80fe1e9965902ac002607809662897462bc8af62b7a002) (ReplayFast.packedGroup 3 0x2bd8ade03c98a23248e6237c40f303c988e01597ee47697ca2a68dc26258a862bd8ade61f8e5e1d28e3e59a40f3000981e1188c961198a86000981e809805626384622e689ea1839ebd015d87e5d18462000981e2be8ade03f97ca0dd833a03c98960159776023860a068844625b932e1d298a1015c0f25d1800260780fe5f2833a2b78afa0dd805661c8a862bc821611ba02626a8a6e484446f01598725d1821603c9896000981e03f97ca0ce8512477988d03cd746000981e03f97ca11b977603c852a11880026078b9a1208ed218389ed03cd85a029805201598720858512))))) (ReplayFast.packedGroup 1 0x111c54e1c194dd068ca8e2a2a1d903cc5268e8405734a80563268f9e3fa8d81015c63a8dc4003000981e015924a000981e2a38a86))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,5378642594998538279),(2,7894517286252685),(3,88108),(16,65383064),(19,55388813),(21,1164148172610763511306),(22,28467802645),(24,14315832778760),(27,15490919776913),(28,22859012653),(36,16455825729186),(40,4758337853920645636),(42,5352224101505545),(44,12528190827145),(53,9998206727893516),(54,105667),(56,1082836231631411208),(58,4902736169602916878),(60,30913940105),(61,32002637870),(63,55397013),(64,9293627408785417),(65,7894519030554766),(67,572496398676731505160726),(68,8177644760814215),(77,11565311006345),(79,7048716754164361),(81,13766483845257),(82,558052020760602333688857),(83,20218437193225),(84,93238),(86,33478519450),(87,4294759097229713034),(89,3483405415522261533),(91,29851458187),(96,53303467),(98,59081375),(99,1082837881437034504),(101,24753123380773),(102,32935062162),(104,8636626986706594),(113,66974421),(116,14321487258247),(123,27690344591),(124,5174290599591316502),(138,3101296730968963601),(153,8353980144777869),(161,6802217978109068),(167,572219426876885858787854),(168,32664809110),(170,59063953),(184,55652501),(187,1750392832935080982),(188,59081361),(189,11969020128410137),(191,5766898775356103197),(200,8985096054718106),(202,6838365632402564),(203,66932375),(205,16305880898180),(207,19248976242696),(209,8738935488675892),(210,293118359199224309131521044),(211,17072528327220),(212,31854777994),(214,2272956331817456446089),(219,21515020424),(220,33193800340),(223,6730611074864262),(226,8740305848271412),(227,23380213643801),(234,19524392069132),(238,32125832847),(240,19657937923086),(241,1749582213826227220),(242,19662099986958),(243,19662099983374),(244,31730010267),(248,31730796684),(249,10071464107324433),(250,3501489495608205956),(251,7825802644234381),(252,16796599267474),(253,13078081645710),(255,11759150042456590),(261,33479275153),(262,110412508661818064681757950112971289),(270,22343102517285),(271,20217631100425),(272,28360118404),(273,8174892081563692),(282,2995146723179033),(287,23129574020),(288,31317905573),(289,15691170269828),(290,30645766788),(297,10351220965264902),(299,2355461360683372335748),(302,24471752326),(303,30917873831),(304,30914203270),(305,8315629300946988),(306,30917873286),(346,896201130673089572912),(348,984109663875323186975876),(349,1587452352362983956),(350,221977),(351,30646816933),(352,31452124810),(374,23801450149),(377,20440229005),(394,16243075664012),(402,24064895629),(403,4294123993434185224),(416,2787442124183145030158),(424,13217269096497),(427,13213479754793),(430,3908838338076685),(445,32140252815),(447,21043474359826),(450,32528492178),(455,29849370259),(469,16792828323893),(471,548644650502140644844564),(474,896254467840275654664),(478,1876317633397928465),(481,59091601),(483,17074570515112),(491,11263473901919785),(502,8775229331034760),(503,4602447398062609058),(516,66945726),(527,32928518309),(529,61196988),(530,4902700979855825932),(533,25949450897),(547,66968769),(557,13081979732033),(558,33484298981),(575,2994940296313369),(582,28633551013),(583,22278551144964),(585,43508599333),(586,600638190020214928398),(588,2182562408059122193),(589,15696547383940),(592,66928279),(593,29175148210),(595,25278107813),(597,2272956331818542517910),(600,2093088959872381460),(601,1750638641696484369),(602,34273317031),(603,32928516740),(609,13907286113946),(610,1206485939503427222062234),(613,65383100),(616,15970888681608),(619,16796599281304),(626,15283961279629),(639,11759150178276422),(640,14817640532420625),(641,11759150178276366),(642,33472999081),(644,4006599577447513743),(646,27835315343),(649,16383207118022),(650,14321487285390),(651,16383207117966),(652,16383207115918),(653,16383071587470),(659,1804295154888351748),(672,9999035523676692),(679,23380216818244),(680,3500503231660102790),(681,11970670340647444),(682,9858297369999897),(684,33479305881),(685,29046966420),(686,65383060),(687,17142330241684),(688,32805062804),(689,32928516757),(690,15489849965712),(691,66940575),(693,17142341011592),(694,1018473647945519507741355025),(709,18768477825036),(714,5912387943879447048),(715,2183160605466438670),(730,19662508932634),(733,19532855917076),(734,4087236379032089),(735,2649236575264828042257),(736,158090122471261836142235707780113),(740,7570346339377648666),(758,26223112801),(760,59093200),(761,59085472),(762,34284613792),(763,59089056),(764,30253593233),(766,25168269057070),(768,16316367451277),(769,17133874262673),(773,1737170257492674095116),(780,50364460),(781,9998210889430041),(782,28639834772),(790,5051962729944855048),(791,50687648),(798,16930943356054),(803,32935873173),(808,6415673073930374),(820,4257672156356309045),(821,13766475698740),(825,24755145314344),(826,213845),(830,4494115958587740834),(831,4367733621030212258),(833,17074301029576),(834,1102436881185352412123286),(836,33347178664),(838,923491852253352173572),(839,1737170469836129591343),(840,4257602201547987468),(848,31853726349),(849,32005805738),(851,32805062809),(852,30914203279),(854,16860746438821),(861,8315629299849741),(862,22349963628584),(865,2003333144297623055),(866,16240655495213),(867,4257390680292219404),(873,66707150),(874,146193),(875,917636171643910927750276),(876,3392699276957342220),(879,33081648818),(881,3392699266219923981),(884,600638190021158911517),(885,4439367835568381575),(897,32810025081),(903,1736990112672209195556),(908,8772542816397457),(913,17075374246100),(917,65399016),(921,11842745355919),(923,51726893),(931,4185966819975155757),(933,1736990112672211292710),(934,13449173917031486),(936,66972910),(937,8317419496219277),(938,66968766),(939,34288009911),(940,34287992991),(946,7614214443188368),(947,15489718388876),(948,51728549),(950,199475),(951,6697147619630635),(952,8173788531552782),(953,15831162245287),(955,7499696068109),(956,30646815381),(958,32931145365),(959,207625),(961,29175148198),(962,25411275405),(963,6626366317419021),(965,15691842407049),(966,18767939905544),(967,217873),(968,1750498385116020253),(969,33344831168),(972,59063961),(974,16316367473306),(976,213789),(978,221981),(979,27970312261),(983,10102389892739120),(984,2356394231619309548558),(987,15283962599051),(991,10383794401464336),(993,203559),(995,188199),(996,34154075369),(998,4087237056412185),(1000,211759),(1001,217903),(1006,16042292241063),(1007,12253555608085),(1008,213813),(1009,62215821),(1010,2182737021973579805),(1011,211791),(1012,215863),(1013,50687647),(1015,31319215759),(1016,17074301002407),(1017,16448427742887),(1022,416168888682548992158728),(1023,222017),(1024,8351982845512337),(1025,6626916073238581),(1027,34290913496),(1028,22591899693),(1029,14181890072719),(1030,208709),(1032,3284824613856813702),(1033,8316453934678061),(1034,217929),(1035,5639677412653593),(1036,50675871),(1037,7568867561991580686),(1038,217935),(1039,19662099986966),(1041,16865318754469),(1042,8283611400332442),(1043,215893),(1045,130743),(1047,7444104811786046486),(1048,22591904301),(1049,199535),(1051,32140283086),(1052,12530075127439),(1056,4602096380721841306),(1057,4401786243832358924),(1058,19670830431770),(1060,24202299085329),(1063,2784589441151505),(1065,1750498381620848652),(1066,9856644067895313),(1067,25953336881),(1069,17131724417160),(1070,1659510221278818836),(1071,2092772301066222106),(1072,1968078748044876128906),(1073,65351829),(1075,34155126502),(1076,8425176207556279),(1077,15486488490641),(1078,31599469722),(1079,17143019446473),(1080,4401504215877573157),(1081,6626779440683053),(1082,60141781),(1083,4258024827678390317),(1084,5047133657292357145),(1085,8775229330510472),(1086,65389264),(1087,16316367479450),(1088,211839),(1089,30255710879),(1091,5781250957926957),(1093,121388),(1094,96300),(1095,17070621),(1096,8600951751733284),(1097,8425243857746611),(1098,32124522121),(1100,6204153847115821),(1101,8947292804769813),(1102,33065617046),(1103,45174949),(1104,11839114910345),(1107,1749582217047980564),(1108,5119330611738457105),(1109,1750498386051349014),(1110,33480855193),(1111,15691170269845),(1114,9858297498448404),(1117,6731298269631625),(1118,6803526734648457),(1119,11497802375311),(1120,16861685436581),(1121,31998162062),(1122,98989),(1125,2182033468608229908),(1126,6414764658943527),(1127,13217237851665),(1132,31319214733),(1133,34150385297),(1134,812739575612828821516),(1135,8951007966985231),(1136,31854777999),(1137,66684558),(1138,21243959945),(1144,8988945152032399),(1145,2994939356789273),(1155,3428939867407014437),(1166,58303627),(1167,50675345),(1168,4087235841634838),(1169,65398935),(1171,11839114384521),(1172,99999),(1173,9857679023157780),(1174,16791486146613),(1182,850137609374258180628),(1208,7224818159113),(1213,4602449189337400482),(1214,4263157299952153),(1215,9857678894709273),(1216,4367839247170372770),(1217,50687664),(1218,15412515340849),(1220,33481125529),(1221,17144351915678),(1228,33479278225),(1234,25682068111),(1243,15420046226005),(1266,8952246238990364),(1267,34154075303),(1268,8776880610180766),(1269,8597929985077813),(1283,43514104329),(1287,8953903055929372),(1305,16792832002101),(1306,15347553949711),(1307,33484291800),(1316,12186470390404),(1317,8738252460667415),(1341,11839114382980),(1348,29974650408),(1356,1108699679660351442441),(1357,3428939870648695853),(1358,8316454204688524),(1359,19662099985433),(1360,34284584601),(1361,30254907025),(1362,11548799724179985),(1363,34267280017),(1364,8742042127146638),(1365,23799861805),(1366,14319463251088),(1367,8989016565060799),(1368,33344816705),(1369,27019522705),(1370,164637),(1371,5119507910001701913),(1372,64072393),(1373,15414812553360),(1374,14868009003144),(1375,16793230977077),(1376,4402949244878872597),(1377,7402625285042320),(1378,23380884744733),(1380,33065624735),(1381,11016496292491),(1382,10068165572442649),(1383,27835048590),(1384,5047133657292880409),(1385,26213949583),(1386,66707173),(1387,4403828994703911461),(1388,10071468406488602),(1389,3068227619003849228),(1390,8315216172442157),(1392,4257602198841614381),(1395,65392839),(1396,4257602198841614893),(1398,8670227180917398),(1404,4258024827672092717),(1406,3717731396601003535),(1407,8953903055929390),(1410,34156429340),(1419,6767926818668601),(1420,1078270508649607589013516),(1422,23129574025),(1423,8738942885097529),(1427,2180107440857894114828),(1428,8953903055961140),(1437,56988826),(1441,34156429504),(1446,3807662936205324825),(1447,28359862925),(1453,4583551040603061791),(1459,4295285901542612013),(1483,17484865962062),(1486,7857613177377294),(1488,29976774697),(1490,4023837646518253609),(1491,6803526735175305),(1493,15349722413097),(1494,14521590422153),(1495,13353362459780),(1508,4023835158358808101),(1513,32125833383),(1516,1059805804962837138319501),(1536,28360124552),(1542,24471752335),(1553,15972895377449),(1555,34156429358),(1560,31317904009),(1578,8318859893299725),(1583,15349722466349),(1584,66966247),(1593,7859057902819373),(1594,7858232599333007),(1596,15691170269837),(1602,31320527015),(1603,7859057904404525),(1619,31585291913),(1639,9998210895723034),(1644,8739484307071497),(1645,8142874722520726),(1647,115401),(1649,30646815373),(1650,9859947972275208),(1651,17075369240229),(1652,2092772301059929108),(1654,8316453904472613),(1661,33484826837),(1662,211743),(1666,147229),(1701,3753621256284446765),(1714,2253679302109797833253),(1722,9859949053882897),(1724,3392981442373903405),(1755,34290919640),(1801,4257672983957496877),(1803,28493289092),(1848,7984500744212),(1860,27834524300),(1865,600638189952170999322),(1891,117436),(1918,6238580965450381),(1928,4439684908055106198),(1947,19662099986969),(1949,13907683254921),(1967,51730597),(1980,16798737560114),(1983,4263158245243404),(1984,4257672570829038637),(1991,3392345773231579661),(2000,31998451398),(2001,32528492181),(2002,1659615777616837140),(2003,17549015999641),(2004,33484826777),(2006,8530935482505890),(2007,19662508932637),(2008,16661983364258),(2009,34290651848),(2010,4494256488447059094),(2011,25543124622),(2014,1024948944659158147087),(2016,17132664728712),(2017,146201),(2018,1587239527471389704),(2019,54366862),(2020,15283959715467),(2021,5768869307158388765),(2022,59091664),(2023,174877),(2025,13833189533831),(2026,16455554409626),(2027,32138435755),(2028,12186336434820),(2029,30253354126),(2031,65389216),(2032,10464704881176),(2033,56958603),(2034,8777776389260450),(2035,4475677003494018184),(2036,1443442098927313420),(2038,17135753573012),(2039,34289608370),(2040,48053902),(2041,17135753573000),(2042,1071499418283345197590),(2043,30255693969),(2044,66972865),(2045,66974401),(2046,174873),(2047,2092913038010362900),(2048,26486067365),(2049,31452124805),(2051,24202299088921),(2052,48054431),(2055,9857680237408788),(2056,199467),(2057,28506688165),(2058,30646815364),(2059,19662106279450),(2061,32928516749),(2064,17132664728724),(2066,66972862),(2067,16318115456154),(2068,66974398),(2069,8424900260371610),(2070,33484812393),(2071,16455825723560),(2072,9893138809500692),(2074,32805857988),(2075,32125832838),(2077,2198555448270330287631),(2078,5066204208534424598),(2079,8777913827689634),(2080,215833),(2082,7893819194637855),(2083,14536653850295825),(2084,8597928104982581),(2089,125121),(2090,33484288183),(2091,2051378452789124729988),(2093,2162420405600921404570),(2095,34267545238),(2096,59093152),(2097,6836922120737924),(2098,98933),(2101,8989020060222626),(2102,7444104398663094806),(2103,59091616),(2104,211767),(2105,66945719),(2106,3500503712831706249),(2110,59064465),(2111,14661852410516),(2112,66944183),(2113,12528158519831),(2114,4263158245243418),(2115,14502291553137676),(2116,29851491994),(2117,1748489366777371660),(2119,19657938711054),(2120,17144229513944),(2121,9857472864203286),(2123,27968739467),(2125,8988401584932002),(2126,20440225412),(2127,25543126158),(2128,31737094340),(2129,11839786261130),(2130,66972831),(2132,171807),(2133,2356394231619846417422),(2134,20440223364),(2135,7047339143139972),(2138,9859950664497689),(2139,10104240880494604),(2140,2143431396337335214212),(2141,14538715573272081),(2145,33193800328),(2146,64087735),(2147,13766475698716),(2148,66974446),(2149,11635106588817),(2150,17554799169704),(2152,28493292685),(2153,7473407698475140),(2154,16864778488452),(2155,8530729332986023),(2156,16800093406370),(2158,14868010840712),(2159,11839114910340),(2162,19670830431773),(2163,4602202692574348450),(2169,34156429364),(2170,34290362002),(2171,19735533097489),(2172,47270111824),(2175,5066202005209113622),(2176,7294181519731857),(2177,31452124813),(2178,62212749),(2180,14818671324571656),(2181,32123213450),(2182,49367693),(2183,23380216818196),(2184,8213862748890262),(2186,11841933744778),(2191,16035439791760),(2192,7047339142091398),(2194,32528492187),(2196,185097),(2197,969608712437626052612),(2198,3525620247299856031271),(2199,96429),(2200,3392346596924733972),(2201,1465024077460194977409558),(2202,33350342356),(2203,1755508912484799240746),(2205,8989020463400098),(2206,17556680574114),(2208,25543392910),(2209,2180108711771348426797),(2210,14175577119366),(2211,9859946764315668),(2212,49903779),(2213,2143575511525681603205),(2216,29046950533),(2218,5766898775895075376),(2219,31854776485),(2220,1644936749329871821354),(2221,3212766672973224491),(2224,2254760378779105778212),(2225,7825384818417805),(2226,6266673246263851),(2228,55388804),(2230,3068228997557279244),(2231,17073763350696),(2232,59081369),(2233,59093199),(2235,16455819415183),(2237,17556679805063),(2238,11084677324422),(2239,3392910653373043239),(2240,7297072978272909),(2241,7472373540659756),(2242,3392910798193971749),(2243,23128252557),(2245,31328406153),(2246,65383108),(2247,8315765919869461),(2248,3212766661833941013),(2249,32931145362),(2251,59060881),(2254,31856088719),(2255,14321487269511),(2256,8775843361131652),(2257,33484820633),(2259,32122162831),(2263,3176491726038966925),(2264,8174891678380689),(2265,10351839440555529),(2266,29968112265),(2269,122591),(2270,8213379965067401),(2271,31316856454),(2274,3500820990654745732),(2275,29980967568),(2279,24471752329),(2280,30914203273),(2283,7894517286255757),(2284,32123213455),(2285,31049471626),(2286,16035439779977),(2287,27690344069),(2288,55860046416),(2289,31735511205),(2290,4584398367353776192),(2292,130753),(2293,50684064),(2294,15693991201412),(2296,34290919577),(2297,2995145789423133),(2298,33484804777),(2299,16930540702879),(2301,8987433863299736),(2302,66945695),(2303,8986886527348377),(2304,17140997254809),(2306,8315613968881189),(2307,8315629272586789),(2308,15283962609323),(2312,15353476362888),(2316,33206932634),(2317,4205462953214157449),(2320,3897947000169374865),(2321,55153823),(2323,50675353),(2325,21244223109),(2326,10067203499766801),(2328,4902734380209545740),(2329,2291817829405723553434),(2330,32927468164),(2331,31854774916),(2333,2179927578348851841556),(2334,10068163423646225),(2335,8314526829172761),(2336,16860071664265),(2337,31853726340),(2338,4476204769075349640),(2339,29173310630),(2340,10877042236038),(2341,31854774933),(2342,17556813740200),(2343,10877042234505),(2346,6415673073933960),(2347,2291601657314299973782),(2348,1921853942472090087977),(2349,4186954599251923601),(2350,8952236575325727),(2351,15415736566321),(2352,15416273437233),(2353,4475925569089118857),(2354,66968759),(2355,738988346639628114956),(2357,66968787),(2359,7614482194442373),(2360,13218598912057),(2361,12527377613369),(2363,4263158916333085),(2364,4006599094658731140),(2367,11497396838026),(2372,3392481287503895081),(2375,14588969297037),(2376,13211067771932),(2377,1922197484753780548228),(2378,32927468181),(2380,1587452355316300313),(2381,34284600480),(2385,23129574037),(2387,2182737366376267289),(2388,4257601499295926797),(2389,28497488530),(2391,7261750340919872),(2392,3825812288484684309),(2394,3898442266671648901),(2395,4439684908055109270),(2396,4006033390420433540),(2397,2093088959743933977),(2398,185157),(2399,3176525109852659757),(2400,15283964425357),(2401,16387099430029),(2402,55156378),(2406,17075373451475),(2407,7895069034315793),(2408,8318931870752908),(2409,2143213952437066145289),(2410,2273262788112291542166),(2411,19662099984910),(2412,7295279149160584),(2414,1178105532474597272274056),(2415,55405747),(2416,16930540694675),(2418,31317904021),(2419,1178105532474597271749768),(2420,33481150168),(2421,4088064381053465),(2422,3418735867608593),(2424,8738247345995295),(2425,17480554693136),(2426,8739896621834769),(2427,65383095),(2428,14183081222673),(2429,33468270233),(2432,65383105),(2433,3392558803611570697),(2434,31854512772),(2439,66974391),(2440,20843670148),(2441,1659510224232135193),(2442,5588936221332884502),(2443,17066897736249),(2447,34270697119),(2448,8178604278108836),(2449,17484855964200),(2450,17488091893800),(2451,23666706056),(2452,34150085185),(2454,7046784136519689),(2455,8178677567555720),(2456,14175577119369),(2457,59085457),(2458,729819441732654226975),(2462,23801436809),(2465,16799417837709),(2466,121005),(2467,120508),(2468,66974367),(2469,30922330279),(2470,2236207381896833352858),(2471,1178105532474597272275106),(2473,33479295647),(2475,8775501783052946),(2476,17136699139222),(2477,25413634697),(2478,1749687426298427924),(2479,17144220045977),(2480,30253596313),(2481,16656067552917),(2482,31319218341),(2486,59093137),(2487,65389201),(2489,1626381703966952278029),(2491,14183496228486),(2492,17061789073969),(2493,8210144768897684),(2494,49890970),(2496,32804014780),(2497,13835339641494),(2500,2143215012239865051183),(2501,34274890911),(2502,34154062479),(2503,8776879538801800),(2504,27018470021),(2505,17143940854408),(2506,21380801166),(2509,17132664727699),(2510,33484820681),(2511,28389473532438),(2515,125101),(2516,2093088960415021594),(2518,34284581521),(2519,6885977045511994415),(2520,173)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30449,get4 s30449 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30449 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f883a81f8f520f1a3463d082be33c84820ed874e0649041052c14a50f568b4159685426cebe510414b426814a59ad0562aacaaa5c956430b087c670d54c30b09665426d37e0528fd642653830e691577f8881e213932e8ce88f1426e762003909a9d8800e213a0e62f582e259b97760b0883a109930670c86d21f3951d426cbae59994be58382c220e888242e502f67ea4592a8c19e2a8414b40b814a4268bd610a8bd29d8839a5c9a14a229a63e2098af63888eaa9c591269628da1426c14a2aacebe5b5414b4df902e05284064a5884e0b8a7620e6932e003943e599883a06489860b089ce68f414b05297469d8a3d200396aa51194c259b883a4558aaa7e18a8140bd09a40b9381510d6de3b097294e0c9425c9503306483a940bd0323af9356506968a0b8902d40cd032426d79a0529382510a052216937e59996d652f943e20c9099510d6aa530944659b96de455a6b94e0c2e24e08ec24d5941a5a2902f40b96414e0c2e25a99382510902e59a579b05297770b8a7628f4884e003944659b883a4559bad5d1e3d24e1414b52f943e4df81525998bae0e18b32380887e052a6255b1c6061b75653064883a0ed56470649ad1250c94282f49332908931286e5c29ab492703987c63c68231030c0c22bc8ba6286a6ed10ec43a249519b1c491994bac08292146d79589329187c6d618792bd4b9de821969b79363cd8e1f1879e4b94d8f53c87a64ba434f0d38ec23af96290d3d61e3ae96190d1d6520d383465914c473119e86363859e77855af5af96ba16e95ad5afc7121c6a2c13dcda263dc9bc95aeda8676685c67714eeb3ba9c255abc41286556a38ada2b13bac3661c58ee9596d1322fd87121c69069593e46e25b8e85581c25e23e55f37a886526da55df5d78821574cc2613255c37999ae21699edd56eded66b785a6798552f16485be7a6552766b9ea2546c14e785550f64e9b1e0539aa153fd4ea53f859a16c9cb153fdc621639c5d53adc6e72f858a73754e3241890a28980d9536c00e43bd0ee53694e216385c276454e376b85aa75e54db43b99da173a2854c0d30200353b780184854cbc84e39f531b4c69dce7a0858a7ad531b4c69e5616c9d814c6c59a1639d9d4c3cde239e530357c93024c38592593530f4c09e9e16f9ac54c0c5c217185966ac4eeb35d8eea401d0066f2500b1909e1538fc74a72243674028e3d0d6c3668b483594bbc02a00482e9492d1da05a910d313c07231391da604816e88a4e3f38f9d9d48cc08a02392593e7cb4e4114f673d98f9d477e07e39651db01c91de4769cf1477c07273351db1629c81443d1da4439c8216d9a71476dc629549a59473d5de4f782c64c64c6b56e8c6946ec082618896e39550477af9045465c5927029c221c69c0d455c2ce0b0938544bc5c679450cf4339bf67a2873279c50cf4339c061c59e7d433c74a1c69bf142cd0b216485ae70650b368c859669150a357495c1411d04681a509b2eba625425c08e86f508f38592461e64f9334b8f9131acc6a42385d29b9508f6a085a26a94f9f3e79da5402e40e402506b6a7859276550431049295402dd821659de1401cd761659bdd3fae4763344fdb2d98dc282a4fb73ed8fda703872a7aa4fdb1d087127024fb7767a3226f24faf00d801a06b4f9f7ba85a27974f970059c2d3e0c71a60b4f7b0d8807e0b64f7717198a53bac5621628ee93dcc5926f14f6b1d69c0e1629bf53d9cf66781858a7a94f67165a26d3bdca862e94eeb38f87426fb8ed71689c1938fe40a79549631f3896135ddbfe6fb85ba6f14d571f582c22cf91b9348ce0e9ce47370be8b3245547231c88d5673f8d221cd873e719a52a7424d571c4871a1c3871674f9c6e94a9bad1c8dd0e73e90061c887266eaa52a7484d2373e9cfe1ce9ba5345cc22433474f1d39d0e71b87426eb474f3459c6a1d39ba9345c7361ce9b951d4e09234587521cf9c69345dd221cd9c89338cba20e7819a27b4cdf54988129914cdb0c49fa5327c90e2a74c9b0dd836e0c3842d325cb568b94c6b56e9dae79a859e6b949572558795238c8e22044c6316081820e88ba5315c3868424c4f35d8d21312cb0e2ba828209f8379311cd8e16b85d27604bff66a859e6634bf72fd8bfe7ac871276c4bff1d1871a7664bf77b39d9e1cb9ea92a2ccfa395498f16785a660f49233768dbd239c23e8a248cf1fb9615230c07269c9cce1679c81210cb120dfc0ba0df47ef5808ec258847eb2d7899d1f9c7a6054476786f80128a247073cf8ad29cf46fb004a159128c4a266646f31439c6d1b9c4b21e646d70b382c24d546b3005a139038c2c203980e1187c2ca50646171f582ca3729c3d182c60a82a460f1f5a28d182cc7639844a31289e4915be66610845670b0919513ec65a19a9e4d12dc616439800d12ad9c213d9edd128c50e75b449f2d9a0a9123c85e219962511dd7de6498a9a64744631148a8e2a2846111bd83e13e98e1119c4522a38a8a34d8c8a310446334d9301) (ReplayFast.packedGroup 6 0x66da695106cf1a08b42a736d8b262ef8bb229f841a3738e6a4328e9a3b68d261bf82a62e4513720d902f40c800d3f6c2ce44d49570c38b663859fda9ab95662a482b62554a1b3f681511fbc3862c988324c8467f0c58e1628641f33808bbe872830607c456b2c995a10edd34e20c87ee0ed905615a83868f9867e667456b15a92de55083b653347ef4b7a75a15a467f49f95f640b8f3d15ad34e0ed856a22c94ce5a2a3e6054456b0ed934e19f933a22ca14a2bd839a2b388324a881529bc87ee1e7885e15aa58a97a467f2b3934e20c82ce0ed96b21e7933a4a788b2041900e06c8d72586869e21788de3fb8ff23e88f4219f83aa15881929c58852572534f0ed967d4ced54e4b751530e19f5e68291514c8d0f27e1999d4b7d0560ed937a4ce93224d3a3e647c92dd4dec3b698b82c62ec937a525a1264908f2e3708f4239e882a0ec8386533537b47c93234158a960b883b698b937a4ce934e0b3a3e64b7932221788a670d537b22c83b698b8a960b882c66ea842a4c583b62a582e298b82c670388b22a582e298b9baa10a88a64de543b2eca1267fe82f54f4c2ce473537b2329c354c5c94210d926b0948fa548ace2622aa3ed46bcea2358a0d5458db7281d9e59403c8a63aa4d47351a0d53e9e14a2298b0e84f4eef229839a2094c2f0e18f612f9cbe6743461b18694d9131cc6a1314be72369cdd1a0c62e3bb43b72f983b64588c2e40383863838ea235ca0522168b667d7a3e63d695e63e981b61a094ee9af96563d891678b9965d403ce0e3a88d72814885a30b8f322d9948620c947a1a7900e8aa91639878151403cfee3f3a2e666f94b60ff94b130bcf32814885a30b81521278dc21058c4f48b926e20c870530be32e3ff47070e1999e1c190bd1ebcc2230b43b72f987ae0ed8c4d3ffd22e8f9926d0edc8b29a4842e2a583b69ab88a21c09f4d313c7ae415a6923ffa05222c930a2f3856622c842e313911e7374c4f5fd88521fd800e0648c4e0999a593ffd22a49aa3e649d47af2f9937a4c590560edc152447a052216a1922d98bb24039b6e6308dc23768de61eb83867d783068f98f520bb91a646b8f4228e9fca0ed8d2e34e818627a47af3839162459947a521a1ce0b394b6738a21e28f905a52c8ffe9af87ae518537b2f9954e53196728f9932f41581514c5e3e23798c062d98e0e398956686651f721486d93fed99e55aa2a92f9e6922f94c2f30b8da13c7c1d65674be74158be64b6a0522168b260b1815251e87b2807a0829d88ff60bf800d2f9e052216846a054a3e64cd422f0398a4208b4b8305296d12dac7c694c4b170c087b22198ff9212cb1621240ef14e80ee5b5972247b8b825508b692e0d60e52f96d621a83865c8a32e4a5869e91699fa3fb9f965994b6b3ae972515bd7223c796d50ffc1be0ff45679d886e1041c8a604140ef2e091ee5c880ee3ae91f25c940ef2e0937e5c887e247b853a52f83860be8eba5c985660548dfe2da88623d599fa8208fd23fb99ca1df80d2124856e5be9f666ba80ee4a5951615686861b288de20dc836003456f15b8be5159d7223ae97260e1a102216856659951f30e68bc6229a04a3aa8aea2bd8e228b9a05547bcb825c88f1f3b0971d2e0c53a5b549879c8975d089cf5a3c7822514ec14a14ea2e25c7453b26191ee2f199be83ea0c22fb92962b7937e2e080e650f884e4cba76227689be0038192698992a05188f623ea41214ea2d947bc986052943a4de884e9d8800e0b896620b0a261261c9862e0913d455e7620034b8366f96f9261d1ee261840e52f498747b8b8226c814a52e839a222884e455898547bcb8226c913e107a2e64a58ae67ed81b24df82fa59d83820f08f5682090aa530943d2e0d13e10394be44f91ee43e8a3a2d5841e4a5937e2e0970d47bd13e10394be4df913e10792965c889325c3513f052971d2e0c2fa2ce8bc224e8b813d8c1ba24e8a423d84dab22488f108cc3aa36a8231120c12a90d414b052943d0f1c3fa804438b87b83e5052c482052838a0f196d50e2caaa9a494bd052c4820e28149426cc7e3248e5d0f1cec25c8438b0f1838a44f9056426513f0f196da3ad9056510438b0f183865b5838a20ca7623b0800e5a99612978913d0f1d66a0f1885220a838600396660548aaa814885a5b59d261a3960d44fc68e74943c70e18bae599a76200381522aaa05221683c680b92963d48f4259443c70c1883a39f8d5e9d88b660e183be2eb885a22b93162f3a19280b83c63d48f420ed818644fa6be4f498c236889b2296a1a600780221f7513f1b6913e439880a31898ce1ca983d410ca360364483052904212088860c5a6b21c0a6ae10483162218e161e69312462a23e4c144831209043410a3d25c950433ad9721120dff641096aa7fd91f247d884e462a0a64cb9d8e003966e3768d5e7d8883a81fa34633c848254787a294451eb064800d410e44e2eb884e462a0a64cb815252f91ea47b9d8e0038dda3579f6259983060e1a1ca)) (q (ReplayFast.packedGroup 6 0x8378b4215d83ca10084165338a5e105a2e69d8822a5c543cb2978bc62a1857607e88b283784220e68ba60f2841658f9f9a2d08a779d889ba26d89be270800e411858231145772979f9a10592a2297a32e0f288b2105963e29782aa29d815253388624e397063f68b3a15d449b2d088b247c8499286c0e667a486f2a8828d0f2c4160a980ee0f28a5e2d0886e286449b1268be9286ca5e9b68a5e22c88df108a0c121bc86e2b38f5921bc3ca21b88de20c841659f48df2978b421058a1a2978416533938e59f83862c7a6da9bc486f105962244784162978b42551a6f20f2886e29784164e392a259f87c62378fee66fa2e63f38f993f6d38e0b0967d3e8c7c60cf4f5f06d89290f2c3ca4158f5b10597350f2cf5e2978b428cb84162868a5e58894ce4a881b60f28f5a66fa2e640e8f9b5c183fe5c54f5f3cc8a5d0ffcd7e0ff4dd32f28e2a95b4db7214800d297c41622c8a5e5a14b93241890a4104a5f10588b229794ce5a281522189f5e67e8fee233967e1e782fe4554a5f2f382a610580ee2978b4e2a188a60e6a6fa558a14a40390ea2624a5f22c8a5e10a8416533968a233815258fa5e27d799fa3fb82fe0038852743883259f4a5f10588b25a188b22978ab310d8941297c41622c96860a9841603b8bd22a1839a2298fa63aaa04a0759faa3888da11fbdf1a7a0866a6de456b37a849d105ca5e1058ab22e444172978b561fb82a67ef856a52f8386105929643e8a3a5839fd2064a76256f4b932979fbe2d587ee15a4a5f0a98a5e97b913d2c7d53e1f18f5d297c2a61fb913e2ae82be0718a5e3af8152534a6ba5a04a5f53181c65ad838637a8e7a20a885205496729309d25249c8623744817205a24a20747ef0a98b922c787ee3cc80411fbcf3224982e22d58bd236d87ed249d0fa3cca69224996664df92960b08a5e05449279d8892536dd4c24df49274a5800e06486aa28e938659b82c22498a6a5bf4c4f100a0dd2e4d3322c7c2a6056913d22fe5f690090c10edca2a036415b2f4839a05642a731388b222f82a636da32e2b28a3a9bc83b6286962253392a206d83862c7a4cd0edcc4e22c88be0ed82a636da32e2b28a3a53592aa2e4962936dc2a64e388be0a9846a53348bf31383b60a98f3236da6f22a588b29d886e25cd96224e392a221b82c622f815222782e27054db70aa8c4d339ce922374c4f0a983b62b4c8b25a14a1b21b887251f49577b488da7c247070b18db5158c7f61ff879111ac2c611a43c31749a61040cce689481010a9c3b615882a6255841643e8a3a22c83c2286886e39a88322b481521278dc231387061a78a569d88da607b94b61b881be3b6cd7e6dd4e6b5218b9249b4a1b5798eda51e49570a98a1a158456b22c849b9b684210a9c5623cc8f1a2a582e20ed856a4cc90fa2d58bc622c839a1fb815239a82a61269fc225592110a9d33646891aa0a94e6b4c7867a499456b4cc96264a9869e15a4b930e18b1e7f44a1b7ef88b29b7842115acf323f68a960b8933243e8b562f188b20e6856a1fb9282255e7622f1800e1b881925f3a58268c47ef0e68e160c9889e7f880c22c497da23197d115acfda21787ee20ca2aa3fc8ff63d0a08215a9216232e76244d47ef4cf867a49c47032a593d119ecf9a22f8dc29d345630ed89562328ebe25583b6232886e1fb967220c85622e494c5158d6720b388ca21b8a962868e6a47f91fa0e4929a385830e59c88320e6889e7f895921e681b21c0849215888de1f095224c4853214a9ed27059da621487fe868920e00345633fb8ff23e88f4219e83aa158819220788525714e6b0548a1a59c88ca1e78e0220c82ce21b88de3fe8fee3fc8b8e4408f423a683aa35f97123738b1e4a64dcf075a729286d30a301a4bd1fbd38a28694c61fb9671286d38a25583b6232886e2a596720b8849a054889e590449b1f188320b1886e380856a0c08f2a3cba08283891023d08ff698a8b76896a2a90a9c86e380856a1ec8f9a0c08f2a3cba08250ea0e24408cea319a62a1dd849a0a948cb2328a1a37348cb5a088320b39732481920a2a588ca39a849e0e48dc24a9a21e4168f4a9d8902d39ac8320b38152123879e39a92a61a788de3fca7623d0902d39ac15222c83fa301a72a54a981a1a5849672491f672748cb5a082ce2a582e24e487c639a81525a093921f188b2804889e7f8843609496422329c0d39ac48e15a8f9a8208dc23fd82fe9d395d5255c3b65898ebe58543930c38bd22d983fa91089560e4a2012c7c1924554ad33ff8ad20b38a5f9d8883200391361aa8a5d2b4cbb252191524554a5f3d08ff239a43c353496820e188328f9999e0548f3e12799fa37090be2b48b1e0f0970a29791bd3c6c2ce0b193353b6c87220c8b91286d73253496822c6838620ca3e628690bd39ac8668aa4dcf4e494d21fb968122fc2c615a9f8644d446b11a88be36dc3862ec83b23d1a0822c990ba2319255349c31204283790d0c34208680d52e4e3e628687051bfcb12) (ReplayFast.packedGroup 6 0x37799f5018cf8e0184fe715688f245d88f9140c50213484ea77d450375b8502792434f0d395fd1a5ccaa32e8e6119ec67a1a586ae1a6928919ed23619e95013f0de9618b9e450fde0c60fd4fab4158fe518dc6366da862e6d8463718d90093e3c2220859b113d7cd8265b4beb2fa99ea08499493d6c54e330a6411bfc6fe1574f37475920a3af91fd0cac32a1e54dd742793ad065c1e602e8dd503ec176065405301480f93b7db1e1919aa1194c17693f46431949e4e1909b8d3b5e49a5a1406364e821e018420b082993a0809949188c6224c0420b08282166874e6b08599f1333dfca81f8e622b98ccd146c51a1399e4902ec0ba07944e313899d538dc51278c4e1f4a692a23ad92a5360c22274b44330f684311add91a6408a9a5f5400766b99f2666862e1ad8fb23ea8f868088005145c51667b85127c4451714685166754d770ce9b2918ed5f218e86366e34d3f7b7850a7ad44ff13f99921469df513fc50213f99ed334ce1e13f84d266641970f6a4fd01dcc6e01d891e95e8195194c6461949b61329cea2313ccc61324beb088820a6e14b6b08e88f92c8cd2e1788c6129dcd3e17749bb3f88cb614c844e31c8d3686b990a24adfca86245df177a205249d05636748df32285fe3c548cb488942e03992c91a5c8b21a586ad21bcb2643c485f16186e920dc83657e81b6070928520dd22652781be51c48334018d761628ed51dfc0726ee47076bf9dce1679e810f0dd360f09c6d1bfc07a85c46e758e847e025836d11ad7421bf441729689b2949a5890f2c2b6868434777f9b1e1679ea10c4c19e430830a0c48aa10cfca120de43237c79a610bfd6ca35f96010a9c406804422b11a88362fa833e0c882fa11a82a62cf87e208a83ca0d18e26003a04a2168b6a40f99fa3fb82fe57843470c8822a0efa4ba0d143cb0cf832211a800e0a98b3e08aa08a2da96360f295e10ccce2a1b943232fa822a10588b2233846a00382a60cf8b3e1f8833208a88b21a387060c8885e0bf8ff682092fe59c4323415948e98f88a60e6931679583223b7469f74e865e72f446b11a869d0d1c2a60cf8b3e08a841622c8eba0d18b6a532475f1409c6d1a7c70605482a63b0822a10588b2233885e0a9833e2cf87e208a885259c88322da9f0a22994c50cfcbea0cf460326c8a5a074886d0cfc2a63ae833d124d9c27b689767b5433f0cf883208a96710cfc33e11ad0561c1433f1a7875e1c182a608a86020cfa08a23288de049815208a82a61058dfe0c19f5e11a8f56558868659ca4c23f491fa3d688521df80ee4c384929a29f5a6308559237c22a49d930a11a48cb08aa4be11a81511d7c22a1d794c51a7d11e1d7822a23788ca1a78925232c22a0a988ca0e1892621a81b624a87ca4159679249d05658748df07e822a4c2875e08a88de0a9822a180875e249948e0e1a08a3d749271d7822a11a94c5237d47611a95ed232d05653247b767081fe6dc475f2fa875d129cd2a0298ca619784a63e38d811d7c33e1c1954e1c19156415822a1d788b210588a60e682a6180832222985861b89eba786a63e7958656233475f1a386aa498470708aa6520a946ef0058499180c7ca1ed96350fbd26a25043cb1a384690cfc2a63b0938a08ac2a63aea76220d86ee003822a10583ca0cfa32e03b8bb20fb860211a9f4a1a391cd1bbc22a10583ca1c180ed180d33e415932511ac2a61ed89250cfc46a2d68be228e83ca0ef83ee0cf446b0f2822a10580ee0fb846a4cd43cb0f2860119ec69e539460318083ee52146030aa83ee1808f3252146030fb875e18088ca47c86ee054867a48b48cb0fb96811d7d0565a046ef4b691f24e4460308a841603b449b26ea1a510ec60200343ef08a84160fb8f5a03b43ef10e83ee3cca32e48b443b0a9822a10580ee2c88bb20b38dca20c87ca1d786ee3f2845a0b89efe70c9c3e2148e7200385d233443ef0a9822a10580ee0b3958a4168f4a232433f39a95e508acb4212682a60fb8152415833e3ae8be28b9a7625348a3a08a97190cfc33e8cb84390fbe762003911e2d0a2e60a987b60cfa32e12688b21b883ee48b92664a487631a3a6690fbcb420cfa32e2f1a7620fb800e1aa9645126cc4e0cfcb429b688b22d0833e237443b0f292a50cfc49a0a995460cf8eba4a9433f66f8b4222c81fa2378a762b3833e0f296810cfca760a98ffa2cf87e22b38b422a582c220c8be28b98a3a3ae8ffe5c680e624e833e3cb8f363d08fc240a913655289822ca858610e8e361d84fff0f297093feca762b38ff929dca762d088b207e88dd29dc2a69398a753fecffa0a94a772d08be22a18a769114ffb3ae93913fcc5c656d4fdb08ea1bd182ce16182492338289213e6c23645042f72ec82f53d6e4ee0a94d8714e94192facec20a9441738b841512bc8a212b4b1f993a5cd297c17645e4a132c0a5711decbca2844167161816515dca421de440327e867636143a30e889ba82d43cb3ae82a70f282a610580ed0f2ca5e7e68a3a))) (q (q (ReplayFast.packedGroup 6 0x7d89b2510541b50684f91a7c15e1a784fa2239205510d55e3a844fb0578e7e322844a2e484fa613909f3a88d5e835469f39f866717f86e1100c5fe8ab41ab06a84b5057c69e427840212d815e8d788f906ac1aa199518f13a984d191de161919ea1427c15e10084b61a7941e08d8549199d4ea003415f427840212d8e7e51089ce276918e13a8666058889a057518f39f84b627694e23a88d5e359918e8355443427a4d62f3840212d8e7e50781623aa8ea22c18d5e3598c02961a2f60f781e53d7de5a7b984a6670443310c8f5e737509f10084b61a78e7e510944e42793c9513d44210084b61a7909e61354435a1840212d869e39f89da3579066538917a9a7509f13a866622291ca15244031a784021b493d1100c69e4f486c6100909e0038eaa47ec8ea442440339f86061b8909e100816227389da8fe815d100ce7e18186e242789da3aa869e13388ea100509f1a78e7e47e920642793cb22e91924198d5e463929b2a28cfa3335207427984d47ec69e13e984e39f906635791fa4818e5547ec4fa47e984d263c002263978d4a1e5e64a6440374e9c9e72f840274b50673768e7927dd28a4a88ec24a6469f27d906612d92861a794e54a1d06627d8e7e539865e48d869244550bb60f98ae162800122ecc8222e506727d90ba5394d2b77d9b161679e99334ddea7a3859e6c2440334a84026d149f727d84b6029943a33489f612d80a639f88f2134888a47284ea49986a644549f741989f546fc262442cf0e69850673a58ec709d928527dc4de334944e3a5a19238b88b24a188ea19994424f28e925cc8e9227d4bfb619983e13598e127dd2a63b1910a4198bfa27d8a468de91bd513c4de92690ba61354437c29e421359de950ec25e8c29c6d334ccd20daa1923fb4cd34f484b650780a608d8cd239f541f13a80f5334c4d235b86a1134c4d2787469f13a823a1a7465f7879e5a1979ee5140c502787a2fe7b740a70298cd278753d34f4941b42780f546bcd6a46b540f7f28e794f4c4fa03d53cb7939dfe1359f1934fc23a34f538f4e3a25e12153c758184fd0c8c32273753bb4a6926e2c690be0e1888a48b538f00480828df8515458c192446463b18e91614e2ccb6331915a8fa86fd1a6d84e9928e1e1a6916134fc0be0f6a491145c5167b79eb614799c1143d84e9928e1e1a68d3e76844ff13f9da2670850e7b7446f11a846e62b4fff81fa3452facbea3ff99c14c8d0560ee53174c8996d454d3164544d0b32da37e0328d094e1ccb68b74f178d08e6103ccf1630280f14dfce2625a46f31bc996d4ded31245684c91bcc6f274c47b700494f5082c20a1ed4fe70588fe53dfc58646e45eb05a85ea88a4edf13a9301053cede3df993a0539b1d351cd463a84fff3ff9ed94d3d0b62c3a34535ec97a35e940d4d2c016593533b4ce86566ac821a7a5533b7c9821a6c253271969ab1497e25e1b8521b497822a486532369881fe6d153174c59b1207f9b854c5c21a0839a1d447d11e4d2996d4c2db861969e954c0d3e608a9601401c5861b84d1f488863708a928913ac636347435f62c98ae0d744e73469df1134c4d276844ab12a84ea13999ed38dde1e38d99990d7c35e73744e340184e6138500767084ee7ad44d313584d27ad40a73349006768405302980514b9e3c63c552df3c598623248e554aad96e698821a74b529f189818227a528771b9c9e1359d0d4a0cb4a2d7a025485d2164f0527f08a92c949ddaa2666821a7915273020a46949ad6e2498c22a512525753b93c254882ce2ec8b1a0ea9f9e2a952279d886dd3fbd2163fb436b0da921708a9501342c0c6342520f4568e622d78145482d69a638520737991c613e918e33351fb47184fa4638cf947de0e65e951bf92c9f0d46ade827c585a277351a38d1a15e155517b47e91d23af92053a5d17a3a59e3145ed17a136a606773517b66484d6675517709a902544fc9b28cf47db57387d9447d9ae19599e140fd13e447467366b903e67c44df19c84de7c484d677d515367a993a0819949239c0be239514344f9f32447c97e6794663198911d44fc97225d99ed44dd2e678c46631989b621959b69198c66e1989e15447db7e790865a7a344df137867143cd0f277d99921479dcd43cd0f2141850a67b50f37c4850e67544f37cf9e9a19a9b89137c4f21379dcd40bd02e6a850cb12f84ba302801212150c36c79aa21979ab142ec4fa427c6664d2869d13dd9ee9699b89128c4f6128503b12e84be009a3b513dd03a13784f6664504366b99f219a994940fc65e666503b77d99ee1369e491a7c69e727466740e866679386567a8503b7a39f2a1979e4119cde4a75b850a78c466719c8666785502f6c786766874627189953913ec4fa7939e1619a9b6113ed02e13e865e6e3502f7a886766da500b10a9cdd401c4da67047b71ed9ad53ffc20e6dc436b4f293b90d7c36a0d78b113fed41e3fe8ec23af945d3fed44e3ae94513fbd3c64ee8ec24ef414300980160504ddf) (ReplayFast.packedGroup 6 0x51c8fa0918559050c1420518205122c5020558082122413701ea30e04d81ad0edc5926c44213241890a0ed41430849a1d001c142223814239f8006114864205d835286484a5190c14239f80062e4845219c42076dc82067b6435b8ce8b92057cd36114a135050ce7e001815e32286420d681421568082982415f1908142153815d191cd36318415f050864214081429928e7e001845234d917205742136b582126c44643191800639fa33a2e4814234d845219086d2400815e137a649191c00639fa33a2e4814234d84520578e7e00185e234d85de003a33a387984e40b819258246430018e7e8ce8b920508d361149686057c8ba057420317b8c8a08044fb009a241126c58204dc03e3ff8135057ccce395414339f800634d845231c814217b835a160803e05790664a6415f0018e7e050815e34d85ee1608176613864262c98ae318435b17b820334d93b5057c00639f814217b8c7234d853e4ed414339f8d6e39f8006050815e3f18d3600398e61a788f27e48581057c1420578e7e0018546178a67a080827e060a0a6279a3162648dea3444203001815e39f85e28ee414708782026e1414339f8d6e5a1815e39f8006114800e1388c2633c8cee3848cb20da849a5d2814650e869e0508b66888835a0c289be3dba0e9051c6a20d78145126d68639f80061388cf20da815e3b186e90d6cb660458cb23848cee309835a8888aba0c2849a83a41430508351057c4fa1528e7e35b800605784fa029864639f8fc619d800e63989be1a78d363db85811a7d83e62b85b65e34677548814e48d829a0a3841210181b24bc93c251883868478f523d08a8255b82be2ae9515191c4fa029854a0da44e3114906613844fb0578e7e31c800634d84528ce8b924198c4233e8cee32c84fa19189be28d8a7a0a08e9623d94e61a7a41261997b619d99111a7d512645464739f800634d85e217781820d4a602279801624d44fb001845239f8d3605785e2419a33a2e48cfa1b6415f05780a6152a649057d68639f8c720018d3611485e28ce8b9213e864626f815e1b4984e0d4817e4618a7a33da0b661a991619d97b9191d15238786d205744fb39f8fc6001415f3a5a649053c14e0579eda3e399e9057c21a08799c1053dad63e39939001c15e39f80060208d6e91b40574f9931e23f9479001c0560018e7e0578c8a11284fa0538e56156a3da37680223579299053ce7e35b84fa0018cf2057853e39f800e419814e19193c9197cd6e8ab44fb39f8d6e13e462f45ca07d13ece7e8ab815d12ac0823c540570018e7e0578c8a112a19201584aa0208e5625b8d623cd8ccd12ac006015a1924f481561568369055c4aa0559e1d015ce7e35b80068648e7e0579862419805633c844a138cf367d840574f4800686484e20da4007057844a39f84fa0018056197862e23e82462e4867389e8ea1197c62e01584fa05788f2226865e1128e7e3a8941a3868e224649f61197c4fa015862e001815e39f88f222691ca2e48f8518bc05605784fa39f8ea23868e22053862e003864603d462f11284a746b843f55891d5053c44a27690c1015c00613e9686463974e1ae405335b964d001c4fa0578e7e00180523a2843e055805607e84a622c851a1af814d146c55a35044a700184fa0148e8a10f81561568fed015c00613e855a13e805201580063a2843e055815e1128e7e3508cde539889a506405700184fa0148e8a10f81560578e7e507862e27d8f5e39a821619c99ae01599ed10fde1e7969ee667084aa129405300184fa1468156014414f055843e053415712a8155146de1e12a8053156a649001c4fa0578e7e00181fa1468052138865e22ca49a1a786be00398c27f3844a46b920629880d91a7e21a057465f05784fa001851a138805207e844a39f941e3fb98c27f392060908a6209580da2f991ae1af800d014c51a00181fa13e8e7e7879ee619799c21a79ad692684ce8d98f8a3bf80522568d0632b8ea11a7c51a3a284fa0578e7e1a78d41146c00607e84fa39f96864638b6a1b0851a5a188b21af9115146c4fa138400723680061ae815e14684fa23c889a3ab8fb23a284ce1128e7e630920628e941a3d78b2e054541b13a864656991ae0034b2f499947a588961608083062cb93e5236c4fa1ae8e8a146869f133869d001cfb21ae8e8a14684ce13e869e27d8f5e08599ae67585922368005481cea2386844a430d4e27d84fb31ae815e39f8f8627694e13e1cc8a112909d1aec4fa0578e7e46386ba35b800e191984d39ace6a6c74e3716499ad1b0c4fa197984d1aece7e18bc08e184a1bd146c4fa92684e2992427b09e88f9055c51a66640570558592015443f1b080063ec8f861ae9e4e7a89f3e18b843d1aec6ba54646bf19186be3ec8f86543859254944e31388e35018c0626709ad60869ed93d7db1e6a89ab212999391a7cf5e787464719790c21648645053dad60539aa113ece7e0578c8a17f869e13e825a50686d2121801200592063aa889a)) (q (ReplayFast.packedGroup 6 0x4c0a71244d854e40f8152595879e5b04467021800639f80520a08bce11985536018b21119c206014827e0a08e7e27484336d19d3272f9c9e65b9d2a19692e1081ce7e014849a053805239f82068ce853e1b2825222642070148e7e0018caa41b849a0538caa34b89b27e38a5a39e8d060848dea503801e8694053021849a39f8006014820632a8d963f1930213a855a08da661081c05239fa20a35b8fc608185523e68465081c0520218bce39f8d6e003800634b849a8828fc642e816e30082063688e7a1198a22197866234188ce27d919e7879e5a1959ed23a7837e0f795da9278b6210c46632f38e0e8148e4e210465f08e81a913ec25e06a44671268edd081c052068c9da39f40530148e7e0018d2e0218bce13740530688052021849a39f800634b844a3228206036a0d68128d6e11990164c08d1e4679cdd119c142347420739f81a235b89b208141a30218bce39f800634b84de01480861268bce39f800634b844a322a25e26f81a20368da229ea0d632aa04a1978d2223389f613a919e07b98ae0f78ba5068c0860018e7e39e849a2f38d2e3658a160688c6213a88ce46490664bd4053001846639f805213e4467198849a01488ce39f800634b84663688caa19c8d6e8ec86f6156812e091926a2f9a55d1bdcfc27b646730a384ea046a609119ce7e198849a01488ce0218006365846619bca1e35b8205119c44a084828e13a811a1198415198c0862f38e7e0018d2e137800639f8d2e2968da232a849a01488ce19784ea0938559197cd2e17b934a160462f10f9f59014c0862f38e7e0018d2e01484df12d8d6e003869e318405313780868148e7e0018d2e18b8da232a805235b964e8a583da8ef405339f828e046805118bce7e11280860018d2e3659d12240940d137c0868148bce39f84de12d8d6e26fa4121a7800d137ce7e0018d2e29680da3688c2235b84dd17ce4e25ba454f4c29e45146cd2e32aa05e3688a221fa44fb153854a32aa4c5137c44a46ea5b9129d1ce1c082ca4ac449b8f48085034cbce90440af3af9459021ce7e0018f9202180d202b855a1538d6e46e435f310a07e3769f52109433745e8f3650341477f291dd021c0ae0348e7e0018d2e0518f923698d9e32e8086092823e7448293398928215540870018e7e34b81463678cba30a8c263698a1e9c68d163e480ae034925e1b18a8a8fa8dea0a489e6081a1a602185550a4e20a155807a468414f35b86e1051c0ae0348e7e0018d2e8dd8f923698d9e32f8cba05186c61b4a3463988ade2bb89b29628c6228a89da05388de0a495764c54293001a37602b8e7e34b8d9e32e8f9203481463988ade1b18c621b484de03481461b480ae39f800634b8d9e30a91c63458a8a37a9296370827b4ee9221053cd2e36786c63698cbe26c8a2a276800e34591fa0cc8815051c00639f8d2e3678cbe3698d6e56786e104dcf3633e40af0348e7e001968602b81363e4814605342077af89e5053ce7e034968602b81360018f923698a2234b8d9e32e82069c6984e387814e23c88fa0f68d6e5a188fa387800e1a4835e10942073f98236146855104dc0ae39f81360818082613a60a13a420712980ae15380d104dc0ae034800639f855a34b8caa5548d9902bd6860348e7e0018d2e1b186d20038f923698d9e6138e1e32f81368cea71a02b88de42592764aa911e23a933902bc006034968639f86c60038f92369984e1b48e1e34b8d9e32f81369c6a33a26ca37608180ae3e689e6263910a8be8f39081c0060348e7e3e4855504dc9b28dd9f8e28a89da04d88de4c588ea1988b2261997b619b98fd04de37604d81921b486c615582062c8a2165ed84fa91381b64eb420747e866104ddaa25e39a1e2c89325034ce7e19780d219c82060018e7e3e4850204d86f612d413739f813601e82360cd413739f827a090823a45b9d3204d950a277903e74b427b39f92362768e7e548916e04d950a2778a4a055df3a67a897a7cb413734b8b5e437a71e32f85f1034c1560da813619c849a034862e09e829254894ee10484064bc93c25188b320b0876918bc1560da813619c9605126c15608184a604d8672001849a2968da5126c36a39f828e277a31a14e81863958dc2495415712986720558e7d122cdbe7d6413719c8e7e04d8d4212292364ba8209122ce7e04d8c8a1298672122413712986720818e7e001850248d88da04d8d6e12645f318b8e5245c9fc9126cd2e27684b611495aa126413708186721299236236800639f814204d85f204fc4ea539413734b813e4378135236ce7e08286c32768be919cce7e12986728ce9226092825208f86c210086ce226d10a00346c30da86da17f84a11afce7e1aecd6e1b7467339f800634b92263698d9e252959d190d9ae1679991137c66249944a739f8f92001420739f80061e3a64a08181571408c8a055808235b8485081e64a5a1878e34b82061b38da6367894a29689b228aa3020929d1280084a1081e64a1e386de17f84dd) (ReplayFast.packedGroup 6 0x3c86061b6855209c8262032826a38b8fc635089de1bc94e613c84fa41040cb32d8c728df8d0e3f880ca27787e9031c05600180c618b8e7e01580f2350800634b8cc2368a3a213080320a484fe11b8fee0d68cdd11bcd2e330844e014429334b84a5031c0f239f8fc60158d4200191c60a4863a03d94e661393c632d8c728df990a34380c63858b5e11b46031d79d31129ccc2113878e129a05d0dfce3664e40f30df8056001862e03c451f5bb822a51640f3180837e2e480560018e7e03c96860da88ba1b680f617885fe35887ee04084f214284eb13a9dfd040c44e32d8d0e2d7814503cc6020df80560018e7e1b3800e0408fe2992984e03c900240e90f209d8c5d03cc4f21fb851e142904203c834613adb5e19a9d85040c6021b3837e2e4800639f810212fc44e34d89ba0d4818205f84e9040c00601586021b3894e0df8e7e22e89960038102385898e12f8d0a39593123988d2a3708b5e190827646f464343c94e654295224bc94ee545904225fa5d512fd8425e49885040c6021b3800e0df805607e800639f84be642a39e4328cc643c8e625398b5e04046030df8056001860218bd37e3a8460318080560da8e7e0df80f618e820234d9756137460323c837e015800639f8d6e180888640e46030018e7e18e84b65398c8a4e3451b145a6490dfc00639f8056146855239f80061b685fe33084c200c8d2e36797a6389a37644a844e35a9f5a8128a8e3b98d0a0df90f23fb45533308d2e47d8d9d146c0060158e7e34b8cc2368a3a296c44a72988212503435b33090d25e940570018e7e133805614c852e1b4835a3f184a603d850341084f21fb8e4227784fb35e84d31349f35129c0560d6827208486d200185320018cc239f8d2e09a844e01484650d6c0561b2800e1b4800614b853214884ce07e844e39f84a62e480f60d6810229b89a21f68c8642796850d6cd36160818205f84ea5a18d660d644eb22ea07e0a1410341087060d18d2a3908d7a13489d22719a9628b99b225f96f6395810227e8c8e35d44d36e0866a7a444a701586ca003800614b85321488e7e34b8cc23688d9e3ea870634a8e422969f8e26c9a9628a95ce66c84a31909939019db0e77b9f320199ed5126df6e10a448b31b8d19019c066895407723384ca18e80260d4405739f800601580763a88cc61138b9289d420700ca06d01dce7e34b8006330805601d8da22f3844e081843e1228fc63ea8d6a18ba0d62a3a04a9048a0e415828e02da06d122c20639f8d2e0018cc2368848a12d9f8e39e84fa922448b149a20a96c420739f8d2e0018cc236882062968211081ce7e34b8006330844e5034077001805639f8d2e330a0e681b803202d844e368802a180405739f8006471829201d8fc618e80f661388f223e8996216888a104805614e407739f8006471829201d96864c0863a89782060d4818232d8cc605f828759d8e6101dce7e00191c60a48076613863a34d843218e8d3617b858204fc016982407739f8006471829201d8c1e04f407739f88ba001844e471899614e828607ea07e8fa936e01d843335b800e63984dd0dfe07e7f2848901dd1c611388ba81f899614e88b20a484ce14a8e560148e6237084b22b78ae201d8d5a191882218e83824f984a6674407716185ee01d863a4f942931138d2e33095aa3458c41081d68604fc44e2e490667d840a74199fca2a240872b98b0684840770b88f1a7109bfa7049f7a6ca40537f28e55001c0521268e7e0818d420018ed63fb8502128860609886e9001ce7e0148206350849a0a480a60018502276867a48d95227879da27b69ede29280762779ed5001c0a639f8086126805208182928148e0e350800634b8caa8178b5e368813e058837e57680922fe916d04fcfc6350813e13a86ae13440a739f849a01482060a48d420298502485413f3f1813d029ce7e1268052081829200189da029823627785190a4c6061b640a70018e7e0148caa31c82063508d2e27682124198c42114916e13e80a5081c206014849a39f8d6e1b6420701480860018e7e2f38d2e35b894e13740531268e7e0148206181829208f86e10a4ce7e126805208186060a482621b8429339f849a014820618186e239f8006014820629d826a277843202180520818e7e2738d6609a80061268292084853e32a906e7e3a3023418b0a2c190664bd913a1159c9e71b9d0e4669cfd0a4c6060a2c2721b84207014849a39f814e0a480520a28252081849a119dd327438e4219542930218e0e01486ca0a2824a08185560a49d1259383ee8ef428b014849a39f814e01480862f38e7e00186ca003828a237827615491090a2c46608480521b282060218bce39f800634b828a114a216060801605f8ef635983a2869967632f89a90a2c49a0a288ce081a7121958e4244d46575ba854f08a94550a2c46601486ca08180862f3800639f8e7a37a828a2c8a2160608ade2bc801626aa1a50a2c4660a28086383820612687da8d1829210a922a)))) (q (q (q (ReplayFast.packedGroup 6 0x18c0f6015800600c80be39f80665a189f6018a2ee046406703d8e7e0018032029852a01580be23c80ca037984e38780622748e1e1338d6e00380661a49ede7ad81027b540f7015800600c80be03d968603e811b3a8a4ca31340fb0018e7e00c8d2e330a2ee19b8da103dce7e001803202f88fa095840603d8d6e7af40f774489e605e81f5037c89632940cb34b8cc236788960ee40b74508155029c5ee47040670df99c1015c00600c80b614980c201980be14d937a395844e39f80a68648f36032a36a01e8162472975a1bfa0c60158b5e66d40cb00180b639f803214984b634d98ea13740c323c8a5e23e8d3e12d406739f800602d88ba14d8e5614984ce00c844e07e8052093823604b811a0918d364708a5e2f9858647596c281f9d323988b4a86a96d6019891624489721399ed902dc032037a4aa282800612c855e39f80b603280be11380f68148f924c0928604d84b6193a28a27689de0308be636084925b040c38be8bca030833634c8a2503dc032037a4aa02d800639f878203da19222a8d2e24895a62c740f700c80de92a8a0a00184b21578e7e02d80ca113928604d84b634f89da7f98be696796c2286935d037c00600c80be14a937a39f80b6032a20a10d83222f99289032c0be23c88fa03e8d3e0f684b614a937a10940b700c80ca92a905600c80ca92a8a0a00184b215780b607e8e7e133844e3e4930203d878204d84b6193824208e9fe622d935e5b080de277849271b94ea1229d2904dcd3604d8f3624a40f739f8032001844e13884b609094e22489f61032c00614a80ca3838e624a0800639fa20a8648d2e33080f37448da1032c00600c80be14a937a02d8e7e4c080f203284b205480f6123895503dd6ee4d7964a21e87a67c240cb3cd852a0328e5503cce7e001852a39580b6882803203c8cc612c88ae0f683de0a689be0a140f30018e7e3cd80cb376844e7d840c708a942d02dc03223c80b6221a4a902dc03239f800602da19283983b902dc8fa095852a1f68e5637aa02657388f20f68d3e02f844e01d80b63318e627f19d1207d40b75388dda7f29f5a34c964e289a3bd01dcd2e4f340573cd8dda7d8405308d852612d40330018032014852e44a862e2e480b68df994e39f88de01586de1788292992984e13a84f214287ed014c00600c80b60158e7e01480768e8a37e330862e1a68202143407701480061138e7e0318b92032968646b8ea29328cc601d40cb0318032001852614d80ca3a88eae331a641032c03200180c6149805239f984e18e8d363f18431031c032001852614d8e7e34b8cc22498f59014c00600c80b60158e7e014a3a2653a37e3098291014c00600c853639f8056029a1922e48e5637a8dc222e844e031805203d863a34d8fc681f81423988ade2d7846d014c00600c80b614d937a1498056014938a1bf8a0a132405300c800614d8e563708dea39f8056029a1920318b9222e852611384b60508d36014a07e8fa40c701592964a1827a23c40a702d85364de8e56149844e34b8cc23d69fca282802204e403300c80560018e7e02980c603296c639f805600c80a6001938603180ca05380f25e9a64a8398fed032d22608240c727d8e1e8398969029c03201580061138e7e13380a603285320318b920818ea2331a275081cfc6140984d031c60603186e1032ce7e0298032015814e03286c227d414f39f8fc6015863a1b09265032ce7e0298006031cd2e3308da2367a0e681b89da44f40a70158e7e031814e00180c614c84ce00c80561138e7e1b180ca2e480a6454931613d88ea26f89d2204984e0818352829817e46196762068a7a36ea65e7d842071fb904213481033908d79029c03201580a5032c00639f8d2e330a3d236740c700c805608289f6029e3d2387403300c805639f80a603186061b840c703180320158bea34740c706880a700c805639f814e00c8056001844e39f820a4a1a19234b8cc23688d6e4198faa12d8c8a44492f500cc05639f80a603196c639f800601580a6031803235084fe2369235031c0a638b80560018e7e13388ba0318e565738dda277820643d82120328a320d79142040a5f25c0435f7cb99ea35e9f39040d1424a340cb1138d2e330906e8738d9d031ce7e22e8056001844e32d853223c88fa276821222280c634b835d029ce7e0298056001803204080ca1b785fe45490f248d40cb45480c9040ce7e0018056029820600ccc728df80323578101029c0560018e7e02984621b18522003820608491521f684be34a9a9699684a1081c0522748ad5014d5ce1138a7a35789be28d8cc236780528148896081446339f800601580a63958dea37088f2082827a4a540a71138cb614c852a34084b634d846211b8212029446f29e8d6e2f286450a4c44e22e805281f920d03cc20a35084fd032c51648d40c72e4800639f8c7232d80561138d5e0d7405739f800601580f2031827209880ca1818d421b6855218b82920d6d0f2992429339f800601580c6) (ReplayFast.packedGroup 6 0x5a48f2a3cba0820c08e021e9887a056a0e24408f4233a907e1dd8aaa0bd838e803872629f8c660ea8b76417806a0c8895e293437f48f8bd64c0834608a964a0b096ee5a1815a7f8889e80482e209581d60948da60bf9c1e7129c5218f86329579bea7008a0a9d88e650d7c22a592835b4bf81510d2cf1e2bca5890d1d23e04b43371b4a3d50c8ce0221ea75d0b6d3623ad9365029ceb2029a71508bc5c608b410308a8101038c22a03840df98b80dd03ec53a03e42a73828ddd0a7c05639e429336b82d90a1c03a0e8427b1a195ad093c31622f424797d839108dc7463da422f58c8ff1084ce127da42074389069080cd021f641eb054a16a5ba40af08a80ad06ad3b208a94ad063cf428f0417b0c2a221057c4561148eed055c0de311414f98b8c45050cc0a39141031aa9221038c0e24ad879e4ae40f70af8aba18740e31ec87c64fb40771f580e1015c0568b8a32e34780f604080760158b5a8b98f328b899be08a96ea52996c25b28e0e30b40f703d8101043c3fe85495b1040c0568b8a32e34780562d6a2e650d810e04080760158b5a2f88a3a8b899be06e9056195942e0548e0e0c18f622e2a155043c0568b8942204080562d6a2e63cca2e28cba7620038d1e1aa945a50d81ba07b930236986e23b6410301580c33cc93ad01dc0562d6a2e62f88a3a8b8a32e66f807608a81020438d1e5b096ca06e90560308151043c07608a80563cca2e2529410301d80f7015a32e8b88f322d6a2e603d822a2f88a3a34796ee5b2811a3c4822a9d8958e064a4624c04077015a2e201d9421030c93a2cd8bc20c18dfe2b6903501dc0562d6a2e63cca2e28cb99be0408d1e4eb942e50d932e2cd81ba0a74057030a0fa9b6841e2d5805601d92ce08a936101dc056030a6da2d5a0fa102841e29c9f9a20a807608a80ee4b58c564ca407701580c283e841e4af92b61f28eba4b480c29b68aea812a0fa10780564af840a4ab8ade20aa76241587fa00392ba4aca58a1a3a66a4b0405703080569b68b5683e841e1954057030a6da2d58a727e6805603ba0fa102841e20a807603dc22a52940570308a727e6a6da2d58aea2b7a0fa102841e66fa76200380f601593f24e794160b28dca1f58bc20be834a37e8dfe94840f720a87e20509056812885a1fea58a03d810e953940a4f8876250c410f4fb93de1d893f503de10603d939603e939a04393a5050c1420538eba511414f3ae9402953886a4fa41433ae93b101dc0762de413b816857504dc1ba0468f1208b410f37f8bba04340c321380c1046e1763a4a08d030c0c22d5a0c2108a692046812f49f935d046c0c22d5a0c2108811a20a822a2d5a2e666f8d1e5b096ca59280e60b081361f9a7627f8800e06c8192212411b50880c220a99be04b811a9d893d904bd3fa66f88ca2d58d1e83084221f199be50b8b568b994369d8815a7f8800e50f81b21aa82ca106411b347942250b945a23281521aa8b3a2c5407738e8075030c84e2f180c229589b28b98bee5568ade2b99fb60f58ba5030c11a08a935e34799be046812e08a80c2039813708a882a9d8958e5928192063412f08a96c1046d4224b2811a66f922219587e250b8dd650d411b19591f2040ceba51640fb528822a4ea40f7526822a4e840df58b963d032d4aa1f59481030d6ea1f59649029e3b28a040770be83862ec82c6818a125019c92e1fa406308a88722199399015c0ee361405301c997d00cc28229e400700180320148056092852e1af40570148062015803239fa33a35b800e1b8823e0949109018c05600c80520018fde018a34e18b835a001805200c80623548cc6332a34e6068e7e3f780be3989fc61ae825a0a99f4207d4063015803239f80528ce80063f780be1b486c600380a683980760188066239a4922f2a5862248af223da2fa84440671c18d2a0d18e425cd8e92019406383980763f78e165738061029c0521b1800e001805600c8e7e8ce8fde02f83ba1328cca3318ea2018984e029a58623940a71c18d2a3909736054887a019d1fa33440631b48fde02f8e622b79fc693f81ea9629f421de917e23d4057001805239f85221004053001805200ca34e18b8e7e01580620198d52309994e02fa37e60696860da931202982460a440a7804860240240673548cc602fa37e8d384aa18b9685018d2ea0304057001805200ca34e18b80be8df805601485160da4057015800600c80528d380be354981a8df862e331851a36a8e627f181e1015c03223e823a0018032014a34e02fa37e18b851a00c805214588fa0958675014c00600c8e7e015806214980c202f9686014806612d80de47240670328651014c44e014824e470932253891ad018c056001803202f80a6018a4920199686037cace0ee8ca5018c032029823a39f8fc601881a9032d32240340a700c8e7e01884b600191c201580be35a80665a1968a4c895d2057406700c800601880be4c18ca1018c06239f80320588612001852a015a22a00c823a23e8465)) (q (ReplayFast.packedGroup 6 0x104a3d504ec4129d886d25ab8126009813a32884ca3028ef100ae32e59c4027008802600a413b156a5ca15240db0be99be50b8b3a24c8b7e5158df62d58139008c1be480835a0088b428b980d90d6c1be10f8bda47f403f0bc81ad008c02200f914a08a91d69d881668f491fe46d81ae11341bf10c81be240a31a0d641bf06f80da29990f9119c2ca3e841bf10c89028c69ff606fa6a60d6c35a45244632358005113c0da240890a3b34433452822a47541572768be1053c14e055438b474833708a9145092e7620cd824a1b783890cdc38a38a8c220c584b20cc87960cd88ea9b1a0fd0cde76209286e20e2424b0e2824a1b286d212c81264358f9e1558cf25a2424b0c5838a2d38a863748e2a308833610c844e9d8a0e6913a2e2104834286ea0fe092826211887969b18799118cda666d84625b395125ce96165c481c25314463537946a5ce444f2d38a8615aa32e5a18e2a8ff8cbe3a8443321383161138cc210c444f38a8ea215a844701596850e2c38a38a83162d38a8611199b612c8cb60cd98461138e5e2f38056992444f2f3805637aa649111c38a0c5843338a83a31e687f21e5438b38a838a0c58b4e2a1a7623e783a21e6879610ca2222c48446254880a30a8c262d38a8643990ee2778ab60b4a0ad10cce2a0c58a862d383a21e5879a003880a64343a338a99b612c846a62f94dd0e2c3160e2434321383420c5a0e62f583a2059960a385849e4528c7a113915a9a39fc90e8e0e69d88bd697b83a20569609109c42617385ca69c442769385d672041230489ba90d0c84e221938210c884e2218bd6118a5ee317930614e84261b483424fe93ae4b282ca4f08dc2258446310c8bd6839960910cc84e839a7622f58166056a5ee0e8441f1a99221106c72e71a440710185b21739cf1101dc621709c810fcc1b6603438b2d383890f9c1822e943ab2a181a693c43933c3a2da442438b0b5a4dd0dac36a4fb87d2504436b1e887ba4ff435f1c9a1fe45a431f0fc89ae0c787910cac38685b9e6d011c01a01182b60ca435b05991fd0d0ce56423a0aa21183910cdcb4e3b4a2a291a8d4d0c8ccf297442ff2d7835d077e0d681241d7304870906fd5a647141b7335967d063dc661c59c69059e3d2057853a01a8bd60e8818e0e18166842882a0ea4167059806a057818e0e1853a2eba3d22f5984e06381fa5cd83e60e288823d499fa5c1a5da33a90765c5a1f228ea7627e389b2829a45686f8dc232789e5063c1de534415b0568005057c1d6057832205981fa06f82be06381520c195e606d918a47aa11506fc15e0c883868f4816607e853a2c6806a2eb818e054a0a63709682579a1ca0e281be3c88f52595965e28e8cea33689b27e38a9e9248f4d063c8864c18e160c593120bfa23e1e6415f2f5806a05981fa1098c5e0c8a3d214e8152057933e57a88760e18b1a0be953e06387350c8c06a521418f0b18f523d58f428208341059c1662f5884e001818e49b42ff2d9888638593060c5931218286c61e68cb68df8d0e4bb8cd9093c73e89941670758165077ceb6533418f20e9119059cbd6063a3d221383a2054800607784122d9885623e8336349800e25384ba05995e653b849671685ca1419a52098995d077c18e8f4815214e9682057c06a521a1ca0579335063c53a01a8bd622190562138c5e4c18006104826a1b386d28c182e225394865a095e63c6888269085ca6f6415f3d48cea832838d056c83a00341231d19b9501ac06a2f48066057839a22981222a18b4e3aaa14a43a9252262412305681220d6822a03b96ea592958a4168f4a0768c31056c06601a835a2f5954e04889f5052cbd65a14067019835a08a96ed048c0660d6822a9a496ed019c22a0d68eb6019815a5ba40673ad835a08a96ea05281de0488e8a0d6806a2f5822a47491d60e6a762019958e5cb964a291818e07641df048814a0d68bd608aa59e87ca76241e958e3d081da59241233ad8e8a0d6822a97981225ba41db0b3837d048c06a0d68bd63738c06091a72a606a76208a958e0bf8da64c081520da86da125868a78a406724f8a527e3a58a07781da2a4804a048806506fca4606f8d7e87c90763f391022818b860c842470c383fa5658bd2093a402091402b004802a0a4435f3849e210d6e44e01ac35a2f5806a0d78ab10d6c40610682c22f5806a0d7841e4a1835a0df9155107cbd601a835e10da011106c35e04b440708a964a0d7e3fa075884e2f580063f5835e01a926e0e88152980853a0b882c69d8888a0e6884e207881a0039066064870a0068fae7db964e69090726898c1668a85ce8ce877270e435b2cc8f4682083590f7c00e0f6c83a0eec84e00141d72f581d50eac34600143a32f5a1e50e4cb5e3ee437f20e90310d7cbd621380064cd834720e9155075c84e001883a462800d01ac06a3e981d6229a04a3888af64038bd27eb8da29c591263bb42f720e800501ac34648f822a59282c25bb8bd65a18b3207e8bae2ed93020df835e) (ReplayFast.packedGroup 6 0x7692a67ef840e48b838666f928e325929224ea2e24848b3a04da762003805a20e823230d83b214e8b6e97b81f205442334848f3e67e959a49941db43e8a3a7ef840e325a2e2036a762003805608c93924b69376046805a3cf81da265853908cc0da66f8c967ef840e43e8a3a9d8800e064813614380e6145805a20e82321a49479145e76200382fa42a8f2e3d0837e016450f9d8800e5c294b25bd811a0168f3e0df41370b08059036c2f2516850e48890fa28ea6a64eba2e24b2805632599be50d942e03681ba04d90ae96b450f0bc945606299be50ba2e223292ca2cf92224eb893250da2e629589b22b98a2a06c96760e09f8a1f58059142e146013816d0f6d26a9d8800e01683da512450780a870a020957906bc7b606b83de05a881d140da5a1709a7113ec4fa16f858e64c44ff6b885a679944fb64d85a666944f7213a76225344f301c9c8111bcd8a01c9c821d0877d0f0c1a60f0440711b9d7e765871a760435b16784a1089c2261c583590eac40674d9c6e16e9cdd008c0220ea41df00881dd051c02205144ef0088d45105c02210543f700883f50c4c0220c444e7008a6990a1c0220a144df0088985136c02281f42930088291135c02286c44bb00887dd12bc022284448300884ad114c02215c441300890810fac02233e43df008975d0f0c0220fa43730088cfd0dac022873427f0089fc9092c02283541bf0089f61045c022310404b008804900ac02a1b481bd00ac1168b8824a4efa2e29d883de00a424b00a884e9d884121b9834206dc7221d48efa1d3415b1fd87f23ba41179d8800e045845e00a4117008a762003811605684122d98d260db9fe613384ba0de830a861827e2138e960928b0205e90667d1801e00a86462a89af206d870e1699d81092c3720da808a09285d67789d7613b99950dcc5ce0dc99de13599a10dcc5061369e3d0dac0220dc83c213b9de213985aa0da9d810f0c02275d85d616a81b60da9d610dcc02266585d616a81b6661836b114a38909fd09a457424b06d85ce65085066c041b764b9a7a13b9a8905ecade2be8379056c02a213a2e29d8815a8f4960904ac0222a8411706f826221384129d8800e04592e60f04117008837206f88de133812a05e8d1209f8bf22138116098a762003a1a64c3801e00a9f62117824a001815a06d836a777437306f88de104884e098a76200381820e4417b00881be213812a045827e13788ba2d982620dc848230a899686986ee2e68b9605ea0e90dcc1be213827e10482629d88e564c48b6639883723be84f22e8818220844f3395812a2d98e620dc8c8e27944df9d892de09f82624a7433f0088262069833d06dc4ce06d883a133a18e515432f9d8a20502cc4de2c38aee39680565a1832e8128ea2214a14a55f87f21fd87fa02c80222c38dbe0038b022be801e7d88c0232a807e15586d9137c7565199f464c384dd13ac7a21f49695137c4de0b844e717385d66a244e336387a21f087ce4d044df0d58751134e55e5b844cb7db9fe28c944c312083760c283168c9412304884c21d08e3d130dd221d69c69063c4c23ef818d130dba66ea87126e541230489bc112fcd4e81a8b4a03744ab129983663d872e63144a71298f8261444a71c4874663644931249771059d0ce059848d128c4a26c1872e6bb44a31c487466be449762d95825f344931649829059c74a1cc8165123d196421448b67d9f520b8447f2b8946d11bc46e7a2871279f446f1d1872e79c446b17e852263c44275de982216d987508dcc6a44c8e7200f82361d28f710f0c4260f0444f1cc9d2108bc44e11a871608b9bed11ad12e6aa444f42c859616b87166b3443f428844e1c5843d10cc43211a9ef61cc9f2111ac4321d287167c1444f7ab9af61649e7910fd0b26ff44337159c2a1c69c390fcd8aa5e2435b6f19bde16b9a250cdde1216b9a9d0cad822612859660a4227089872a1d0a31e1689e71089cfea1689bf61c49bf1081ddc2782871a77641678b29ea904ed0c6496407f59696a100fc2066b29db100ec07e95a401f0cd91d2213a292016844a115801e23a946600fa76200e403f30f8c1a7efa0de37c401f9d8800e114844a439801e00ec15a451401f9d8801e00e803d016c1660169486057818a59c405b059815e59c805a66f9655016c05a05796724fe9f9a28e8b429d8800e0e1835a4cd83f249b8192039916606e822691e405b4fea762003835a4cd83f249b819204e9682599805a2ec832a22095e50fcc15e0bc96710d6c15e8b8967104ec13a8f49649057c13a592a3d25a08eb659fa60205793f9059d64a04ec22a4fe402b104884e00a88f9042e2ae11f808e188402b9d8800e213802a04e86d210486e600b81664698109059c2620e4410b0088342213836e4fe81664c382d67d195dd00bc02e04280260db413b00a8342104845204e835a04a810a04580229d88182114975e4fe81669808ef634483f10d6c84e1048e7e9d881820d4817e0db8f962d3a4223bd41bf))) (q (q (ReplayFast.packedGroup 6 0x9394265a28eee5b9969652a8876453434763e872e60e434394a92720dd431f8c98efa9cd43070ac8ba50bfc05a80982fe1879bba6e89a226ec9b9a1a09b9d0bfc22a01993ad0bbc05610aa3fe03042cb6a1871a6a742a70d884350a5c24a3a84257748841a73e424f0f68ec2195421308a8b8107dc05613480660f694b228f94b5063d7e65f0872a5fe40af10e80721778c0e145843a01680721ff818d019c0ae41588b201940af0548db622c821202ba0521fc8922007824e8648e0e2d9805a1e7822a20a93021d894363648d960da827e8488e7502bc0ae07d424f20a805a21888b2039824e21ba0823fda2aa1a39301093c212010822a50f421307d8ec215342038648d92365827e6db41f70159261076c1f60a541cf39b89ed072c0e24af93f21e9940506cc39a0fd418b030818a07281ce06c8da2388a149073cfa603041cb0308fa6095894106dd04a15f418b26c8a5a074834a0e5818906cc1ca0738d3a062cbd21c7815f112804a04a809e279414b121a715039c0e64e4927e8f4935d039ce8a03040db20a882e44640c301980da2f580e651680c214e814a58283ba057802a488a44e4eb8342054887e97694360c18e02455882a06281b24f084f61e8841e11781b676788ea77441b304c8a52080418b488a5da50d8baa50b909229290760bb99fa44083822e383ce3a681b235c9185052c0e64fe8066036834205480e64b28302030853a5168e022f587a60b2960a213814a00193ae21f835e95d414b2f492ca0b2834205487a60c08baa451888a0e6884e48f881a419922296f870a2599ffe0ae942e37082fe06f8e85030c06603680e64518bd60309609039d15606280660368bd6001884e01940c32a18dea2d2847e49182a608484d5019c0c2592942214780e60548e0203a806652983860c1908a21f8eb63d48f565ba8f423f4814a5b58b1a7fa824e667414b2ae8dea0af8e7a20a914d039c0c214781da030964a50880e64d780ea019814a529885a47980425b5414b38580c250880e61478066529814a37a8b4a0c7414b4d7942259296d6479888258040e703094220528dc20398dea03a80660d194a5052c0ea1278149039d6862f580e50d1c0c2508838659296d603a8b1a0d190bd076d6ea3ad80e9030c51e0308ebe07640c31478ebe03083d9142c5861424507161850506bc58606b428b1618289042c58604243e716183e517ec58624640a716180a517dc58649345ef1618645178c5863e745c3161a1450d4c5860d445b7161a2c5168c58680d4583161a22915fc586318457b161904515dc5863eb45731618fd915ac5861d9455316186a114dc586951453316191c114bc5865244527161a6c9146c58620f451716199c5143c5864784487161a63d060c5860604473161896d119c58691b440f161a4950ffc58661843b3161a2150e2c58686f437f161a2ad0bcc5862b142c71618d59003c61200342ab17f800d08cc47200341f3161a02907ac5f600341e317e800d06ec58615f412f1618485043c5861b64103161858103ac0da0f680e707680c3030851e03981fa0ef8aca29596ca66f96c250883860439601039c38a3ae887219590fa28e8b5608a805666f8a5650b943606ea08e3c480ea4f0832239ea68e09f40c314780e63ae865607c811a08a80c204b8b2643e8a3a07e805639e8e7e370805a1f182ca66f942e23284663ca8f2e8208a5635b8fce33a8ff650d800e2a9893a040882e2dc8ce627f40e7015942252981e2039916201594223cc812e07a82c62ec83ae08c8f4507aca960e08e7a39f8dc2320838e416857a07a889e91942335088656413958a01640e70398f324d740e750881e214780e666f96c1039cb56039a2e65b240e703982c62c98a7e290893a08c81523858e5a370838e414902a8168b2908ccbbe380830281e90a9078c11a07881f37e6805637aa7028c641e314786563cc9f9a04b8a6a5b08a565b280e607c8232078901d08cc93a2cf9f9a28e8b2a2608e422438c5907ccf2a078cfce0ff9601076c0da0f681da347851e07882aa52941e308a8eba4eb933219541db1478d1e9b7878604686563aea32e508935e4be8059046d43e08a96d5036c3da01dc0da0bca2e266f80764e492124dc811a2d0a2e644193764b68386043931d046e2e207680da03b8076078a2e60469375078c0da8b881da03b82f201d99be2b9811a4dd8a567ed8bee10389b29d89fc6078a4561eda1a5046c0da9d8800e046818b20e8059046c2f28b8807648499be4dc8a420368bb29d8800e064939206292da0e1811a843407707699be036a76200381f201d805a0be81920b0883a0df8d563d18a025c140779d8800e03681f206481da66fa2e201682c220e837e3d1904e08c8b4244194b201d94cd08ce762003805a20e805603b82e25629bae10394cd07cc1da03682f24a981f2062922d07cd2a237e99be4a38b369d8800e0be805a0b0883a1f592fa183927a14e8f2a2db8b42836a2e64a441db03682f2) (ReplayFast.packedGroup 6 0x1128a862a48af22b7800e29b8a6a45582be023a20a16890621458c7e2698112555813201282e605a80020b1853a10d818d0b1c47616584950afd1561128b9a2a38af22b789ee119837e02089a6357837108ce4823a0400f2e68af22b789e2279899e26683fe00340e314e935608a92c5027ca8608c847a0278096038853a0c18a862a38af62b78df2398853e04a88f9038c09605e8a865cf97fe5f0833a03898061ce8059038c05a187822a01980e280492ad063c18e88282bd063d7e60b1805a013818e5f087fe1d680726058e7260442c70d282c63f180010b1c2c6601434b0d282bf17a8072604424f09385a60af43cf0f3869d059c166433848e0fd85927ac87167b343f705983f66c1441f1098492167858a5e0441b56e859216f9e910fdc16642187166be43f356e858e6ae427b6b0827a6c542cb0b284a26a243cf5df85b25db43bb4488e3a3909e0d0edddb660c80250e2de960ed9ed90d4c68e4a2434b60497e61739805093c24e6bf43377439cba1699a5d0c9c07291f41cf060813e073430760297c22a698150bfdcc674b859a71e40cf2be8af22a480cd0bbc07275542c716697e50afdd826ab85ca7a042a70158e7d0a4c182904425f09785be16984fe3909e55097c25e6b4858e6ab425f0978e4209ec58e6b8425f3909ac1093daae1669a89075d01206e801a075407b01e808a0db413f04f8351042c10a12d4243234800506cc7ca06c422f22c824d081c10245541ff1158dba04541b70078291011c04601240cf0338049054d1aa0549d821739e85054c59a16a9de104ac1fe168805a0bc8e7204a8152060843d054c12a2e88b962e681523768e721468c9211282c61ff81b612c84e504ac15239c81fe04a85a214682f208182c620087fe06d8e1659d852a3984207016843e08188062e998d61c597e1081d8d21c597dd054c1fe04a85a2016805620a82f23708e7208b843e081815221381b203796e604e942652a85e20e1a7525b6422f1468c921128dba0b188021fc99ce2a1857a2b88aee0cc84e507fc12a168851a01682f2324844a352824208b81fe36e82c620084b209e99ce2a1825e15e427b3248d4a04a82f201685a2090822e36e844a07f851a0b184b214a878a2008e622b7825f2b884e5090c2421fd825b81480c1090c7f604a8206324844a21380de178a26a07780c1081c47200587fe1fd8946040857a89a415304a805a1ea815241580c107fcd4a04a85a201682f2324822e0b187f23c181b615e99cd06dc2f236e8c9211c801a1fc82c63c18506146808215685a23928d020e88afa2c28326213857a0bb82fd06cc22a1e7941104ed42601a96e504ac5a239c90a20fc813a04a83e504ed7863dd98ed04ace7220185a242840a722980a5028c7ca1ea968e01a9405017c22a1f287c64b34023009871a0f393d6015925a0b8805e008a01201080dd008d3d601583ce009871a017839a00884a610d80a20a090fe8b040a34f5805610d925a0f380261c6805e1ac80220e693d6015925a12980a20af807e06d84865a140a31c6801e5af833627c8252765809a1fd81b1017c42a72240230f3925a12993d600792321be82e29889572142a58a00889ca270a06a12f82062ba959207d40270f3925a455802601780a204e825e71940a3028812a017802645583ce4f58056496807e5ae87f671985321268f7906dc34a395412b0f380264968362719405f0f393d610683ce009805e09d9c65017c0260f393d64969c6601582a5009c3ce017802610693d5009c12a0178026455925a0af850a7c0818227a412b01783ce4f5841a01783ce455812a0af9f0209a9c6504ad1564f584a606d405f0f38026081998a4559dca12993d62fd812a07f92320179c2606dc7f620181b5028c84e4f5405f14489de76f8c660178976247901a3c080a26d6857271941ff01f96ba14c828d04ac3ce00982066628bf6088812904ec5c23e586b205a8d4e2779c2504ad3d62138d1d009c25a129925a455802609083ce04a998a6d682ca07f83ba4f5805623b88e2387a72604e425b04a82820f39c6504ad3d6129925a45580260f3807e5ae880643f4027007825a09b8026270830604a425b1708f961ac89d63534243455825a48c82420e2425b0f3825a2fd91560fd853209e425b45583ce4f5825a10690050fdc3f6096841e48c8389107d3d67c082be106c8ee71943f701f89da70943cf45583971c4874612993d60e583ce2fd85ba1629f0679f880630043cf4f587121d183ba23b9d090eec2be39d43971c4874612982ca0d685d279f85ee7c1435f0d787461c498dd0d7d8561c698310b2c4a20b2434b31c801e11f892281384da0fa81163969f5232da48e13842bf496946612a834a0d7805600782be5a1848a2488cae13542bf31c801e7f798c204582be34ba1910d7d116015801e38b96860438bce7d99fde0dca04e34b87fa3aa434b0d29ef23908e3a1c49e0d0d2ce560afd46601596862f3911620a925a0af84aa17b88ce)) (q (ReplayFast.packedGroup 6 0x10b837a0aba1a236d885e443406736d809a00d9272016884e21785523ed83620168fb639c82c5018c06601881a901bd42a501887e4e740372d9805a025806e1279f5239592463828e320dd8546150925a1ff870a00d8db6068823501bc09601b811e36d805a3df8e720568259047c06e025805a42d8b0e36d812a39c815a81280c101bc84e02581ae2d98056047806e42d934e6008b020c3853e36d842e09a8e72078822501bcb6601b8e0e030411f9bd8abd025c096026cb666db80c1025c0962d98dea39c824e338809637a8b660938e7206b801e09f89b627b8c8e026a6be8b4a431025c1ae007826e2bd8afe047836a3928dea09f855e02583550dac26e38281ae00784d5047c26e38281ae007811e1358afe2bd801e37a827e0d5c2ea0ac90d909be6be2d98e5a32381ae007a31a09f8e720d5a1a2013808a12b82b20da9f8221383ce09ba1410f3e38e436436b049836296289b63b289e10d5cb663968e729af8c8e0158356049a5a10d5e6be2d98e5a323a31a4bb836a0d58db639c812a1318562328436b4bb9fe636d812a328408728a80860da43c73788dee04543c32a182910edc08e6d985a66dc427b09e952e570417f05f83b616f85a672c43b73719cdd05fcdb2696416b5da97f616f9805003c17e0058ba60cf800e29e81690e3c38e74d9cf216f9a710e3c38e17585010e3dcde1719a610cfc9c62748f3a3bd800e869416b05aa12d020c08211941df077833e6f08716742433f1c6874a6e9417731481750b5c09613140ef0b380ed07cc1f243385ae10c42d300787f20f041df73e844e6ea41db2d9830e0d0406b4af806a4d6407b01680562b4813a1f580a20f182d900ec0563c98db639c8c76015807a07684c65a1968a6309f660538b6208981de3aa8ea21fe8c4a00e42273118c7601684c20899f01077c01e0778aae0b482d606d828211441df39c801e37ca26a1eb81de29887fa00e41db36d8c760d181e101ecdb631d83460788db639c8c760d180560d283660d7807a076834601688321c59c262008dba2728c3a37c41db09b81261528cb639c8c760d1801e0768df21398aae0f441db0158de25a2833d01ec126007802e01e83de105a582076435f10a91d90d2ce7231d805609c826a5a1968a6309f660d280de362434b007a19600b807a0f780390d1ca86966433f4bb90220b8403b0aa833a2f3801e00ea2d2962a05613b433b2f38b0a2c18af224fa5aa3a842b70ad83271fca1ea81243070158ad201682be0b6861604e42db0b693590b9caf607842c7443924a1704027016805600942ab2d88b460b84123016805610d8121095c05e50987d64af41b306c94261ea940507cc1f242142330d782a9009c42a095823272287120d780250afc05a015842a04842ab0d198c909dc37609da041093cf96007843a170826a0cf42331d1871a0ed41f307c9afa1c59b0507cc74a1cc9aed05dc97a54c416305d816213141e320183e506bcb660c840f708a80f61b540d70e39f9e03541a32c38aea17d85c20dd41471348976031413f3aaa04a34b824904cc1be39f40ff10683f1038c24e1c140cf03387c21f2879e53e40cf13a95061ea94f102ac056068809e2fb826a401409f7fc8aea38882a68b9906e223408f6869a1e1639a1501bc54639840330a9801e2d58e0e398a12286498c234b8145002c3ce1a785be1729825000ca86002853a00c806e000a6b608c400301b808e027826a00080561108435000c06e078803200082be600400301b809e09a81e246c808e5a780aa03385aa7ec8001033c06e5a791b200c800a2a1800e809991e63b99225d897de25e833a4da40ab0028a86003a0266409752482990625e9369027c0322a1800e8098b9a278817a01b8a862a48272947806e078808e00c800a05e8a860389fb20c9406f2a1800e80983e200cc0322b786667fb8ade01b403300c96860aa8af62b780fd00cc00a2a1844a2bd8ade935809239891ed002c0aa00288de100a20a32282aa07c809e23b8af62b7852639c8e5e0158a86003a0261128b9a2a39686935836a00c89e502bc28240140ab033800a04c88de02b98022b7a0c2001976a5f0973e02a97fd04ce20a00240cf00282aa11280ce023826a06b88ea40140cf00282aa04f80ae00282aa3228a86003a0262a38af62b780020338df203fc52639840cf1ad85a65e580fe5d940af002840e0aa400b2a18a929558e7e03380ae2a1800e8098a8e2a48af62be81ea00287fe1fc870a000879a16b85225e5976614680ff2a6979d033c0ae2a1800e8098a8e2a48af62be80fe11d870a39f83a2148918102bcb9a2a1800e80989ee1128b9e02381e201380ae04c800a20885da05a852e033413301380ae60091b22a1800e8098af62be991e63b97de63484766489762324897a0ce846a1e5813261b42bf0bc8e8102bd556078400b015a6b602b980223b800904cc76e4d1404b39b81e9003c00e0128e6e36d404b0129119044caf22b78a6e92d404b39b800f) (ReplayFast.packedGroup 6 0x22882a1012c01a0438047069848100bd15604385660498e26007804a09a819e069836e00b8045012c01a455810e389856604985561898d5e630801a04383161e58126155804a39e4053006a715013c01a39f404b31d81fd00fc01a052402b00f8bce012804e10b818e05b8582401803a3f18029013c39a04180529628569012c01a052803e10b8bce006900605a801a401817e17b838d00fc01a0128b5a5508be239f89da006829e39f8c8200f801a39f8bce8b9801a08a900620d81ee17b808e0ed81920d49219012c01a2f3804a01383be1088aca830a53639f8ade0a49006276817d014c01a2298afa2bd850e84f404f006804a00c822a415829e0528dc210892d652a948a83787be0c0924203e404b006822a10d80a652980e60f682fa0e1804a0648bae2cc81360eba1164298f46083a211012c6368f4921e08a9221010c3b2330828500fc0360d1403b10b801a53f402b006842e0ea40270068005008d026006c0c236d802a00891161038e72119801a8828026019805a0c9816500ac026008812a39d402721380c200881ea2f3803a149804a000a6b6116801e016805620a90560fb802a1038c8a39c813e3958ac21fc87fa009856e7f7809e077a04e0a081160a589a2365865607d8fca3909c4d00ac02207a8066016802a3c2918214d81d607c402b00881ea149804a9ad806601584ce148802a10a807201482ee3629caa7528e4205d402b008803a012802a09a828227c402b00a802207a85269ad836e19582f2381403b008900607a40270168056018402336d801e00e802239d8d6604f80c1008c03a213802200a8026019805a0158e720d984c63d988c600f8af62a1804e812a3ca20c82ce3fe403f019802639c84c60d98022007805a00f8ba2200839e709871620c809606680763a9831100fc0660098e72131836600e884e008802a01688260308bce41582b6812816e03380ae04981a100ec022009806601687f21fe803e39c8366131815a013809606780c2213802a016905622980ce00ea36100fc026019805a39d807e08c84aa30040232138026019803e0d98022015835e2f4805e19282e21428eee0108079017c02600f8066015835e0d9805a05688323d9825a23182560b0806900fc022019805a39c803e022804e192a6222098232099403f39c802201680569a1925a0af957e048825a0b4823a3e98ad20c1a3c9008c066009841e44c84c60168056213823639c82e2008803e01087f20ad8e3a01782da54d96f204e80ca220834d009c026213809202680a201980c22b3a69205340a302680660098092311884e016805600a96862b3822e0288139026c056026802a213822e01980260248c465a285f102bc7f28c9a04a0ae8aea0dd409b0198026024884e015842a2304093026884e009805602b839a02c80ee10d809103bc0ae0fb80c102ccbd2179850a0c69df902bc09a2138026019805a015842a01c84f236280921c4864a741409b213805600a9686213809a0fb9005026d0562138bce00a8026019805a015a3ae026850a39d826200ba1863a8a06e02b80ce36240af098884e019834a155409b0098093019846e0164027213805602496862f3802639c809a007805a5a280de02c80ae1fc87fa40184aa0e59fde813812603ba7062d8833a0dc828226a40ef015968608b9f660ee96e902bc01e359813d024c02639c805a00a847e00887f209640270308e72026801e0098e5686498c20248d2e36883ea962880224840270099005027c05608b9421009cbce39c8066007805a3598d5e092a04a009809e1fc8405027c05a1fc84aa0998359009cd5e0078d660928ea2812809a0158bce39c806601698365a283ee1fe87f255f826602c802643fa58a3ce82ca96a81267769dd60aa81462ff409b213810d01dc06686882d60ba406f168a20a39d406736d80661fd8bce0b9a049019c84e1fd825a111406308b80ee50840370a7805639f8de6007806e01d90fa2d580360158bc634d8a72019885e06e806101dd0fa27682a501bc06e43e805601d89da18685a23a1407743e806e00d828901bc06e00d9fbe02b90f901bc056419801e2d5810a188832206f40670c8827d018c00a17b4037027807500acb6600d809a01883160d0816200a805637a8e7221380661ff87f2131867e0f297b1019c036213809a37a8b6601883164c48e1636d83a2217811e09d4063058802a02680362d98efa8c987fe1fc801a0c2a05291a8dea39c884e0198db609d805a0158f6620c806201b82ce0844163058802a02682460fe831d058c036213809a39c8dea00a81da0c38b6601680560198e164c483a22278db6132811e1ff885e0588c9a17d8235047d2ee8df40672138e728c98db61ff885e15d84c500ac09a00d8b66007805a019802a0308bce383a3468148ea21fe87f66308dea39c820236da056146810e2a484c68688159025c4c6709836616d87120ca40672138066025a69203040970268e7237a80360158b66326a52a))))) (q (q (ReplayFast.packedGroup 5 0x5a1915600080060258016021804e357801e401824a00b8ea1010c0ca39080b100bc14239b80f1005c0aa000800600a9156009822e045808e097400f0148003042802a02a9686025804e357801e0928ea281291562f38026060804203483c23f181022a48016000800a0439006044802e1bb828208b94220b781060e99769000c10a02a9686455804e3578096007824a04080163a8a04a203841206080d23f18bce010802a04b833e000800e1569e7603b402b04280aa5a180960138d5e007824a81291562f398c20118a8e0a491560098006023852600a80ae033a57d00ac10a02a9686455804e3578086630801e0018466004809607f9f660149422137802902ad15600980aa030801e814a192071804e06f80866308cc200f905602d880e06096761a540b70428e2e001840e39b837e02085a213381ae10a80b202d85a60329a2203d81c9045d6ea042e3d203041075d985ca5f140ff35780060cb8206002809a48e40fb3f1800502ddcc27238176658401b00680b503bc01a05a40e7006817d038c01a09e400b0068009037c01a0e240db00680fd033c01a09040cb006833502cc01a3a340af006846102ac01a41940a70068209028c01a188409f0068629026c01a63940970069d8d024c01a12d408f006a219022c01a5e340870068e7901fc01a6c3407b0069e9101dc01a7b5407300698ad01ac01a7b640670069b11018c01a64e405f00699e9016c01a6b5405700699c1014c01a208404b00699ad011c01a04c403b3b89b4100bc1261554023069a3022bc8415001c0c28f4801a455802212d861a276905600b803a006800601682f620b942100ec01a00d8bf2037931900bc01a014802218684b627691562b28039008c05a00691562f380560088566017801e011802e0e4801a03381260129025017c01a03881520988049011c046043404b069819e0db817a06d82b230040470068049008d156401801a4558046015802200b801e017826209c823e27389de0bf8026018a192419810e02190f613480da01640630379cba1669c69015c01a9c5804610b801a011801e455842a0158b6612e810d015c01a455826a00b804601680e200682f606c4047006802e455803602a90068cb80de038402f0068566455810e00b8046017402f15980569b6802e8fd40570069156159805645d8625015caee00780562bb915604388a20cc405f0068391012cb6612e402f00691560438316159801e00b84b20128626015c1be) (ReplayFast.packedGroup 4 0x37800e01589760188592012405701f859201e4053010801100bc02e0044043999802500fc01214c828e00bca72009401300c80a6013853200c80a600b8042013803e26f80262f18a6a29580920398bde0148c8a2e981720f581e606580ba00480be04b855a392a4ad014c29e009404301c8216022402f01580621aa819200b403f00f804201a821a01640430888216019403f015805e0878061006c9a20068015002c092026800a17b403300f801f000801e1e18041007c0c200080320078a960a9829e0258d5e0148df21eb8295014c9b229c81d22f38bee9b68ade2b98aea59d923a1059fb6812880e0e781a6094815e02440470429585010c10a046403f0428d1d00ec10a401402f042942100ac10a2b2402347c8001005c0c604296c1003c06a015897601d4007042842a039400304280aa5a1915601380960218d5e007824a3a8802a000800600385fa0f18082330855a04280aa5a180960138d5e007824a3a8800e4558002001808616885e200a900608b8116062842a010400f04280aa5a19156007808600590062338002001810e673800e2e883820bc802a370803e08b9422045856e00b81868eb823e00880d6865803a4d481c24b5402f04280aa)) (ReplayFast.packedGroup 3 0x455804e000808200380fd000c04e000800600789da27381562fb802a9b08ade01140070038006002809d001c01e00185ea07380070008036003806e0008bd600184fa02899be005801a27480da25e8012038401b000801e030802200a4007001800f00c81fa00e4007001804e2778026003804e03e8005003c04e00189da001804e3508bd6006800e33d8cf2004df6603a400f006804e2f88b522d58d05001c04e00b803e004829a0038052001840a0094007024a0261789f9a001400f004803e0038042005400f)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3021:=zl 58 0 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3127:=zl 60 0 [61,62,56,52,28] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3222:=zu 62 0 [60,58,54] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  intro h16 h56 h64 h78 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30449 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 11 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z810,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),Z810,Z810⟩,⟨(R u93 Z1498 93),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,20,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z166,(zb 62 0 (by decide)),Z166,Z166⟩,⟨Z1002,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [29,33] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2674,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2674,Z2674⟩⟩,⟨⟨Z356,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z356,Z356⟩,⟨Z1135,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1135,Z1135⟩,⟨Z2018,(zp false [3,39,51] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,21,35] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1292 93),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3359,(zp false [24,51,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 39 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1541 u29 29) u62 62),(zp false [17,29] [46] 0 1 (by decide)),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨(R u113 Z2521 113),(zp false [9,29,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z191,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z191,Z191⟩,⟨Z1031,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1031,Z1031⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,5,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z383,(zp true [7,21,26] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1154,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1154,Z1154⟩,⟨Z2056,(zp false [5,9,30] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 Z3070 64),(zp false [18,29,30] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,26,31] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1321,(zp false [3,17] [46] 0 1 (by decide)),Z1321,Z1321⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z931 u90 90),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1592,(zp false [20,29] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [21,62] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1091 u87 87),(zp true [21,26,59] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,⟨(R Z2809 u56 56),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z399,(zp true [7,26,62] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1173,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1173,Z1173⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,17,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z618,(zp true [11,41,59] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1397,(zp false [5,23] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨bk45.1.2.1.2.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 54 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z985 u87 87),(zp true [14,41,62] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1630,(zp false [23,57] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z320,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),Z320,Z320⟩,⟨Z1110,(zp true [21,41,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u102 Z1973 102),(zp false [3,23,29] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2946,(zp false [17,24,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z471,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨(R Z1227 u56 56),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2206 u110 110),(zp false [5,20,51] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u64 Z3283 64),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1424,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1424,Z1424⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z820,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨(R u93 Z1509 93),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z177,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z177,Z177⟩,⟨Z1006,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1006,Z1006⟩,⟨Z1745,(zp false [29,54] [40] 1 0 (by decide)),Z1745,Z1745⟩,⟨(R Z2679 u120 120),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z363,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z363,Z363⟩,⟨Z1140,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1140,Z1140⟩,⟨Z2026,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2026,Z2026⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,21,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1309,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1309,Z1309⟩,⟨(R u107 Z2241 107),(zp false [5,29,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3392,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u126 (R u93 Z1554 93) 126),(zp false [17,57] [40] 1 0 (by decide)),(R u126 (R u93 Z1554 93) 126),(R u126 (R u93 Z1554 93) 126)⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,39,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,19] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1038,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1038,Z1038⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z387,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z387,Z387⟩,⟨Z1158,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1158,Z1158⟩,⟨(R u102 Z2076 102),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z3099 u128 128),(zp false [20,23,24] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,31,38] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1325,(zp false [3,29] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 48 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z936,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z936,Z936⟩,⟨Z1604,(zp false [20,39] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z261,(R (R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87) u120 120),Z261,Z261⟩,⟨Z1098,(zp true [21,31,59] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1879,(zp false [3,17,29] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2827,(zp false [17,20,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z403,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z403,Z403⟩,⟨Z1204,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1204,Z1204⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,17,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 Z3220 64),(zp false [20,29,33] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1409 u92 92),(zp false [5,29] [46] 0 1 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2312 45),(zp false [6,30,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 57 2 (by decide)),Z141,Z141⟩,⟨Z990,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z990,Z990⟩,⟨(R u64 Z1638 64),(zp false [24,53] [40] 1 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2628,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨Z333,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z333,Z333⟩,⟨Z1114,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1114,Z1114⟩,⟨(R u102 Z1981 102),(zp false [3,24,39] [] 0 0 (by decide)),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2970,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z489,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1244,(zp true [31,41,47] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3320,(zp false [23,29,30] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z750,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u78 78) u90 90),Z750,Z750⟩,⟨Z1428,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1428,Z1428⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z824 u78 78),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R u93 Z1517 93) u125 125),(zp false [17,20] [46] 0 1 (by decide)),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨bk113.1.1.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z182,(zp true [11,41] [32] 0 1 (by decide)),Z182,Z182⟩,⟨Z1016,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1016,Z1016⟩,⟨Z1755,(zp false [51,53] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.2.1.2.2.2,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨Z372,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z372,Z372⟩,⟨Z1145,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1145,Z1145⟩,⟨Z2041,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2041,Z2041⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,23,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1313,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1313,Z1313⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3399,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 42 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z904,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z904,Z904⟩,⟨Z1578,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1578,Z1578⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1042,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1042,Z1042⟩,⟨Z1840,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1840,Z1840⟩,⟨(R u126 Z2769 126),(zp false [17,18,20] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z391,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z391,Z391⟩,⟨Z1162,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1162,Z1162⟩,⟨Z2082,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2082,Z2082⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [20,23,33] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z602,(zp true [11,31,59] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1333,(zp false [3,53] [40] 1 0 (by decide)),Z1333,Z1333⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z958,(zp true [14,31,41] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u93 Z1611 93),(zp false [20,57] [40] 1 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk49.2.1.1.2.1,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨(R u102 Z283 102),(R (R (R (zp true [25,55] [16] 0 0 (by decide)) u56 56) u90 90) u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1102,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1102,Z1102⟩,⟨Z1886,(zp false [3,18,53] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [17,23,29] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1212,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1212,Z1212⟩,⟨Z2177,(zp false [5,18,29] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R (R Z3258 u125 125) u128 128),(zp false [20,29,54] [] 0 0 (by decide)),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1415,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1415,Z1415⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 59 0 (by decide)),Z158,Z158⟩,⟨Z994,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z994,Z994⟩,⟨Z1653,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1653,Z1653⟩,⟨Z2652,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1125,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),Z1125,Z1125⟩,⟨(R (R u102 Z1990 102) u110 110),(zp false [3,29,30] [] 0 0 (by decide)),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u126 Z2978 126),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3325,(zp false [23,29,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z767,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z767,Z767⟩,⟨Z1432,(zp false [9,53] [46] 0 1 (by decide)),Z1432,Z1432⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z828,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z828,Z828⟩,⟨Z1531,(zp false [17,24] [46] 0 1 (by decide)),Z1531,Z1531⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z187,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z187,Z187⟩,⟨Z1022,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1022,Z1022⟩,⟨(R u102 Z1774 102),(zp false [3,5,20] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zp true [7,19,35] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1150,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1150,Z1150⟩,⟨Z2047,(zp false [5,9,23] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z3056,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3056,Z3056⟩⟩,⟨⟨Z565,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z565,Z565⟩,⟨Z1317,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1317,Z1317⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3434,(zp false [29,33,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z921,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z921,Z921⟩,⟨Z1582,(zp false [20,23] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1067 u29 29),(zp true [21,26,31] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1849,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1849,Z1849⟩,⟨Z2787,(zp false [17,18,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z395,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z395,Z395⟩,⟨Z1166,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1166,Z1166⟩,⟨(R u102 Z2090 102),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u126 Z3202 126),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1365,(zp false [5,17] [46] 0 1 (by decide)),Z1365,Z1365⟩,⟨bk45.1.2.2.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z971,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z971,Z971⟩,⟨Z1625,(zp false [23,29] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),Z300,Z300⟩,⟨Z1106,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1106,Z1106⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp false [3,20,30] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨bk49.2.2.2.1.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1222,(zp true [26,47,59] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨(R Z2202 u110 110),(zp false [5,20,29] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3263 u125 125),(zp false [23,24,57] [] 0 0 (by decide)),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1419,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1419,Z1419⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z162,(m.conC 0 (by decide)),Z162,Z162⟩,⟨Z998,(zp true [19,26,31] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2663,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩⟩,⟨⟨(R Z351 u87 87),(zp true [41,62] [16] 1 0 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1131,(R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1131,Z1131⟩,⟨(R (R u102 Z1995 102) u110 110),(zp false [3,29,54] [] 0 0 (by decide)),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R Z2996 u90 90),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z512,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z512,Z512⟩,⟨(R Z1275 u29 29),(zp true [31,59,62] [] 0 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,24,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3339,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z775,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u90 90),Z775,Z775⟩,⟨(R u93 Z1493 93),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2486 u128 128),(zp false [9,20,24] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z811,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R u93 Z1500 93),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u49 Z2505 49),(zp false [9,20,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z167,(m.conC 6 (by decide)),Z167,Z167⟩,⟨Z1003,(zp true [19,31,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [29,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2675 u120 120),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z357,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),Z357,Z357⟩,⟨Z1137,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1137,Z1137⟩,⟨Z2020,(zp false [3,39,53] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z3021,(zp false [17,30,53] [] 0 0 (by decide)),Z3021,Z3021⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,21,41] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1293 93),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3372,(zp false [24,53,57] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1545 u62 62),(zp false [17,51] [46] 0 1 (by decide)),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨Z2522,(zp false [9,29,57] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z192,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Z192,Z192⟩,⟨Z1034,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1034,Z1034⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2731 u125 125),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z384,(zp true [7,21,31] [] 0 0 (by decide)),Z384,Z384⟩,⟨Z1155,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1155,Z1155⟩,⟨Z2058,(zp false [5,9,53] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z3076,(zp false [18,29,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,26,35] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1322,(zp false [3,20] [40] 1 0 (by decide)),Z1322,Z1322⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z932,(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z932,Z932⟩,⟨(R u93 Z1599 93),(zp false [20,29] [46] 0 1 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z247,(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),Z247,Z247⟩,⟨Z1095,(zp true [21,26,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1862,(zp false [3,17,20] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2810 u56 56),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z400,(zp true [7,31,38] [] 0 0 (by decide)),Z400,Z400⟩,⟨Z1201,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,17,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,41,62] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1400,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1400,Z1400⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 9 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z986,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z986,Z986⟩,⟨(R u64 Z1632 64),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z321,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z321,Z321⟩,⟨Z1111,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1111,Z1111⟩,⟨(R u102 Z1975 102),(zp false [3,23,30] [] 0 0 (by decide)),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2949,(zp false [17,24,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z472,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1238,(zp true [31,35,59] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨bk43.1.2.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1425,(zp false [9,17] [40] 1 0 (by decide)),Z1425,Z1425⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,17,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z821,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z821,Z821⟩,⟨(R (R u93 Z1514 93) u125 125),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,23,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z178,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z178,Z178⟩,⟨Z1007,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1007,Z1007⟩,⟨Z1746,(zp false [29,54] [46] 0 1 (by decide)),Z1746,Z1746⟩,⟨(R Z2680 u120 120),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z365,(zp true [7,11,62] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1142,(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1142,Z1142⟩,⟨Z2032,(zp false [5,6,20] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,21,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1310,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1310,Z1310⟩,⟨Z2242,(zp false [5,29,51] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3393,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u126 Z1560 126),(zp false [17,57] [46] 0 1 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk49.1.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1039 u92 92),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,(zp false [3,9,39] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R (R Z2757 u38 38) u56 56),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z388,(zp true [7,21,59] [] 0 0 (by decide)),Z388,Z388⟩,⟨Z1159,(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1159,Z1159⟩,⟨(R u102 Z2077 102),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z592,(zp true [11,31,41] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1326,(zp false [3,29] [46] 0 1 (by decide)),Z1326,Z1326⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z941,(zp true [14,26,59] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1605,(zp false [20,51] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z270 u38 38),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1099,(zp true [21,31,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1882,(zp false [3,17,53] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2830,(zp false [17,20,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z404,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z404,Z404⟩,⟨Z1206,(zp true [26,31,59] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2155,(zp false [5,17,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3222,(zp false [20,29,39] [] 0 0 (by decide)),Z3222,Z3222⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1410 u92 92),(zp false [5,33] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.2.1.1.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 57 3 (by decide)),Z146,Z146⟩,⟨Z991,(zp true [14,59,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u64 Z1640 64),(zp false [24,53] [46] 0 1 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2648,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨Z335,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z335,Z335⟩,⟨Z1115,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1115,Z1115⟩,⟨(R u102 Z1982 102),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2972 u62 62),(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z500,(zp true [11,14,31] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R Z1248 u87 87),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3321,(zp false [23,29,33] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z752,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨Z1429,(zp false [9,29] [40] 1 0 (by decide)),Z1429,Z1429⟩,⟨Z2435,(zp false [9,17,29] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 35 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z825 u78 78),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R u93 Z1518 93) u125 125),(zp false [17,23] [40] 1 0 (by decide)),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z184,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z184,Z184⟩,⟨Z1018,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1756 u38 38),(zp false [53,57] [40] 1 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zp true [7,14,31] [] 0 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1146,(R (R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1146,Z1146⟩,⟨Z2043,(zp false [5,9,17] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1314,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1314,Z1314⟩,⟨bk43.2.1.2.1.1,(zp false [6,9,20] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3405,(zp false [29,30,39] [] 0 0 (by decide)),Z3405,Z3405⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 42 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z905,(zp true [14,21,38] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1579,(zp false [18,29] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1063 u29 29),(R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1841,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1841,Z1841⟩,⟨(R u126 (R u102 Z2777 102) 126),(zp false [17,18,23] [] 0 0 (by decide)),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z392,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z392,Z392⟩,⟨Z1163,(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1163,Z1163⟩,⟨Z2084,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [20,23,51] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z606,(zp true [11,31,62] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1360,(zp false [5,9] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.2.1.1.1,(zp false [6,20,23] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z959,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z959,Z959⟩,⟨(R u93 Z1614 93),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u90 90) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1103,(zp true [21,35,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1887,(zp false [3,20,23] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [17,23,30] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1213,(zp true [26,41,59] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2178,(zp false [5,20,23] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R (R Z3260 u125 125) u128 128),(zp false [20,30,53] [] 0 0 (by decide)),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z688,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1416,(zp false [6,17] [46] 0 1 (by decide)),Z1416,Z1416⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 59 1 (by decide)),Z159,Z159⟩,⟨Z995,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z995,Z995⟩,⟨Z1654,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1654,Z1654⟩,⟨(R Z2653 u56 56),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z348,(zp true [41,47] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1126,(R (R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u87 87) u90 90) u120 120),Z1126,Z1126⟩,⟨(R (R u102 Z1991 102) u110 110),(zp false [3,29,33] [] 0 0 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u126 Z2983 126),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [11,19,26] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1252 u87 87) u120 120),(zp true [31,47,59] [] 0 0 (by decide)),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,23,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3326,(zp false [23,29,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z772,(R (R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u87 87) u120 120),Z772,Z772⟩,⟨Z1434,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1434,Z1434⟩,⟨(R Z2483 u110 110),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R Z2483 u110 110),(R Z2483 u110 110)⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z829 u78 78),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1533,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1533,Z1533⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z188,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z188,Z188⟩,⟨Z1025,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1025,Z1025⟩,⟨Z1781,(zp false [3,5,23] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z380,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z380,Z380⟩,⟨Z1151,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1151,Z1151⟩,⟨Z2048,(zp false [5,9,24] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u64 Z3063 64),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z573,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z573,Z573⟩,⟨Z1318,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z1318,Z1318⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3436,(zp false [29,33,54] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z922,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z922,Z922⟩,⟨Z1589,(zp false [20,23] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1068 u29 29),(zp true [21,26,38] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1850,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1850,Z1850⟩,⟨Z2803,(zp false [17,18,53] [] 0 0 (by decide)),Z2803,Z2803⟩⟩,⟨⟨Z396,(zp true [7,26,47] [] 0 0 (by decide)),Z396,Z396⟩,⟨Z1167,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),Z1167,Z1167⟩,⟨Z2093,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,⟨(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(zp false [20,24,29] [] 0 0 (by decide)),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1383,(zp false [5,20] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk45.2.1.1.1.1,(zp false [6,23,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z982,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z982,Z982⟩,⟨Z1626,(zp false [23,33] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z308,(zp true [26,31] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1107,(zp true [21,38,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp false [3,20,39] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u78 78) u90 90),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1223 u56 56),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2203 u110 110),(zp false [5,20,30] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u64 Z3270 64),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1420,(zp false [6,29] [40] 1 0 (by decide)),Z1420,Z1420⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 60 1 (by decide)),Z163,Z163⟩,⟨Z999,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z999,Z999⟩,⟨(R (R Z1674 u92 92) u128 128),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2664,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z352 u87 87),(zp true [41,62] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1132,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1132,Z1132⟩,⟨Z1996,(zp false [3,30,39] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2999,(zp false [17,29,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1276 u29 29),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,24,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3351,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z776,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z776,Z776⟩,⟨(R u93 Z1494 93),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 33 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z812,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨(R u93 Z1503 93),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk113.1.1.1.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z172,(zb 63 0 (by decide)),Z172,Z172⟩,⟨Z1004,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1004,Z1004⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [29,51] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2676 u120 120),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z359,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z359,Z359⟩,⟨Z1138,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1138,Z1138⟩,⟨Z2021,(zp false [3,39,54] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,39,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,21,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1304 u90 90),(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3378,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u93 Z1547 93),(zp false [17,53] [46] 0 1 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,30,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z193,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),Z193,Z193⟩,⟨(R Z1036 u92 92),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2734,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨Z385,(zp true [7,21,35] [] 0 0 (by decide)),Z385,Z385⟩,⟨Z1156,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1156,Z1156⟩,⟨Z2067,(zp false [5,9,57] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z3080,(zp false [18,29,51] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z589,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z589,Z589⟩,⟨Z1323,(zp false [3,23] [46] 0 1 (by decide)),Z1323,Z1323⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 10 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z933 u90 90),(zp true [14,26,31] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1601 93),(zp false [20,30] [40] 1 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z249,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),Z249,Z249⟩,⟨Z1096,(zp true [21,31,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1863,(zp false [3,17,24] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2811 u56 56),(zp false [17,20,30] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z401,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z401,Z401⟩,⟨Z1202,(zp true [26,31,41] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3211,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1401,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1401,Z1401⟩,⟨bk45.1.2.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 57 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z988 u87 87),(zp true [14,47,62] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u64 Z1634 64),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z328,(zp true [26,62] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1112,(zp true [21,47,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u102 Z1976 102),(zp false [3,23,39] [] 0 0 (by decide)),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2962,(zp false [17,24,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z475,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z475,Z475⟩,⟨Z1239,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1239,Z1239⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,20,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3317,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1426,(zp false [9,20] [40] 1 0 (by decide)),Z1426,Z1426⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z822,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z822,Z822⟩,⟨(R (R u93 Z1515 93) u125 125),(zp false [17,18] [46] 0 1 (by decide)),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z179,(zp true [11,14] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1008,(zp true [19,41,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1752 u38 38),(zp false [29,57] [40] 1 0 (by decide)),(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨Z2681,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z366,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z366,Z366⟩,⟨Z1143,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1143,Z1143⟩,⟨Z2035,(zp false [5,6,23] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1311,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1311,Z1311⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3394,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z883,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z883,Z883⟩,⟨Z1572,(zp false [18,20] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zp true [14,26] [16] 1 0 (by decide)),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨(R Z1040 u92 92),(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1837,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1837,Z1837⟩,⟨(R (R Z2759 u38 38) u62 62),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z389,(zp true [7,21,62] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1160,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1160,Z1160⟩,⟨(R u102 Z2079 102),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [20,23,29] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z593,(zp true [11,31,47] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1327,(zp false [3,39] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,17,24] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 51 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z954,(zp true [14,31,35] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1608,(zp false [20,53] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z272 u38 38),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1100,(zp true [21,35,38] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1884,(zp false [3,18,29] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2834 u120 120),(zp false [17,23,24] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z405,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z405,Z405⟩,⟨Z1207,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1207,Z1207⟩,⟨Z2175,(zp false [5,17,53] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3237,(zp false [20,29,51] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1411 u92 92),(zp false [5,54] [46] 0 1 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 58 1 (by decide)),Z152,Z152⟩,⟨Z992,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z992,Z992⟩,⟨(R u64 Z1643 64),(zp false [24,57] [40] 1 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2650 u56 56),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z341,(zp true [31,62] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1122,(zp true [21,59,62] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R u102 Z1985 102),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u126 Z2973 126),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1249 u87 87) u120 120),(zp true [31,41,59] [] 0 0 (by decide)),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2225 43),(zp false [5,23,30] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3322,(zp false [23,29,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z758,(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z758,Z758⟩,⟨Z1430,(zp false [9,30] [40] 1 0 (by decide)),Z1430,Z1430⟩,⟨(R Z2457 u16 16),(zp false [9,17,30] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z826 u78 78),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1519,(zp false [17,23] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.2.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z185,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),Z185,Z185⟩,⟨Z1019,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1019,Z1019⟩,⟨(R u102 Z1768 102),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zp true [7,14,47] [] 0 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1147,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z1147,Z1147⟩,⟨Z2044,(zp false [5,9,18] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,23,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1315,(zp true [41,59,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,9,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3432,(zp false [29,30,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z906,(zp true [14,21,47] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1580,(zp false [18,29] [46] 0 1 (by decide)),Z1580,Z1580⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1064 u29 29),(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1844,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1844,Z1844⟩,⟨(R u126 Z2778 126),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z393,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z393,Z393⟩,⟨Z1164,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1164,Z1164⟩,⟨(R u102 Z2086 102),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨bk45.2.2.2.2.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z609,(zp true [11,35,41] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1361,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1361,Z1361⟩,⟨bk45.1.2.2.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 53 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z960,(zp true [14,31,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1617,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z1617,Z1617⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R (zp true [25,55] [32] 0 0 (by decide)) u56 56) u90 90) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1104,(zp true [21,38,41] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1888,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z1888,Z1888⟩,⟨(R (R Z2838 u87 87) u120 120),(zp false [17,23,51] [] 0 0 (by decide)),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z429,(zp true [7,59,62] [] 0 0 (by decide)),Z429,Z429⟩,⟨Z1215,(zp true [26,41,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2179,(zp false [5,20,24] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨(R (R Z3261 u125 125) u128 128),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1417,(zp false [6,20] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 8 (by decide)),Z160,Z160⟩,⟨Z996,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z996,Z996⟩,⟨Z1659,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1659,Z1659⟩,⟨(R Z2654 u56 56),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1127,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1127,Z1127⟩,⟨(R (R u102 Z1993 102) u110 110),(zp false [3,29,39] [] 0 0 (by decide)),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u126 Z2984 126),(zp false [17,29,30] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1253 u120 120),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨bk107.2.1.1.1.1,(zp false [5,23,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3327,(zp false [23,30,53] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z773,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z773,Z773⟩,⟨Z1437,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1437,Z1437⟩,⟨(R (R Z2484 u110 110) u128 128),(zp false [9,18,54] [] 0 0 (by decide)),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1536,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1536,Z1536⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z189,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z189,Z189⟩,⟨Z1027,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1027,Z1027⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z381,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z381,Z381⟩,⟨Z1152,(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1152,Z1152⟩,⟨Z2049,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2049,Z2049⟩,⟨(R u64 Z3065 64),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z579,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z579,Z579⟩,⟨Z1319,(zp false [3,6] [46] 0 1 (by decide)),Z1319,Z1319⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3439,(zp false [29,39,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 47 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z925,(R (R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z925,Z925⟩,⟨Z1590,(zp false [20,24] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u93 Z1076 93),(zp true [21,26,47] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1853,Z1853⟩,⟨Z2806,(zp false [17,20,23] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨Z397,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z397,Z397⟩,⟨Z1169,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1169,Z1169⟩,⟨(R Z2100 u120 120),(zp false [5,17,18] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(zp false [20,24,53] [] 0 0 (by decide)),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [11,41,47] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1384,(zp false [5,20] [46] 0 1 (by decide)),Z1384,Z1384⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 54 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z983 u87 87),(zp true [14,41,47] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1627,(zp false [23,51] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z309,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),Z309,Z309⟩,⟨Z1108,(zp true [21,41,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp false [3,20,54] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1224 u56 56),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z2204 u110 110),(zp false [5,20,33] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u64 Z3271 64),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1422,(zp false [6,29] [46] 0 1 (by decide)),Z1422,Z1422⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z164,(m.conC 1 (by decide)),Z164,Z164⟩,⟨Z1000,(zp true [19,26,59] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2669,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z353,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z353,Z353⟩,⟨Z1133,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1133,Z1133⟩,⟨Z2006,(zp false [3,30,54] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,21,26] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1278,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1278,Z1278⟩,⟨bk107.1.2.2.1.1,(zp false [5,24,57] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3353,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z808,(R (R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u90 90) u120 120),Z808,Z808⟩,⟨(R u93 Z1495 93),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 33 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z813,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z813,Z813⟩,⟨(R u93 Z1506 93),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z176,(zp true [7,31] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1005,(zp true [19,35,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1731,(zp false [29,53] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨(R Z2677 u120 120),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z360,(zp true [7,11,21] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1139,(R (R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1139,Z1139⟩,⟨Z2025,(zp false [3,39,57] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,51,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1308,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1308,Z1308⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,29,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3385,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,(zb 41 2 (by decide)),Z35,Z35⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u126 (R u93 Z1549 93) 126),(zp false [17,54] [46] 0 1 (by decide)),(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨bk49.1.2.2.1.1,(zp false [9,39,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z194,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨(R Z1037 u92 92),(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z386,(zp true [7,21,47] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1157,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1157,Z1157⟩,⟨(R (R Z2072 u38 38) u56 56),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨Z3092,(zp false [18,29,54] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,26,59] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1324,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1324,Z1324⟩,⟨bk107.2.1.2.1.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z934 u90 90),(zp true [14,26,47] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 Z1602 93),(zp false [20,33] [40] 1 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z258,(R (R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87) u120 120),Z258,Z258⟩,⟨Z1097,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1097,Z1097⟩,⟨Z1876,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1876,Z1876⟩,⟨(R Z2812 u56 56),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z402,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z402,Z402⟩,⟨Z1203,(zp true [26,31,47] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,17,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3218 64),(zp false [20,29,30] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1403,(zp false [5,29] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 57 1 (by decide)),Z139,Z139⟩,⟨Z989,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z989,Z989⟩,⟨Z1636,(zp false [24,29] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨Z2626,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨Z331,(zp true [31,41] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1113,(zp true [21,47,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R u102 Z1979 102),(zp false [3,23,54] [] 0 0 (by decide)),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R Z2968 u62 62),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z478,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1241,(zp true [31,38,59] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨bk43.2.1.1.1.1,(zp false [5,23,24] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3318,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1427,(zp false [9,23] [40] 1 0 (by decide)),Z1427,Z1427⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,17,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 35 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z823,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z823,Z823⟩,⟨(R (R u93 Z1516 93) u125 125),(zp false [17,20] [40] 1 0 (by decide)),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,23,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z181,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),Z181,Z181⟩,⟨Z1009,(zp true [19,41,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R Z1754 u38 38),(zp false [33,53] [40] 1 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z369,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z369,Z369⟩,⟨Z1144,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1144,Z1144⟩,⟨Z2038,(zp false [5,6,29] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1312,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1312,Z1312⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3395,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z894,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1577,(zp false [18,23] [46] 0 1 (by decide)),Z1577,Z1577⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1041 u92 92),(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1838,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1838,Z1838⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z390,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z390,Z390⟩,⟨Z1161,(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1161,Z1161⟩,⟨Z2080,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2080,Z2080⟩,⟨(R Z3102 u92 92),(zp false [20,23,30] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z596,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z596,Z596⟩,⟨Z1330,(zp false [3,39] [46] 0 1 (by decide)),Z1330,Z1330⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 51 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z957,(zp true [14,31,38] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u93 Z1610 93),(zp false [20,54] [40] 1 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u102 Z277 102),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1101,(zp true [21,35,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1885,(zp false [3,18,39] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z406,(zp true [7,47,59] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1209,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1209,Z1209⟩,⟨Z2176,(zp false [5,17,57] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3255,(zp false [20,29,53] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,(zp false [5,57] [40] 1 0 (by decide)),Z1414,Z1414⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z156,(m.conC 2 (by decide)),Z156,Z156⟩,⟨Z993,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨(R Z1646 u16 16),(zp false [24,57] [46] 0 1 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2651 u56 56),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z344,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z344,Z344⟩,⟨Z1124,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),Z1124,Z1124⟩,⟨(R u102 Z1988 102),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2975,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,14,59] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1250 u87 87) u120 120),(zp true [31,41,62] [] 0 0 (by decide)),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3324,(zp false [23,29,51] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z764,(R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87) u90 90),Z764,Z764⟩,⟨Z1431,(zp false [9,53] [40] 1 0 (by decide)),Z1431,Z1431⟩,⟨Z2479,(zp false [9,17,53] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z827 u78 78),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1530,(zp false [17,24] [40] 1 0 (by decide)),Z1530,Z1530⟩,⟨bk113.1.2.1.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z186,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z186,Z186⟩,⟨Z1021,(zp true [19,59,62] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R u102 Z1770 102),(zp false [3,5,17] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1149,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨Z2046,(zp false [5,9,20] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z3052,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z559,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z559,Z559⟩,⟨Z1316,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1316,Z1316⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,9,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3433,(zp false [29,33,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z907,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z907,Z907⟩,⟨Z1581,(zp false [18,53] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1065,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1065,Z1065⟩,⟨Z1847,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1847,Z1847⟩,⟨(R u126 (R u102 Z2780 102) 126),(zp false [17,18,29] [] 0 0 (by decide)),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z394,(R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z394,Z394⟩,⟨Z1165,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨(R u102 Z2088 102),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R (R Z3127 u29 29) u62 62),(zp false [20,23,57] [] 0 0 (by decide)),(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [11,35,47] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1362,(zp false [5,17] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 53 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z970,(zp true [14,31,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R Z1623 u87 87),(zp false [23,29] [40] 1 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,(zp true [21,38,47] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1889,(zp false [3,20,29] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2839 u87 87),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1218,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1218,Z1218⟩,⟨Z2201,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2201,Z2201⟩,⟨(R Z3262 u128 128),(zp false [23,24,53] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1418,(zp false [6,23] [40] 1 0 (by decide)),Z1418,Z1418⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 59 5 (by decide)),Z161,Z161⟩,⟨Z997,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z997,Z997⟩,⟨Z1665,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1665,Z1665⟩,⟨Z2662,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1128,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1128,Z1128⟩,⟨(R (R u102 Z1994 102) u110 110),(zp false [3,29,51] [] 0 0 (by decide)),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u126 Z2989 126),(zp false [17,29,33] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [11,19,41] [] 0 0 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1254,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1254,Z1254⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3328,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z774,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90),Z774,Z774⟩,⟨Z1439,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1439,Z1439⟩,⟨(R (R Z2485 u110 110) u128 128),(zp false [9,20,23] [] 0 0 (by decide)),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1540 u29 29),(zp false [17,29] [40] 1 0 (by decide)),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z190,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z190,Z190⟩,⟨Z1028,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1028,Z1028⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z382,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z382,Z382⟩,⟨Z1153,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1153,Z1153⟩,⟨Z2054,(zp false [5,9,29] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z3067,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1320,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1320,Z1320⟩,⟨bk43.2.2.1.1.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3451,(zp false [29,51,54] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z930 u90 90),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1591,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1591,Z1591⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [21,62] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u93 Z1077 93),(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1856,Z1856⟩,⟨Z2807,(zp false [17,20,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z398,(zp true [7,26,59] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1172,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1172,Z1172⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,17,20] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(zp false [20,24,57] [] 0 0 (by decide)),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1385,(zp false [5,23] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨bk45.1.2.2.1.1,(zp false [6,29,30] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z984 u87 87),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 Z1629 64),(zp false [23,53] [46] 0 1 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.1.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z310,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z310,Z310⟩,⟨Z1109,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1109,Z1109⟩,⟨(R u102 Z1972 102),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2942 u125 125),(zp false [17,24,33] [] 0 0 (by decide)),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z459,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R Z1226 u56 56),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2205,(zp false [5,20,39] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u64 Z3274 64),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z724,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1423,(zp false [6,51] [46] 0 1 (by decide)),Z1423,Z1423⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z165,(m.conC 7 (by decide)),Z165,Z165⟩,⟨Z1001,(zp true [19,31,38] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [29,30] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2670,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩,⟨⟨Z354,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z354,Z354⟩,⟨Z1134,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1134,Z1134⟩,⟨Z2017,(zp false [3,33,39] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [11,21,31] [] 0 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R Z1279 u29 29),(zp true [35,41,62] [] 0 0 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3357,(zp false [24,29,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z809,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90),Z809,Z809⟩,⟨(R u93 Z1497 93),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 31 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
