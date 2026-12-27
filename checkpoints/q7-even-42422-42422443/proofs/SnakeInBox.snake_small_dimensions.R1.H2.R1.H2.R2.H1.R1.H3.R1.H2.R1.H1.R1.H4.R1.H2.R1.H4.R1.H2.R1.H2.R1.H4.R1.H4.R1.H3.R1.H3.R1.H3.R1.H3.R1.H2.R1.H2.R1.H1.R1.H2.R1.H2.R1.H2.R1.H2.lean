import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28861 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144008872412823596) (lf 548869) (lf 548869)) (node (lf 12416524453) (lf 1035926877187260468) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758518798) (lf 1130511268542185492) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056437) (lf 7674701299961603538964) (lf 2056437) (lf 2056437))) (node (node (lf 13624254603) (lf 963872583764852794) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1080976068271767606) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 6789068428839538032652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 925793) (lf 990906277297782806) (lf 925793) (lf 925793))) (node (node (lf 98966046916740) (lf 125351037140997) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126002723126591642) (lf 9371927876426256826426) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076773038304280612) (lf 7674512145478718750734) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440955) (lf 7969849211738563002400) (lf 3440955) (lf 3440955))) (node (node (lf 4228128791) (lf 7896017206044386557996) (lf 4228128791) (lf 4228128791)) (node (lf 1035945575395639430) (lf 1008926169741606996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 990896381156114446) (lf 1958059) (lf 1958059)) (node (lf 3359083) (lf 120958627577912) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 1026919677798285317) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 8855355988668131672116) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353737) (lf 1022424878290599968) (lf 132506252353737) (lf 132506252353737)) (node (lf 958565) (lf 6493947550754970746902) (lf 958565) (lf 958565))) (node (node (lf 139279) (lf 112159112151116) (lf 139279) (lf 139279)) (node (lf 33538661720085) (lf 1144031961552699446) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853203) (lf 693631312455745548) (lf 14832853203) (lf 14832853203)) (node (lf 3178773) (lf 7010501423015074758682) (lf 3178773) (lf 3178773))) (node (node (lf 5972893719) (lf 1080981565829988357) (lf 5972893719) (lf 5972893719)) (node (lf 516155) (lf 963882476215369804) (lf 516155) (lf 516155)) (node (lf 108203214782563847118798886) (lf 6125012664882062114830) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 828752495416639524) (lf 3440973) (lf 3440973))) (node (node (lf 15100813457) (lf 1144008871808253996) (lf 15100813457) (lf 15100813457)) (node (lf 14027399365) (lf 8412724221582542372950) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 7969669061156398088212) (lf 16175177933) (lf 16175177933)) (node (lf 3449251) (lf 120959567183932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 9060335670) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 8265105214304626065460) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1044959919931719728) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 7969714098252183502870) (lf 2089207) (lf 2089207))) (node (node (lf 5436088337) (lf 1080976069681348684) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 918836584202731578) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114554583) (lf 747674507984289804) (lf 17114554583) (lf 17114554583)) (node (lf 3522847) (lf 1044919782925107226) (lf 3522847) (lf 3522847))) (node (node (lf 14564139161) (lf 1144034161180262490) (lf 14564139161) (lf 14564139161)) (node (lf 104465954111648) (lf 8486529206778466173004) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108608659657) (lf 7969714093854136991758) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408215) (lf 855775192826740774) (lf 3408215) (lf 3408215))) (node (node (lf 125906229436579) (lf 963864884029276204) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 8855464099248444571744) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 720657308266528788) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 1646727) (lf 126452897726518) (lf 1646727) (lf 1646727)) (node (lf 11142328850567661961254) (lf 9372026952319524274228) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12618104419557713690646) (lf 124809335324742) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1108019664322756792) (lf 7674638250666331865110) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10403094675) (lf 126452763508814) (lf 10403094675) (lf 10403094675)) (node (lf 1515701) (lf 963872580610719802) (lf 1515701) (lf 1515701)) (node (lf 15101272225) (lf 990896381021896716) (lf 15101272225) (lf 15101272225)) (node (lf 3260721) (lf 990883188224344096) (lf 3260721) (lf 3260721))) (node (node (lf 2214813709) (lf 1144039658604183652) (lf 2214813709) (lf 2214813709)) (node (lf 1026930679425286276) (lf 1026940568519524430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 7305703364793423233038) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 936845484885508144) (lf 3318163) (lf 3318163))) (node (node (lf 126455045701766) (lf 8855419034664868462636) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301325) (lf 1022401787338113038) (lf 121510062301325) (lf 121510062301325)) (node (lf 1085498367919587504) (lf 792714902304587796) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 94563234840581)))) (node (node (node (node (lf 1204357) (lf 837768495797583924) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 837768491972378676) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 1022405086409916438) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 7674728321559367811092) (lf 2056439) (lf 2056439))) (node (node (lf 11476885643) (lf 1008908580172857402) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 123151745400886) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 7674512144379207122956) (lf 15101272279) (lf 15101272279)) (node (lf 3416479) (lf 6125039693076896153626) (lf 3416479) (lf 3416479))) (node (node (lf 5838921751) (lf 126452897726548) (lf 5838921751) (lf 5838921751)) (node (lf 4094124085) (lf 9371954898024021098554) (lf 4094124085) (lf 4094124085)) (node (lf 134705812644005) (lf 5903633721598635327502) (lf 134705812644005) (lf 134705812644005)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935))) (node (node (lf 4228079631) (lf 8855247897879028072492) (lf 4228079631) (lf 4228079631)) (node (lf 5973286983) (lf 1144034160575987796) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 7969885230639977381902) (lf 2056363) (lf 2056363)) (node (lf 3506539) (lf 990899682509619256) (lf 3506539) (lf 3506539)))) (node (node (node (lf 303109) (lf 1035926879268028468) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 981883680853704756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823225868432) (lf 1130507971080994852) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564533) (lf 7305604289999667413014) (lf 7852564533) (lf 7852564533))) (node (node (lf 79174434898054) (lf 963882476215304197) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025196665124454420) (lf 1080983764853276726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569883) (lf 990876589812301836) (lf 14698569883) (lf 14698569883)) (node (lf 3162391) (lf 7010555466210603302938) (lf 3162391) (lf 3162391))) (node (node (lf 3825475609) (lf 1144031962157006934) (lf 3825475609) (lf 3825475609)) (node (lf 8523341879) (lf 1035940071327039564) (lf 8523341879) (lf 8523341879)) (node (lf 135805324288167) (lf 7231817309306648477710) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440975) (lf 972867685371576356) (lf 3440975) (lf 3440975))) (node (node (lf 11476967587) (lf 7896044227642150830124) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 8855464093750886432854) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 6493947549655459119124) (lf 15906480301) (lf 15906480301)) (node (lf 3391869) (lf 120960775290940) (lf 3391869) (lf 3391869)))) (node (node (node (lf 335877) (lf 117653515976709) (lf 335877) (lf 335877)) (node (lf 8707655931444491223180) (lf 8265123228703135580212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623812) (lf 124807723647036) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783959) (lf 738672806287671318) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456911) (lf 1144026464598868044) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 8412634134196832010298) (lf 34638307581975) (lf 34638307581975)) (node (lf 17047486682) (lf 792710504258076684) (lf 17047486682) (lf 17047486682)) (node (lf 3375405) (lf 7969849208440028119066) (lf 3375405) (lf 3375405))) (node (node (lf 745499) (lf 1035951068523839584) (lf 745499) (lf 745499)) (node (lf 14161584323) (lf 9372026965513663807564) (lf 14161584323) (lf 14161584323)) (node (lf 15638257833) (lf 7010501416418004992014) (lf 15638257833) (lf 15638257833)) (node (lf 3539287) (lf 7231979452087373643814) (lf 3539287) (lf 3539287))) (node (node (lf 6641602578041397330052) (lf 1080958476085739564) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386436) (lf 9372026976508780085344) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584161841) (lf 990879888884105236) (lf 7584161841) (lf 7584161841)) (lf 9060335621))) (node (node (node (lf 1646725) (lf 131950455947318) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 981886979388424246) (lf 1450033) (lf 1450033)) (node (lf 14564384967) (lf 124809335472216) (lf 14564384967) (lf 14564384967)) (node (lf 2056411) (lf 7674674279463350894614) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 131950455947342) (lf 12013723795) (lf 12013723795)) (node (lf 1515673) (lf 1035930175722389562) (lf 1515673) (lf 1515673)) (node (lf 123709890896033) (lf 7969885229540465754124) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 8560081971703559094304) (lf 3424565) (lf 3424565))) (node (node (lf 4093861901) (lf 1080990363466727526) (lf 4093861901) (lf 4093861901)) (node (lf 56630687899719) (lf 1026943867054456910) (lf 56630687899719) (lf 56630687899719)) (node (lf 811083) (lf 828740400788733966) (lf 811083) (lf 811083)) (node (lf 3424613) (lf 7305766433879904206896) (lf 3424613) (lf 3424613))) (node (node (lf 7046766631) (lf 9371954890327439704108) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 1130512367651176462) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 8560081965106489327636) (lf 974965) (lf 974965)) (lf 963864884028997637)))) (node (node (node (node (lf 1204359) (lf 98961684070405) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 8264979113515059462196) (lf 3959791659) (lf 3959791659)) (node (lf 101553901283135817486237712) (lf 1022405086678351898) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056419) (lf 990900779605344276) (lf 2056419) (lf 2056419))) (node (node (lf 3020038157) (lf 1035930177802911802) (lf 3020038157) (lf 3020038157)) (node (lf 837768498751226002) (lf 119852807913526) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272265) (lf 5903633720499123699724) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 139646903238740) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 8855473085556978401338) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041039229092) (lf 7010438366023221690382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260741) (lf 990910676015448096) (lf 3260741) (lf 3260741))) (node (node (lf 1288063580436119566) (lf 94563234922540) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 7047028805) (lf 1144037459110920276) (lf 7047028805) (lf 7047028805)) (node (lf 925805) (lf 990910674807488526) (lf 925805) (lf 925805)) (node (lf 3482023) (lf 882809985133166652) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1351813) (lf 1144013269854748677) (lf 1351813) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 1144013269854961716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1728595) (lf 1022424878693253158) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 6125039690877872898070) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973581) (lf 981896877879017548) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 1080987063388209206) (lf 134702591025317) (lf 134702591025317)) (node (lf 123160135155916) (lf 720652910220017676) (lf 123160135155916) (lf 123160135155916)) (node (lf 3391773) (lf 828746997858500634) (lf 3391773) (lf 3391773))) (node (node (lf 10805780631) (lf 1026940570868416602) (lf 10805780631) (lf 10805780631)) (node (lf 17047216314) (lf 8265105227498765598796) (lf 17047216314) (lf 17047216314)) (node (lf 9076870068535266394278) (lf 990876589946519566) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 990906278237306916) (lf 3178833) (lf 3178833))) (node (node (lf 8338730055520019054755) (lf 8486340038001930223660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 8412724223781565628506) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 7674539170375017906196) (lf 8523735143) (lf 8523735143)) (node (lf 3506557) (lf 990906280384790596) (lf 3506557) (lf 3506557)))) (node (node (node (lf 335897) (lf 119855827861558) (lf 335897) (lf 335897)) (node (lf 3288686631) (lf 8412724202890844700724) (lf 3288686631) (lf 3288686631)) (node (lf 12544308436063486509076) (lf 138003205521468) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577667257) (lf 7010510428015306260502) (lf 16577667257) (lf 16577667257))) (node (node (lf 14026940557) (lf 117656670355534) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 102260219166778) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288977) (lf 990888684440387596) (lf 6510288977) (lf 6510288977)) (node (lf 3506477) (lf 7969930273233320935450) (lf 3506477) (lf 3506477))) (node (node (lf 120409073868939) (lf 1144037459580928096) (lf 120409073868939) (lf 120409073868939)) (node (lf 55531042054213) (lf 125351037141070) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241481) (lf 7010510423617259749390) (lf 15638241481) (lf 15638241481)) (node (lf 3293529) (lf 7674728331454972461094) (lf 3293529) (lf 3293529))) (node (node (lf 8412526040113757855876) (lf 1026915279752036396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124496039062568972) (lf 1022398488668962828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192074449) (lf 7010501419716539875348) (lf 132507192074449) (lf 132507192074449)) (lf 810742499852582956))) (node (node (node (lf 1384601) (lf 918836587491065914) (lf 1384601) (lf 1384601)) (node (lf 132503030833321) (lf 1080966172666970166) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134423) (lf 7010402336126691033100) (lf 14430134423) (lf 14430134423)) (node (lf 2089087) (lf 936831191234347030) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 117653516222469) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455803985946) (lf 8265105217603160948794) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 843875) (lf 8560226075896518934540) (lf 843875) (lf 843875)) (node (lf 3473719) (lf 855771894291857440) (lf 3473719) (lf 3473719))) (node (node (lf 4093812749) (lf 1144046255204073477) (lf 4093812749) (lf 4093812749)) (node (lf 98531217785703672605851654) (lf 1080989262411497550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 855761998687207438) (lf 1958125) (lf 1958125)) (node (lf 3408231) (lf 7969876242132420296752) (lf 3408231) (lf 3408231))) (node (node (lf 3825606697) (lf 9372026947921477763116) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 1022399588717477908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 990893083023835156) (lf 974947) (lf 974947)) (lf 1008900883591462956)))) (node (node (node (node (lf 1335435) (lf 981883680853491717) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 9371783757939645825076) (lf 11611234467) (lf 11611234467)) (node (lf 132505178579145) (lf 124809334964250) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859763) (lf 990910675210141716) (lf 1859763) (lf 1859763))) (node (node (lf 918813498284261508) (lf 1144016568389681157) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834773) (lf 1008923970718318646) (lf 33538661834773) (lf 33538661834773)) (node (lf 190221619183642) (lf 5903651734897633214476) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227913) (lf 7969714100451206758426) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 1008923973335646294) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 963882476215320652) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7969669057857863204878) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 6789194542823244169252) (lf 3227975) (lf 3227975))) (node (node (lf 270361) (lf 1008900880973873196) (lf 270361) (lf 270361)) (node (lf 13490512069) (lf 1080990361923141716) (lf 13490512069) (lf 13490512069)) (node (lf 893005) (lf 6124994653782087483412) (lf 893005) (lf 893005)) (node (lf 3473779) (lf 1044939574134423612) (lf 3473779) (lf 3473779)))) (node (node (node (lf 319495) (lf 112159112134710) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1035926877187506228) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 1022424879364341808) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 7010483406417541988374) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 1026932874152804428) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319124) (lf 1144039658134208566) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15034196172) (lf 990879888347234316) (lf 15034196172) (lf 15034196172)) (node (lf 3408159) (lf 891797393312808986) (lf 3408159) (lf 3408159))) (node (node (lf 12416393365) (lf 1080983766396960858) (lf 12416393365) (lf 12416393365)) (node (lf 12416589985) (lf 9371909871923351961676) (lf 12416589985) (lf 12416589985)) (node (lf 62129454243941) (lf 7010483402019495477262) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391829) (lf 828753594928267302) (lf 3391829) (lf 3391829))) (node (node (lf 88253503491431971867082756) (lf 7896125292435443646508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 9371972930014716657754) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 6051252713483388846100) (lf 1040495) (lf 1040495)) (lf 3408255))) (node (node (node (lf 1106053) (lf 125353251864630) (lf 1106053) (lf 1106053)) (node (lf 4228210727) (lf 8855464075059188760628) (lf 4228210727) (lf 4228210727)) (node (lf 48934106488855) (lf 1130512370872401982) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 7969741119849947774998) (lf 15638143161) (lf 15638143161))) (node (node (lf 1204243) (lf 123154362794062) (lf 1204243) (lf 1204243)) (node (lf 1405154423445192728) (lf 1026922976333381690) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101305049) (lf 855760899175579660) (lf 15101305049) (lf 15101305049)) (node (lf 3440943) (lf 1044956070164627482) (lf 3440943) (lf 3440943))) (node (node (lf 119859250946186) (lf 1035953267681312868) (lf 119859250946186) (lf 119859250946186)) (node (lf 97926681115943860034904068) (lf 981902372551442510) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8855486620552901755048) (lf 7969741115451901263886) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440987) (lf 8560118009296671146032) (lf 3440987) (lf 3440987))) (node (node (lf 6912663591) (lf 8412679162496524402732) (lf 6912663591) (lf 6912663591)) (node (lf 112713566560397) (lf 1022424876948422668) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856689) (lf 7231871355800711905300) (lf 132507057856689) (lf 132507057856689)) (lf 94567060127788))) (node (node (node (lf 1812062219) (lf 102260219002885) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 963882476215304246) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 5903624713299868942348) (lf 1777753) (lf 1777753)) (node (lf 17114718399) (lf 990896381692985366) (lf 17114718399) (lf 17114718399))) (node (node (lf 83418980840614172431630340) (lf 119855827861588) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 8265123232001670463546) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 5903624714399380570126) (lf 1859747) (lf 1859747)) (node (lf 3277113) (lf 120957016965152) (lf 3277113) (lf 3277113))) (node (node (lf 2214813719) (lf 810742494550982700) (lf 2214813719) (lf 2214813719)) (node (lf 963880284776317062) (lf 1144046255204073550) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941675) (lf 1044913185855340558) (lf 1941675) (lf 1941675)) (node (lf 3539303) (lf 990910677089189936) (lf 3539303) (lf 3539303))) (node (node (lf 11879653543) (lf 963869282075590708) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 137998641889300) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 936830091722719252) (lf 811059) (lf 811059)) (lf 1035922481355735084))))) (node (node (node (node (node (lf 548899) (lf 98964972421172) (lf 548899) (lf 548899)) (node (lf 15637749925) (lf 1080962874132054068) (lf 15637749925) (lf 15637749925)) (node (lf 12322920480632667160590) (lf 1022425976996937748) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007267) (lf 7969849205141493235732) (lf 2007267) (lf 2007267))) (node (node (lf 10403045515) (lf 963872583899070522) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1144026463994478646) (lf 3959857203) (lf 3959857203)) (node (lf 12691760790363645214744) (lf 666609714691473420) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 211114689167456) (lf 8560226081394077073430) (lf 211114689167456) (lf 211114689167456))) (node (node (lf 98966248267908) (lf 125353251864660) (lf 98966248267908) (lf 98966248267908)) (node (lf 9224227823600260169882) (lf 8412724206189379584058) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076771388835266596) (lf 990873291411587086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 990896382364074016) (lf 3473723) (lf 3473723))) (node (node (lf 4228128783) (lf 8043591158634331406380) (lf 4228128783) (lf 4228128783)) (node (lf 1646665) (lf 1026940568519524436) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 8560145012202737745934) (lf 1859787) (lf 1859787)) (node (lf 3391851) (lf 7674701319752812838968) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 1026919680013271092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 9371864822732938641460) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132506252353681) (lf 124809335013408) (lf 132506252353681) (lf 132506252353681)) (node (lf 958549) (lf 693636810013884438) (lf 958549) (lf 958549))) (node (node (lf 5301739535) (lf 112159246368844) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337380) (lf 1008926169741606966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853195) (lf 7010456379322219577356) (lf 14832853195) (lf 14832853195)) (node (lf 3195157) (lf 747682204565684250) (lf 3195157) (lf 3195157))) (node (node (lf 2214797333) (lf 1080981567239487574) (lf 2214797333) (lf 2214797333)) (node (lf 8523341883) (lf 981896874993287244) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 6493947546356924235790) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457357) (lf 7010591500505180471332) (lf 3457357) (lf 3457357))) (node (node (lf 123156108083344) (lf 7527109346167288709164) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270277) (lf 8486511197877514797142) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 990874391325884436) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 972891874627551292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 5637586949) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 8486466143189543338036) (lf 130303739076749) (lf 130303739076749)) (node (lf 981902380672499858) (lf 138001057808440) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023655) (lf 990879889018322966) (lf 2023655) (lf 2023655))) (node (node (lf 5436219409) (lf 1080976069815566412) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 7896125300132025040954) (lf 34638441930775) (lf 34638441930775)) (node (lf 139653010899158) (lf 7010510422517748121612) (lf 139653010899158) (lf 139653010899158)) (node (lf 3195173) (lf 7231979445490303877146) (lf 3195173) (lf 3195173))) (node (node (lf 7969822190145161576596) (lf 1026943869269082208) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12349472928) (lf 8855464088253328293964) (lf 12349472928) (lf 12349472928)) (node (lf 16175145191) (lf 990879888481452046) (lf 16175145191) (lf 16175145191)) (node (lf 3424599) (lf 882796790993616934) (lf 3424599) (lf 3424599))) (node (node (lf 99517413531813) (lf 981879282807193644) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921925) (lf 9371972933313251541088) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654084813030) (lf 7010483405318030360596) (lf 139654084813030) (lf 139654084813030)) (lf 3244417))) (node (node (node (lf 1187973) (lf 131948911968261) (lf 1187973) (lf 1187973)) (node (lf 11142328850567661961230) (lf 918836583665713206) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 12618104419007622332438) (lf 124809335406672) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135255501242552) (lf 990888685111476246) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12013707411) (lf 126452897726542) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 981886979388637242) (lf 12416622761) (lf 12416622761)) (node (lf 15101206689) (lf 7674728317161321299980) (lf 15101206689) (lf 15101206689)) (node (lf 3309873) (lf 792721499374354464) (lf 3309873) (lf 3309873))) (node (node (lf 4093911067) (lf 1144039658738401380) (lf 4093911067) (lf 4093911067)) (node (lf 1026932878448541828) (lf 1035947767908483150) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909411) (lf 7674638246268285353998) (lf 909411) (lf 909411)) (node (lf 3514795) (lf 972874282441343024) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 9371927868729675431980) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1022405085873045518) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085498367919390896) (lf 7010555462912068419604) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 94566926106668)))) (node (node (node (node (lf 1335429) (lf 918833288956182580) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 837768492375031860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62128917192783) (lf 137998776107030) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 990899680093700116) (lf 2023651) (lf 2023651))) (node (node (lf 13624369291) (lf 1026922976333217797) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 125351037091894) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 7969660049559096819724) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 6493974574551758274586) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546404981246148614) (lf 131950321729620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124077) (lf 8486529196882861523002) (lf 4094124077) (lf 4094124077)) (node (lf 128108474179749) (lf 6124994650483552600078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 990900780410650656) (lf 3547567) (lf 3547567))) (node (node (lf 4228046863) (lf 9371756731943835041836) (lf 4228046863) (lf 4228046863)) (node (lf 7047028807) (lf 1026943867054456916) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 990900779202691086) (lf 1663147) (lf 1663147)) (node (lf 3539307) (lf 7969930289725995352120) (lf 3539307) (lf 3539307)))) (node (node (node (lf 565253) (lf 1035926879402246196) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 1008905279020580916) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080987069898653840) (lf 1130511269615927332) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7852433461) (lf 7674539171474529533974) (lf 7852433461) (lf 7852433461))) (node (node (lf 9664848006) (lf 963882479369502796) (lf 9664848006) (lf 9664848006)) (node (lf 101716973740197) (lf 1144034160575987766) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698504347) (lf 6125039685380314759180) (lf 14698504347) (lf 14698504347)) (node (lf 3211543) (lf 7674638252865355120666) (lf 3211543) (lf 3211543))) (node (node (lf 5972959257) (lf 1008926172358901850) (lf 5972959257) (lf 5972959257)) (node (lf 8523341879) (lf 1080976068271833164) (lf 8523341879) (lf 8523341879)) (node (lf 128108608413863) (lf 7305604285601620901902) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457359) (lf 120957285400612) (lf 3457359) (lf 3457359))) (node (node (lf 12013838499) (lf 8043618180232095678508) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 9371972927815693402198) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 6789095454835348815892) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 127558113624124) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598021) (lf 117656670355510) (lf 598021) (lf 598021)) (node (lf 1062946280693907596) (lf 8486484157588052852788) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623764) (lf 138001863180348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781975) (lf 990882088041611286) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940559) (lf 5637783557) (lf 14026940559) (lf 14026940559)) (node (lf 65424633159703) (lf 8486421110491804434490) (lf 65424633159703) (lf 65424633159703)) (node (lf 17047486678) (lf 7010555458514021908492) (lf 17047486678) (lf 17047486678)) (node (lf 3391789) (lf 990896381961420826) (lf 3391789) (lf 3391789))) (node (node (lf 6107389979) (lf 1035951068658057312) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 117653516222542) (lf 13624729795) (lf 13624729795)) (node (lf 16175145189) (lf 7674584203072756809742) (lf 16175145189) (lf 16175145189)) (node (lf 3211609) (lf 7674701309857208188966) (lf 3211609) (lf 3211609))) (node (node (lf 8412490009117514285188) (lf 1144008871808450604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12248998395249496195084) (lf 9371981942711529554020) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129454063665) (lf 8560009907512451268628) (lf 62129454063665) (lf 62129454063665)) (lf 117656804573189))) (node (node (node (lf 1253521) (lf 139646432886789) (lf 1253521) (lf 1253521)) (node (lf 7583703085) (lf 1008908577555300406) (lf 7583703085) (lf 7583703085)) (node (lf 16577667287) (lf 5682236762817187397644) (lf 16577667287) (lf 16577667287)) (node (lf 2056379) (lf 7969822184643240591382) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 139646433083397) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1080966172667183162) (lf 1531963) (lf 1531963)) (node (lf 123709622460577) (lf 990900779068473356) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522869) (lf 828750296393383968) (lf 3522869) (lf 3522869))) (node (node (lf 2214764557) (lf 1144040757645852677) (lf 2214764557) (lf 2214764557)) (node (lf 56630687883331) (lf 1035951066443415630) (lf 56630687883331) (lf 56630687883331)) (node (lf 811051) (lf 7305739393590442262542) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 7674701315354766327856) (lf 3457381) (lf 3457381))) (node (node (lf 3288670245) (lf 8486529189186280128556) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 124809334865934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 828743699323617300) (lf 958563) (lf 958563)) (lf 963864887183458348)))) (node (node (node (node (lf 1335431) (lf 98964972666932) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 8412553066105004310580) (lf 352291) (lf 352291)) (node (lf 101553901350691461298454544) (lf 124804905009178) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056403) (lf 7969930269934786052116) (lf 2056403) (lf 2056403))) (node (node (lf 5167751181) (lf 1035930177937129530) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 123151745450038) (lf 1482805) (lf 1482805)) (node (lf 15101272217) (lf 675616913946230796) (lf 15101272217) (lf 15101272217)) (node (lf 3383707) (lf 7231844337501482516506) (lf 3383707) (lf 3383707))) (node (node (lf 963853893275631750) (lf 139646433132551) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 9371981919621785370682) (lf 4094074925) (lf 4094074925)) (node (lf 8707908163813707907236) (lf 7231799294908138962958) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342661) (lf 1044956070567280672) (lf 3342661) (lf 3342661))) (node (node (lf 1288063580436086798) (lf 94563637575724) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 5973352521) (lf 1035953265466703956) (lf 5973352521) (lf 5973352521)) (node (lf 893029) (lf 5682272796012252938260) (lf 893029) (lf 893029)) (node (lf 3359091) (lf 936853181466918972) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1613957) (lf 1144013270325116980) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 981883680853753908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 138003474595878) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 6493974572352735019030) (lf 2023543) (lf 2023543))) (node (node (lf 2214731791) (lf 981896878013235276) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025301) (lf 1144037459110920246) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034196186) (lf 7010483400919983849484) (lf 15034196186) (lf 15034196186)) (node (lf 3440925) (lf 7010591495007622332442) (lf 3440925) (lf 3440925))) (node (node (lf 12416393367) (lf 1035947770123173978) (lf 12416393367) (lf 12416393367)) (node (lf 12819308721) (lf 8412679180088710447180) (lf 12819308721) (lf 12819308721)) (node (lf 9076843046387410583718) (lf 6125039686479826386958) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 792724797909237798) (lf 3244369) (lf 3244369))) (node (node (lf 1351717) (lf 8855274919476792344620) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 8486511200076538052698) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 7969687075554907602964) (lf 7449927759) (lf 7449927759)) (node (lf 3539325) (lf 990906280519008326) (lf 3539325) (lf 3539325)))) (node (node (node (lf 598041) (lf 123154228576310) (lf 598041) (lf 598041)) (node (lf 4228259879) (lf 8486511179185817124916) (lf 4228259879) (lf 4228259879)) (node (lf 1761367) (lf 16846127164) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 7231871356900223533078) (lf 16443580633) (lf 16443580633))) (node (node (lf 11879587985) (lf 119852807864325) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 963872580610670650) (lf 1515577) (lf 1515577)) (node (lf 53332287299617) (lf 8560081960708442816524) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522861) (lf 990906277566218266) (lf 3522861) (lf 3522861))) (node (node (lf 102264984453258) (lf 1144037459715145824) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042086981) (lf 126450682986574) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241449) (lf 7231871352502177021966) (lf 15638241449) (lf 15638241449)) (node (lf 3342681) (lf 990906278371524646) (lf 3342681) (lf 3342681))) (node (node (lf 1368103) (lf 1035922479140995116) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 1022401787203895308) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074417) (lf 990882087907393556) (lf 132507192074417) (lf 132507192074417)) (lf 810742499986800684))) (node (node (node (lf 1646745) (lf 918836587625283642) (lf 1646745) (lf 1646745)) (node (lf 11879686289) (lf 1144016568389681206) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 7674485122781442850828) (lf 14430036119) (lf 14430036119)) (node (lf 8523800639) (lf 120956345876502) (lf 8523800639) (lf 8523800639))) (node (node (lf 1220629) (lf 117656804573268) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 8412679170193105797178) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876195) (lf 990910674673270796) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 882793492458733600) (lf 3522871) (lf 3522871))) (node (node (lf 1279055281669750804) (lf 1144046255673950320) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 98531217821732469624815622) (lf 1144039658134208590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 936826793187835918) (lf 1941731) (lf 1941731)) (node (lf 3424615) (lf 990899681972748336) (lf 3424615) (lf 3424615))) (node (node (lf 7046832169) (lf 837768490630168628) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1022401787740766228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 855765297222090772) (lf 974931) (lf 974931)) (lf 1026915281966759980)))) (node (node (node (node (lf 1597579) (lf 981883683739484212) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 918833285265195060) (lf 12550774955) (lf 12550774955)) (node (lf 132506252353741) (lf 138003474497562) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 1044956069761974292) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 1144016568860000314) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286629) (lf 1026938369496236086) (lf 33538930286629) (lf 33538930286629)) (node (lf 190221619118106) (lf 6125012663782550487052) (lf 190221619118106) (lf 190221619118106)) (node (lf 3260681) (lf 990879889286758426) (lf 3260681) (lf 3260681))) (node (node (lf 1677910037) (lf 1026938369496236037) (lf 1677910037) (lf 1677910037)) (node (lf 4228341815) (lf 1035940071326990412) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 990874390923231246) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 792723698397610020) (lf 3260743) (lf 3260743))) (node (node (lf 270353) (lf 1026915279751790636) (lf 270353) (lf 270353)) (node (lf 14027399367) (lf 1144046255204073556) (lf 14027399367) (lf 14027399367)) (node (lf 892973) (lf 6789077440436839301140) (lf 892973) (lf 892973)) (node (lf 3506547) (lf 936856480001851452) (lf 3506547) (lf 3506547)))) (node (node (node (lf 581639) (lf 112159246352438) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 1080962874132299828) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 936845486160740400) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7231844335302459260950) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 1035940071326973957) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 1080990361923141686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101288663) (lf 6125057699778824273932) (lf 15101288663) (lf 15101288663)) (node (lf 3440927) (lf 936833390257602586) (lf 3440927) (lf 3440927))) (node (node (lf 14563877013) (lf 1144034160575987717) (lf 14563877013) (lf 14563877013)) (node (lf 12752191664) (lf 8412697194487219961932) (lf 12752191664) (lf 12752191664)) (node (lf 13282160193960214593576) (lf 7231844330904412749838) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424597) (lf 7010591501604692099110) (lf 3424597) (lf 3424597))) (node (node (lf 88255274414891845003001860) (lf 8265060173910305767468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504387) (lf 8855473103149164445786) (lf 14698504387) (lf 14698504387)) (node (lf 909391) (lf 6125039689778361270292) (lf 909391) (lf 909391)) (lf 3441023))) (node (node (node (lf 1187975) (lf 125353386082358) (lf 1187975) (lf 1187975)) (node (lf 2886000655) (lf 9371972909123995729972) (lf 2886000655) (lf 2886000655)) (node (lf 12618104419557713788998) (lf 138003474792510) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 135256306680024) (lf 990883187553255446) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1543675923) (lf 125351037091845) (lf 1543675923) (lf 1543675923)) (node (lf 1405154423310975000) (lf 1035930175722340410) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101305041) (lf 936825693676208140) (lf 15101305041) (lf 15101305041)) (node (lf 3457327) (lf 6789140497428692369440) (lf 3457327) (lf 3457327))) (node (node (lf 981886983751221386) (lf 1080989262411497477) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840344261) (lf 1008923970718318670) (lf 125907840344261) (lf 125907840344261)) (node (lf 909421) (lf 990883187016384526) (lf 909421) (lf 909421)) (node (lf 3473755) (lf 855780690384879664) (lf 3473755) (lf 3473755))) (node (node (lf 92370185240710) (lf 8855401020266358947884) (lf 92370185240710) (lf 92370185240710)) (node (lf 121509793849485) (lf 1130511268005314572) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057660081) (lf 7305658332095684329492) (lf 132507057660081) (lf 132507057660081)) (lf 837764097616855084))) (node (node (node (lf 9597722763) (lf 102263507550266) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 1008918473160097846) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348821) (lf 6051198665889813790732) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443678910) (lf 8560145016600784257046) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 810731505810817156) (lf 123151745449989) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078634) (lf 8412697184591615311930) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 6124985643284297842702) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 1044923081459990560) (lf 3309881) (lf 3309881))) (node (node (lf 2214813711) (lf 6862999537914772619308) (lf 2214813711) (lf 2214813711)) (node (lf 1035937878814244998) (lf 981902372551442516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958115) (lf 7231979438893234110478) (lf 1958115) (lf 1958115)) (node (lf 3228009) (lf 1044956071641022512) (lf 3228009) (lf 3228009))) (node (node (lf 12416524455) (lf 981883680853508148) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 855765299705135124) (lf 43435743043599) (lf 43435743043599)) (node (lf 679987) (lf 972858889278554132) (lf 679987) (lf 679987)) (lf 1080958477495304236))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98965106638900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1144013269854765108) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 124809334915092) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 990896381558767636) (lf 2007251) (lf 2007251))) (node (node (lf 11476787339) (lf 981886982408585274) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 5637783606) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 7010429357724455305228) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 990910675344359446) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 126450682986501) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 8486511182484352008250) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 8559955861018387841038) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506491) (lf 8560145022098342395936) (lf 3506491) (lf 3506491))) (node (node (lf 1812127759) (lf 8264952087519248678956) (lf 1812127759) (lf 1812127759)) (node (lf 4899528773) (lf 1035947767908483156) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 7674728318260832927758) (lf 1859755) (lf 1859755)) (node (lf 3441003) (lf 7969849224932702535736) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106501) (lf 1026919680147488820) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 98961684283444) (lf 1417261) (lf 1417261)) (node (lf 1080987069898653896) (lf 138003474546720) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958517) (lf 7010456384819777716246) (lf 958517) (lf 958517))) (node (node (lf 647183) (lf 112155823800325) (lf 647183) (lf 647183)) (node (lf 93091568025198314593337364) (lf 1026940568519524406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853147) (lf 7674539165976971395084) (lf 14832853147) (lf 14832853147)) (node (lf 3277077) (lf 7010510430214329516058) (lf 3277077) (lf 3277077))) (node (node (lf 3825410069) (lf 1080981567373705302) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 1008918473160163404) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 693632411967373326) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 990893084097576996) (lf 3490125) (lf 3490125))) (node (node (lf 2617548835) (lf 837764093925867564) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 8855446079352376918102) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 5903651739295679725588) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 120960238354492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 139269) (lf 8926167094) (lf 139269) (lf 139269)) (node (lf 792728653582860428) (lf 8855401024664405458996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 124807320944700) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023639) (lf 8560009908611962896406) (lf 2023639) (lf 2023639))) (node (node (lf 9731956877) (lf 1144026463994478597) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 8043699252721969889338) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034171606) (lf 7231871351402665394188) (lf 15034171606) (lf 15034171606)) (node (lf 3260709) (lf 7305766421785276301338) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9371972922318135263308) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404873) (lf 8560009904213916385294) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473751) (lf 936839987327369254) (lf 3473751) (lf 3473751))) (node (node (lf 125905692598437) (lf 1026915279751987244) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 8855473106447699329120) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7674566191972782178324) (lf 1974385) (lf 1974385)) (lf 3277185))) (node (node (node (lf 1253509) (lf 131950321729590) (lf 1253509) (lf 1253509)) (node (lf 11142328850567661928462) (lf 102259816349750) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14564384979) (lf 1044959922079203408) (lf 14564384979) (lf 14564384979)) (node (lf 134155989614776) (lf 8560081966206000955414) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14161191059) (lf 131948912164869) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 1008908577555513402) (lf 12416622745) (lf 12416622745)) (node (lf 123709890961617) (lf 990899679556829196) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375413) (lf 7674638256163890004000) (lf 3375413) (lf 3375413))) (node (node (lf 1812111373) (lf 1080990361923141637) (lf 1812111373) (lf 1812111373)) (node (lf 1026932878649892996) (lf 1080983764853276750) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909387) (lf 7969786151448175050766) (lf 909387) (lf 909387)) (node (lf 3375461) (lf 120958090706992) (lf 3375461) (lf 3375461))) (node (node (lf 2751782949) (lf 8412724198492798189612) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 137998239236110) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367650955440) (lf 7674638249566820237332) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 94563637493765)))) (node (node (node (node (lf 1597573) (lf 98961281417221) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7896044232040197341236) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 855766399216762902) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 8560172037099036901396) (lf 2023635) (lf 2023635))) (node (node (lf 7453250302387237781643) (lf 1026922978548154426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 131948912164918) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 990873291277369356) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 6789122479731647971354) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879251) (lf 131950455947348) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 8855464078357723643962) (lf 4094124077) (lf 4094124077)) (node (lf 134705543946405) (lf 6493929531958414721038) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178821) (lf 990906277968871456) (lf 3178821) (lf 3178821))) (node (node (lf 1288047087359016974) (lf 837764092583657516) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 5436416069) (lf 1035951066443415636) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 8560181040999756775438) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3285391) (lf 990906279579484216) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155205) (lf 1080962874132037637) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 1035926877187457076) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069898621072) (lf 137999849848870) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007269) (lf 7969687076654419230742) (lf 2007269) (lf 2007269))) (node (node (lf 9597698182) (lf 963882479503720524) (lf 9597698182) (lf 9597698182)) (node (lf 101716973740181) (lf 1026943867054456886) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224362949183415074970) (lf 6493974566855176880140) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 990888685379911706) (lf 3277079) (lf 3277079))) (node (node (lf 5973155865) (lf 1026940568519524357) (lf 5973155865) (lf 5973155865)) (node (lf 1040447) (lf 1144026463994544204) (lf 1040447) (lf 1040447)) (node (lf 135805189808295) (lf 7674539167076483022862) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490127) (lf 7674728330355460833316) (lf 3490127) (lf 3490127))) (node (node (lf 11476983971) (lf 8264979109117012951084) (lf 11476983971) (lf 11476983971)) (node (lf 8560262142083443769540) (lf 8855473100950141190230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211047) (lf 693635710502256660) (lf 7584211047) (lf 7584211047)) (node (lf 3441021) (lf 7969930293024530235454) (lf 3441021) (lf 3441021)))) (node (node (node (lf 204817) (lf 117656804573238) (lf 204817) (lf 204817)) (node (lf 1062944631225090188) (lf 8855419039062914973748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974708232082422267924) (lf 138001997414460) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577798361) (lf 6789149499130388987926) (lf 16577798361) (lf 16577798361))) (node (node (lf 10805715085) (lf 8926167118) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 8855355991966666555450) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17047437526) (lf 7674638245168773726220) (lf 17047437526) (lf 17047437526)) (node (lf 3440941) (lf 990899680496353306) (lf 3440941) (lf 3440941))) (node (node (lf 6107389979) (lf 1080987064797626464) (lf 6107389979) (lf 6107389979)) (node (lf 8338874188302428700867) (lf 119852807913550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388489) (lf 8560027918612425900046) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227993) (lf 7969849215037097885734) (lf 3227993) (lf 3227993))) (node (node (lf 8412526037914533249156) (lf 981879282807242796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827885064449117683724) (lf 9372026978707803340900) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7583965233) (lf 6493992585651732906004) (lf 7583965233) (lf 7583965233)) (lf 126452897726469))) (node (node (node (lf 1384593) (lf 139646903238710) (lf 1384593) (lf 1384593)) (node (lf 11216124826914660876304) (lf 1026922976333217846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384919) (lf 5903597691702104670220) (lf 14564384919) (lf 14564384919)) (node (lf 892989) (lf 990893083158052886) (lf 892989) (lf 892989))) (node (node (lf 12013756563) (lf 139646903238734) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455804051498) (lf 1144016568389894202) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1013430876934635680) (lf 7969930265536739541004) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408183) (lf 7674674284960909033504) (lf 3408183) (lf 3408183))) (node (node (lf 4093911061) (lf 1144040758115811430) (lf 4093911061) (lf 4093911061)) (node (lf 56630687948871) (lf 1080987063388209230) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 7674674275065304383502) (lf 614443) (lf 614443)) (node (lf 3506533) (lf 990896383437815856) (lf 3506533) (lf 3506533))) (node (node (lf 3825541157) (lf 8855464070661142249516) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 138003474399246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 7010591491709087449108) (lf 958547) (lf 958547)) (lf 981879285692973100)))) (node (node (node (node (lf 1597575) (lf 963869282075574277) (lf 1597575) (lf 1597575)) (node (lf 483371) (lf 8486340042399976734772) (lf 483371) (lf 483371)) (node (lf 101553901350691461164236816) (lf 1130507970409906202) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056371) (lf 990906277163565076) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835723) (lf 1080966174076698682) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579221) (lf 131948912214070) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008925627905540248) (lf 7010438364923710062604) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178761) (lf 7305631313796454940698) (lf 3178761) (lf 3178761))) (node (node (lf 117657945956486) (lf 139647037456468) (lf 117657945956486) (lf 117657945956486)) (node (lf 499765) (lf 9372026955618059157562) (lf 499765) (lf 499765)) (node (lf 9003056068993060733092) (lf 7305586271203111387150) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 747687702123823140) (lf 3162439) (lf 3162439))) (node (node (lf 1288063580033433614) (lf 963864884029079596) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 7047094345) (lf 1080989262411497556) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 5903633724897170210836) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 972881979022753852) (lf 3391859) (lf 3391859)))) (node (node (node (lf 122887) (lf 102263507337270) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 1008905279020630068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 124806381404208) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 6789122477532624715798) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 1008918475643289676) (lf 3288473615) (lf 3288473615)) (node (lf 828761849185206420) (lf 1035953265466703926) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123160135155916) (lf 7674566187574735667212) (lf 123160135155916) (lf 123160135155916)) (node (lf 3490077) (lf 855768595756974106) (lf 3490077) (lf 3490077))) (node (node (lf 14563877015) (lf 1080983764853276677) (lf 14563877015) (lf 14563877015)) (node (lf 12819308705) (lf 8486466156383682871372) (lf 12819308705) (lf 12819308705)) (node (lf 9076870067985174806694) (lf 6493974567954688507918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 7305703377987562766374) (lf 3260753) (lf 3260753))) (node (node (lf 55528894308389) (lf 9371783753541599313964) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980291) (lf 8855446081551400173658) (lf 13758980291) (lf 13758980291)) (node (lf 909415) (lf 990876590349172756) (lf 909415) (lf 909415)) (node (lf 3359103) (lf 990910679236673616) (lf 3359103) (lf 3359103)))) (node (node (node (lf 598057) (lf 123154362794038) (lf 598057) (lf 598057)) (node (lf 3288653839) (lf 8855446060660679245876) (lf 3288653839) (lf 3288653839)) (node (lf 48934106587207) (lf 138004279394364) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443580601) (lf 7305658333195195957270) (lf 16443580601) (lf 16443580601))) (node (node (lf 14027071633) (lf 119855693643854) (lf 14027071633) (lf 14027071633)) (node (lf 31339772813353) (lf 981886979388588090) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288929) (lf 828739301277106188) (lf 6510288929) (lf 6510288929)) (node (lf 3359023) (lf 8560226083593100328986) (lf 3359023) (lf 3359023))) (node (node (lf 119857170497674) (lf 1035953265466703877) (lf 119857170497674) (lf 119857170497674)) (node (lf 97926090784102505085681668) (lf 131948912214094) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145161) (lf 7305658328797149446158) (lf 16175145161) (lf 16175145161)) (node (lf 3359067) (lf 828759092486406192) (lf 3359067) (lf 3359067))) (node (node (lf 6912548903) (lf 1080958476085788716) (lf 6912548903) (lf 6912548903)) (node (lf 121510062301387) (lf 1022405085738827788) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507191877809) (lf 6789149498030877360148) (lf 132507191877809) (lf 132507191877809)) (lf 94561624227845))) (node (node (node (lf 1646761) (lf 102263507501114) (lf 1646761) (lf 1646761)) (node (lf 16174686381) (lf 112155421147190) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 990869992742436876) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884563640382) (lf 7674701301061115166742) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5704458261) (lf 119852807913477) (lf 5704458261) (lf 5704458261)) (node (lf 11584834533905444192282) (lf 8486466146488078221370) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892579) (lf 5534689832924518449166) (lf 1892579) (lf 1892579)) (node (lf 3178809) (lf 936836688792485920) (lf 3178809) (lf 3178809))) (node (node (lf 1279055281669750796) (lf 1144046255204073479) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 98531217821735768226848774) (lf 1080990361923141710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056429) (lf 972855590743670798) (lf 2056429) (lf 2056429)) (node (lf 3457383) (lf 990900781484392496) (lf 3457383) (lf 3457383))) (node (node (lf 7046897705) (lf 98961281433652) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 1022405086275698708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 882786895388966932) (lf 974899) (lf 974899)) (lf 1035922479140667397)))) (node (node (node (node (lf 1335443) (lf 1008905281503756340) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 918833285667848244) (lf 11611234443) (lf 11611234443)) (node (lf 123709085556881) (lf 124805307662368) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 5903651740395191353366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828891447050372) (lf 1144016568994218042) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538930286613) (lf 1035945568885194806) (lf 33538930286613) (lf 33538930286613)) (node (lf 1558295504352788506) (lf 6493947545257412608012) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 8560009910810986151962) (lf 3293449) (lf 3293449))) (node (node (lf 2214797335) (lf 1026938371710943318) (lf 2214797335) (lf 2214797335)) (node (lf 4228341815) (lf 1080976068271784012) (lf 4228341815) (lf 4228341815)) (node (lf 65427854647335) (lf 8559964868217642598414) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375437) (lf 7969786163542802956324) (lf 3375437) (lf 3375437))) (node (node (lf 794657) (lf 1035922479140749356) (lf 794657) (lf 794657)) (node (lf 14564270279) (lf 8486484176279750525014) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 675621311992741908) (lf 7315497005) (lf 7315497005)) (node (lf 3539315) (lf 972885277557686332) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1171591) (lf 5234933765) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 1144013269855010868) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1022431476434206768) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7305631311597431685142) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 1035940073407561804) (lf 5435957261) (lf 5435957261)) (node (lf 1098977826827436180) (lf 1144046255204073526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17114603739) (lf 738667308729532428) (lf 17114603739) (lf 17114603739)) (node (lf 3473695) (lf 972862187813437466) (lf 3473695) (lf 3473695))) (node (node (lf 12416458905) (lf 1144034161046044762) (lf 12416458905) (lf 12416458905)) (node (lf 12752191648) (lf 8412724216084984234060) (lf 12752191648) (lf 12752191648)) (node (lf 132506789404901) (lf 7305631307199385174030) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473749) (lf 7674674288259443916838) (lf 3473749) (lf 3473749))) (node (node (lf 99517413499043) (lf 8855355984270085161004) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698504331) (lf 9372026973210245202010) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 6493974571253223391252) (lf 16175194343) (lf 16175194343)) (lf 3473791))) (node (node (node (lf 1253511) (lf 126450682740741) (lf 1253511) (lf 1253511)) (node (lf 4228177935) (lf 8855473082258443518004) (lf 4228177935) (lf 4228177935)) (node (lf 12618104419557713788950) (lf 1130531062570352702) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 135256306679992) (lf 792716001816215574) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3422740499) (lf 125353251864654) (lf 3422740499) (lf 3422740499)) (node (lf 12416622761) (lf 1080966172667134010) (lf 12416622761) (lf 12416622761)) (node (lf 15101304993) (lf 972854491232043020) (lf 15101304993) (lf 15101304993)) (node (lf 3506479) (lf 738678303845810208) (lf 3506479) (lf 3506479))) (node (node (lf 981886983751221386) (lf 1080989263820882020) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 918844288368394372) (lf 1080981565829988430) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 792711603769704462) (lf 893027) (lf 893027)) (node (lf 3490139) (lf 882802288551755824) (lf 3490139) (lf 3490139))) (node (node (lf 1035920284480454790) (lf 8265123224305089069100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 124809334849548) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789224625) (lf 990883187419037716) (lf 132506789224625) (lf 132506789224625)) (lf 837764097751072812))) (node (node (node (lf 10403029131) (lf 102263641767994) (lf 10403029131) (lf 10403029131)) (node (lf 1080961228892078224) (lf 1026932871938015286) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106603593) (lf 6124985642184786214924) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040497) (lf 990900779739562006) (lf 1040497) (lf 1040497))) (node (node (lf 83572884127876) (lf 123151745449991) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126004372998078618) (lf 8486484160886587736122) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139018789) (lf 666610814203101198) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 7231979448788838760480) (lf 3359035) (lf 3359035))) (node (node (lf 4228128795) (lf 7527082324569524437036) (lf 4228128795) (lf 4228128795)) (node (lf 8486466154191170060422) (lf 1008923970718318676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 7674701296663068655630) (lf 2056431) (lf 2056431)) (node (lf 3260777) (lf 855785088431390776) (lf 3260777) (lf 3260777))) (node (node (lf 15637749927) (lf 1008905279020384308) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551622) (lf 1130507970007253012) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13651122103079349665842) (lf 120956211658772) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1144008871808172037))))) (node (node (node (node (node (lf 1138821) (lf 837768495663366196) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 7527109350565335220276) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 1022401787874983958) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 7305793440084505690132) (lf 2007219) (lf 2007219))) (node (node (lf 13624270987) (lf 1008908580038639674) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 119852807864374) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210304249880) (lf 7305577262904345001996) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 1044956069896192022) (lf 3195139) (lf 3195139))) (node (node (lf 5838675991) (lf 126452763508820) (lf 5838675991) (lf 5838675991)) (node (lf 4094124085) (lf 8855446063959214129210) (lf 4094124085) (lf 4094124085)) (node (lf 134705812644037) (lf 5682272792713718054926) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522875) (lf 990899680899006496) (lf 3522875) (lf 3522875))) (node (node (lf 4228079639) (lf 8486313016404165951532) (lf 4228079639) (lf 4228079639)) (node (lf 5436416071) (lf 1080983764853276756) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 7674737325460087685134) (lf 2056395) (lf 2056395)) (node (lf 3457387) (lf 990896383974686776) (lf 3457387) (lf 3457387)))) (node (node (node (lf 172037) (lf 1035926877187244037) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 963869282075787316) (lf 33538393350181) (lf 33538393350181)) (node (lf 1008921229187940496) (lf 137999715631140) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852564565) (lf 7231817313704694988822) (lf 7852564565) (lf 7852564565))) (node (node (lf 79174434898054) (lf 112159112200268) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568007182266614972436) (lf 1035947767908483126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439131) (lf 7969687071156861091852) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326229) (lf 792718200839471130) (lf 3326229) (lf 3326229))) (node (node (lf 5972893717) (lf 1144031961552699397) (lf 5972893717) (lf 5972893717)) (node (lf 516151) (lf 1026932871938080844) (lf 516151) (lf 516151)) (node (lf 131407277777063) (lf 7010456380421731205134) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408207) (lf 855774093315112996) (lf 3408207) (lf 3408207))) (node (node (lf 11208532131) (lf 837764094328520748) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 9371954913417183887446) (lf 14564335817) (lf 14564335817)) (node (lf 15906676909) (lf 6125012668180596998164) (lf 15906676909) (lf 15906676909)) (node (lf 3375485) (lf 1044949469739221052) (lf 3375485) (lf 3375485)))) (node (node (node (lf 204805) (lf 9060384822) (lf 204805) (lf 204805)) (node (lf 1062946280693907620) (lf 9371909858729212428340) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 138001460478012) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 6789140491931134230550) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715087) (lf 1144026464464650316) (lf 10805715087) (lf 10805715087)) (node (lf 30239992635415) (lf 8265060181606887161914) (lf 30239992635415) (lf 30239992635415)) (node (lf 139653010899158) (lf 990883186882166796) (lf 139653010899158) (lf 139653010899158)) (node (lf 3309861) (lf 7674701303260138422298) (lf 3309861) (lf 3309861))) (node (node (lf 483355) (lf 1035951066443415557) (lf 483355) (lf 483355)) (node (lf 13356277955) (lf 9371981929517390020684) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 738668408241160206) (lf 15638257865) (lf 15638257865)) (node (lf 3490135) (lf 120957419618342) (lf 3490135) (lf 3490135))) (node (node (lf 125906229502117) (lf 1035922479140945964) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 9371981940512506298464) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 7969714097152671875092) (lf 7584161873) (lf 7584161873)) (lf 9060139013))) (node (node (node (lf 1384581) (lf 131948911968263) (lf 1384581) (lf 1384581)) (node (lf 11142328850567259275278) (lf 102260219002934) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 119311441748119) (lf 1130531063778312272) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 828744798835245078) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 131950321729614) (lf 10403111059) (lf 10403111059)) (node (lf 1515689) (lf 1026922976333430842) (lf 1515689) (lf 1515689)) (node (lf 123709890961569) (lf 7674737324360576057356) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391797) (lf 990888685782564896) (lf 3391797) (lf 3391797))) (node (node (lf 4093861909) (lf 1080990363332509798) (lf 4093861909) (lf 4093861909)) (node (lf 1630279) (lf 1144034160575987790) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 990888684574605326) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 1044931877553012784) (lf 3391845) (lf 3391845))) (node (node (lf 3825541159) (lf 8855446056262632734764) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 1022424877082640398) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085497268139327664) (lf 990888684977258516) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 94566926155820)))) (node (node (node (node (lf 1138823) (lf 98964972617780) (lf 1138823) (lf 1138823)) (node (lf 368683) (lf 8043618184630142189620) (lf 368683) (lf 368683)) (node (lf 101553310987325458780586000) (lf 1022424877619511318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 7674737328758622568468) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 1026922978682372154) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 139646433083446) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 5682272791614206427148) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 720660606801412122) (lf 3514795) (lf 3514795))) (node (node (lf 83573018345606) (lf 139646433132549) (lf 83573018345606) (lf 83573018345606)) (node (lf 499771) (lf 9371972912422530613306) (lf 499771) (lf 499771)) (node (lf 9003074085041039229124) (lf 675618013457858574) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 8560226086891635212320) (lf 3195205) (lf 3195205))) (node (node (lf 1288063580436119574) (lf 918828887084285996) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 5973286981) (lf 1080987063388209236) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 8560226076996030562318) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 990910677626060856) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1220741) (lf 1080962875541815348) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 1080962874132250676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8855446076609772716176) (lf 1130507971215212582) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007221) (lf 990876590483390486) (lf 2007221) (lf 2007221))) (node (node (lf 1187857) (lf 981896874993221637) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 1035951066443415606) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890977997) (lf 6789122472035066576908) (lf 123709890977997) (lf 123709890977997)) (node (lf 3375389) (lf 8560081968405024210970) (lf 3375389) (lf 3375389))) (node (node (lf 10268893333) (lf 1026940570734198874) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 8043744298613848326220) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 7969687072256372719630) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539279) (lf 8560172045895129923620) (lf 3539279) (lf 3539279))) (node (node (lf 12013854883) (lf 8412553061706957799468) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 9372026971011221946454) (lf 5302231115) (lf 5302231115)) (node (lf 925807) (lf 7010456383720266088468) (lf 925807) (lf 925807)) (node (lf 3473789) (lf 990900782826569796) (lf 3473789) (lf 3473789)))) (node (node (node (lf 335889) (lf 119852807667717) (lf 335889) (lf 335889)) (node (lf 1062946280693858444) (lf 9371927873127721943092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 138002668585020) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577798329) (lf 747680005542428694) (lf 16577798329) (lf 16577798329))) (node (node (lf 11879456909) (lf 9060384846) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 9371864826031473524794) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 7969786150348663422988) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 990900780007997466) (lf 3457325) (lf 3457325))) (node (node (lf 120409073868947) (lf 1080987064931844192) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 123151745450062) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 747675607495917582) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277145) (lf 990896382766727206) (lf 3277145) (lf 3277145))) (node (node (lf 8412526040113556504708) (lf 1008900880974118956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531386380) (lf 9372026979807314968678) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 111225344864161882050265136) (lf 738671706776043540) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 139647037456389))) (node (node (node (lf 1646737) (lf 139647037456438) (lf 1646737) (lf 1646737)) (node (lf 11879686313) (lf 1035930175722176566) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 6124958620587021942796) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790460) (lf 855766396733718550) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14161240211) (lf 139647037456462) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051482) (lf 8043744288718243676218) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 827491) (lf 990906276626694156) (lf 827491) (lf 827491)) (node (lf 3424567) (lf 7969822190140798730272) (lf 3424567) (lf 3424567))) (node (node (lf 4093911053) (lf 1144040758250029158) (lf 4093911053) (lf 4093911053)) (node (lf 98530627489893313900199942) (lf 1144037459110920270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164704931299370) (lf 990893082621181966) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3359079) (lf 7674728336952530599984) (lf 3359079) (lf 3359079))) (node (node (lf 7046766629) (lf 9371972904725949218860) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 1130531059349127182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 7969822183543728963604) (lf 958515) (lf 958515)) (lf 1008900883457245228)))) (node (node (node (node (lf 1204363) (lf 963869285229969460) (lf 1204363) (lf 1204363)) (node (lf 352267) (lf 8855274923874838855732) (lf 352267) (lf 352267)) (node (lf 123709085556937) (lf 1022424877887946778) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 8560226080294565445652) (lf 1859795) (lf 1859795))) (node (node (lf 774698310208405636) (lf 1080966174210916410) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834789) (lf 981902372551442486) (lf 33538661834789) (lf 33538661834789)) (node (lf 190221619183690) (lf 990874390789013516) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211529) (lf 7674566195271317061658) (lf 3211529) (lf 3211529))) (node (node (lf 117657878806662) (lf 981902372551442437) (lf 117657878806662) (lf 117657878806662)) (node (lf 499757) (lf 112155823816780) (lf 499757) (lf 499757)) (node (lf 9003074083391570215076) (lf 7674521152677973508110) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 7010510435711887654948) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 981879282806997036) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 1144039658134208596) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 6051207677487115059220) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 120959030247484) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 102263641554998) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1026919677798547508) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 138000520937520) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 720658407778156566) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 1008918473160097799) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476296319140) (lf 1080989262411497526) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832845004) (lf 7969714092754625363980) (lf 14832845004) (lf 14832845004)) (node (lf 3522845) (lf 882790193923850266) (lf 3522845) (lf 3522845))) (node (node (lf 10805780629) (lf 1080983766262743130) (lf 10805780629) (lf 10805780629)) (node (lf 12819243169) (lf 8855401037858544992332) (lf 12819243169) (lf 12819243169)) (node (lf 1908841) (lf 720654009731645454) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 990888686185218086) (lf 3375445) (lf 3375445))) (node (node (lf 55528894341157) (lf 918828887621337132) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 8855464095949909688410) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 8559982885914686996500) (lf 8523735119) (lf 8523735119)) (node (lf 3383707) (lf 1044956073788506192) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 125351036895237) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4228259855) (lf 9371954894725486215220) (lf 4228259855) (lf 4228259855)) (node (lf 65426915254343) (lf 1022424880303865918) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443449529) (lf 7674593214670058078230) (lf 16443449529) (lf 16443449529))) (node (node (lf 14027202705) (lf 123154228576334) (lf 14027202705) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 1008908577555464250) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510223393) (lf 990893082486964236) (lf 6510223393) (lf 6510223393)) (node (lf 3408175) (lf 990910675612794906) (lf 3408175) (lf 3408175))) (node (node (lf 119859250946194) (lf 1035953267547095140) (lf 119859250946194) (lf 119859250946194)) (node (lf 97926681115941660810297348) (lf 139646433132622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145129) (lf 7674593210272011567118) (lf 16175145129) (lf 16175145129)) (node (lf 3391835) (lf 990893084902883376) (lf 3391835) (lf 3391835))) (node (node (lf 56628540153895) (lf 1144008871808499756) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 124803965485068) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 7010510426915794632724) (lf 132507057856721) (lf 132507057856721)) (lf 94566925910060))) (node (node (node (lf 7379454317793767374980) (lf 102263641718842) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030833297) (lf 112155823800374) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 5682263784414951669772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783935) (lf 7969849206241004863510) (lf 17114783935) (lf 17114783935))) (node (node (lf 5704687637) (lf 119855693643860) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276699) (lf 8855401027962940342330) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 5682263785514463297550) (lf 1859779) (lf 1859779)) (node (lf 3211577) (lf 972865486348320800) (lf 3211577) (lf 3211577))) (node (node (lf 1279055281267048460) (lf 1144046255808168048) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 127008023060679) (lf 1144040757645852750) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941707) (lf 120955809005582) (lf 1941707) (lf 1941707)) (node (lf 3506535) (lf 990906279042613296) (lf 3506535) (lf 3506535))) (node (node (lf 11342766245) (lf 98961684086836) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139655) (lf 124804502355988) (lf 44535523139655) (lf 44535523139655)) (node (lf 811091) (lf 891794094777925652) (lf 811091) (lf 811091)) (lf 1035922481221517356)))) (node (node (node (node (lf 1597587) (lf 1008905281637974068) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 7896125296833490157620) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579089) (lf 137999447195680) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007157) (lf 6125012669280108625942) (lf 2007157) (lf 2007157))) (node (node (lf 918828891648401540) (lf 112155421147141) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 1080981565829988406) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558295504352788506) (lf 6789095450437302304780) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 738675005310926874) (lf 3326217) (lf 3326217))) (node (node (lf 3825410071) (lf 1035945570965700694) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 1144026463994495052) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 5903651735997144842254) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391821) (lf 990888686051000356) (lf 3391821) (lf 3391821))) (node (node (lf 15100813465) (lf 1080958476085542956) (lf 15100813465) (lf 15100813465)) (node (lf 15638012103) (lf 8855419057754612645974) (lf 15638012103) (lf 15638012103)) (node (lf 16175177957) (lf 7010438369321756573716) (lf 16175177957) (lf 16175177957)) (node (lf 3252619) (lf 120959432949820) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 8926117942) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 8043744285419708792884) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 124809335144496) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7674566193072293806102) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 1035940073541779532) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296204436) (lf 918836583800078394) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 17114603735) (lf 7969732107153134878732) (lf 17114603735) (lf 17114603735)) (node (lf 3490079) (lf 120956614311962) (lf 3490079) (lf 3490079))) (node (node (lf 14563942553) (lf 1144034160575987719) (lf 14563942553) (lf 14563942553)) (node (lf 12752126112) (lf 9371954907919625748556) (lf 12752126112) (lf 12752126112)) (node (lf 15638257893) (lf 7674566188674247294990) (lf 15638257893) (lf 15638257893)) (node (lf 3490133) (lf 990893084231794726) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565667) (lf 9371864818334892130348) (lf 125905692565667) (lf 125905692565667)) (node (lf 981896882577490058) (lf 8486529217773582450784) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114734831) (lf 6789122476433113088020) (lf 17114734831) (lf 17114734831)) (lf 3506559))) (node (node (node (lf 1384583) (lf 126452763508790) (lf 1384583) (lf 1384583)) (node (lf 11142112670088564097038) (lf 9371981916323250487348) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 103367511405016791359471638) (lf 124809335308356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135256306548920) (lf 7010555464011580047382) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10134659219) (lf 126450682937349) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 1144016568389845050) (lf 12416622745) (lf 12416622745)) (node (lf 15101272273) (lf 120955674787852) (lf 15101272273) (lf 15101272273)) (node (lf 3522863) (lf 747685503100567584) (lf 3522863) (lf 3522863))) (node (node (lf 2214813717) (lf 1144039658134208517) (lf 2214813717) (lf 2214813717)) (node (lf 8412634141899923931268) (lf 1008926169741606990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 7010555459613533536270) (lf 893003) (lf 893003)) (node (lf 3539291) (lf 891809487940714544) (lf 3539291) (lf 3539291))) (node (node (lf 126455112851590) (lf 8412697176895033917484) (lf 126455112851590) (lf 126455112851590)) (node (lf 114912724033677) (lf 1022399588314824718) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919587536) (lf 6789194534027151147028) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 918828890909671468))) (node (node (node (lf 11476770955) (lf 963872580610506757) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1035940071326974006) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 6493920523659648335884) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040481) (lf 7969930271034297679894) (lf 1040481) (lf 1040481))) (node (node (lf 810731505810817156) (lf 123154362794068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998013082) (lf 8855419042361449857082) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 107598678076773038304280644) (lf 7010429358823966933006) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391803) (lf 7674701306558673305632) (lf 3391803) (lf 3391803))) (node (node (lf 2214780943) (lf 810742496161595436) (lf 2214780943) (lf 2214780943)) (node (lf 1035945575462789254) (lf 1080981565829988436) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958091) (lf 7969849201842958352398) (lf 1958091) (lf 1958091)) (node (lf 3309929) (lf 972878680487854136) (lf 3309929) (lf 3309929))) (node (node (lf 11879653541) (lf 1026919677798301748) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551566) (lf 1022424877485293588) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023669) (lf 1044916484390223892) (lf 2023669) (lf 2023669)) (lf 1144008872278605868))))))
set_option maxRecDepth 524288 in
private def p28861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c42a585e10bbe143c32e8511040a035c019807700262fe610282e104ea0722412cc55185a146c62644b1942615f42588825040a155c2f04a138c1215f430085550bbe25161d3865a904b12c452889450cce19ac41290d904f60ccc8668323188d209613d8824928b12c452885890afa19ac2f185e10a8619644a2882501a2092c170830f21c2284a412c2e1104a3fec4468309104520964478309104925166288945202630b45fc895903b2216a5fccc511ff640e40198bf91896111c48149458cce0354211833f183e251426a8bc298a7035403b44b1a1ba294430086090cba155c2aa865f0962199c13d90cd0cfe436c26c8c52896329442be85e30962065c1a150dd94a21804304865d0aae1554187857d0cd6223c44690d900ee178c06a834294a305042a58a5082831824300865b02821972528c57d21ba178c17486090c02197c249813f027609d433386150c020ae4528806500e219ac0e890df0612438618989ae94a3296c33f8a50a1bf185430082b91886307c5fc8c4f184e135c14f8a50a1bb0ba430486010cba197c2ee8b69827e0d0a258c6010c1219742aa85570cbe19a45b480d50846107c2588c24928b19fc4a24b698cce433433f84df21b524be498892f00ed251618c86690cd62c0c4a18945176201dc20f8b69167a0ecc2cc814d2011436e4a1894500ed4366447888d2191435e7e686eca1ab121c34dc0570d361d3a867d0cf0d31434e20a90d18e9a433e3cf8732a19b25844b18076a197050403b41598cd219ac0abc159002e055a864c27b04f201da863c11f025a1172862c2f1218a127a83cc28f051a41e2862c7070e161d7a860d0c10802134426b84612187064c3a187a10d754306394872b0f421e443a186bd08c213540c950bf8cce191c2e0867aa14318fc85050bd8f421d0a3d4c7a90cf542ee3b1872ca173050410290b781ae01da85ac70b0e0d42ce37890b18f221dd282ec56f20ba1c0a82cc31f20b142be14290ad863a0bb2855cfeb0f4d42a60a6849aa14f41cc2c6506589e24192852c0c90151428e2c186170959428608482d0a13f0db428f50819c0a05b4781507b874a01da3c1c7570f0642027ddc66b08820c047dd828d051e41ea84ec69b00ad1106335858b043e0884220509b8f061eac39350998ea21bee3b086faa12f052424c5095886e1172849c5a10bbd1ea630782fa8f0f1e1c2b746898d121ea23aac7b70ea942462dc8ff8a11f19ac11081510601423603780730345422e0738116a11311ec22e508783b23d3a842c4f10a45420e0fe81f70a211e063aa87812103125c2fb856e8d271a4c3c0856e8ebb19bc2b787a70f6e1e02347c68f0eb941fe3d58756a0f70ef483d507d8116053c83dc3bb004541e61dc83b5004510ae2158756a0ef007c0aa5075a0de1eea839c4f709f2008a391c7910e451bfe2d490308dbf13cc2d390308d1b13c42b787830d121ee433a43fb89e21bfc38186890d1a1b5c3b8878704ce148c1fd856e8d231a4436f50718a421b6636c906f8f421dca836c21504c141ae107826b04c141a62c08571048d419e2c0857d05f53f167e2856ea0cb0db429150638eea1e443a250618cea412c130505f8ade1d6c82ec7910f0d416e13a8246a0b30a14176505784ce15b41ff5055842a0a1417a5053826a043a828c43308b50f3e1e787550f6e1c72827c7550f6e1e9a826c7910db5412e36d87910f79044605680ab002e01ac08850498082076a823c2d900ae1be434dc78d0d3541161a3837a857f00c40fb81a703990ad615a8607057d410e02081f903b5410607280e30c3940fe14382faa07b00bc3178102a077138c2f1446b88ca11ac30e5039805e04e403b5033808640ca81bd0310b1a19a40ae503583f207dc123503386960de2818c66b04361632817c04103f601da07dc0e101f540b60a9815505f240ae255858ca053038409c80faa04f0e6c216502580860e7c03b50238a7e0732787c5c90b9a3c3a810c4f50cce191c30e501f81c20abc07d501d812e026480dc5a9048d025e0168096a0331eac3b846c38f4a1b0a809c041202540560fb9014a02f0cd419c8f5aa02b01040d381dca02707740058076a02301040fc81de8e2b1e8c38a500f882e01da806c2f5032a402e37f87ab0d714026801849b05de1d542f790078d2640163d3866ea0071bf438286930d1e1e9c3ae8499093617b4800c55f0cdd3ffe19080a503213ff610d824d048e0c0403e80cf01311a2e0db83110d153fee17382e900ed3fe631c832b0ce93fde1d480769feb3fd433787a70d261bf43c982ed0ad617f27fac55d0ac217f41768ff38f2e1e843804fcb81be0402345c3530c4e024c27785030ed21a2c36687211f9615b41e84ff180d612527f7c7250ade1a3c3c44fed886611ec22d4feb8f6e1bf2215c6890f711096212806f08553fa620383af079d3f9e335821b05fd3f2e2ce8fca9f8f13bc31485971f8d3f9607b844a9fc70a1c15e4fe189e6143a7efc669076e12b27eec67f179d3f6e19281471fb30c2c10882f09faf0b8415c4fd58746196a7e9c14d05e93f46084818e9f9f1ee47e6c7ab0dfd3f2e04982349f930a0c1764fc7836e140a7e2c7ab0f053f0e21a84969f8305341784fbf8f6e1ed27dec68f0f7d3eee256861b06011106256843f0882008a1c0c34b07013ee61d7836d07f9) (q (ReplayFast.packedGroup 6 0x1edc37744678c0a119c32f4d4990060c6401984b10c4a20d442c8dbb0b263fca65dc033096240644b047b58f6a0aee317828705751ed602c80670016076c2c38031005a439c01984b10f6a439465d8d491e920c4c41988290652076478b822d19853d2601780310ffe1f443fb832903b23c5c1508dd69a930164033800b03b600b401880331a92418431c90ed104620a42dc820f065213bc0ec8f491e2e330c27e82290a421b6413050ed80b2019c00581db21da255c19490f583b23d02876c1b7065643ae0188f26a0c300c4419896112da06dc0ec83271e2d352601887ff0fa21fcc3fb85b9065218e4312859303b23c5c291c5230cdd32ee018802d21ce0164033800b03b6018c0038859100621b43eb8593036e083c1898cbb045e029c1968f1704aa352265dc3130c42164c369870b0f6619ba3dac05900ce002c0ed8587006200b4873803309620c6419790eb21da18e43da90f5062620a42dc820f03b243dc65d822b20c143de10785b9044e418287ac3150fa11ed601984b100ce002c02c8031005a439c0ed8587065e43ac18c87b510461fcc80290f38b7218e43c0c7810f4d40162cd86250cdd1ed601984b100ce002c02c8031005a439c0ed8587065e43ac31c83190b721bbc3c0c7b70f6a19d2377c6210b264012291c28109de1ebc3d687910f421dd437785230a420b341b3853709fa0a7c3c050f18c4243be2c9866ea1db00c401690e700b2001c03180a710b2200c3eb8313036e20fc0528d46a1d70164033800b03b600c4419896110da1ffc4b68313036e43a60ec8f148b0f13d42c350e784ea086c12450e58c8223da790cf211c920b1478a46cf8f221b3a871c3b31f8543860b28c109f933a2c6de8165195936ee10a8fc899573a2465581651b753956084836d1ca9161e2a186430b0d437e1348260a1bb150c2de85e0a1b710dc24c50cfa19e3e6286cc7910e55433e27e8f90a15b08541765071a05e32c40b28e8ea05f057c0b58ca0a033164c312889b20270854141900785da3fce80386fc857700bc01882ba98a30a4430e4c4f842a42b2626c4eb0345310e17082b4985b09d41274c2b8a422fa41764c0b8b02178a600d04d0e052f6e7f985fc96d316d431e81d920e2099236ac7b70da923de2df867a8f0300bc0198dd91c0e146c7064615805a00c42f085810491161e2de85308afb1914244865a896313cc25844c38ee61e8439444b18c5a152c2874141898600b401881410a6e12c42c4857d0bba09242c3841b0cce1fbc2c9802f00621854300878105770b8415d45878a8619a4333866b0b0e165429b84ef0cd2199c335862116d223da3c0c62109de199c5f28313036e19bc30985008ed71e443b54587918e22f443887df116216c410885930c420c3445083b3200e1e022bec4c3005a00cc0a085430a6e12c427786690cce161c2be866b0bc60fbc2c9862104ea2f6c47b47ef8ffe19fc3f74be5906619fc40e48f790f61f9c4538911120e23dc18682110b620ec43ae4bdb8c4219a4333866b16d2231c45e88710fbe22c431a830d086a0c8c7fa828510712da63108593005e00b4018803309de1854300835309fe2f6c6008c2b0ed21e843d6866f045a0a8415e87d094a316c428f46998f3e1a6402b4a1388261e0e86780568c271da43d087ac898712c40a087830c2615f42f18a130cd2199c304860104f643247fd865f091e124c2614611904a184432f46a98f461aa2426c49300ed184609e86108c2715f430985e290571eac3ca85fc8c2700f40218041007e155c27d86131056313c6218be5185a313460582c507f22102415c0130c2a19ac300827503960adc81746138a861964309803f0086182423b80130cce19ac170827506662fe4415884d16d229446288c4d08b2302a5b4c6670cd622743ee883710120ca41898c468f0712c40a0855709f6284c30485890cd618042ee87830cbe2da4809801305c207341239019205f29443ee831310112946184830d0fa5213602086670cd624a44418a5110994066020803d17ca30b412a8c36a02718243008ffb0cbd1a8e3d286a298bb0ebc1e64c59861226b262ac98b061226d2625c38f090d1e0e3c18b69884619a433384c88f0719642ee85430aae14dc26f8782925725bc33f894a8f07164c277878286a30d4482347838cd2199c3358b690f0624ac33f89408f071e0c4a9894b11b2222419185b90c6a0ecc10a868c8f0719fc4b7886f113a23bc2da81d90c7a08541d9852120321e0a5b4cb6900ed0da61b490469867124c617c42300ed30a63d58782984f1e843774c1f8c522fbe3d087970bf91b9e3d586e68e9b1e7c3a64a51864629425f4d0b10e05218631d845b20c6147a412c13f0c23034c03b41418962284c2be85e10bbe1804304865d0cd6050401882e104ea0ccc41287f10c22201c3ed81b718512096018803318aa309c27e8c4a8c2319ac30887f1065220d23f8c30d06121f42308c6670cd61ffc186889a8283035c30086090cba08140a0865b0cce18442be866b00ee40bc00980430a620b8413a833317f220ac41288610fe221bc18d889c8fe319ac33f8be918661394444830d0fe12fa6021803d17de146c12e8be897df00f412e8bee90c33174617851b18b120ae449896f105621843fc81b706120c7c7934a5183b230ba258ca130c2218242be860114a2) (ReplayFast.packedGroup 6 0x19ac17e42ff8cd60bfa180c66b060112c6279851284a313cc28b42138b3e12c206ec6692145029e05382130ae203741284381a13615ba1b4c14d20063f0206ec53715762a7c31d85b501ba1b6c28d8a8d04b6085a128c21315762a7c31d85b509e20da42c784f10ede1edc3b282510c3e18b43178ab7152a280c28084ff036e0d4c4cf85a91501084e2b88abb153e2af40ea87bd0f221dd42da867f15620d0c0d0836b01ba43dc109436b8c7613c41b4d09f1519029e05385c315762a7c31d85b509e204543208a8d014a0db410b8537213e1dcc3d087290806157c14b8ab70ab2188403681e306d6084a14bc4f10c5a197c23c8796842f2a7c3318479152a1254219845b0e8a1e443958403076612f455440a7842e2aec54f863b0b6a13c405385210ede1dc43b987b70f561e843b287a70f2a1eec0ea8abd04a2187c316862f156e2a545018593086614042fe82970cdd09462da87a283ab0cb470540a7814e01b4057825103aa156431686f5157616d43d18a9e83ab2aec0ea8a9f10ce218c08a86631eb239940838381157a0da48764381953e2aec87e838084a301b455d85b5153e09443a185590c5a1bd43d1c4f10c82197c23c8a8d06da1e5e430843315291d0e2da86db0deb2af433f904a8db72a7c31d90fd1851029e05382128d0b08341078247133d029e43280771576075408a825304aa029c2a98ab70b2618841b5cabb153e18ec2da84f110ce218c1bf8a8d21fe02ac1b6909f1b0e34543b780c3020e1edc8238765071a13fa053cabb153e18ec43388630cc643fc8808abd1c1643b433f87bb06da1e843a18a950866431c5098c6518ce029c6c74217a1f6037654f8abb01ba0dfc546821306da01b40ef8f3484272a7c55d837f151a02ac052836d1ac1037629b8663153e2aec4338863022a07cc06e90ff00da077c79e8e4d020e440455e90ed0cfe0db450940dd83e614dc3318479153e18ec2da84f110ce218c8808abd065a382c87687bd0f760e2c1b587910f421b6c3a18797152a188c21985fd08ba431c06e904705b202d437a82670f46084c10b86850009440654f863b0b6a199c320867b065e2a34538836d042a30a2509c0c3142543fe54f8abb06fe2a3405580a506da35aa87ec36d151943ee29b8a9f1576146c33190f7070243e68768abc87032aec54f863b0b6a199c3208c290cba083412d86030b1a0e046b08087015943b619690eca1ef14dc3318abb0a362a7c31d85b504a2094c61490ed157930a63318479153e190432e862d156e125454a8593097a10cc5468aa908b60ecc6148740a1db11e431d8e0b0f761e843a19051152943ae6008266a097412c5584a13870e284a053c0a7010a021c2c650e9894a055a825c1a1068532466488d9502ca387221ec5850442087c30e843b887610f40114fa39f463bd42688ef69f47135c26a8fa2811b16142c1808d20e53ef67998f55058a3972396c5b707fe19d47de872ca0330d2c1bd50058c06182c32d4fdb810e02a27eac5b9014a3fe482582669e2f18b42a5865a9c77165c0db822e9c1716d431a86748ccb0ebc20383fe8a1f18b47ea850e8cc7198c2ff86649a931954329814299cb21342764cbb887a25b2426c491109930ae0af816b195125b62478476929334ec71d81851d2521b674d8e43030a350a3dac00f0022055237ece0b1d9a059467241db805e00c462181da8d1b1f5c18d87da8c2b13c42da863d21f1148e3fb87d70fb613c42da863d03b2085461541db82821ed401984b121da148c87281db1046201c41984ef0b26188410a85b917ca18543e8868d0f4e1edc37e8fda8d1b00cc25890f110451856016803104ea09242c085e30836203c40583af0eb9076e0a0852321ca1ed48768033096218540ed888d12c20c8c80241db82821ed487685230c2a439402c800b00ce1a340ed8949041e161c0db859b0c4a00c478b81d912da22447f990588d1b05043da90ed0a4618540a090e50d1a43a4191886c8d1b06dc87690ea8c2b43943da803309621a3444687f312c209d430a83230b72437429b8dbb12ae1c0c27886350f221dd429081d910b11a368728d490f6a1a344a4c31b0652226a346c05900ce002c0ed85870b261ed401680311976406431c85b904ea18541248537041a16044a485e308361a346dd87078e0e1c2c3e086749a931ed46a4832121ca43a6196889a9a93164c31290130f6a20d2291c1410f6a43b401984b100b2002c03383191a92076c2c385231046201c4148593042a0a1417681d90c7a16d41fd880e8a470164033800b02821ed48768d4903b6161c18c80330962148c2cd90e9111a255c1078dbb03b218f42da83fb11b943a60a087b521da3524291800b0b36189402c806703b60c6480981b70b0e43b401890e91121148e02c80670016076c2c383190f6a00cc2588523111a1fcc4ab8dbb04ea13c40ec863d0b6a1c0c30a87910a6e1dd4290468d8b7218e4448887110ea0ebc34649498b7218e427790f71b761c0c33f879112921dd487cc1d90a4143de33f88868a470164033800b03b6161c3da85229cab076472a45238b26189418c90130b26189418c80311122076431e85b50a463c52876c02d006230b43f8880706261f6a830c125208d40166dd86fd0f6e1e9c8024f499e920bb26a4c7b51a91406601984b10fb61fcc6dd8f498dfa))) (q (q (ReplayFast.packedGroup 6 0x41ae0a4849a9fcb362424d4d75814e0ba46ba4f0985060bba6bacfe515762a3454f836d0c760dfc2d98ab1014e21a443282e11ff6029450184951aea3c242008729217a3fb454a4f0989ae1344784505f810602b27f2cab1151a029c33f8abd0982029455482e114062aec7f28a94a0ab410407f4d7581aa031c18a8d7309a235d27f2c6250b6610d48718d610eb2134439d8fe49b1f16546c75053838e0ada825c7b920fe30b26c4d04f0cdd361e2cd866e814f2aec6c380a7092601c433185590c5a197c3208abd0b6214dc7268a9f09e22a343d0906f0f7607526c3c0a720962a7c558806b15762a341bf842d01560db40528d8709ae134469e813f1b1139363228e4ca0972ac4053867f157a1924726c071091e198c726865ea08b020c3ba503f810602a281ac4e70cc51e6631d87bd0f7642c485e879908b614dc817c4790cc540a627f84490e7e1db23cec4070f39408e10a830f0cde42ac1785019819602aa6b0c3b320323f0a10bd0d90eb5029e05384051576358410b8abd0e5a2a3280fc437203b0ec424b472d865a382c3de90d90c6a16d4052872d08020ecc1b68aa909762a7a10bc0a7157612fc5468a9f0c7610142da80a506da1004394906f042e147a6b0cab1014e101455d85b509e210b4546806d01aa035c06580a503be407454f837f06da35546b0840121ee1ca483787a0a03b19fc55e8341065e29c410a80a5080a2a547ea8f590abe40663ad90d907fd3d662608f58a02707fc0e84cbb840e156234fc3b3092d14760a48190814f029c65d8abb0b6a13c443488650a3a2a5434f8ab70b26319c4cf820f1fa9319e139826f00ed1a7e54a864910d22194316865d0aa6130403b8a8d155209cc1d98fc3133e319c3ad46858e761d6228ec0a7197619243338abb0b6a13c454a86230d0a13cc316865f098211ac5468aa904fe029421a83b31f861d6c3ac868f209a43645f784030a3a1a7c2b0826706320cea34fc69f042a29c4197833a8d0b029c65d8a950c46192455b85930d0a19743178a0306763ff618c832f14e23f6e18490128d0b2adc2c980a719762a543248abb0b6a13c42ac82030d0a15c429a832f098229c45468aa9042a053421a83b320be1262342ca950d0a3f562608a8d15520ecc34f868f1f853f2e073810e997732ec0534fb989763d6654690e315511b8e34b86e304d932ee55e832d1576382c3dc868919753cd61038e4d8c5a15626c7c35309fd32ee54a8645157a19fc3118ab10912197c317862d14062adc18a90ee86d7034c0d14297842a0bd2053c0a706d62a3455d8a9f0c7616d41b680a5052e085e29b8216852f2aec54f836d0c8218ec10b8207052e1562346c0c901550dae55e836b0a6e198c55d8a9f21fa1a321b5cabd065a2aec70587bd21622a7c2da836a98cf166c619c20f0efd029e43480a6985b0ec47e1468d8cfa43b2291c68d0a450fee2dd83fa942700ec5094bf9864e43ca5b4c201204529463358ffc90c313c4430496d884230ca3dbc02d20391eae1938fd48a1f13cc28747a989e22da23d2c03117f11e8631d909e8f3f199c3d4479d8b663ee2086c10d1975119e30684668f3705b4817479989e229423c9c5a318591e462d190e68f1f19144b6478d8b5e41aa088c03f02211e1e10d90348f0b0c6c82a477d8272407a27fc4ef09fd147e278851e837700a40dd41b9805206e21aac02b06a90d5e0158356821700dc08540f9804e03e21acc02b06b10dc601d837086e700ec1b9436f80760dba1bac03b06e9148627885208d971eac36546b18f561ac238fc7ab0e3d1ce63d587388ecf1eac3b3477b8f6e1e123b7c7b70edd1c463c687108d8b1e3436247638f1a1df2370c78d0dc11cd63c687348e371e3438d47198f3e1dea385c79f0e311bce38586f28dd71c2c37546d38e161b4a360c70b0d811ade38586b68e8f1d8c3a3473f8ec61cfa392c7630e491afe3b186be8d6b1d8c35a477f8f221e1a3b4c7910f1d1ba63d086e88e771e8439d47138f421da2384c7090e251d4e38487528ec31d843bf46e38ec21b8a363c7610d8d00163d280048e1f1e9438745fd8f3a17f23c5c79b0bf91e263cc85fc8f0b1e4c2fe456f8f1615ba34fc7890add1a763c2856e80af1a7c02b46978d3a015a34ac69700ad1a1e34a8056800b1a1c0024757864a053417785fb05e215b42fa85670cea1ee43d58757093d140627785008a0713bc281468b8b3a1a2a614c043203123de01e8fda8f4700fc82947978cce43923cac66711ed1dd601e90a48ee707dc824474389e6420a395c04320891bd601f908a8db719ac81f467b805e40a207dc02f01f5077602081dc83c301040f0437d80860df21bdc04306f50de6021837886ff010c1bf45358cce19ea0efc04103bd072e01881ca860719ac18144ad8cd212b204ec02d013902660168098836313e40d8434d89ee0d32080c02f020103f601780fc815b00f4056453389ea14d2298c02f1f95044e01f8112822f00fc08b4115807e0452055c03d015502a601e80a8813700b404d409f805a027a07fc02f01fd043e01f810e820700bc081451189e6144228ac4f30a2914be27a85328a2f13d4298451389ea14ba0e4c0310391074601881d0839b00c40e641cf8062073a1afc03306bd0d76019835c86c700cc1b1436180660d821b2c03306c90bee33582fa85fb) (ReplayFast.packedGroup 6 0x156c55d8a2e8ac7029c84b87590d1e1ec43df8645228e2a7c89e8ff9223a158c51782810c4a2fba89ed14314c144762db8ff8953f17a431c863d14c22f3c18a866f0b262f343168a9e8beb12cc26c84bf014e17d45cf8b650212447489e51458c82451a89ecaff050a0c74187814705de1c1435f80a50329447631f810916ca0cbc85f8bbb0b660db488e90850eee1d1c2318433170d447619790bf03b22eea2fac5f5014d4426142911c8beb19048a39119212e1d7c34790b50f6245140a4910b227a42fc18c85f522120a04312878b0aba19ba884d109142d17d62fa863f05de2bda8a3c62f05c2197a8a2c32f217e14d489e91418b021b6a89ed13d0eb21a3c85e87b12282450e140862517de157455d5141a27a28bc5228a5d227f04241b68462a27b18f431f8baca2770a1c1805139838e1442859c63d03b2185485982cca26f0c4c337513589e218f45f75133850e0bf2898c31514c130ce2dd8c32a25f088417f5113861e444a896c269225144ae108830d215d44a605285bb04c5449e0bc817d1ced449608b86f501d20bf2891c77b0f4d44260a5830f22114486170833a8ccb02942dd8664a117422c22e511f821218fc844c433211144761408a169faf18bc7eb511b8b16092a88cc437086a2dfa88bc3b3014a16ec1ff5115850a0bba889d00305dd444609a8114a21f0644360875ea21b03341f7510b862a0c3c50b5109a0061e12883c1fb03bd441603680710345419e2ff860720ce14d2881c315062e2622853c151029e0be48535101a09e126a87fc287057143f6098810ea1f7071c87cc5a704a143de1978d74a1e716941b050ef85060bca876c21b05f5439e143861c8f071e0c2085083810a02b26bac21b0db535ae03f80969ab304f403b4a818c862a020bac6b502e92a7e29f865a952b0d241ae470b8e161cca546c01905212a0629f85130a5e15c43a190e68ce7190c29f865b08d2144c29785710e8635d2053ca8d1ab22af42db86730cfe2ac425d8a9f0c6e029c302861f0c5e18b454a8a03156e10cc27785931ad629c48418a8106a603dc18a844f0cde1cfc3d8508394062a541db84af095a053c08080f7062a37f2053cd59157a19fc5588d59157a19cc25d8a9f0c6e2a342db90830ce612ec54f8a950866188c05386431ab22af431b866909ea1eec3dc90bd0d12116c55b84ef0b262fbc13f861d094212a4311886910ca19bc1878fbb14e1116e321853f0cb6197423c82e708b60d9c289852f0ae2439e82481a70a2143960e98ffd86ce14ca6acc0a7217e356430f862f0c5a280c55b85931ff9426e1a383789eb3191c2a38f589ab319cc05384c11ab22adc3108593014e42fc1978a7106323f560a390229ab3191c29f8d591eb33f5432d4673814e19cc26690bf15522a7c21b8f591519422e3a3878a9fab1704323839d0756144a7acc31907660cbc53885bb042a0534862849f0cda1d6c3af877f216a17e47e94d658922151c32d4d598b82191c29f865d0a26145c0fd837900424122339ca8d1eb212fc55e85b7014e192c55483b30912359430286070c3e18bc3168a9514062adc7e1859309de1d6c3af868f0efe356486c86c10f620834339866f061229c41808145014a100c0ca8367020a11da6b2cf591552029c244864b0cb614fc32f82e1156e280c3148593151a0ecc54a8fc30d1e35927acc4c91eb22a327dcc1fd20913d6605390bf15622aa418c83b3065e16ec0528a71029a42a43ad875f21b21b041ff84d7032135d60d790489acb1ec455dc3150cdd1e661aa870900ad1cb634487408a1f154428741078b4a0d6c7f040a7820e2af455d8a8d1aca2a7c26680a7052a124454a872d0f3135ae19282830cea20ac3dc472d820e2af454680a700de2aec055832d0e5a029426e83351b011e66219836d0f3207526b2c10715762af42d88635052a2a3425d909b155135668458fb8852b2af433f8ab0820f2aec08384bf1aea2a7a12cc68f0f15041e12c8641153e2ac414a8abb151a0db42d9863b09e20b840528a03152a189423d843308b61d143a090d90e721a244158403020e112a14acabb151a029c0378a95015602941b685b30c7613c423d84330c46218422d85370e82198c32e873910560e74317844b1ad60a5450142599562029c2468a8d09822aa41d98abb0b6601d4039806f09e202ac0ef80a504b235641ff872720fe41aa6acc4d709a235046ac8339066a35941298d7e84b32a3405284c115521924432865f0cc618143168a95204a2adc7ac8d6108ee164c3af84d709a204147ea86c11ab209640c950c781ce42ae099810ea14b007c1bd4d75897a2aa46ba8a8ca14708242ac500184360c026bac6991529219e1d984370ee21ddc83f90bb0e8e127c201818508c51a661b685b307663f0c3ad90d9014a100a14cd0bd0eb1041e14c9000814f2aec6ba80a721462a7c43288691ff602bc0838a8d099a2aec8518a9f06da21944348ffb015e041c55e81a10d321cb61b685b10e5a02940ea84050f7a13b486c84af08060ebc540469990ca21a47fd80af21f2041e31d84cf09e2218c4338671097a1a0c5548a8d0f8610dc1d985b306da02942018729217a41bc22d84630f4242141cb810703d21a62851cabb097e12ec5468abd155216cc31a909ba1362a5284fc13901fd426e871908b8d1e1efc841c32d0ce9)) (q (ReplayFast.packedGroup 6 0x18c489c469b8d36120290fc5a71fc148761a38360a43712041ab92198e221d3a90bc1fb03b914b6295852d0cb548560d381c8a427033c04b521184ba3cca907c28d043e0bea906c5331f72144a905c25104063f82904c5a90499481e0a8912ea40b19048f4520381aa035c19f510d81aa4432900c5a1083e03341f845db818e40fa2eac5db0baa16328ffc437093d47f62f283390cc547ee7fd80770aae198a8fcc5bd0a86177a8fbc5bf23d147d68fa86630922124c2f3d0c90bcb179c2b885e4a3eb108c26f84211ff6198a8f9c5a10836177a8f8c4f10f4147be30d84a10952110418151ed8b8e0ff28f5c2810c7e1dea8f4c32f0a69479e00e9048a3cb04cc08a51e3837a3f8a8f0c4a91f75477e3bf8788a3bb1dac3ad51db840607428ecc3a506c917be29f86608bdb167c2a58511055e198a2f4c5ef0bd217b430f8c27217a0b3c22e82d308f2197a8ebc21105d93f461958fd0a3ab183c15b4fe3850e3f8c15b813901f9474e0e385a7048d4746127824b037a087401151398b4e44e27eecfdd17891bce30a81d90ef21bcc16851cf81d203ac8e64c4d81aa31328e6c6530c9a18728e5d0412381472607580e90c39471e22380db01f1452e2b8857f07dd0fd68a5855887db0fd42bb83eca38b0fa41ed858ca3870a3410f8300a38304dc07e45d7804a02f434345d18bae17442c641b5836a0d5a8dfc63104a146f6223834506a946ee1f0842ea373034421651b7873e0dfa8dac5710afe0fc28d9c5770b16091a8d8c3d707c616328d7c12701b6116408551ad802a01da8d5c3df01a2006c04c51a9a1621e228d3c0ed0c39469628481cca347038407e51a19b8605c4778519f8a160d828ccc07d0131464e0448154a2ef0dec29e8428a2c717741a0514980f60314054513d80fe034404c507b83fe07327b8c03320f52f3e285836497830e4c1c68f708ec31d8429d4b49834a06e254fc23d0395294619082151ffe402c17849d58c8a2752510c1d90f55275633582870c5e0c042c2861c8d7704ec08145f5827e12542b1c06f034510f62b184a50bea10f426c84dd095e12ec35d49bd87f2118a35dc9bd0d752726219877a937b029c84886390f7a1eec3dc868914a227244de91490cde15742cc8b37165628842199176937b0a1c4de83010cde086c2f5862316aa2cac4ea83af18652726053816f02da058c18a831713920a1c1478a45022e04040848d9293930c04847821b015a02744e480a518d5294605390910f7e1afc3dc86890656458c5288a9f229219bc2b0859916562c7451080f717812a7e14389bd211e19bc05686231a6e02945aa4a51814e0c5418b816702d22944143828f148a045c08081091b292946180908f043602b404e89c9014a31b235dcb9b16922de45d783af0b3210cc31180a70c7e042419385bb014a1aec0c9819502c2058c33787af0f5a1c8c86c90bd07a2100c1a9836d179a1af622d8bce8d7718fc21986bd0d761ae48588689153e44f2339c28f060110f6339843d0ac6129433f8ba50c6e029c195810923161eec3dc8c27217a1a245c784331b0e11744f3847904360c04303827f0c1e29441674bc1814a0cb488e82810f561eec3df86e90d7e0a9416281928ce7158c21e84a3094a17d405390910f721a248c9819d09722e3c6c389e7043616a418086070c320a1c8188a550b862aec2c986731781464e21e8563094a029c84887b90d1246645b680a5171e361c4f3821b06020a1c1478a55062a464a8ccc67f087b158c25084a50bea10f48cc519d8866112a8cdc0cd013d46665e480a7175e18fc084819d233229848448b9aa333029c33582870c5e0c042c2821b043e18744f88643062e3f740f081d91c9e3b7c8cac131022910f62fa8563094a2de45e4819d014a25dc4b9866b0c8a465421e8301211e18bc316821b043e02b45308bcd039e27c48819197836e351a8cac287051e298418a8b9b232703dc0808cfd1b82464606380aaa31f01f40aa518d810605528c5c32d231316e433a4d39830a34e28c3c6e90549454607b82a48beb461c25e85f4a11311ec21990890c5603dc8a85187865e461c2529184a30f461c2624d87862e361a8c3c4c10965361e3118d86a30b0bf417f860f0b0214d28c1c0f7089d46060778443003605528bfc0e7022545f61079128a2f708547e05179836e18a4280517785022fba8bac67f171d45ce1848dbaa2e30c8410a8fd2a2df1584179516d8ac219ba8b5c14d05e545a60db82a2a2cf05248b2c43509312d0e0e382bc94a30b4c32f49bd8b1e16642c9859b118226f45a181c714a1458e0c8818f021202945ae5161876616ec201515f8856126a8aec1d9214117f637985fca2b702941d782670adf1a442b750538c62414a21ec43d06014566244906aa227053488951578c623f828aac62d1501454e2b48496a26f18942cd9136a2a3112c8a7c7390e81453605287a8a297190c29945638bea158c266445b8c5a116a8a4c6250c4628ea8a1c643228d2a7e8a382e10c86198c5e785370c29158e2fa84b309b2029c2b18bbd16ca44743dd87b90dd21a2454f8b86a0d719148a34abb8c4a2aea54fc6230c8a451c5268281062a03dc33782a50b260b4c5db862d0cbd1d5e80187568ac712cc2fa84d9014e158c2f684350c8a451c54f868f16aa0ecc8354a9f8f621efc5cd8ff9223a) (ReplayFast.packedGroup 6 0x1d2c1bc845309051a9e1cf8017003e0f0404c8cc9078e45dc7b04057888e046c01b8027009e004405780570e120d64959806b24be035466483c71ec102860f28f5f06e63d746f0811b006e0414013804f003a0734149828b238e1a9484e80af0d4e0ae430280f101424aa2353c009015e409400e82e5039907966f0801f070a07947b1929b0147116408d8037004e013c00b801d068a111c35091c70526073427d83570e1a1c3c38a80a30d291a8622c8037009e005c35086a50e2a4274051c36f015e028c8de41e5870a0794082801d0cb214a68248fbc870b0e141b98f5c83cb378408d8037004e013c0f28f63075619647aa9047002e004400480af00ee04fc77180b323790dce00f919e83cb007400f929b235e1aac351811b03ca471c27d829303990ace08d8037009e005c1d483a51ec23d742eb925d19910abe0c28d5c83cb111c1a291af0d5a0d5a027c04f1eaa078c0f391e71e6506d609f925e80a31294259404f809e397400f8b691ebe06d4149828b03ca0abc6f092b5057a467c7ae80510cb23d8a157c1e5036a0a2c0f1801d186a30dc07282b3055e187402acf330a520772028c45900aa01448e384470d4e1d4c24141e5803a4ac20ebc017012d06d60f1801d214a4ad45b48f5f009e397402a81e3003a007c61a8c370cb23d8c22c81b509f62a040ee8f3303ca3c6c8cf8f5d068a486c6f0844706ae1c3438a86a906e6075c8d7521b8c9e410290cc05500a2486a240d219090106d60278e5d03c6007400f8c35186e073478d81e51e66077428c852920823784950834500aa11641b987170d461c3c0da52b5803a195495852b3a54e3b8a958c1e321492da60f1801d16d242967b381e925592da60278e5d00aa01440f18009003a007c61a8c370c9e0e7c32a86590a5641047b18f331bc2079478d919f1eba111c8528b690526471c35387532562120a295c52b03b94ac600f845306f14abe00f8378a55b412479952aba5264aa681f8d5ca54f05ac9408cc8836b015402891c7088e06d2950cf5d253f0e941b0529ba33e3d7290fc1c9243e0732943c16519920334286c3e501310aae1cf8378809f037c6f080e71d4e4a7c7aa81330556013c7ae929d202e143406392868a1b078c008801d24ee3dc41cc8f6703de07a478d8f33039a07742868a80809f30dc61a929f1eaa04cc23a8f6301be378402a8051088e013c9508482809f4a9c7af929f1eaa04cc0f1929b1dc6037c6f08c37186a11d47b180e71d4e01540278017002200243a7873502ca3324066925f013240941cd83c11ece3d842e384d108294a9e94f8f5502664a6c77180df1bc230dc61a84751ec6111c0738ea700aa014400b83452542120c3a5870f02ca0d5466492a587824a8e0668098a543114c08a529f83da3c6c0fa8f67186a30dc0f1801d03ce3ccc0ee8529239214263178508a53b057c771529b81be378494cc0e702be3a9a23ac6510cae4722155c13308ea03ac61a8c3725323ccc0f282ab1e354a660f191e6a52b033404b42ab8556192c08a447583c6007423a8f6703d24a5223acc35186e11d431791c8a37b02a46ae44758526037c6f080e71d4e03a40f18011001217fc15c8133237a01dc23a8ee3018e405c943c1891ab911d60998475250d46f602a805101b2005c037839f07520eac1d28f5f1ec23d8c7ae844701f21a9438891bd252f0f041e3809919914a560ee8f32a52705fc0bd8e5d01ce3a9a948c44706ba3d72947c34707320d72946c38706dd4a2e1048076a513152c2cf85e0a50f05e4942c1151cb94a0e1ce8378a50305fc93fd1491ab949f603d80c5013149ee1ef80988227037c08942af83ce07947aa82af1e3549e60708ff0a4ef00240088076a4eb001c0078076a4d349a407e42b1a08203f2155c2b105561872939c3a701aa109a938c82b0ee24212937c3a724db11a41bc526b81fe49a681e90408f3300ec1a28798a4cf0aac0e642ad81fe0ab4159861ca4cb01fc040858ca133426416d519f874a467a90ac1f72429498e1a2851b06e148e62d19238a4c3031404b525f805a033403b525d870601bc38691bd0782026292dc4dd0345142628482be88e311c40758112a4b3039c3d14ff1827603f238dc06f1fe106ee0f281a50375000638d909d00020dba84dc39921353fde06b8ff6a4af00ac1c7909c98ef0acc919479b8f3631dc0b18c8297af2f5c0b7816317a54956123824d019e0262928c58509e613e4609809900da033c0e6824698271614126925104952f5e609816117ad494e018802d0499494627984f920f5493e1d18360a49b04bc06f80fca4970f8404c4bf797ee05b40b18bf297ef2fdc0af8c12a46b48d45eb816b17ed48d60b69234a493003c02d8098a46b05bc5e84c03873a48d258ecb71163a0d4c5aa4bf1980611645f85247826e040a922c2ef02e6490e35a8704a4830384080523f802e0262356c7110d5902fe05f86e2a47b182c30b84f509ee0dec23b523b89e613e410181cca05316541a99028a47309dc2f1523789e613dc1b0523589ea13dc234837ca46704e408152318f723f3417751bb97ba05ac6024c6581a246ea620cc650b9a3102917c0d1084d48b62aa85de928b182c30183a9128948ae10081cc94270fe4509522980e601c42ac52278ebe42d417752258766126a911c3a90bba488606b842ca273)))) (q (q (q (ReplayFast.packedGroup 6 0x46f4026806d002e000c2378f6101ea4a4c77140038146397401d835901be3784013804f000a000c1b787150d0e02cc05b8ee301ea3d82002c03b06b2028c72e80df1bc2009c0738ea7009a01b40278017000a0dd41b7851b068a3d9c7ae820304123c6c7aa80790d2e1b1c08580a080f301340368017016e02c41af4005814639740738ea700f200ec1ac80df1bc2009c026806d009e036400b87170e2a00143438345016e02c47ae835f9ec249ec66443598146397406f8de1186a30dc09381251ec611d47aa40ef81de469a1abc3791ebd03d6026807100da03d216cc5a50a210abe11d858c8147028c771804d00e201b492d8f6482170a7c5a48225012d028e026806d02f24aac7534053a3620262026c04d01c2037c7538e5d00a605e47714055873a01da029c04d026e014c93b80e11d4e037c72e80c7055d014e02680df1cba01bc0708ea7002e06148de404d802e378405180e71d4e0b640298f63009a111c7ae92871ec9013616c810b0146039c75380551ece014c7b18397009a3784013804f01b2005c00e86a702ca01bc6648f652546452428683c11aba3d7401a909d0d2a1a94387835901f10b6605180e7049f3a9c94e8de08217028c6f086a702160dcc7b0410b80e6378405180e71d4e059466480af229235740598ee301eb138c0d140a39cba00dc02a8f6700a63d8c1cb804d1bc2009c027801d02163d7c22c824f1dc6028c7ae80f5015e031c06a86871aba3d8438a83f906ea146c95640a380a63d8c22c80551ece0e5c0268de1088e0d140518f1b09fa0d5c387874b090503d602a8f6700a63d8c1cb804d1bc2013c00f80f51ec20e847b284e907ba4a44217835f0906171427d87610ea103d602a8f6700a63d8c0268de1002e0b6407a8cc90a1a3d9207ac0551ece014c7b18037072e013402780d9003a03d42eb42d9806e0e5c013804f002e3d942868cc9017a42743a781a3099e1212127cf671ec60e5c00b816b05b2093c6648f65075a01bc286410b9cba005c085806f07360e647b08f5d252e0dcc0298f631bc2111c01b80551ece0e5c0268027009e007484e86950d4a1c3c8e3835986b20a4c27d84fd039a3c6a1b9c0bd06f9042e72e803700aa3d9c0298f63072e01346f092af08a6093c0858ee2849f009c0278017003e057c0b582d91d4e33247b28f61049e0e0c269869a821739746f08f6502163a9c0b2818506e5042e72e810b1eb6062c1c2410ba1d2129426e832f099103d6354810b209203d21c2c5db1ab90b660b58cc91eca0ace068924a80a737840298ee3070a4a9c6f04053809a01547b38de1004e013c0088009003a04fc0298f61072a0acc72e803709c2104403b80af018e1a5c6ae86fb0316405c7aa852905b1104609f856286fb02dc1b94371873a04fc23484e109290ace6f081bb81ce3a9c050813f019a3d9427381a2809b378408d8e5d01ce3a9c02680a182ca3322029c3a7014101366f081271ec6048c771804d00a6046402a8f67002e004400e80cd24be0e741d183a71ebe3d747b0846f254a06ec38a87310b8e10420ddc34524c60dc4799851903b903d6098813d1f79024614f82da80af005c054405580ae3c6c6f08c35186e024407a80f70d421ab466481651d4e3d9407380ef01da39741be82b3006e009c027801d003e30d461b844725223d741ee83611ec213ec28380bd0726187434a86c303760152356c0170022033404c86ab1ec6111c7ae83e51ec91aae1d581b48d433b8c0af816b1d4e332407392811cb914ae06883e1227a1eda1c1c44725220f947ae40919bc20e0c3538e5d01224aca127c0af018246641f08f60812337841c186a71cba015c78d8c35186e1aac75380ef01da3d940489277049e0df68e68f62849f03547b080af023600dc013804f01b2007c1c9909d0d4a03e414f8f5509a21a6c22984591ebe1374252837d066a42fc26340919bc2015c1c186a71cba1ab46648f65023600dc78d8027009e036400e806b027e04f47b18f55053e03e435286c5012206e45a480031e66093c2958f5e849f0e243504091809e007c048909d24ae0e4c7ae8f6107ba13a41af854b085d09161228579049d1ab608d8f1b009e036400b8011003a497c0668097027a08947aa829f01f21a943628b4925591aae3538e5d0236013c00b801102ca33247b2925f019a025c04c83e1250e04fc09e822507823d847ae8f631eaa2f0414f91c70d4a1b1438881b900060d52353c01101ce3a9c0af81651dc63324098925e870701bc1c1839f07520eac1d28f5f1ec23d8c7ae81270566079472e42b387563d8c1d28f5d073e3d7c1a283a91ec20e0c037801708b20acc38a928d08df0fe48de41e5804e013c00b80e71d4e05946649149013235741e086ac80af3784013804f002e004402b8e5d01ce3a9c0f2846f1dc604c435386ab02ca33247b2925f019a452404c83e1250e0e7c6ae83c11ec23d747af86ad816e1e62355c01f186a30dc8cf8f5d088e473c7b146a7824e04947b186591ea911be6f08057070b4a6472e4373a4fe33220f2c0571cba007c1c183851ebe0dcc7ae838f1ec611bc1bc4057803e07947af83731eba015c1c7838d1ec649bc7b040a1827e035493b405783ca3d7c02b839f003e49b202bc1e51ebe0dcc7ae839f1bc23d8c05084fb00ae13ec223839f0236007c35383590e1e) (ReplayFast.packedGroup 6 0x4dc0d152a380fa4a8a918c5b7028e0c949188674a59f024c1a985970ed61c8c3678d8f07a608cc29b900f880a403a921d24302ed1a16825918a892f112c3428496a59b3fac3b252cb8a7a1782349c5bb075e1a4a8adc14d1f821c1485a868f0f66456a950c3b325414b2613a833ea2b719bc2af915aa58f160412552c58b46092a961c321014a35fa960c75522c945ee0a6900322f54afe18689dca57b1b643d6517b864245ea95dc6a523ce178a0e0c25103814ae6037835ca56f057c6fd442b88561a7a528c14714a1498e9319128a56b360473c817f1e054ace1d08364a5630b1c5f7527182e232628dfd27107e53fbe2e0851286df3fbc1b74251806600c412841c1838246fa957c36d178132c66588ef5078e3bca956c3b707e14aae932809ca53b0a14311929c872f0e5c02646d98c4610cc36c529d88664a7288ac62d222926f6084863f137a0652954c16519714a9e1a9836e871f0e3c02652a58c86144a330c6070c1e1982950c5bb0efd4a7631f8ff4a53701040218532a533009c015844ea52f09fc18146d989e21b62949c06b247d4a46820810098a3007c0108c50a50f111c788528588921cfc3c5528188721872245c48b028549fe35b8172893b1d5424e46d98c762fba290c2610db214827f2c2891fc949ee2e086470a2d49de600912885eb1d643af8bef216a15ac17a486786da219c3a94fe584323f92938c5770b1609328dfd1bf24e21442939c01b003e054a938c3a506b949be00f815c968718c45a14cd79f1a0f1c66b521d89e24872936cee71ace05fc7314233812616741194de3875e0f42665cde31d52059466552679bfa337c0b58ef8a4c741fc36b52618b3a1dfa92ec1711df1496e09c91a2a4af059c7465251843644ea925c4350766127a1f3cde71d5a059466843d987b20f9c2c6521d83b21a9a90dc28104b148369328098a41712ec0aa51f1a4aa01f412651e7819e027a8f0c5710afe0faa8ebc53f23ab190c28b51cf9aee3be40bf8e728383070401151bda37a3b8a83bc01b20ed471e00f8100995b3a2c0b48caca37b33240b08ea6a35f18b429f91550733144428a8399068e16941ae51ad82923ab28d3cee71bce057c75651a5827603fa050c0d10141467e0778154a2ef3e3c6f884471f11456e21a849ca2af03dc5305123851a359418150858b660db44339084a22b094490581c8a1f742c484250e780fa027286bc2752197168c2f150a783b20b3413090a5a09a1bc283dc5ff23a9419e82f80ad010b0214180412fa3ca045409782b8a08f0a140a6843717b644525b4c3b70b422da2807c2690bc93ff62c986210a013fde1db86fe9fcb06f40d8441d883a403a7e8c5a31f7b086c1234f5f9aca470a7aec20f1c753cce320853481cb16e405280e50ce939362d4920920f6092a6b2c019003a055265ec3b11fc9314e2b885ff0a693136049831119791b4e71d86d30f6530be2108c2e986f436482685af014a44a413385cd03a63ff42004c1385060c148eb4bcf8b76456a5e0c4f124e12da633590a68a5700cc2954355871e0d52156c1390559000601d8000969301ac8d14a9f8ae649422f6c62f0bd91bce31e86f2950312848f047a180e63932386c5c10e190df601f837c8f3f190c6b24799840646923bec20124cd044e09781128ee713ac93947618ae6304a3a9c5b323e11d2e0ff8a9e821b19140864743805e1df203dc07b24c11cc609b91a28e570e6490e4717874648da2bac63121f505062ba81408e2b069c3b9471187321caa386c64724190e0e1458382820f153408347078e0e166c4e747078b222e3c3838b910b7e1c34572821b0e1f0cbc3cf470d8e1a1c0c2b0830f215e2a4a386c591171e164c5c5858f04ea1c1c5c885bf0bc214f45c68b4f0a6e178c202855d0ab6436485887a116fa130488b8b808e0f2a4c3868ae5063e18e42ad85610cda1c1c82c470d8b222e3c13a8599164a164c5c5858f0436092c2a5821307be1792384c42b0ce91b1e05285bb065a19d43de904d21b21b0e133856d08051ab610290ca8d5307fc0e446a790561bb4166469582721a5216cc35d05b20d82352c0d1013d1a861cd837e8d2b31dc15846878392455c0e545d78c5a1442065c0cb207d158e1d28bce8a57106c21191ad06b914a606780a08a3703540d14483827e068a240c13f189911d600a836088df072c010919e8823081c7fb43c99c6e05ec6874089811602242c643ad81ae081c2ee827c872b0354217438b81a249ea1c2c74303b90e0e144802286fb04c462942d1850a0b4486b82ec86ab12041aa43758cd6439a1b9c56d0ace436485883fd0b8e147a1b7c3af07910d7e55d828122450d66302860d0cbd0d5e1cd837a83ef16bc13141e5895a10e426541bb83763f420dfc2871fad06ee36087c11ff1042e2a1866280f301e41f540f5865e419a075c1bf036103960c886bf0f7d036609b80fd2346039425640a3819a028603e809680f316a404b83ec809f1834302865a809b42743a78484800b01d4038849480070134038800308a6028c942400380063d7c0518e5d08e6007c026807506ae000e0518e5d01d203ac61a8c3700060e241c58f63239a3d9a001c3590146397406f8de101ce3a9c026806d002e000c79981f702be05947718f6519924a1c2958f5d1ec2079422381bb1ec5000e026806d002e)) (q (ReplayFast.packedGroup 6 0x4cbc24f5331829a0ecc80487030eb645c42fd849ea65f1d7c3608194986713bc619532d828e0bca995c5a108364ca61db84af07d54c9e11c9212a64b023c8a550c3841e430a982c58b07d54b3e6a184e11b211f1639a87c4a54308d405d822ea4c707b47fe521b8ed6363a619c59718651b1e0e986c6a3eb16a41f546c786ce1b1a8cec47b23390bc619082f0a187361c86187aea35b3d946bb82551e8d43ee0ab91990436092a867c4dd0959430e18b92cea117111c6f9500d87662c460a68b10a01308549504b139b12438a588c30f20112c2e8678f268d8b1b1437c4b05a1f6118a57ac43308f62bd257ec5390ea52bd614281090c7e422a574c1092019219e31d886695b7035c2144acb86423f52537cd8f0c2619ba384d0ab0e1128562ec858c9127498c8714891880a435a228c02700561142384d24d05691a7e38490da877329bc4488b0b09de112c588867d16261a045828adb07722ba4311889315ea10cc31f84d9097a451457e8a1524361a7a4d8c07300e21564331489388962c443408b050cfa12fc589489188962c4433e8b130d022c145378893112212fc57a489388962c443408b050cfa2c4c3168a6f0c82197c2448af508962c443408b050cfa2c4c32083b91122136432f489188962c4433e8b13064e042431f8681160a2b6c57482d305c2285414082cf0dda41fc994444b9122224c2258b0b13622c1433f8aca9363112c5858891112626c4565c449162526c657489b115ea10cc2258b0b0c46084c99c834f14de2b6c195810919aa02943dd87b90f7e1cec34486bf089e19bc0b381949363112c58586338912191478b444b959618cc4d882750772112c589867f160a13749784acb88962c4c5fc8a6e8c67361c574444b8c662bf45658adb0766112c3ad83b909b616fc2c984ef21ae30cc4d84acb8c6612cc1dc46338f2e0c6457484bd09822b6c5828af5086611ec53781090c7e02940ce90c308b9112e9958ae8889318b499343b995d2188c1dc8b050d022c44537863315ea10cc23d81090c7e11743a0873908961124079834f04262c2c277882b264609fc7eb8a148c670ee45828681162219fc5898797063213049928afc87730ee4588867d0b5e2c4c25e8adb014a2ba457e81570292358469885cd0d1a46b21dcd3390c6628548ac8af505c2224444991f50a6e152c5858acb0772138c26f85dd068245141984acb95d216842d18acb1362363c3098d8687732ba41dc87650e263efc3d68d87136209d486b833b0b7e2b6c18c8cd516250ee6574862309fe363c1a78acb07da0fac2bf83b9260918ce18a932d16224cbc589933915761e9c7df93310c66462a998d32d16224ce455d87a71f7e0c549978b13266212ec57a863723154ce62cc859b0b262b2c4d88b0b266f106c99ac2752667152c2f2533195d203dc1498afd02ae05248b28db50d1e1aec3d88f171576164c585532f95d2188c25f84bd15ea29bc57e82810c7e3f0a996cae90b2219f455d8b130f4e1d54995cadb2653438c25e8afca64f16fc32090b8a58b09d496250b98b3e152c9448f170a1e177c85c865ca64b06740a493250ebe1b040c880a515b54c9624d83b315b54a2e1d4928aa6171c6c9855323850218ac415532183f24c7e0d69048a63b436420151c9822a043c32291c8a63704dc07d5319851e0c0a98bc09d21ce08841805315802e01ac07f52e5a26e0c4c0db92e50f594c4e21b869ea60f1684983525d82d64972891c21f2245335631b8cd49b1f189c6c751798b2e45e23bec1ab0ef90d7e312835ea62316842f042cd850a0b3462751f3861e19bc8f987a6a0bb085482e8c4ea61f1a443a4530da1761c12985c3a7084d49de10a927722e53f0e21a91530cde15742af8bef0eb23f0a7f7c6471fdd47ce7f58c4ea36b106c1f883ed236a0ed494f91f2a61306740a3878520163ffa983c41b0bc54c162f190d724254c0e10a9277189d3fce2cd8ff2a5ef01cc97b43998e2a0e62980c1ad03c14bfe20d92fd8b7e435a97dc1ff068515d613a8575038e474c8348793043a0e2c86b52f980d6109a1b7c3af06dd4bde03584288dbb170428b8fef03a60d9c133840121761b72627c285189d49862db9260a5eb05b46d152f3a5ca1c02825d04b0ce910ae2158cd4a27b168c89e498986160c1c4c4513d84ea09148348247227a435a66ac5b70ce908fe66a8eeb02c23ac20bac1750e0908de11b823f0b194bc6198833ea5df410c1a152ed883617928d4c4f123521852975d0b10c290dde2a2864b0b7a0ddc289528586620cf28bec4ef06a64a12318c26b22f907062cf863103814ba610a9006a5cf083c1358230854b03dc18382a481d303a408b512b8b4617827f9c30d1fe644aa965c5bd25954b9637482a2a583361c0a492c10f4d1a9e27881d9064e1a9a5e7c32709e22f3a971c06b04f93f8e14382bd01c23f8a970c28f029e0bf28c3d18715754b7e09e81a2a30f461c3d64fd184ea3f42166c1d90e02309c16652dd8f7619d296dc01d02a54b661958a6aa5af447456b51538f5a1e9c5f7875522a543ee87d874497d31e145f48614a5ab0c3c94e52d3841e2882965c59f259542560ec80a51aa12f3e0ec8bce853304240a4909505321262930c3af24c12f6e0fe81de85eb0c741428435029a0bd424f856d0ad22f6c7e942f5863a0a140a682f4a5a3) (ReplayFast.packedGroup 6 0x1fb2342d2170c723764140882f03b61684342880a9bb310d490b86390c4600cc6ec882f0b72084c0ed88230b1e16842d184ef10161f441d8820f23bd376621a86390c46454c89b8dd90ff63fbc4ae84ef0b260d7a6ecd137086a019c00590490c72188c01780330426076c2c785a10b4619bc3ef87f70fe60d4c19481d9243a0a746ec51538c72454a9b5c0330426161c4ab53678502307a9b2c6230b32362461652a98af20fba943c62d0a2948f6317923785c21972222c62b0c720a043bd844505513fbe01880331fdd0c7e18f830d26cd184e89b86131f8d485e01780311885478e0e98586a353190c2a1865a8fef1fec2c387f6983f13bc60f4c4d836e31328b5cdc7196e059474c4edba15215b48b54cbd8b3232f271ccedb05423baa69cce911a7238e28bfcdc925523a6a783cf07250e372287cc14702e93fbe31690f89907320c6e081611b5937be0948dee8b4b166c9b242518b4a18b41284cbb810e02b2158c6bb0c5e0ac262fc2391ad5315e31e91a89893182c30b8477073648f2607c3a9181d30e61048f70986330640af8c049843171c6204c178262068a607c4f309ea177465d4bff897e068a5f3c433089d2f8e504830d12fd139e2e2855885af04c48bf408d807e039c618408381061c5c0419237074a4012041cc5f011a020c26e8c2081b300fc0218476811b0b5c5ff8083184204dc27380d9094a305c0d180cd018e02345f38185181d2f6606681a281b30b5c5ff80831842139c2c180d881070b5c5ff924d01051b161f084b88107303c16b8bff02f205fc60b808317cd139e2598c5e81bf0f843524083807a020a046c137005e00fc06f808d018e068a16bc6c505ae2f8c305860309ce317a16bc2d717b203345f1860b0c06068c09f865e89cf139c32f4c3189f213dc0168fee97c7485c6188be3187209545f3914918ae31248f14c5797c630e490b8c3104aa417c5f34c4997c630e490b8c31066a094c62b4be386721b16610816d18910b5e0b88c4883730b5c36281b897bf2f8c0bc817b17bd455e3408ab29813182c27984f50c06455c32e4be3981206145f14083805e13e427b808301c2008a9b4c5910b262f329b3c28526cb08448035363862a0c3c50c53618c42164c99d521789ea13e490b535b90de07644b74c078c4e301a308c2090c1613cc27a8603214618449ad49b5862e0c3c4da52cda2f24b34609535f819e4d7693a80969897111c62550e1a1c22fce0b5816117e531569ae8c54a0b716142b9905aa6bb0c4c1868a18980f164c5374be1980e2f840bf8c10a1c343845fa41dd83fa07729adc57b0ae6178a967c4f309ea01bc0368558a53707fc0e551e398422f640b08c16a2af197c1d58cba9e570eac2ac489d853a0a7c7954897874e10b243bd15717351e963d284d709aa3ed23d2cf1109a23c323cec5790b021782365c6cb0dad1ac6358817288d7195c235456f8f3a130c3a945118aaa155c03b43f780c2017424a415d90ee0fdc0ae8889002619fc340889d112e18b432085bf0a96167c94485110f4a19721fbc05b02ba01841fb842d080a2224020803d007e19fc44e8587077220dc2d980a503b2342c0848883098222146b0887c87ef223c2c984ef0086010401e91e30b0e0ee42d9929b0b7e1e5c18c90d7106e1f7405281d9041e355c6aa826707ee15ba94dc15d111219fc44e51e382ba22243408896a0530db41dc452f8b82191c94d415d90ee137c26c902909c2010c008800f007a11e48f18d8b259e05e4698815d0976220c1b683b90a5e21f28f1c17f1e160fe47865029808600f401f8e7d1d0221ce1fc8d1a8a5f220c0218041002a11e421986430a5e14cc29b853f0ae2223c94f93290c4e40a443950a58a864a92839c1fb2091416647488e70045402e30a83b8873318b429f8398887f41cc334862f0c3a10fc8f18022852f0c948c58fcf052d039619680e49fb3026404f85a324c90156021805488e311c4256430b9f2e33840b88e0482eb0c2c04981751fb13e7e85090a504cd2ba61428ae88acf402c0c7449b826645fa151cf9f1bfa111c7d4422f8f723f343dd86e90f7a1b3c3b5859704220a0c1828629036e45e482c822f05464a841548503072207cc83042658762126a12fc2650ace097a130c5b504c145be8b78abaa6b3081413e53578b360c5c3375355814a343a989c3b32626085c201535385f20cfa90dc16b19b144be054903f225d43be8ca8340a0cb486c3de4ff5850618948034fc182120b42600c63b20c90b3631e82cc8bf30c1c0a590ee8be308548948c011f8117ae2fb849e87a717dc2f585f10bf23fd2178c21505e10f2e1e9855f07954d463d7876b22f14d3e2ca86210cdd4d360a38784a69718dc33a42618636313c0ec8c0104c14bce14191730612189497953498c5e1c5482481fb056d4d1e10181caa68b0a3410f8302a68736740bf8cfca68335a40bf8e6689331d547df849b093215942f98674a0cb16cc832533f8c564a0607b82a88ce7040492086728e1f16fc38751ed8b322aea5a1d251050e2d0c92d90529fdf01f40114fc58cd24a0234ec3250ce9145e2d9836d09e21a747e2906f0e4e47b43a943998c8e17047f783990a2d4cf625e8afea037086c80d46c38b76029436150938b7e424a99dc30f200d45ae0a6916b0bf612628dfc5a9237d4ce63b58ffca65f))) (q (q (ReplayFast.packedGroup 6 0x1a605a80bb18e9019e090811f1f1d019603e920a80c710342048ad680b3001c03b86ad040e1972019c59f0a96175a018d117042e492a017c62f06660ad415c81ff0356072a016c5a10b7a10642a285de801b029469a400b99320026647817f18d5001e90b8059005a002c0068009000d003601880330a2a314c258400780160034003400b80b200b485f81c1001600cc03380690ab23fbc7998571222900360068065014a2282004c059005a42fc0048065005e0036016805903820032017c8bd0a7222e2003c00700c602a40ed802f0062353468282a11af100b612881db005a0a0402c832f063200240ed859105761a0444342bb8c4a0dba128c02d00b20cbc18c8009063e12fc0ed828100ca0aec1dc8907117a247c8b9843304a218fc3808c1f12ad0aee0ec863d0b5e076c1408625044a21d443d888108664aba112c30922e6098438185c925d500b602c832f063200240ed8835050645cc340870110a60c7c25f884510be1b644254009838200b40048864805b070402c806511820036031802d006601a479985710afe452c1f984db085900260e08059057614dc1e2896703b218f4112895d0b26002c0038009001a41640ed8319065e225410a83fb22e50f160058067209249ea15dc1c100b20aec18f896700ce08940348559001a0dec00580070012416403180a9097e248c1b680a51b190aee0e0822512ba164c0ed862500ca230402c8063005a00cc034842d22963ccc9028319080d089603281c104a22302032c0650382239c112840d11ae016418f82bb03b6016418f8fef0fc60c4c47084f10c4a002c0198641222a12fc2b888d10a6a47a425e863b063221d446a9047107d0aee03288e10382239c2cc81db0c4a00bc018803300ce01a42ac88dd0a7223341a98a6f1e5e0a84706422580c601a40e083c10852076c017803100660aec03282250fc63fbc466835311b9089603281c111ce16bc2cc81db0c4a018c03483c1085200b40198067044a083c189826b04fa33347b78c3b078a1d7215dcf2d1c120a847cd406580c601a40e083c10852001c05481db005e00c403280a51a9634041508d7280cb029415d81c1081216640ed862500ca101e7ed889486df0c2497442bb88120704203894d0b76016418c80a5217e259c25f84bd124624dc1b6931280cb0164003806301520cbc01680331af60f1c6384059838201644b980650895096e2c583ee80cb01640e0897311da096c3d789110ed21c8c2c885af006200cc03288c708124a9c4b08fef0c5a1ffc28a826b0a6e173a032c059038225cc12d87af0d9e23b40ed806500c600b4019806700d2094486682bb127a0edc25783f30ae216a427e87ff04d63d7215dc4ef00b225cc2c883b3201230cc44d82bb0ffd096e02c81db038225cc2c885af11da001c03180a90016019c0348523113644dc3ff82bb0436231c214904924a6102412d85a712c1096e02c88c7006613bc342836f1b0a096c7a845238b221894184866e88971a044a841db838220bc2d780591066018c003800d00d21a0440e80a9101e029418f882906f6076c40984bf102e0db46c685c7097a358440d431f80160034034844b0e19076e0e0882f101e029400380630152019c03485591fde094413e831f101610a42048d6283830164016803100661e4c10981db0ae2070441987d11046481431088031fe6201a0e0c1db0ae200b40188793038213f602c87df06261f6c90287fe8383076c2d08033042600b401887930016019c824858709fa1f5c42c883910be083c2da81c089fb0a04033800b2092161c0ed85710066084c01680310f26171402c87ed0ffe1fdc3f9920503b2148c78a84fd1e851fb6033800b2092076c2b88033042601640328063005a00c403487ed219a4dac90281d9111a330478a822904c11fb60188067001641240db862505020194004810f1e420b4c97247eb862606dc79047e78fce134426a8dc48fcf384c26b8dc68f2305ac0af8c9c84c30854130477f8c5245a2342c059118e0d4c488444b897e0de218fc82f04d61f4202cc67d00b10aee01680310436482202cc44b12161a142cc83c108961dfc02c890303b60aec31088450b4621ec18f87e683830c4c2cc84ef03811dfe3428599089600cc40985b90426076c48185a309de1f9c1078313038306dc3c88fc7226e1ebc36781c10efd1e4638987ad226d07061e2823480b301640048007001a07023c0c5bd21491a16225890b03b61684453444b88961a140ed85a30b4200cc109862310b220e486187d68d0b2194225c5b9065218e43c0844b005e00c46c387fb1fde25742c98abb188620ba225c6850cfe0ca43c8844b050a085431181db0b1e168c80387df805e00c462187f08897019c0059049005a00cc44382130b0e076c995888d0896168c438835303b21f6c0498cc48f2300b40188791057619fc34280670016412403280090066084c08787df0fe64dac4a1882309760a0448e92bd226d1f7e0ed85a10cfe1a1431c862309de1fac3ef88b510160c4c25d82811156272437747eb8d0a16e431c867106a61fac5f286130fdd1fae1a9806700164124311803309761fb414086130fd61fdc21981d9178245f422c8e528fdb188c86187d08fbf16842d187de8d0b485c03280630066019c0348685126e206c10981db125e16842d188b10d16) (ReplayFast.packedGroup 6 0x441c1bf81070426167c2df852b0bbd041e47280a71caa2482025c025005200ac4af87cf12e2152c0e281070ffa23ac462859b041e0ebc34986c90e3a08c480783cc808b1b34000804511b616c431a87c90096227c083867d11c9041e316854b25da041c411849310f5012e3e480250052166433e88e5038a20f43f08329041e19d43de86cf0469011e014802705a60b840238818808b000436680450096215c88e87bb120218d431180490b6218d401480270dd241bc28f85370cc60b4c170874b1041012e42b863509e20db448d91590976208449686250502240421a825921c50126015802708f2122448d843320a2453c22640478c4a1d2a022c6cd03aa01141e587c6808b19f436681d5008a0f2c43140458cfa1b340ea8001099e071431a918b06da16c431a84f1008a012c02487bd0f76436485890bd0a3e14ec38c87630e661d3c02381090faa083c0529261082a1002023c0470096118c2308433090d0f2e194880283ab07543e5867d1242071442492d30fd1075631684890c8a456432f8f1705a619f4014802710c620b43128281054e1b947df911c8003075436684fb0b2a140c3b687250e261eb439f87650ede1884267802500560f441e587cd0aca0004478915923da2042000c045008e012c024802b004e114422784850be61d3c39a8001082614e428f44fb8c421654281876d0e7e1b5442186cd09f618842ca85030eda1cfc36a87651f7e243c2d88ff88dab00ac0138be689f71654281876d0e4a1d943aa87cd203e12f446941d58daa13ec2c986210a061db439f87130f5a1d947df86cd0056009c3f284bb097a2f9c0ea89268fcb1b4401580270cde2f9c18a891722b220623a5c281054d13ee2c985030e261eb4310866f0eca1d543fa84fb061e4d5c55d881105c21b3401288790fca49443cc87d110861cc480a81bd03b20d0c3a58cc68feb12bc33788f5061e4d5c55d88790fca20449289159028a436c47846d58b26140c3b6873f0c421b5445786d111491b562c985030eda1cfc31086d511491c8618782f08dab00ac0138be7097622a2368c43525311b3646f86cd128e1a0433f896512d616fc42e920526120ee2366c8df0d9a25942c886d50da21fd236ac8650d921b54318832710b91b4636689650cfa25ac46f80a50da2209c39083b8904f0094013814724860bc2390c32f10ba43b47f38327051e12f48c68d708da30c54187882721ee0ee2366c87510e21b4436688df11021c844aa83170fea216486b47cd804a00ac6f147218f9a0094014854b038a221c3fa8269041e08c2368c87511be1c8438e87131f7e140c42989548d9b21d436687130a06255443886d10b02217c43346d190ea237c3688725110221c486b886690e321d44384881804a00ac202841b1101221e012802b0bca4bb4202888198ba22ea0e2c2750066152c0e285e51052211443dc2e90cc521d62c9859b0b3225543fa9337117521c643887af0f4e1dac7df850312aa237c429c7cd0892214c4b548718cde188c4824503805200ac310850290cf0c5c3fa4865804a00a4973485f84ea474c18a882690b316fc4b588df005200ac2c986210a061d947df8853a23a217211ac317046918467d983c719d5001e00386108a23001c288443f800e10fa02ac00700a911260038448909b001c85c45e7800e179a20ec0070839212e0038b68908b001c617437d800e0df21c1c00707051ab600386ac8823001c208483f800e47ea41cc00723dd20d60038a808877001c21d4833800e319a417c00719c920ae003884c9053001c4b64825800e41e2220c0070881208e00390c8903b001c7dd481b800e41f240bc0072049008e003802280ef001c03b469f8b721a7a409ccd11eee0f1c7b9480f8c1e197a405c62f066e0cd43988fd70f320ad430782890516451c32e813f040615542a593470b46202c93a81529017001c02d80cd24e64742401c1d910050bce37d82f2900f0c3c4d243bf81160efa401cc0120ea33523ffc1df220e07f433147fb89de18a4140882a8fef001c1d390b68fe70c7457447f1864e457215dc28305751fbe1848ff48be30c842f8469f8c6e1a7a3f6c62525c91f8e3118b1285eb188c17a47df8c462b2a14cc63f05311f6e2028c208d3b16dc34e47d78b66219a166c31b05990a9631582a48fa30a1c05a47998c5e43fa1bac62f06e90af631782bc857318bc15c47698c5e1e623aec1390276198a36ec6470db90226044902c8d2f16848da4299886e0a62342c62322b504be317812e8bff18bc7f142a585060a922eac62b22a114ae210852a8b9f001c1d582071049151611e8528837706ec05342f1828e0bc2291c17b1a3514560c1818b1c7d13f62ff860508ed130e021803f087212c63228476889730b48ee8d8e880f04ec10b83fd8c8a12521fdc46d222104ce09991c887e70fcc676838919cd0fce1c3839319d10f1605285af080610042b685cd225100b62d087810b0e13d40a090dd23f200b499090330ba90dbe0038ffa863f001c94542f3804a02f434b4233841e09ac3c686cb04650ade03e84a502a90ac628f84c307f90946003860d0cb60d641048d58842f04ec15841db84ae09547a741c19ace356c1298d8083572e5c89b830504220a0c0db86290b2e1ebc3d687a70d9e1ba47f582350552059417940bb803649ba05ac62f056d)) (q (ReplayFast.packedGroup 6 0x38b40c08ec890bf217c0bd817919e9217e6ca818519f12036401880d0306060468341c383860b7415a40b98b8e3992059ccd30b8e3332058c0b3017202c205ec85f1a7d02e605e80b718d902c665a80b11a7d02ce05c80c1016631ca42fc5151dfd217677285c71dd121666f485c71bc9046e091811a90af33dc6d2817f1b25214e696884f82fe38aa114c2290a05046e093811b1c81213608e812b1b4121260c08d1c908705fc0c18e7a907f094c12b8cfa907b11cc08b48318b9a33c2416c5cd1c2d169e2d3862d1fc120a665b81691d31209e4138f5703d63c92413c1ed03e23c7a410c29d05423c8a048c1ed01211e6e408816f0f35206669b8e8f030a38da40ac16702d231e2408d071190520367128e9102fe349a401c803031205f40c38d08900734e40bd81791a21184620286111f5d1bc60ec836d0de11ff60848e508feb07646a847e98c5a213228fc51f0842108c414836f04f20d023f2c62b23051f8609e80d5063d1bc605285bb21423e7c378856d26391f56093812b025a36fa214c0d70bba0ea421447cf8e2a07f41ef47cd80e24b8a3e5cd231d1605fc71047c9886618fc89f47c79b5e3a440b58ca286e70dcc28b478d9e0638140af8eca85230064148477b820a21b40bc817f1a611dbe1418285140908ce0ec82328edb18e431a863715391d9676884d71d311cfe141873e8ec705940b08dc28eaf051c0a48af88e9f1d3c77784d11dd91d3e26b84d51f1505d60a3819d02e90a4600b82908e970844141932c8e7f0a04535473d808207f403b4737833a459c0a4927f0ebd1cd61408c568e67457c7fc462783a2476c173866282b72a340ad45399c16294a243c487234232ca243c53902da121a280c6270a011c96170907b056a085c8a3471d8c86156203ac06f00ea09f2031c063158e102c55f4719829226aa389c7130b9a172476a47139d56171c75746e7845233720d5ca3d13ae06ac57646e58dca2c2418d8ab28dcb0c8c96c46d5864e0c841968a728447006c01082228da31b4426a84d71f591b4678084d11dfd1b362db867519aa382c31c8a9c8d971dec37292808d93076453646c794c60a0450346a7941e0a04534469394160a0453345f394e60a0450c45038be6277c4cd850313de16e47fc87b920fe271487189d08be717cc4f2850313de19f44f6899b0c7212ec4ec89c5079627ac2c386c70f0117ce281867f13dd14ee7938f7d053e37ca29cd21b1be5072e14481ca89d706840cf85390a22124427585e68a7306840cf883f0a2210848fe451f884610841b791630cc5140e4cd83270a7227ac32385c10a06277c25e84c113ca27144ec85bb014a18fc08490c106ce14cc0e9851f135e08541428f9e8a0714e44f589c50b76029428f899b064e26bc2818215050a3f4c0e990ea8a73266c193863d03b214e44ec8109138a16d4052908506da14ea29cc99b098227144ef80a50a7207642da8327042a0a148758fd28a0726bc4cd82850636085432385c10a660d9c28189d9098227144ef80a51fa64c348b0450393360c6c31f8109138a16ec05285030a77430429d45ad80da412229dc9df097a279229cc51f135d14ae187814b0ead147e197851f13ca12f44ef832f0a3e279485f89eb097e276431d89c5210a07644cd451f8d021e5c4f64503842a266c052814d0fe513ee0e582dd25f5121e6e1816f190907ee82481fb03fa1972231c4a50601114618d82ba889f260c1868a0e81d708640754349874a0d241b0444d840a080412243df816a0a2482443cd87be0d72029d26500a50ed6090838908b212121bfc4f30c5a187217ac5bf14ba28e4153c5910fbd07d60fa926284b30c8c8c442358c8614fc316865c84630ea421741d5876a0d320e2c32f0f2d041e19791412409012e320865e809301f40a940478c5a196a022c0cf04f90006000804500961b34023804912be18b4083857d124d041e2c8886b038a18f4278890f0866041a0e2c28110620c9c0ec91390ffa2194365878c820f188c01580270ef61b9439b8107205e1132024c6cd0056020c01386670c820124316865b0cba11e4248848905c2441c1bf81d5038a212419381d904620cbc6eb41c5804e0714465884306da07646ed41c58c7613c40158083004e188c219844d0e7a1cdc858877b04fe18740e2883d050220320e2c0250056009c1b687531c0e321c54a85c707be383a024c4bf11b6240448d8623086618ec1b68049228a198c41082d310ae0a04353404780961b3429b8047038a257a023c553008e21ac47585370d9a16b42e2802b0b86077c052832703b218543d4877904d209ac34887fd04ce169c106821511321b7c8d9824b0a1645246a941078052009c16982e11062189415340478a6e164436685ad097e12f402388d31196188c368873d2162185441e4047897a19043168537046a451432f82d3020e1d4c3eb8771109e1b9c023410790920c9c0834235897a14dc23c865909c208d4197833c846b13c411a836d0fae218421988f4846b21fc99889168463212440a822510fd075682091a4820f212440a82812165012e36684f10096041c29b81c50a9612fc47286cd12421f5c25e8934838b236c25f84bd12361f5c49641078c821b34083895b120212fc25e91f7123624b444588570c760bd2083c6410d9a18b432d865d09261244244911105ce) (ReplayFast.packedGroup 6 0x1c324aac0cd0905249e073918e844b0c6c1124863a20e249a3b7c12310c5024609280908be71dbc2f948d5819a2352426c13717b10f36091884c87430e841e646dd8b761b724a8c3271f3d0ac62d982b0837307b40dc494d8c4a461a4a4cb6f08122cfa4a3cd5f1a1a061c69148958cfa455a424c8951086212201dc03b006a362a4a1c0d5085924f62a991d8926f0b0c1608e5a926b0954661492f84d627a2496c67d0d02254a463c8c71c21237649688dd1b92058c6da48dd925a05b446e492d9bfa3be40af8ebe924f1c540f082890169248e17b8330924307fc48b491f8a5222aa48ecdfd1be20a6c6e9491b804e418248bc1cb03a1243e6818c7502ca34c20d6c019035a1eda478cfe71ad60bfa46ad23f23812346070918e91530b841a148a5994205e4649400982d6002244bc8d502c2057c640479181ea17343c840f581ea36c44788e9681eb03d44788161191103d64548dc4817303d493c80b88beb35cc0bf8e7087072344452413587060af207ac0b9026a12f40ab80b90bea01f409a84d909be12f4320866701ea195c44b8717233d237e2e385cd1ecd225e07a8659112d03d605c8135097a137c26c85f511be01f432087170cce03d4329919e81eb190407a865c91bf04d444b84bd0bea02e433386410f32194c03e90e702aa2a7c0774897817204d426f84d90bea4664067886c8beb04d427084d9115508e613f86f0826b08e409a43f7851a008a09ac0b9026a0cbc87483f711be04d4197871b122e190405c86670e2e0124487862d01dd0fde38d8917233202e209ac3f7122e17d432080b9098a14d4252889723c20e8c09a4917898a02e42fa8911894a22aa378c3270de1243e03e88bd24e6493a44bc71b233103760528a888173037405c84df09b2225c48786770cce1c5c10b490f912e199c3208f330af6085a44bc0b9112e452426c84e12222148a44bc0b909c21e6a05cc0b90473171438d8896817302e48a491110bea08e442cc7cb0666200a11cc5f501ba237c05c871b000a199c2e28859181209f42d48239121e0cf246fc3b7098902e688886410e360fdc06e85f511be19641b783a3229614d419980b891bf17d432086670b8a216460482170f3521662fa91110e3621623c8c7911f91236e3118fc291a3236c6ef829b1b9922065ef8be0909f05940b38cde8ef70b8405a46ad91021ab40bd884e8d5b34b40bc8d168a93345c6b682c51aad10be2178e2b1a5a062c763442f885e152468b442f8312061473a421d9aba3a9c0c28e5c826b0cfc19e80cf0d59037648580dd09b21f6c26f8491092623441a1865910d9037625c86410cce131406e82170b8a1c6c217890b11561dec93e8099013e237c09a821d01020904487c6790b19242e27085f491af39c46b981851d752346924883323cd23366b38e63030a3ab2432c5cd11ad1f6e46888cd1df1016606780588173217438981790fb6173405c47db90ba21942e487da920f058c0af8dfe90631a3440140b381661724418485981561f2a416c8590b9220b2436c86d121d21fe61f85cd18c5214e4a4887f02f605e468947cb8f96245c483890b10a521b62e68910885f0e9c21747db90da1c4a238c5c509ea13cc79587da826b14d4401857f026a11c248bc5cd0f9524462e38f7a921f3ddc2e48fb6913f3cc444f8e14921705ec0bc85cd1a2d241e2e688808f971f2c482c90502f605e468649059a6a061471948819c7e34fc0c28e9690db05e47414811902245fa3bdced31c2a057c786452391021dec291886c91bf17348d34549830e35f20edc54900ed07060ed81c111be3db23edcc410fb6172461e49039c2a33bc0b28ed290bb3c3c42e49019aee058c69848f59c86062c6a148e19eca238477348d799a23d940b48eac813701f404d425b8af2096a38bc71711d923464688cdf02c23afa468c16311a11e4646b879102c231fa0d7c5330e1a06bc81048f182be05ac65248ed8ae6160c1f541cb83960ae245ac8b51df523ae110802291cf0bf441292a905fd072e0e582b491cb3c347d2816f19dd23860b78cd091bf097479b48dd82ce3a6a46dc8a505420a7478c48818ef638ba40ac8811e1920466158db502c232323cdc79b102220549388da491af1e446d448d5993e05ac6d548d3a1c22f545f98bd102be2f4a468c16f1951233665c81691d35232e5eb8c2283b7076c0e048c782d633aa462c23904821632460c5730b0a092a45ec079013122ee6fc815f1d7522e67898fab02da386a45acee30b963bd2458c577223522be2b892c6915722bc4558dc8915f499c0b7816d191922ae92e8cb89153059465a48a78b520fc2452cf1b1eaa0a7c6f048a19cce3df41648f38855f090c157487190e236e46df829b1b81227e14f8f8c913706040bf8d7c9133009c014802518f522566a28e4503163c12446c88d1f0639d41628f4a911b223473482c11cad223616182c91e79203616182c91e7d200e4068802911715e498244f789ee3142443c1871d1d220677385cb1e2521d601b887490ff34a40bf8e268a2b345c28a8e74900734e44018d1f0316387243dd21f10f300841bc4875807200d4685486b90d6391c1508e6690e338e414e829f1db921ae14e829f1c91219e01a8d1a90cb3b9475581791cc1217e42f8ea90316388242fc189030a397a42bc85f10ad218e3ea8dee90c3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x327c6458cae993f058c0b78c9e8593366c6ea82c91bd9326e663816d24ad322e0b48e8c84a7094c66243cd9e823d6c12a8d7082370f3408d4c418b063102633cc671955013e02784769913337c6448ebe98fb3ed470a84471f6130f697a8e728237046c61e81211b2905ae0b58c8b02c236ca0b5c16b02be329a633cc6718fa05846d34c6782d6057c64d48bb99823a2a3eacc6711751dbe3b787d519b9333e6678ef699cb009c0148dce93170c544c5412d825604b2666cef7199a3af2670c39321a9337677781250252371a207c393081e434464c4cdb891e123403b45479de23ad40af8df283b7151c0ed4cd99d7a33740b28dfa871b0e4c1c68f9c99a700e401a8d4e917722ec77a4ccfa56e3af265fccbf21d933360b08cdc9997336c75d81611de9331e6d581631b7d134e74784d31d7920864108dd1053637b2662c2571a9d330e75d8df902ca336a660c1671b7932d60b48cb48efb1df418041ad834e06b2649cc931efd32fe3be8fbc9973080c0e44cb78a4a170a633cc6702c605b46d84c679d2e059c6e2490798ce241a656c1d91bad32967588deb02be3baa650ccfd02be349264ec07d115532661c98484992737ec14f8f28991f48446ae4c5f819e317c8e24c8982ca37f2643c13720a9320e6f08cc902ca3a9a5b9c13724d52a060b28e1893af3ecc22c8e808f07086c9648fe725464b121c3c3870f05262e1878a8093032e6c13589d68fcb3f447af81cc8f170c5c18a898a8e77208c19d468b96e628c458f89cb0d162d5a35accad02c605bc64e462b8c6e18aa0bbc7ad0f621cec35a87e502ee0d3c992437386da0dca24ec63f09391b2e18a8317130118ae2dc8329050244d496e425d86da09722aec7b10c4a2aec2ae878a862318ac18886ca87e3106c2d083f0875b0eb43314c81976e08d45dd4c7f862e0c544c146cb89de06dc3654c7b8c6e412a600c62f1392197a22fc83311510976600825d22c10b1e219836d0c761ebc3d690b1217a1b643a98c01058e14dc817845e8b4f14fc2d3915498f318bc8a1879f1152124c4194c75860e0962639c315061e2822637c315061e283a636c5611b1131ae07d84868ad318fc1af449d8c4a0c54337835f0f4e15a424e4c598a9600cc100866285630db415845a7a136169a2f7c6430c5a17ba44bc89718b10f6604f8097089a47141ec85a101020faa463c8c71e15319e633816302ce372a633cdb702da3a72483cec1120e3bea618cc3118450c8e5fb8c1c84b30c8c12c8dba98bb19f458347c7861e1644311866e8ec71f1c3b18cb302be321262ccdbf195e05947464c57819e08f49ae421f91521aea0d8c21f051a06c22bbc5770afe177a629c62f05723146307865c8c1b1814306865c845308a47ad4c439d6a37cc0b28cd8907f20fc6654c418cd215dc2bf83b7241930fe83992ee987b0f3408d8dc6835306a43b44c3b84ea44aa615cc2b1b8530ce41c84ac840308040e449df830e360473c81851d95061e4ef8d31030e346a615ccf903123692430c8611d323c040c38e40961730cc5858e77030a35fa585c1870312346248bc4d51855153e101891684532c2c793822919b115362a7854d00ed30266048f0118123a640c48d40986734bc764818b1c5930be0c181891d350866457928904311cf61d2873c908f211c08488f28c3b1954327861c985b134471f4c2b89a23a5a610c17b02f2343a430d12710c130266048ec902f635fa60fc4d71da130260be81831a5d2fce26a8c2297cf086c9624be5937a445a5f0c2e1250926be19892c88d4f26bc3534bd782de325a4c2c315062e26125e9c317061e26b24ecc743068523d64ec88f525692f46187831514212f0652b867d14a92dbe5b7831318b12dbe508830d13092da65c887938cfa2e3a373c23d124104b6090812c889b034422686a4825b04b471a411d82520474735422d845a3ca43738f62889b35ac8d8421984ea168c3c9824b089a08640e64b3f80e601ac2164b138d02442a4c4c98913660c4450b4ae981a246624a7c32d129d08b65748ccf045a3c72574c22b044e32fa565c11f1c8128de31186210c4a28da54ed1470c1e3f5a54ac2751151259e2cd8966951b3c44742817f1b212a0618b897a94e70c24186897c8ec32a7c03e876094df390c78584591e21272617289c894bf144432d4419883e106403b49ef80e64be223ac55508e927b67d484d51df127ae8d885e2926b3814765816519c120fe41f893504a6095c6374935926a31c241fc83f02ca23ae475825304ae3482475cd2704aa3a9241fc83f1bae095467f40f181e24d14475830293cb16fc86549df8312062c71749d993b206040bf8d8093b339e40c18d1a892f00fc01e87b5100509de21a849684e309c413b807687ab0f542f149d18b2611424e4c2e300ed27168ba8b9a935f0a1414189fa93370c9c84349739b0e43c428142599f9e09624b6c5a512ce401a4b5c5930fbd207e40f80f710ad259e2c9850292cb006496d496194be18545024175863205d24afc2810ba91ade18c91728d5f0a0c0b986af0d6e3fac3d9916e88eb152c23a8510929f0c8458a4949929e19fc4bb440d881a25242058b1e928f1a0433e8b6e881b10344a4485f90be251a4aec67d125d256e4ad8d3d1c7a061474a495b92b634ac0bf8e2892b705ec0bc8d148013057c004495788d2) (ReplayFast.packedGroup 6 0x49f425b8669094a128425e84bb094613cc27d9285000e160493e82e10c3a0a4404c809d24aa033c38a87d5025a17348858ca104aa3a8c0bd8ede89f7160425b84a501d30bfc18086070c1e03a432f8333087d13e62e6910289eb11c421f44f3800e327c955903125e111c608a9293022d10fe3e5843c869f001c32a813286470b1c6c342f589d6147a097c0e9025d0b8e2718942857b0a1c21f42b389f6073a128c63b1609093e3028250848f247c46e415b81da056a114c5c105e9087e25287b481f7129425b4083861a169202cc2e116dd001e07d800700b204fc28d805901f6020c65385730af6178c10f82e1000e182c30c84f309ea180c159865c843f020c02c80fb109a087a041c00700b204fc07d836b0c3203ec003805912aa020c1a7857309f2230410f82b9057a19641718686843f23042bd85730bc6016400380fb01060d3c30585850c3213cc27a84f90c06073c8828f2b08e2197419a82fb1e6608a202cc007048e1aec02c860b0c06087c6079236843f001c10f8247800e25fc02c832301420e9c07d857b0c3246e412382bd0572151432c912a848f01644bf8323183a028202cc2470c16180c02c865d05c2093a123c0fb01060d3c2c1897f064601f402888bd11da22c406788a90ec1016612380fb01060d3c2c1857300b20fbc25c88d511950166003813b07561964305857b0c3213cc2b984f50c06093c67980590bc60ace05a82031e55093e35d8006848f25fc00386590c320ae40038c0301f6185c123846d0f1e0c8c12780510e2d093e00383ab0c1615ec2b98603249249f402c85e3259e466404c80170f462202123d23b01f6020c1a785850ae6091c4768c3123e2439a123c4c5094a0c8a003c60b0c06197c003808d85c248ca003c60b0c06197c046824700de016c06a80072009091e07d860b0c064b7c32f40f9888e03e2046c4f50566093c48b8c31011a312435080d1116231a430586030cb6197c4a28c0f01f616142b98247247627245f9808311fe1edc48c42b3849e245c61888b101060d3c03e8583117a182c2bd86030cb648e4967424f81f6014419140fb849e0acc07d84d917ba232a07dc60b0c06197c43f813911a6451c07d487f8566093c4bf42b38566235446942b381060d3c305857b09e615cc30182b309b2300c249849109be23b4924927d00b2178c6318c6117d621fc1fc8b1c85670acc469c58511a6186418042b38c06182c32f88d30b0a186417d833305651ede2238bf08567093c602807d0566182c301865b0c321edc7eb923a91a7180c469860b09b2197c61a8a9e8f6f15ec2c285730bc64b3c3db4a9f953e093c191c32317ee30440b38bf491a72a7c469824f01060d3c62284df11da49f46188c19249a2f7a622c60b0af613cc27a86030cb613b432f83a90412303c06890a3260e492481c8c30953f234c87488b101060d3c666807d049e301426f88ed0c323f5c54f4c058c1615ec27984f50c06196c276865f0752303c57493072145234e1278c051196136446986030c16197c61ad1472465301612790e917bb245c46ac60b0c0649e492d865e849f020c1a7860b0b06185c30184dd09c2138c802865f11da082409e8d09049e033446a92a324fa205c8678c1918c631a46028c6117d6111c1fc8b4d02962b42127c4e1200a180c305865f1a1213742718bdd02ae12f419c86190e62020c1a7857b09e615cc27c88c10bc64d1c15e833513163114151824f18692f765ee82e1248d34262c28619066a0bea5eecc1917ba05946024d0781ce0122679c01119e534160678c5f1fb133e602888aa99e7017407e4cef9e9a39dc1628f8499cf12a48c0438787f20e1a5eac5bf0b42420c5ea4a158ba6285266ec327064229aa65dcce70681322e19380a687ab16841ea858c950333cc5408ed6984719a48154c1d8af6416c13a923b225522c6041834f21ce028447646b58d6a46f236fc8af048a22c436f81cc97ab32ec2c6423f991608fa4bfd23517aa30740b88bf48117022c2558154922f46ec61148bb862a0c5c4bf488781aa409a0c5ce73031635da385ce1502e233ba209c70b0825060667c8181110e38da3b2c9170ec91f9e3ea8fa311761f9c2688cdc996b168c2df920d01a248e20b0c8291f46058448b84d1196934069a08eea9087360c4218f04922324443cd4ca1994234da67dce2302fe34920c0c18102fa388a67ccef11cde05e475a4cf5865a4d8a212c3e1084902ae0569315015532be0fe931e98e335c473781851d692b2e0c28c709303168495648bb995e1f9a127c32d130104b612788bb02c605b46d4411d825a04745658eee99e3067440c4ccd81c20122653c0d325a120a6666882902de058c6534ced866e1e6a675c5bf0991217e42f85cd085d33a62e4910a99cf04cc4014cdd82ce3a62663c149028e2bfa662c0cd25bd32ae0ab8ca58966237264dc14918dd323e00b8100931306b48244229929e26241144c2f985e350a46fc8df1f4e17247b0425384a6323a64cc39321a6326260fcc9b1949252610d8d6a914332ac4508e6f058a3d02496c92d129105ae0b5916a82c3135c26a8ced02c2307a660c64506b211da605c579181532be26b84d502be3b4264fc0cf193d32ae45082c30582393a64fcc5f241924de8408f9683af040c080806b03ad203640689371cd9014e06880529917)) (q (ReplayFast.packedGroup 6 0x3a7c75c8eb11d76349408c80b103da0e1a0f3d145095e12fc0d7814903ea0c646458f330b22079c912868f0f622aec19389f30fbe27da0fac14903ea48943ad87590ebe436485e86c104ba15842c8866d06d244640538be515ed09760a492250d1e1ec43af86c10eb242f43ad90d907662c4455d8a0b13e6283488b8435137907d60a48c73200607d42b0859106d22b720fac1490e422b4c504849d14c906be1979205038a42fc891843d03c216440a481af03ce48943ad868f21b242c43d88abb064e280412e89f883cf052419381e6835f16440a481af244a1d6c3af868f0d821ec455d81f513ee280434c89f883eb42c486c80a5222e06542e381090c2a290a0d7c149035e079e54289f5086a0c5407b8177157506be0a481af22ca1a3c3d88abb144e28b408481d9224a39420d7cb4b093a289208bc08d074a045c22984af22b206bc87483c1099e07d42e285a123f20cc419687ff054a05240a38c9b141e2b8c53483b903ce03dc65642a59d223b247638199033632620fac1f518de1a9c33e80a70c72160a119c67d170d07d60a4867d2216029c8018639269a442411941afa2b212bc0d7867d087a168431991f904be31fc0fa89730f5a1e9c3748fbf054a44748c58635154d0a965b08a29150e270c27781b7088a184a0facb4d170a2a4496989cc835f456425781490cfa10f4319825f035e4594960868f0a061ec43df859312e62aec45d911d12f106be51b81f5117606ba0fac1490b6e489434787b10f7e4d5c7fc8992835f2a142c28b50825316848fc4117811a0e94257811722b2191409485910b262ef43198bb882532e2452780f7062a188c49f893b15761ebc3d687a70ed61ba47f581af0cc60d64279865f0a6e0b2c3168b011772051c152934d0d5e13fc09481f503360d42165cb67149e19ac1bf8bb922f2278c10d867320ce029467e41af85a6257c5554117a2b212bc0a481170c6628dc0d791650ebe1a3c85a87b10596097c9b1866f21e2158452d85f9161d0b2e3c5897284bf09d43f282e7068506be1e38593172d045e08b843d26c606ba08bc1490b220f1c21a862322ca045c3ac868f209a43643d88abb14620ecc50280a5222e0c9c99785cd03ee097c2b582cb25610f1e0a48b57147a48948278aba84c709ac13143a5811a12bc2664365863a4b52119c8db15d506be8bd8b14822f1d6c84b40e98666198a04fc5790b02177a046c3c70119027632385c1035d023608b80e9096e023413a85e50ac644f2046c08d1222027404f801b25710236119808d0bda47621b1c007197508ce0808103003e08ca191c4f30605092608481d91c9d08ce039835c822f03a411983d1096e128425d866921d209244a78117064618b41b18365003601bc286879a8647001c3318133087d045e1d2835d003e045c21f424981d212dc3348573074a47642b18a9d06ba141c282801f09ee0c8c08b864f028620cc3e5851f210609221e8c4b70cd2001c1e843238f36479c28f423381d210f425b84a509760c8c2388233074a0d7400d801f022e13d433e8775165a215c54e80f714450c8e21e84b7094a12ec33e843d08e208cc1d2835d0036007c08b84f506461dd4204885716ae03dc54e8a3088e3001c33583d1811a0e948ec850b06ba007c392810084a3076412840e981d20f1e25e84b684a317ec12843c38d1a33b469b8d25022630820f3d24d030103a607484bb096d06ae14086f081d303a40f389af096e079c5f0898b042606ac25283c70a860f0a1e3c6630bca48cc1e841ab842628dc2cc866f0f4e3efc3d790b1094a11c429b85430c161a2c1e381aa88e302342f283d1a3ce1e6a0f3c4b7094a16940f343c7980e2eac3a98bca83cf084c0f382c79fa209d410d877d0685079e163821303ce0f0c18b831512f90f0e51b8603065a0f0c36687b90d1243c49ab850287872c5c50d8a7516322c6c219862a83cf079c163c543235202342f2860723ce33b417e41e7899e00040f38317062a1b2c45d878b12f20f2c4c341e78b32084c51b866f0f4e3efc305868b03ce0f0c30383c683cf1ffc29891e508e2044444b876f058e03d40b58c670162079c4898ce08787084c51b85990cde1e9c7df87af0e4605042e28007078e183c94887d50f3649f442983c307a2182e3b6918a858f1ebc3b586630a6e363c55c8bab058e2f2a1e8c007078e183c948879b199e046c341808f24fa1f0c1e888570e9a312a1e3d067262e235c4298cb1078e22922d2c14104261692301cb1f16722d1c5418b45165a1f2439690f08b4b001c928872523860aca2c2cbf921e1127621b849c8b072bfc9188b648af73f3c9a643238d1a1ab2074c0e90646023604686628ae71294119432381d212dc25e84bb096e129433191e5064608cc4a7843f86621d8c93e8802864712dc252843d0467241c2e387d481d303a425b84bd04662f8491992848467001c25b84bd0942129492684bb087e0dd414392510c86193c454908f05fa1dd418c843d0d5a19f419189cb062e2c7c4e58a8f04662dda191c409165a2ce454189bf06462d1a21fc4b7094a4934081810100d6005c054843f0ce6086c3e6451fa4fa11c43e544fb822a200a27ac43d0f2249f427a40e981d212dc252879a89e7181c40740e989e6090425b84bd0af212ec07492f0848309048f340e9896e129493e80e889e7) (ReplayFast.packedGroup 6 0x85c8a341bd8f260bb41318ae511fe15841c38be71fa216f45a78a932292025438a8b8d014a0f2c0ec8b7d1a9e0c540de8a348ac3273c5a78a93041e1eac969857485db19c45b4867104c62b941768a350c5e0a1c1e384ca85db2d3c052832d164a0ebc2dc91ed0f5e1e9c86c8fbf0806382c1b387811719098e2f58b8f0ac208be3208a93063a0a142f58b8f045e28d4317914505c202e432e8b4f042a16bc29b87cf014a0c3c1768703209a42c41318615139e2e347f289568c3302e48a246178b7641722f5c5eb17222a4c30b870723e5185e47f862108922e2a2f5c22f146a18bc2f58b8d0a86190c91b45eb8b6217ac5be8325269617de3dc8fcd0e4117ae18785eb0c6a05041178a350c5e191432f8217057209fc9188b4e8bd708bc1708a348aeb478c5c6422f8aea2e441178b7d0c6e31d2117c6170bd62e342fb8b8f0b7a192c2ba8b9111fe23ec47e87e90a862e2c61d8b4f139e08bc34e46178aea2e4431c8a928bef15d42b045eb8aea2e4431a8c748aeb1c1c2f58b8d09e217dc2608575169d17de5498b7d063a17ac5c685f7171e2a4c14181090c2e273c18286128c2f2a4c2df8c3b0a6e1bca2f5ca93042a17ac5c084c1169e2df405281470fe517ae10a90bf06320a0c383814d1fa61c0c382868f169e40241d985ea8bef190410a832122e61c0c2fb8b8d0b8230dc5a745f7844a2a4a2bad3311701158633e8b90878f19141e343ff8ac22b0c18785f707fe2ce48a285750c2e164c59945758aea0ffc59c8b1916421f8c30e45f78ac22b0c1ff8b390aea287c18482830bee2cdc58c8321042a42b438181f70c3917de50f862b13722c641ff8b390c82158456182110b360ffc59c857506121e5425e8319165e05341d990c50bee1862315c3ff167215d42b08ac3143e0a0c1848321215a4bf4381840521b22c6488b861d897a2cba30cc56126622b0a2b0c3ff167215d430c8b37065e47dc3c190bf097a183c58c8b2f076618740a491010ac1187659a8b1914f2218c83380a5064e1fd230cc3ff16720cbc05c8b19014a0ffc59c90bf166a15d44568a790ffe0c9c0ec8d51203246442f0c50709d90ffe53c863907fe2b0c142830f24622c621ffc3ff137229e433e8b371632083c96987ab23c62cd21ffc67d166e29e413a85a31fa206cc58c911d0f7a1dac85883ff0a6e18547fe8b3525962cca1ffcb19223a1ef486c80a50b6e17942f084050b7a0ffc59a856d1441052e0ab814a8aeb2cc42ba8a1f062a18644dc85610f4e3fac3a58ac30c562cc434081c5166d186650f83151662067430c8b390c3a2b0c5288b188c3b2cc410d870f0c3915d65988647137218ac3438a7921ee2b0c1878c4f216a1ecc878866f166616442ba8b368c8f191c3418ac28d0f1884599861722891a0e59086231fe629e2323cb31020e18ae33f8b388c3b1a0459b46198cfe2cc230bc8ad089202e459b41bd837a10ea133c7790de61a440c282668c27085431d81d91f81182e246848f0e750f7e38a83de8c07278405c89e282970c3c0a58ebe8bfb18bc32282e1228e197424785108bdb051c0a48b008b07160c2f245d1842a0da22d9c2e101e61e622d2c4d90a0d163631186211729161628384930922139441185e70b0719641a141f58b4607d22bcc4330e6915ce2cc8593167515ae31984cc8ac719f456741f7814a413486c91170b9a07da228cac1143a114453b4561937244dc50f443b8c8a10ec1af402d8c7e00b21d6c3ad0685147e1938a048a1b16fc27a92ba88530a0c07b924480db01b40ff90fa81d310a407443bf8bba056483b8157077e4d4c27f450789b60002282c0e71f9642ac3d04007800e308a27fc0070ba113de0038a1480a7001c02943d5800e0f5227ac007196912760038bd488e3001c62f446b800e327a22dc00716e511360038c8687b3001c1ec4445800e187221fc007118910d6003844c882b001c4f542af800e0aba099c007026508de0038236880f001c2034217800e085a1e8c00708d50f1e0038fc4874b001c8e44387800e3fda1bac0070d290d7e003837486a3001c93540ef800e03ba156c00705590b2e0039268854f001c8e542a5800e473212ec0072361094600390408473001c37f41f5800e40c208cc007206d02260038088822f001c2c6408d843619ca016c4f10bfa1fc2000c1190002045c04681f5097e12bc8a28c6f005a08e453482a7155100b600390e90cce19c41e084cf0b8a16fc9838bd51a0a02c44148ccb072600b211cc239173e0a9c57742398d4e10cc31f836515fe283c56a85910aba1bc42b48747077213bc22d8afa83eb12bc5718147095e2d3425f8b7b15c62a440f3c0a5042a1fca08cc001022e023425784bf0232079a0bbc7c920c61d4a08cc32f217e451490281c50ffe160421e8591023207d454b8aa713f610cc18a80f7157605dc3d68145252e1b620fac59103ea2e745258433021218fc07b832706be30349268bfa83eb16440fa8d871576260c51f823921d907d63d790b1064e076430a85c71e9504665ac8a8716c628a4219811883cf0cbc85f8b7b169a2a445c281af821216cc1b682510de104662788568805b1a0c3e284148003001c08b84bf0292199c04684af078245140d7815703ce17142d085bf0f2e1124849802d25fa2f5491693070c4e2f6c8db80011316334c4118d050666))) (q (q (ReplayFast.packedGroup 6 0x488c25687a5028a1bd48e783091456079c520402d84460c6419b832f0666057401780dd005a0a1407485a5045e188c04189dd04ea09cc1378bb50b220aec524839d228903a618c832f0666057401780dd005a19c4134826101d202e426284930922208c4198b650c060c3498140e98632057401780dd065e0ccc01683330cc6081c320865f0c5a451406e802f02ba0cdc333826906320fd415984ed04ea19e407483a90ab20f7c29987152642071a130c26904c2451425f83f596be2924184930284c309a4244848d091e2d7c41992bf260500b613083f5005a1a045c3402d8c46113c3408285173e10cc57a802d09de3202227c2850c46020c134868113c22d94139826f2606336c184914514990fd6134814d050a08548b887030e0a4134347912922ca1a045aa426184d209d413d8279089209dc130828522e21c143478703209a1b3c10a814d215245942b2906d03a607642c38a391726274c1848e3a84c309d413d827904ee113c267826904c24c0c2628b6319b6042a1e4c4c122210eb60528548859f442c13a898a849b0f247114223805e037414283192225071e2d4824c81bb071c017815d06660cdc33383190c82037411180a7059e098c2d2865f0cc613b415986790c5a081c07484170b5215641ef83f50e2a4c84126c25d04990b3e55182cf06120c344fe8999228a09cc137839d99b602e2167c2150d0a2a4a111c27504f609e422482770492259c15d89fc81bb071c26784c5099e00bc0ae8333065e0cdc18c80dd0d02029a06ec68d04ea09ec13c84490bfa336c4b383ad01b9071e0178319097a13040e380a7017209a48a28681151249dc4fe40dd8c4e0374111830d1f45071e34684bd005e0574199832f066e0c6413a827b04f2112413b8967202603740e38223857625e20e3c211038e1fbc05289f4838f0c340ce8d3681bb266406e8aad13fa2dbc8cb402f82ba0ccc1978337005e071c134822304ea09ec13c898d041e2634224827714da27cc89b83130da509de22486410739088e535868114e1071e0e38a710b5e098c2d28a6514ce13b405284bd080a358453441c784f609d413c8248805f0574199832f066e0c64111802f038e1f3413b85a50d1a0acc2448263022a2bdc4d98a1715ba0424189935485670eb4276427780ea09a43469221056609dc167868113590b3e159868103f62b5c107889309822be2159c9b3160e285c56e8313014a35cc26b8d3684ef190413b4263891202e20e3c02f044619040ae8333065e0cdc18c827304de071c41585070cbe198c417862d08220ea491482b307be050c386801d0201071e13782730c82071c66d865f0cc6488c30f82cf160e285c5758add0e9e3e8c2dd80a509820a7457f826309a23582167c2cb0d022b5c2c884c115f22f443f141c78c82071c13bc0b90cbe198c30f862d0a6e09dc165c68103f509de13b868115e109de31f810908661a045088b030b220a0427793670ff61e243d686ed0ed60b3c280829b0cdd071e5838af7142e442413b863f0cba18b40e34277821218fc29b86f3077208d40e3caeb161a447c21987fb0e8100be111864102ba0ccc19783370c5e451432e83ab0a6e081c017827308be336c415813b01720ad45838af715d606cc0e3911f161a4ce43a2402f86661904317865d04461f3429b832f066e09a418c82cb005e08d41dc86150ef21a440ec82768597190433382ca84ef16d43d48277041e02944d242238c820574199833704ea09ec13c84490492088c1cec62f228a072c32e813b0a2109264158507075a20ba111c27502ba1124809832f066e0ccc1ce83b9202209e413d866708e2198c2aa84f7249a09246608c2904460dea124c2491422283450581d9021211ec72c44f784f6057419986630a22190432f83371a920ccc3318537065e0cdc0ae839d07720c64082826909ee15d614086f289ef4534504447199b644441248a11141a25ec50581d90b6a083c88f930f04ed09261248313050218f427889a9134e1fc421993230dd909267908471036e09244d444718d922bcc0848e4e873b09e413d85bf0a8647543c0810b25de0e7466d88788447088c27b42b3a49a12fc2d282b287bf09cc2e08667204e2b6c25f85a52066426c21f8237237d07e60fc83de88d70cdc46e8ced048311ac238824085671bd446e415d86660cbc159883702ba14bc1dc8043007e190432f86631982451430f8537110620242bc887c85670c3c297826906320acc10a861c856709a419b85f110aa19dc2978333065e0c640098681014e09d410a8575100a18bc32e854b0566216c3bd862104fe25b22f8c4bd108217c4428461d84c2313c381904d2252238a2bac01304d20a4c3548033008200fc2ba87dd106e1fac4474575842a0c248b987030d9e15d471d885b04c225622bac7d904c21fe2227c44f06260c244d5456189ba169213bc33d06860c6486f4263876609da0fdc561139e098c572857521da183c3038a93241e3f9c0de8b91064e42fc0fd8b8d169e417c84a4575837a2e44131832f15c915860de8b9104c62b942b081c5171d15862b08a350e0e15d436b85eb8d122aea2bacb4f0c620c9c549456184c62b940de810717210bb619387fc837b0cb438381bd170205241768a3509332aec24c87a685db098c5728287037a2e040a4832d0cd61a7c5be8fd70c8a) (ReplayFast.packedGroup 6 0x1374008800f0546054c1ef42a3802a0184020800106ba33cc1c3805b001e02640df8be705460c5c18a87d287bf0054030804100020d746798387001e016c04c803d007e2a0448786fd088e36d40c28da28757010c01f8ed71d9e116471743878082025c0218781007e23cc4678909108e06f61b68e7c8083017402d81a30017002c3da805d00b6004400780410002026407e89108083010433f8043007e1e0400584a50cd201040a283ab007a252c31a88d90996473c0728645098602940b682171a0501061d588ef0082254c005803d0f6a067405284a51a85010600583ab00ba016c02180410022003c01e805f00c206f42d0841b11de054c3da84bb095e24a4956935d070e02942de896f06da4d6c6aa41bd807a002c3da803f037a129447a41bd80b60eac00587b5001e026401e803f07ee200418b84a5239d002e1d5805b001e00f401f83df037a254c4018423013223241fb88010a46024c00489410292002a211c3ab037a0f7c0008952837b0f7c0de885500020f7c0de8855007a00fc40183ab00b6003c04c883b07ee1f642918317001221442b58149197a188442d41bd87be108c01f803d10060c6402187811296382c3dc8fcd269a22241d584c9099610e43228cf3037a0d7c40f4423807e00f4211816b8a46002601f803d0976016c007801500c213642578cf306ba026442b885302d6002422388471921108e1d5809709990fde1d58be706610f7e1fb8519075619fc0ce935b07bd0fde26783ab00861e0449543ab87ee00fc02e805b034614bc008800f007a07140a983ab061e051c2108cf11296076442a4421808200f401f83df1c3e05fc69043ab8022003c0a9805d00b6068c44483ab033a0f7a1fbc00f00b616fc25e801102aa00f401f83f7100605749838099096e017400880fd10210fde0e28041007a137427184e125fa0fdc0ae9145131646b21fbc4dd001e004425e8155007a00fc4ef43df808200f401f83de87eb16fc08b43eb8cfe06f21efce311a66061474443db808600f422c817f1b150f2601e803f15190dce27883730f110f0e31c8868877f164c99843ab8772076441b439d86da25a21b1c043007a00fc4ad434b887219a41a4c64506fd0b6607683f702a50b3e1868978852f0a1431c82968567237413bc545115502f605e889b0a2909c61cd91b884c317ac3b8425fa16a1ecc3e381fa849b0a1c3bd424981ce43f211bc131021f4934087828b057108be29291b6841318bc316922a8037006c1a588bc840b068c257815502ae03b487642018412205a09dc1090ae904a60d0819f00ed03662ee84ec812f122432280970afa181406c866302521794210842306dd04a60948489012e198c10286450afa181406c82e90a0e211411741298912025c3318339012e138c2f2411b946e19ba04bc4bb000212dc09484890c66155404b85430aae13ac8ac825f0bc20efc3528423108a0dbc08d924d102104a62448097097e13ac2f0833105e9046e66080b18286471c1bd4097800218cc29b8489098612fc058803f0c8a010c23b84310a86025c45188bf116618d4215832b1075025e2448001097e18cc29b84c3016200fc322804308ee10c42a180970632046c80e875b0d1e1dac3df8e0b1212363c4ac411b926224cc47c90651c15025e24480970986125a067c63d0275025e24484c3007e010c66084dd012d02c646489151282112c4b14097807a00fc19a87b513bd000605881412292080425d80cf046e00042a5841b02521784276803f001e010c02d87b507b613f404b811b058e0cc41b14129840202c4000841b0252050406684dd04924784445930704ea0f62124c54b0e2211d41a481310f1d080610084af046e1332100c5a1083608dc06784cd265202c427680cd0002067c23a411b8ba610fa067c0b10002106c2d0849302360edc99484af08ea48040678582823708dc24484cc81eb19040168794816300042a58697095e080411b84dd08361784679841b007a02c401f811b0782171426784cd0f6a114c07a42378c8216fc3ca802d260d0806000854b09b21a5a07ac16b193203d2009c3b915c22b8c3eb8ad08003004c27592ed083615dc00083f10b420fac03080150402175c1b0420180ba017c0308c5680274bb420d857700020fc42d083eb09da124c248801300be00549278c570065004e976841b000213b4249849104e215dc1f885a107d6033c41581ff0bae0d8400d92128003004c33192ed083609d417480008027106c2d085df25da124c24882750bce09e41008015002633cc9af914b06c200cc62981c88403124424992ed0b42177c102865726be452c2f382e1002a004c10082d880034bb42d085df046e198c000820500c20054009935f05c2452c62c8360846f0ce481a422f8cc60ce4276422389d60d0c13c827b049104ee2da81d90a41037626b8e40805f13bc57a402d805e451401680dd0946057425e8333098219e409d402f805a037433384a50cf200bc926846a805f0374333802d066e0cbc017868d098212f425286790482088c1268147078605fc7474223859e03a63408bd081bb00b406e84ab066e1a34291924d11b9037619b802d0d1a19e4260832f02ba12f406e802f066603a41e480b9239e0b3c09dc71b000a1904333862f0cba0eac24a813b056a08dc13b87cc81d313048a2866306b2)) (q (ReplayFast.packedGroup 6 0x86c8f88f5f00da073218dc5370a8615bc1dc42cb8292436a10fc421091a123c32c800f2406087a15bc2b7090d09661838f0883ef3a440b38dc281df03bc02441ab98760ea486b400584b22cb40d583ff000a12fc16541ab800a0b2c0028259165a114c05c8b17228a28740fb8ac1065e42fc53b81ab165107de12c8b2d000a114c05c9145143a2c5c10a8321061236ec38181f7097a020a172c62d0f3e08d42be91af22aa0b9c947887a84b319f4002414d814a16d41b687530802100c29b84050ada44b42f240059656053412c8ac1038a2cb453b8b2b012e2c840028b2907962c5a12cc14d000a2ca42788b2b04b22cb40de84bd164e020c1df8b1684b3001459483250bee382a0a6cb2b03f619fc59681bd164e164c31085bf240a2b0410a8797063229dc142933a800b2cac2a185870f0209645968005097a025c0418b21162e0ecc0a68a1d0c5e46a426f92830bca0084821414d8f2e0c640a681c5158105360a682830612489c8ff40058f024a3c1098b270b260c6c22887810c86150c31791a90cba11a4002871b05ca015218dc259038a2cb212cc5870a8616f40e98c3b136e29dc10787ab162d08ce1b785e509da09ec13c805a81072a441198b8701060b2a119c25915c60c3c12c8ae3063a0a141198b89037a2e0c10a8f4881072a4412c80830c5e2b8c1428233171219048ac914505c219745a68b7b04c61f3c3788b870b0e2e12119c25907d62a4404182330cfa2e1c1b78a94846709641f58a9101060b8411942b198160fb43ce42598562041c1708b89063609640fd8233844608ca18dc2b105c20a1c7eb8b4324a21cc493c91a322862a544d842b194660c541588b891ebe0cbc90285c1230a2d3482f8b8503c22a4405281d91a9d0ac67af8a3315220c5433f867d03f62e1c1b78411187e161c7a381d91709096626783ea810728cc571830901062e2431c8258810728cc041831d05060ac44e6859b0422304c3808c27063610fc5c3431b897e2dec85081d30b0e00045c28b4d179e2c8a158c309088210fc5918b870b3212fc2df92fd18762dec20285370c7e2d341d782b1170a14f45c184ef0c2d020e519828503f60c6c8b9870321621a045c385bf0106273413a85a3187614dc30a90dd1709020e312808288834bfc5c3831d087f19045a6821522e608943818b850b8230da21dc2150d090b6613d82b28013002416c42238012088a215c0090bc104a60048128884700242b044218012182a20ec0090bf9106e004843a883300242c2441180121692204c0090a0d0fde0048c0087db00243f041db8012076a1efc00919b50f6e0048c78879300242a643c3801230ca1d5c00914bd0e76004841881e300240784135801204d21c3c00911cd0bd600482f486df00242754363801230e2127c009049d0d7600487f6836b00240da431f8012173a15ec009063d0ace00485108547002415e421f8012179a0dec009089105de004841c82d70024425415d801221120aac00924bd046600486aa81bb0024208408b801220e203bc009106901860048f7080bf0024419405d801220ba02dc0091055010e004882480830024220403f8012208a01ec0091039008e004881a802b00240114011801201da007c00906dd002e00584d51859002e06e8e7e80130104005832f001e017402d800903460cfa007c04100ba016c00481a3007a00fc0ae8803043e23d2005c009001624b42978011001e054c01e805d00b600240d1803f002a200c1b1800b00c212cc0ae84c1037a10b43e540418012002c496401580ba016c00481a30022003c020400982ee0044007800909b20054020c15302a90056020866b02d64924030805d00b6017c9ae85a90012136426f8177002a33cc46e87b509520bdc99482a506c2175c1bf82b30ca20d0a020c16b00b62524924806100ba017c9ae85a90012137c02081770016010c008800f002a00f401f88030f6a022c08c932906c245542e1416b801213640bb805d002203f445540098012114c02084cd001205dc021803f02d612941e48a6f07b633cc61e416b82ee00f401f816a801305dc01e803f0546148c0048041054600f40bb803f0a46136440183190016010c1c38645198211dc218835d12ee23a41e1842b12710d76151803d02ee00fc29184db10b10a8e020800b0f6a12ec151415599e62372020c4bd02ee003c0088155007a00fc02084db0a4506f60058925073a23a2020c00f0022055401e803f100614bc005815d065e1f2c020896910d20764210417780ba016c008800f002a138426e84e302ee05540de8bff08860eac1ae852f0cce002c01e803f00be018442f886d066a19dc2ac84f306fd0eae00583ab12490d76007801102aa00f401f802d13bd06f6007801102aa00f401f89df008600fc19a8cc1099905de27184dd09c212f425d83870016016c021800f002a00fc030841b06ba310445e836122aa05dc474886912d204240de417787ee171c33e896f122a05dc437435d802a01841ae83ed21e64ab21aec00b002a01841ae83df118619f446443df88360f7c20483f68837010c01f89d71f690fde33e88ee87bf33cc0058043007a00fc48688e910d231f408488730c210eae2298011001e00f401f8155099a0eac4ef832f00810e1e00582a3924a19f449440418292051c442400b8016010427080410016) (ReplayFast.packedGroup 6 0x18c0698339051e0bec87693210346120c45087cd0cc626142ee888d09a233ba0e9c24907ed061e1938339066e061c0e990bf20223cec0ec83b90f2e0cdc85f83391efa087c1848681056a297210fc06306120ad452941d3864e0ce419b81871efa018c0e990111e76076410f827505873f7411bc6810cfa2f1a10fc063056a2dbc33f8c5483a70c9c19c818701a6074c13c805582161e0409f805483a70ce419b8f7d00c60ad41614187864e018c19c833704d2061c11b82c9050a42b43818701209a309c1b5831f03a61c54808906d07de16e42d78a612142291c10f810a863f034c18f436b81a642fc808831f982e2282164c2c9217e404487a83b88593034c16483ef03fe1c544508f41026246540ec83b907be076c33142c9942219fc50c4187830e018c19b830f056a0a74508867f0d0228643cb8a1685872c4c5e842c1867209d42a58920856b0ce4629831f153907e632081f9009508de19c8337046e0b04450423189e6181c30781f9863e19720c3c1870262071e031836a830f0cdc19c82b5030e0b0c0fc833717fa0ce4990806301a6120c701866309e60bec4c58bd104ea134438a90111c02149c0e3823085870cdc19c8187066e0b0c907904285870cdc80890bf0da90b0619c81f8856b37ac6f982c31b39061e16481871bae0b146cf418785860b046cc4063866e0ce406982b509c2018c8978423241e410c0c38249089a094c18a831712f213cc8764253901a094a226c4230317062c7cb418785fa0a3c87e89de80c7108c15a8337030e018c67a84bf097a1a348ca815713bd018e211833700c6113425f868d232a277a226c187056a262c13a910b089719f49b14063833e0ad40818339066e055c27184ab030e138421180d31316198c03191f525460c2a072c63701c9061e2118337030e3e5a1eccd6b07b1061e21186d5097e12f4346919502ae061a1fbc2fd051e43f21f7c8210a750ed62118f96856b0cdc15a8423067208dc34689de856b108c19c819f066e468c15a87990a8a055c25e86d506150e1e1c385ec87431b54638434789221544331417da20619f43c5401d839603f400e929b02f90b4631f82d08313015c60d8bed031205ec612418997da062433586690cce0d1c2f641898c1218041d0818918b50e8627083350cbd0d1e33f875680370d1c00d43878cfa331a02bd14900ad05a633e89e880af1f6c0b480c700ae4702129cf4f101a39e41628f868407051c38c416983ee32244278169191905966d18165192d07de6da8ca902e232220c0c2550bb6346a0bec28b0169058e16e92fb01690486101850b08dd02be8d583a0810f13a428d4063840e0182012c06302c605f40c08e25006e021c42692d1194e328c05780d5018e3aa4012842f03ee2c2c090839304a6114c322804d08b607c41708eb284a7018c0be808703ee132c120c137207a4514320844c83ef4234203408782c60604712817d211a44146d781f7229233140da8eb31616021c1208ec5076a11643a88a990df60b140488ea50e2a3a82120c0cd00c6452404384c5211a44140da8cc51882198c1ac822f095a090419d41f782c636bc65181711d6906060be908d220a49348ca813103460554129417d82c605f4926818282fb3a444019149194605bc75a416382fa07dc3b1924d030205a40b18cb283ef05f40fb924d232a04c40d18253818e094a0fbc1f7018e4b441c38c8502ce310a1c3c169188507de0fb816918e107de5658c9482fb051c8a4817d03ee441484680cd02aa04c404388f118e22bc453581670212367a0fbd14902fa060e0fb854682fb4934426880280c719ac3348062810f021c401846d1812094c1c383ef02fa060c67b8d3103f612e422383e51a510fbe401846d181230ac0fd8447185e12e41f28e93031234ea1c3c08704a6200c2368c090f1a0e1c61581fb0972111c1f28efc870f0e1c0af817b19fd0e1e043878d04a6200c2368c091b5e07ec25c844707ca3b0a0fbc1f702c605b46d74253810e1e6a083c327065a2aca043d08d220a00c40fd808713be12cc25c8439020e03340da83e511e22c2c12986e521163e42083c9df096610e48468031020e4b7c241825318861b9427982fc84a7191412983f717a1041e4ef84b308721914882803101a6041c129912117a1094e1af8fe71309041e62186e505fe4c7c1294087a11a44140188c1702620df406680d3089212cc25c81070946021c1c383ef0c5e16842d48bd11886320c4a7832d125d1126185890f1912062465481711b69041e84681310966021c3168361015b007c87e40878cd20e92031c757182900c626080630c9247dc0de85bf0eae07ec0438af915ae4b0401888911359021e043896b1761021e8b2875f216a1c82031c063029211245da4063889616440fd87df09661124083815715ae02943f180311a622f4c2028063015a452404388a6820f16441978107217e45943ad868f21621ec455d8a2b13fa294c01885c70c2911262c881fb09661f7c57c832f217e448c55184491765112e5da8b6d244a1d7c85a8721160e0cbc21e90bf22462ac45e2844983c2266a210c6450c5e0b84210865e85cb08d429f82e105c9017602d840900b9110e211803c8537114c08486f510d6366c14d8d9688830c84806443f89d21022201c6bb248e10aa1f5c19708210efe9a8913680db)))) (q (q (q (ReplayFast.packedGroup 6 0x35ca07ac2e100720d0c031880b06de01641988799050e04dc180851b1815026e3ef81fa812700e44544059838a03d40de8797063201640cb836f0136042c08683c1233605d418b80930972337a0bac98d135a09d43bb90bb0cca2692086d0f912ce140c3108fd48217026c1e0805901ea0dbc3cb83350072168c4f2913d0216092c06a81a90906012a04dc05901ea071404d836f0c8216fc01c8141021a298c24e85a114ca178c05280d509064b448a38a6713e603dc18a8cfc81eb16fc01c931101e904360e2809b037a14dc2a1827507721dc43bb87790b6a07643b3868921761a440868ac90c423ff40d99357227a268a086c1c5013601641b787970c820c642df81bd007216842f1840501aa120c8a3810d15b231cc878410d814a415a04dc05906de1e5c0cb8641063216fc0e28039013604342d093110bc6437429b80d50906451c09f81470f0a1c1435f8fff18e62d4c2148a2c827f0a1410a813e821b026c3cb8319037a03d429b8543021904fe2da81d90c2a099c5f4410d850a08540a38be926c22d0204dc797063206f404d8a7d0c42164c7ea40f580b21e5c19a80390bca1dcc331409b80b20dbc3cb8335032e0c642df81bd007216842f180d50906012c30f809a813f0c1c214409b828e0c3c8118a510b262a2a02cc0f500b2090401c809b11520d0c04f8a728137026c12080f50462130402c83ff056612f40de810d14fa29fc53d863b06da43c43d690bd1fda0012086cc4f021a42d45a087b321e1026e07a8231098201641ff82b3048229d404d810d1635016615982410462130425e8059013604fc5ad8b6b021a2a2209fc05901360acc12082310982190425e80f5007205040ba82790b46279454a813f057909e64e08991021a271a04dc241038a00e44548343013e0c245f14059848208c425e81c5007209e4277859501360d0c04f82bb00b1026e13c8231097a09ec04d8537180e07ea04dc27b04f208c42608641097a03d42df81bd007205042f2912b203227bc08a92b3059201bc0fd82c106a6026c42942c9a45e0b0691e82bd93de0d4448842b38462130425e80f50b7e00e42a192a50b0e17941cd8379084e00842d6427b848209e42ca84ef057509e61208231098212f43cb8319037a00e413c827b0b32140c2d190dd05660f4c15dc3af042a19942dd838085672ab45d0810d177d09ee13c82410462130425e8797063206f4108859d02ea2ab45d08bcf02120b448f18bbe82eb09040ba879684f309040de80390686027c18685028483071411884c10c8212f407a8797063216fc0de803904f609042cc8a6d16062bcc56c81090cca029418d87290e4e1cbc2f2912b0bd21c7c34486c1203227bc2818fe90cde065408a822b1209090613d81c50072090413c427b838a08c426084bd01ea1e5c18c803914c62afc1ff827b0a8609d41dc87770ef207641b690bb0d221b0a13dca6307fe18fc0848abf014a16ec56385bf0bca44ac20289a3041e1b7481490c084f3071411884c1097a09e429b8543180e0ee40fd8ad10ade2b8213cc1c50462130432084bd01ea16fc0de80390bca44ac80c92b313de04549858663228e0b4c13c869304f509e61a991cf094a214a13ac5370a86402a118c039068609d40e2823101ea06f416982e1013e09e41598a070d8e268c3f68ac885670aec9a782b30f4e17ec3aa901c85774d940de8ae685674d9413dca0b0fda269a13cc6a715f6283c3f689aa8463071401c8241046109d60e28039048322a41a1898b013f0ba42df8039013d08c68bd808301ea06f42b986230cde1e9c7f580f5037a15cc3cb831900720aec62788a913f5027e4f2912b013e034415e40f5807216fc2d085e3083e4c442aa800f068500e607a803884330cc403141ef8c0e31420bcc17909a235020c3c667048104fe333850c821b0c9c309410b8cce13d204fc2e1013d03e602b890081b3015c48740d3824e03e2028c42300a1030627188868163139421f406380c60cea04fc275043102260e5854b18a500e600e827b04f2022401c805b08120364331408984f209ec00e808900ba00e601c84ca81130ba401c827902ba132a01cc27904ea09ec00e8097083a19141ef8089001e0ba41d58039073a0e6c27e853101a500e6322827b04f20f7c04482e90756181c0078377202215541998f1704ea1074313809708a6007404f82fb00721b447d18c55065208c201cc6e500b23e4c7788f951e4e3d047cc812b018200a40f78039072d022600e833d04f209ec1ef86630bb20acc2e9814101620434044827b04f20f7c33182b306b202c43c7924d0282174c23540b184f209ec1ef86630566042c2aa841d003a11cc05840d38972091a031c33d003b0cdc09f879704ea00740c3806301a60ce496884830cc614dc160854b059227f408383ee859319fc55c8a05077e268215acc8b03f31a0466e41c793fa1a04501413f866e0ce415a90bf03f218b40e3813f13610ad60c38063007d0a5633f8a60807f2254053401d852a09e413a8339056a04dc00e803e852b18bc0c38063067207e414a818700c60ce40fc8894846308c41898309131908c616789f284270c3c18b898c803b0b6433183a30426007210fc0dd06ba198a0c3c187026e071a0c3c33904620c9c0c383390f32087c19b82fb05fa074c9909193094a094a10fc33703a6) (ReplayFast.packedGroup 6 0x43048728950813b1a04053825704c20c8429b813f0ca6099c13a863f021211e48b98701217a118422e83670862027412e4275a6122d72133c6810482099a130c681014e0a1419091130c5e19048a383210d02029c12b8537027e0984133c4c108d2119404e8bba84c31a04053832126122d74084830f028e0bc40ce856684bb4c245ba42578c821974121c62d0485092e1208681014e092c1848a4d1476296426084ef15ea2912125c681014e08548578701216a42f43d990f1176e2e54260911f1751090e34080a7061e085485790b50f6643c49848b7084830c84340821506d219b41848441145d06de0db92cc813701640538591097a026a023c059014e16441979205217e16ac12084bd04c2011a120c3150c4a016405385910482085c543424180b2029c2c882410f5e2aea120d0b121b20c543128591042e2a9c052836d0ea6171c2004047865e42fc22980b915122abc3a98afd0a6e011c0b2409b813629aa108c283064a0bba0dbc1b70b2e18a4108830505061c0c380876b0d9e1ba47e38e3b25421dfc154839103e2246a107c345041d08ce66b8f888463154c0944227a0be015a10bc1491b12436a022c23d0089083e209928c84130974574420580ae350a100c0b1084907f6021806283a743f48558342838b029456e41a38f360f843ea418b8292051c57d416582ca062c33f8ab88317062c02c8ab682cb2ab40c58ab702ca016455c418b8cfa2ae43408aad031612f4552418b8cfa2ae43208681155a098c8a389ff0c4a2a2c2c883b3088229b419784bf217e2a6c55a84370c76145c1b9820f04fe43b428141659516000453e809715360cb466a87b90d1247b407a89fe82ab368c0bf8d02827b193410b40cf841e033a008c2df05ba004207dc0f70e6d010e09e804281b3171459f40bf87260fcc9478ce2813303640fb818502c9021e6ae85cd1ae5010e19a8087017e028c9518bd9019a01f410280fb008616a404c801d05ce05541ad8cbf12ca41240e040438b524ca48fa888b02ae010c17d40fb810e02fc5ec92a305ce05da05fc335017e03ec17a851a81f7007405f82b101320cd41138087263605642f2836f0f2e0d3c0c5878b065a0c2c07d84a519d60f520c5c79706de1324252818a816720b4059817111bd02fe043801d017e074c0e281a283a7138c28d41c585ce026404381fd066a007402881c0835b1c2c7d241a382b2055c93990e9095221b40e28444817f021c1738099066a007405f81a303fa10f48d641a392ca43a482491ac817f440c885920f0dbd02662ed8087810e452404380cd03460d8c1f68335198a007404c80bf1e6641a48cd84dd23c102fe00e8335035a021c06681a304020fb405f88f103a6442c67a8c7304123dac7b483f91abd08262e68d7d04aa3d2a0e9c3ed066a195436a8c47202e3e4c1d285cd046506b604380cd003a06b48394099810e068c17381550132485415f81a70a12090c2a083848133021c06681a306c602fc17383ed02aa0cd44788cc5003a074c04c86d5076902664c58cf5048615440e6801901324ca41c388eb1d51074e19a8087019a068c1b183ed05ce05546628f330aa2108c2bf81cd003222f20d1c087017e033419a88f1198a007427181a3041212f40e94209819a0cd44788cc50346237c4a783b4834748cc0d141d3866a237c12041a3a21620b40b38712817f021c1b78cc4810f0cd400e9233017e089c15882ff1316322404385e51986196466c836f0f2e03ce268810c817f02fc06a80c7066a007411880f31fce074c42f910281e7262c12288af0e2a3ccc67a883e817f0b9c19a801d0346016c10480bf2466092c07988af1fce3ccc67a9191107d092e9198335003a322404382308413007412280f304120cd491982319906310c66185cd191503ce19a801d0462262c04380f3225e1122120cc8b198e3ad2119cc8b18e108c64c5910303a644bc42f4209810e0822113c8af22560fb486b4209a46632220fec335241e41220f5c89d1e4a0a847c04181a35a04ac0b68d431dc20954773412b9bce377412a8d0282471cc41a14101975e19fc5d240f38cf6427c07182fc817f0afc0d38209202a14b48aa40b58cce0fd201bc039068100a605f8029046600a400e88f4805300a401b801d025500de014803d05ee053c7398037192e151419980b5020100a601481231b4600f47398c3d1c8603cc1184123824600f40b7c7310cf60d0a091c1230f320cd4095cc3d1c85048e01e87311c86048c09589d9203504ae01e8b492331048e5eb8e72817f00f47399149192e00de0b8816f1b461cc47214029807a398c73980290456325c0518e43044e392c4ec8c3c805300f40a88e73017e390c014812b02463a1493c8da2805339cc731803d02a202fc7218037005200f40a88e73068602fe39892950462368a014ce73187a05bc3a18c971c96028401481eb1d02173405f839324f23a12079ce631a36033495180f304aa262472d40f38b5203cc7398e63220a070c0c08e5b03fa1e1c9768ce91d0d08ce7318d1b04ae39e2118c171192d00de01b886682bb0dbc17482e70462057432c842a84630ba40ae82328117022c1af41c5852200220dec5910881011e32080468353443c8ff4073833e068400e83c90bc901c603880730e3a1d720bacead0b9a3b4a086c6e50049042e7a28f6104aa)) (q (ReplayFast.packedGroup 6 0x29a05dc04f00da1312027c24302d6091403181f700c608c40c484c10c8242fc0368667067e049c05d815b07a21b449118357009d09160c4879700da0ad2121c06d006108c62368641098206240ab806d096649340319147008623720c4c23108da190429a85810f2e42fc2828189064508c6260806d230a417c259806303ee23d2111d1e521dd083e193803e82cf3e5c70281671d95021604280a884132c243408b14840b19fc62e416982d2279a0dcc1f700c506968d6812b053a35bc79f82551ead00561468014823f17347408f311ea63e3444f811f058a069413581b883a301640fb806306622f9c0e8854b04864cca00fc32f2386441400e86df0392010c00f8c8900fe07844c2401f808600748e191050dbe07241978205003e41248469191128600fc21e85cd075a251a102c383026307845e0401f8cd604c412491c30412081487e801d074a4234882851b003e0a3c36f862d06c20c04605825b0972322448184f907cd08263cc83352265081600d919483ef0b8402141f38dea00a20f5c32f00d9078e40c8c2119f50786340829483530cac4da415f9bea3adc0af8ef2824f00744184111a586044482f919110c101b621190bf00da049c3cb81a9097a07040f091231aca322c6638eca8353464419f4127803a1e5c093418d88462372093c06d024e12fc6458411097a063437a81130f19063634681571005049e21184bd0c8214d42c086db230a0bec03190770cf63274004406da17e12fc2e280b90c8212f479984230ae216040c68127003a13b406b8199001e4d6436d8fe70a1e105c03641278846063425f80b9097a42fc89181e1024e07020c6c5c5084612fc05c818d09da12f40ab8641024e42fc0d482e909f506a61a081998cc6197c1d48f34831b12f40ab84bf0172049c271801d232a217a093c127232210220c4d0c7263242aa00ac61b051e075400a41759eea398c22c8f78815f029421b83b3093e06a41f580ae812f298c0ba8acd03322b1c0c683b9157e0624567809707960ffa0ccc1890cfe2b3a0c6c189159e063433e8acc831b0624567818d0cfe2b1a0c6c5bd0a860b9407a80971876001451b8ac9140e0ffc4d1843309de47ac18986ee831305d402c8acc82eb05d43408ac682eb00142b1859104c6190455f9147140e12f456283150fc505ae170806281df0a1c84782a2813316d431e90a6808301049a283c306060eec1de828f0029023e46e80ef115501fe0f5891c8077302c03f9326804f05640c4401b812e009c21184bb091219148a3803b09c6067c0d080431982198c32f839f03b640f41bd90770036026201dc4bb097e108c24481270c8a451c013842b11ea148c0ab803b011e330465b8662824f40648c884ec820b015c29140af8eb61d7c86c86c1222e0644202819709d9023e33582f924820824455403b8cd60ba4173837502ee148c57488aa804f4934211808f028a015c0138d0302ce35da013c08f028a009c01d847308da108c25d810509c6204404180af02f63c1a082c1051c22059c7d0410587f20662047c473084612ec0478ecf124e039c87e88c6811f11b4211808f020a13b41248ed2820b12ec23680270846138c08288111dae36d404180af088e3b32082c4e3084612ec49388aa811f009c01d846d084610141fc84ed003a023c0ba85cd0bb6359a047c42308da13b40cb8027020a12ec04b808322b2063452686b9062a03dc358403b897e12ec5b3867d012e2d92013c47308da108c25d84cf02d64524493803b09c604c4066801d011e052476b8d311d9e36d47698ead02ea009c0938a1303c607cc0308ed8833338540b38fa4811f00ec00e84e3097605ac493914908e611b42118453099e052476b8d311d9e3b4c0ba8ecd071202dc1fc820e8077108c0b5914908e600ec25d8927011e11b422984cf085610140a48e9b1dae3b3c6da819903360e2401380af1d9a111c1a2869b06aa48641d882650b2a0f3a0b5c42311560924211814903ed03e612589a101f219f44cf414d868e08c207cc24b134216e4122899901f2265c1968001012e263c4ca8c7b132503e6122899906de09144cc8991014a10440a680f90409053612289990976104412589a1065a265431b918b0f7a42c482690d9132205344ce85bd0cd21bd482f88f509520cc4491814f02d64c5c1118643055a2442125c245133212f44cb8149048a266421184bf1322089c4ca80a50b7634c49898d6506ce0db4386899c848b1a0433f899f00b22682120c4d31d7505968bc81648347068c46e413f827e016404e413f8cfe0bac09f936306420bac198809d048200e419f8063220e46441e642438902198a120c2eb0cfe04fc2f98321215a42d43d9809d00724374965858f023504fe07a809d8d0219fc0178abd26122de2017c4cf013a0b841748243005e04fc28c8f5904ce125209fc09d05c20b4c34080a706420854125830f059900be04e82e106421a0405386410486196c29b813f05a60a1410a824b217e3d6429f802d066a16341208245148a28ec0178a58848b133c10a830925e63e8c4f681b312da319412242418d02029c2608241149a27445db424b973229741848369253a2eec2608bac813b098404e804b0c3e18b4125409d84c20c8434080a704ae14dc09f82850c820854329826704ea042431f809d0452297451785bb014a) (ReplayFast.packedGroup 6 0x3240a281730d661ba406785d505a6018a067d24112460be42318dfc819310f401e40bb8c8a10e41af802f00e219fc89840b7805e01c4267804c805f01c40238319005a0cbc05380b7098200bc57b8add038a10cc88f863f021206bc3a0874907721b041cc8193161a065c3fd88a9142d02de023832f063201c40548aff15ba071487185bb1ac21d7c36084d70a3902a609f8070805f00bc038408b8cfe01c605d80a900e2133202ec1bf05c2110c398805c80e301c405d80b7028e0a5c05340718152033c57b80bb016e16e403887a71f7e3fe405340718152022c311935713b6086c221814f00e22914339831501ee0322038c0ef168606fc03880fc819f022c21180cf0152029c08481f30885033e05d80b7065a071411383311b0102ee05480cf011602ec25e8b9e819f022c06780bb014e0d9499e40cf83d6022a05dc08b03d6033c045806d06320524165875f0d1e1b043d880bb014e04240e281948177188c18780ba819f022c0368319015207ac57b830f087502ee8b68684816f02dc5de80a9175e25c44ba80cf0176052496082cb13e21d6c3af876b0d8204bc06b82871aea49445a18f5f014e0c6401685ff179a4da49a481090532063c73181b31cb611f423f819b0dc607a428040d7977a052c58a40cf8846022a05bc0a9175e022c05b80bb014e04bc0848423005102ee05b8a6101ee0c540548baf0116029c05d89f1043619cc064c4231bf902ee21982810c7e15743a3859b062215a45e684f10d7902de0548baf162a0d94053405d8686017403140a98036022e045830f1562313c1b290b5174a1f040188bc90c721a745b6408b81162c1c10d80a90db60b840df9251005a048a054c08b04362954339831501ee10f46fe408b93ce166c3ef8b071b0e1e9c7df8ab1212201945e440758c12197a032c32f008d016e29f915523ae169c84d9215250d00b601c802c807f04fc0fd402d866600b4022805f00ba016c03a87cd06320074134803f0662043c1438163043e019483586632286022c29b82c30212033c005816880cb01941fe923c80cb19ac09e405d8202007402d87cd066601141438163043e10ac3cc9159005a49e422184cc80b70174139826f008a00b4199801d00b501761378045005a0ccc00e805d20d6451c54e84f30cc6450c045907b022600fc8298537245206cc10f82c30b6a18543b8906f0ece1eec7fe81091ff2002c5e1405d805a0114199805d00bf1e64198405d805a011402f833080b70f6c02e805b0662066410f8a9d168601c202fd27924a101361028208808b007405d804d008a017c0f1914908221f6a02fc045009a0074298818c808b013405d8039005a0ccc00e813100be14c43cd8c1f229232840228871022205ec14f8dac80bf013405d801d03c603248a480a9191e33b2026c04d005a132c02686f5003a1044199924100ca124c248805f048d0196331814301ba10aa026c0bb007200b4199801d0c8a013403290452482014405b84890856122c33180d703b6066205bc13104ee0382032c68d03c5013619980bb007200b400e8531009a0194244842b09e6198c06b820704fa4004198406588a61e6c46e91490d8a12e465087d5078211b405b876f199e3e8c052840e809b039c822833308ce14c422980bb007200b400e87a31f9613cc093804d0856019425d815702a61f32026c53119ca1e8c3b78131007e21c4649819b033a07ec07b8deb19fa0b5401a804d071220f46fb4127866600e428282350c8a039c3d1865f0cc60074373876912ca24447af41119a8e05ec74f40e190e234049a1829f10d605fc6a340bb82224524070823d0202086c139826f007200b4199801d0176049c27986630602249c4688143043e205c2158cc10995049e02d817c817704448a480e1047a040410d827304de00e40168333003a049c05d817d807e04c41ef91110d76022c438829b02da215a05dc02d0072007419980e104de09cc080821b0222049c098823d09e60c0405d815b894a01fa093c05d00b6110c25d815b043d04460708101043609cc1378039005a0ccc00e811109e60d64180812700ba087c0a984bb02b71bd4339814282a7086c3358f5f25ee39341a484cc824f086c27983010ce633e2088c0e1020209cc137802d003a0f7c02d821b098e19cc4884101805a0cc2070c039005a05f205dc3330a8a01f407081530fa24902022c1ff008902e639585ef0e21022e080804f8cfa1a045d340478f2e011c0178047009e1e5c85f806d0172022c5d28ba30c3229041128a988173011c0278797217e01b45b68b6b0c3228ac1128a888117011c32080bb042a14d4027808b0c3208a41848625050602e408883211b761c0c380904d21b244a41e2826908ae115422c8223181a2fba05dc04705d6013c03684c5035e026a045c797217e01b45e281af1561011e027806d098a011c34080bb0c82013c85f8797014e022c21e8041044e1bd447a890b00861ffc12940bb808e1a040278797217e0ee456e812715ed011e02790bf00da02ec02383b915e22b5c0d78a6a808f01b402786410f2e42fc045804702b62e8c5b5832702120294012905f0dea34420adc06d0f2e013c320808b008e056c05c90bf0ffe0c9c0ec8025064e417c37a82ed1aa202945ad40479532011c0e3415b80da013c3cb90bf174a2f145b68127835e))) (q (q (ReplayFast.packedGroup 6 0x7a2036c0c503c5002e00586ad0eca06140bc4027896a009a035c0590c320194001404d8b8e020a025c0c700d6045406a842f12162c2c079806b022a031c4858b0b01aa10bc03284d1020e0092024c315008f0cb428f401380fa086c11d8ccd000649cc09a40118022331407d40118006423400980d5002203ea01fc3310daa20fa009c039115e058a001c003008603ec00180470092004c025890b0632065c0ab8145098200fa025c003009242348828043002649cc4b28157009a198c260804b055618b438684e6809b000c02380490632065c0098145007f04c4026809f007d00d605980871972076c01a81dd021617346f08cc91ec63d5478d8125072607b417980908093011c0098157097a0cc2023c1fd0007000c0098157094a011c045867b0daa24da006c039067d000e00981570006244433d808a8007000c009815902ae12ac04b82af0cf20cc2001c013009203b46668157094a00b4045809720d201b40098ccd011645246838049117205ec03a85c905ce0ba4574800302ee31cc5e8819d0019025e00991491a0e33340248157094a00b4050809700ea027204bc01302ae022c02480ed095205642224075917201d440a816d02a901d600188b50b9617d2036c15702b2111432a864f094e023a029c659013900c602c812700a613242bf80c903c9004e036801300ea108c01880970f3614c435d81e320323e8a04bc06d002601d421180312292078c1fd80c91f4501d603680130fb62374298914903c501ce300807480db05a400d842309c6010c00981650cce01b425e8679003a06848ca9191015203a4039809d019e05f48ed8ebf028e05240c58203141e313404b4169808603ec00e801300c60594333867708b605a40c38cc30b9a320a0c3c01d019a452460b80a882d342340bf416580860862056c66301724a7c0568cc08247399c75881851ad1043e00e890b090611b406380a9843a173446b4013802602a402180fb80b20862074c1010072048c08782188153262c009805b80b2016a009c013015102be264801b0999004e074844b097a31bc64d806d063212fc0cf81a109c2007402181870cc631cc8c8853703b62f6c0de80af01f6004c07b8a0c81f736a467b82551b4d02a6074842311ba026e919808a80b70cc40b4403181f600c4054816515f22b5c5788a1100b2026c2c881af0772170402d8b0309de07ec219856882cb03ec02c814701f600c4023831902ca290451581e713f9059612f825881f72f4407d81b7161201340fa86eb0e7e29ac0fd8ad702ca44740d987b900661a248788b0283eb29ac3e092d6836f2f4407d8283036e07d41788701216a1ba43d981fb02ca43c40d98033178507d65e880fb0b220a0c0fd80f70f8e25343d382d31fd61adc03141b7828e1894192867d042242d43d987c123da382c0fa863903f203bc07e8101167a22dc0db89ba83f3035c55741f58cea156c33740fb9422295c0a3829713f902a607d8bd1015200c402c859103f217445088af10c4a085a07dc0a90d020162054c0fb0cfe03ec2958149142229ac37280a9093103ee0fa8a1926c62c2407d8aec83eb4d8c0fa85d1063a28120fad3630292189480185f918da3b6a0e8cf650b9a3e920b2c315267d03e60b280f880bb171402e401f8b8a007a017c1d1005d01362e2804c83e710640174039807200ba0f5c5c5041d035e06b802e807700ec01741e9856200ba0aec15d005d02d605a802e806f00dc01740cf819e00ba0f0c421005d016602c802e80e701cc017405580aa00ba044c089005d03d607a802e8263171409841ab835600ba0ecc1f5005d071e2e282708003000401741c5952a00ba05dc0bb005d024e049802e837f0b1c01741bb87e200ba060c5c50181066e2e282e2833313fc0174195930200ba0c9cceb005d06462e28200831f302c01741898b8a32da0bfc5c5128505f61ec802e82f730ec0174173a58a00ba0b4d2c9005d029e053802e82c7432c01741538b8a0e520a5c5c50f99050e1b7802e82834ccc017413fa66a00ba09ecfd1005d00ce019802e825f1e740174127828200ba091d03b005d044e2a5802e8223150c017410f8b7e00ba084c5bd005d04062d1802e81fb168401740ef8b3e00ba073c557005d03862aa802e81bb17142e140b78b8a10b204ec5e5005d020e4248842805f020c017809d016e1104336917a813b019404e40d780724372067c5bf260d032605886c4805f00bc5aa40bb8072160a015c02b071d029e2d08414813b029c04e40b7805e2baa054c55b0abe1cca053c0a7010600bc0a4867f03f6006c017832b01061a7c5bf408b8116018a04ec02f1735020e017809d00ca271404e80bb088600bc04e80bb014e020c5bf805d00ca2e6c08481450dea4904054841116aa16dc61e81ba815300bc0328b9b032e13840d0819f008606ec33181db015102760178aeb016e02ec017809d097a07ea05bc0a7005e2bac5cd8b550af64472041c02f0106130425d80b6817700bc04140b7805e2712054c5b117310296038816a805f02a401780a6811700b41a1402f816e00ba038c02d115100be017807101162ef40ce916702921d7c3608327032202945bc40b7816e00bc03880bb0cfe01c43118baf223e18fc084874121121ce40f085b3233902ee0178071087219141af80bb0cfe298443b819d0502) (ReplayFast.packedGroup 6 0x46425988650e15008e6558f5f001200b425988ab229230fc0c0401f803e008c65280511156452449391ce8047007c002800302ae2a74240810e803f008c00f4027800a242c04140238046001484681f700060ae401384a502fe043c2794027a11a00740bf81d0804719143348023004e00a4004814f005a074c4559149239d00a6001862f011d009e2528023802623743cd81910faa002c33e840c802b21740b6882c801f19a4013400b80160b8400c808a8017002c2528019080a000c35d8009008a0fec00787cb22921e42007c09d0cb2022a005c4a5003219a42028015007202740a0818f01c2029400181bf0116002c339800f069e2614036879a802b00542528019002619a42028023001200b400584cb094212944ea89850052244492680ab03c500a60eb895d0259008e00a84a50032004c0118405081600a412081470cfe2b7a014c317100d008e001862f0026132c1e3828905160b84330845309420a4c252801917a60434016802308e64934384879b183e1dbc667812d0a9e04841f4914903e2030c8aa838502be334c01540238c8a114c08e847703c602e48a4838d105208fc35a848503e2426200ac4a50032004c01184a50f360f9404a8083076e086c11c83010c0e183c00a81890cb5008e9268023066220c419f4023a4a20232005c08b02c21f9c63b81332292002a00fc013099500660098005066206e2009c4c100d500160048335005a19ac00291c3000e006433181ef0c1a242c180864513aa160410d812f06fe073c1b885132602082c1ef86bb00250066003800500120cd401192470032004c241801f09e62524180401980120cd40148019000a00f42518007022612e407e802f07f6305c056910c805f01940068009000e00148e18fb900460cd48c892470222044c07381cd027a00dc29b8123005e00cc4b3811b0f5e1dac8588961053e3c8407c403392ce19fc08d81fb0f4e03dc7df8538805f36b46ce818519f900a600380428047006403b8005000e01944ea84ca8033019400384c88027033400f4007801200148e18335005a13840d080a9028613cc3318085060232bc21184e30036086c8ca9347049a491c08f88cc800b002419a8197005a01940a282f90bb600140cf84e1034202a40a1866303b61ffc271801b013e0374003805d263601842d480a30c4e06c401a878b0d96039445d400580120cd40169105211a0104126931b000a05fc00980b3036a198a009c66b001200b419a82f7220a0104126931b00860014322908d00ca004c1ac837f00a200bc27340138cd6119415240058012010c020824d00320cd40168065027a028c17b866b2636176c1249105209221d417c84c900a2008c254815b005200143318481002500164138033054a06640568067032a0012021c06509950016002804319a23d940b88de680870b6c37c86e10dee1a8c44c8069213a09b48d6812b045a08ac06d80d3017d010684691050032002419a802d00ca1cc402f81cd039218b436f81b50cbe191426540198e62002419a802d00ca017c00c81b1220a077c028802e806f1e2c33f8984805f01fc01780d5002604c4088402f8262015200cc1a70032008400482f905ee0cd43359105211a3d7c0179295254606d40668c4101d60abc3318051253e47840cd8198805f4414004833500ca017c2ed802d005e01440d28130804b08dc44a81310276013a004c1b9067e00240328039241e009436d8d750442106c04b84c6804b00e4012800d006e43b414780630cf60adc49b4037829614a463540098846009400d8037003a41140044037804a006c37a8423008240fc47a816b006d01060d0833e806f009481f80010846067c27080430cc6027c0a884ab006e01e439e81c0806f018404f4025804a108c020809e804b44cc00680650cd600940ce80370082131c781864508b6015c4ef8935019a305a01bd13303fa012401c800d004a3f9c023803700a61b42024d1331fce0034024801d0306052c0814049a2663f9c0068049008e010c882908d0a361204060815306fa04dc1ac84f307ba07540784049801a00940ce913303fa018c368865910b9011e06f8763249a0122006c0bb06320034023806503d5011e18c8063063202ec3358047069e19642158001009340644014047863202ec211807d064e05ac032801b0092479402385910c4a0cb4550821715560104000905f009a02f205dc319037102a627081f7029a198a04fc065015d025e0a5920725c2484c488816b01fd01f60ae8036802721b404e400189c6004c000802d115205ba009c01b0196138c21180098116126c47a4001805a032c26f842311562ba400080091172198c2e490c724d9002621188ab0142004c57483d702b20f8c08b801b00fa339c1c5822f069a0024222808a810f025c04380bb0855025e2118091a4f213b2043c0870846006c0ac8ce709da496493685c911720a94329864d05ee023a043c4232292032c47085cd11c9018604392a309760b5c398814309ba1384271801d033e06840fb866303b646dc03080910b9a06b2048c81302ea0ffa030c93d00c1021e0d0801d0122050c27084e3097612f48ca824f03ee433c27980868123050c037c01d00de138427184bb097a46540fb84f306b2433c043c58b11ee0c04198885e81072a740014005a2ee08cc00240758672)) (q (ReplayFast.packedGroup 5 0x404001800901260bdc0ac8005011600e47de80d7218e132426584a906960f1c1e88445245613f404e802106ad001e00080030012024c17c82f702b20014045803902de014445590e70142029c04e819309521112002c423000200e40ae83428007001400192510002003c02c800d08460cc436a81668007003c006842311ba003c0038002801f003c0128001000a003c9288010801f00040028101002a07140018173037e00c409f4005802a001489d800f0662000402c400f8002016400b80050002006c211801901de003c25180ae8037005c00a80052276003464481670352084a00cc00d002e1e6c002910503ee072a007c001007200343cd801522760064011800f022e04248c88863003900660008019084606ea00cc00103c2132a00bc015000a44ec00680010036466c94a80fd010202d400b8213136a0cac19881670846006425940178002005400d919b01fa4a5404080b5002e43f403d800522760cc41d0401b814a001600a800d0002000c180828f003601ec00288dd03e6037c01c808b03a602740f186590fce261200dc003001a00143cd4015801a00042c485810036007c00a879a803f006c2c585810002076402d401b801a162c2c08001003e076400d401f803e00960028002803f007c011c0010285007e000910500ea022200ec00d007d006e00181c30b02000400d81ab0251006e0008010802b10d401d400d802a108c00680010126026a006c01500024b448468005000618bc0fb8059001a101c835833100950056926810500270014005c00301ea00060058001002a100c052800b002a006c0008423003a01ac00980ae803b1cc404840158016000400e801f002a00240168086802b002c00a801f8036009a00ec00b0036009c0c6800a8027002c211801b1216018403781a1049e3f7a000c00b09c6002c058800111ba0074001801301a22524339401d8016007c926801c803f000405888dc803b002c0008013229201c440140138016000405887da801b182400680728017004c0058015814a000a006cff1096619a4128400b8026022c00680650cd6002c16982e1027219ec84f835101c619143218131112a009418082370502172410680988027002c0dc8005066204dc81e86670c820a9a005c00b03ee018c0058005000607dc00e801300bd002e0058015094a007200ac01d0046132c21c801f0046132c455800b002a071c06c8fcb0961008e009801c803f22ac00e800b0952005406883a7016d0056005801f003a19a404582e10006002417b802d088a0052005c8dd003a12e400581a2803b007c011801d000a44140fb800302ae0ae42798c530902) (ReplayFast.packedGroup 0 0x16004c03280070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28861 : (runProg 6 (evenMask 217) (s28861,get4 s28861 0) p28861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h23 h46 h62 h64 h78 h79 h87 h91 h94 h96 h103 h106 h111 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28861 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4188,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R Z5322 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2002 u47 47),Z6140,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2931 121),Z7139,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4386,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),(R Z5450 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,Z6737,Z2264,Z2264⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7279 u46 46),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4565 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1498 u94 94),Z5565,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2582,Z6895,Z2582,Z2582⟩,⟨Z3593,Z7456,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z711 15),Z5079,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1817 u103 103),(R Z5761 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),(R Z7005 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3801,(R (R Z7693 u46 46) u94 94),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4289,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z5359,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2073,Z6318,Z2073,Z2073⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7176,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4470 u103 103),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1305,(R Z5480 u91 91),Z1305,Z1305⟩,⟨(R u111 Z2322 111),(R Z6769 u94 94),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3412,Z7311,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z555 4),Z4605,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R Z5663 u106 106),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2635,Z6919,Z2635,Z2635⟩,⟨Z3674,(R Z7512 u94 94),Z3674,Z3674⟩⟩,⟨⟨(R u96 Z804 96),(R Z5101 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1857 68),Z5796,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2782 117),Z7048,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3861,(R (R Z7750 u46 46) u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4328 u91 91) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,Z5383,Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z6486,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7197,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4498,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,(R Z5522 u106 106),Z1346,Z1346⟩,⟨(R u111 Z2439 111),(R Z6808 u94 94),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3467,(R Z7360 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z592 68),Z4648,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5693,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2695,Z6941,Z2695,Z2695⟩,⟨Z3718,(R Z7588 u94 94),Z3718,Z3718⟩⟩,⟨⟨Z899,(R Z5139 u103 103),Z899,Z899⟩,⟨Z1924,Z5839,Z1924,Z1924⟩,⟨(R u117 Z2843 117),(R Z7072 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4352 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1151 23),Z5414,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2214 u47 47),(R Z6638 u46 46),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3102 124),Z7232,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4534 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5542 u106 106),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u111 Z2487 111),(R Z6852 u46 46),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3548,(R Z7419 u46 46),Z3548,Z3548⟩⟩,⟨⟨(R u14 Z654 14),Z4690,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1762 u106 106),(R Z5726 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2725 53),Z6975,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,(R Z7646 u94 94),Z3756,Z3756⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5168,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1965,Z6038,Z1965,Z1965⟩,⟨(R Z2907 u128 128),(R Z7108 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4145 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4260,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z5329 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,Z6174,Z2033,Z2033⟩,⟨(R u121 Z2935 121),Z7146,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4396,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R (R Z5457 u91 91) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2274 124),Z6742,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3331,Z7294,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z512 15),(R Z4572 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u62 Z1507 62),Z5571,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2601,Z6902,Z2601,Z2601⟩,⟨Z3613,Z7469,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z719 15),Z5084,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1827 4),(R Z5767 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z7017,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3808,(R Z7708 u46 46),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4294,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R Z5365 u103 103),Z1088,Z1088⟩,⟨(R Z2079 u103 103),Z6368,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2955 57),Z7181,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4477,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1313,(R Z5484 u91 91),Z1313,Z1313⟩,⟨(R u111 Z2334 111),(R Z6775 u46 46),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3422,Z7334,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z563 4),Z4620,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u23 Z1571 23),(R Z5667 u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2648,Z6924,Z2648,Z2648⟩,⟨Z3683,(R Z7526 u94 94),Z3683,Z3683⟩⟩,⟨⟨(R u65 Z843 65),Z5106,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),Z5803,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),Z7056,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3874,(R (R Z7759 u46 46) u94 94),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4333 u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1125,Z5390,Z1125,Z1125⟩,⟨(R Z2157 u46 46),(R Z6538 u94 94),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7205 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4512,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨(R u111 (R (R Z2451 u79 79) u103 103) 111),(R Z6819 u94 94),(R u111 (R (R Z2451 u79 79) u103 103) 111),(R u111 (R (R Z2451 u79 79) u103 103) 111)⟩,⟨Z3527,Z7365,Z3527,Z3527⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4654,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u65 Z1694 65),Z5704,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2701 124),Z6950,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3724,Z7597,Z3724,Z3724⟩⟩,⟨⟨Z911,(R Z5144 u103 103),Z911,Z911⟩,⟨(R Z1945 u46 46),Z5849,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u64 Z2877 64),(R Z7078 u46 46),(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z3930 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4356 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R Z5423 u91 91),Z1182,Z1182⟩,⟨(R u111 Z2220 111),(R Z6674 u46 46),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7242,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4540 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5546 u106 106),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2495,Z6864,Z2495,Z2495⟩,⟨Z3566,Z7432,Z3566,Z3566⟩⟩,⟨⟨(R u14 Z660 14),Z4696,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1773,(R Z5732 u103 103),Z1773,Z1773⟩,⟨(R u53 Z2731 53),(R Z6982 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3778,Z7653,Z3778,Z3778⟩⟩,⟨⟨(R u4 Z980 4),Z5177,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,Z6076,Z1970,Z1970⟩,⟨(R u57 Z2914 57),Z7116,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4153⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4273 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z5333,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2053,Z6234,Z2053,Z2053⟩,⟨(R u121 Z2939 121),(R Z7154 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z242 14),Z4402,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R Z1282 u91 91),(R (R Z5465 u91 91) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 Z2285 124),Z6749,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨(R Z541 u79 79),(R Z4586 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1517 14),Z5577,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2608,Z6908,Z2608,Z2608⟩,⟨Z3637,(R Z7479 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5091 u91 91) u103 103),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1834 4),(R Z5773 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7027 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3830,(R Z7733 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4309,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R Z5372 u103 103),Z1099,Z1099⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u121 Z2981 121),Z7189,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4482,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1329,(R Z5490 u91 91),Z1329,Z1329⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6783 u94 94),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3452,(R Z7343 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u68 Z577 68),Z4628,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5673,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2661,(R Z6928 u46 46),Z2661,Z2661⟩,⟨Z3689,(R Z7553 u46 46),Z3689,Z3689⟩⟩,⟨⟨Z859,Z5110,Z859,Z859⟩,⟨(R u53 Z1879 53),Z5817,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z7062,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3878,(R Z7804 u46 46),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4340 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u23 Z1130 23),Z5397,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R Z2162 u46 46),(R Z6552 u94 94),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3088 124),Z7218,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4518 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,(R (R Z5532 u103 103) u106 106),Z1367,Z1367⟩,⟨(R u64 Z2471 64),(R Z6825 u46 46),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3533,Z7383,Z3533,Z3533⟩⟩,⟨⟨Z645,Z4670,Z645,Z645⟩,⟨Z1726,(R (R Z5711 u103 103) u106 106),Z1726,Z1726⟩,⟨(R u124 Z2706 124),Z6962,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3730,Z7606,Z3730,Z3730⟩⟩,⟨⟨Z916,(R Z5151 u106 106),Z916,Z916⟩,⟨(R Z1949 u46 46),Z5958,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2891,Z7086,Z2891,Z2891⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4374,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1221,(R Z5427 u91 91),Z1221,Z1221⟩,⟨(R u111 Z2228 111),Z6722,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3211,(R Z7251 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z436,(R Z4553 u106 106),Z436,Z436⟩,⟨(R Z1471 u61 61),Z5552,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6872,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3577,(R Z7444 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R u14 Z669 14),Z4717,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1788,(R Z5739 u103 103),Z1788,Z1788⟩,⟨(R u117 Z2737 117),(R Z6992 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3786,Z7662,Z3786,Z3786⟩⟩,⟨⟨(R u4 Z987 4),Z5189,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z6102,Z1974,Z1974⟩,⟨(R u57 Z2920 57),(R Z7124 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4281,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),Z5339,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2068,(R Z6278 u46 46),Z2068,Z2068⟩,⟨(R u121 Z2943 121),(R Z7163 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4417,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1294,(R Z5474 u91 91),Z1294,Z1294⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6764,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3353,Z7302,Z3353,Z3353⟩⟩,⟨⟨Z546,Z4596,Z546,Z546⟩,⟨Z1553,(R Z5654 u103 103),Z1553,Z1553⟩,⟨Z2613,Z6912,Z2613,Z2613⟩,⟨Z3645,Z7501,Z3645,Z3645⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5095 u91 91),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1848 68),(R Z5779 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7040,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3839,(R Z7739 u94 94),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4322 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,(R Z5377 u106 106),Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z6462,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),Z7193,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4490,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1337 u94 94),(R Z5498 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6789 u46 46),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3462,(R Z7355 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z586 68),Z4636,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1649 96),Z5679,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2667,Z6937,Z2667,Z2667⟩,⟨Z3708,(R Z7578 u94 94),Z3708,Z3708⟩⟩,⟨⟨Z885,Z5129,Z885,Z885⟩,⟨(R u117 Z1907 117),Z5827,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7068,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4346 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u23 Z1140 23),Z5404,(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨Z2198,Z6576,Z2198,Z2198⟩,⟨(R u124 Z3098 124),Z7222,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z387,(R Z4528 u103 103),Z387,Z387⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5536 u103 103),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u111 Z2481 111),(R Z6839 u94 94),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3539,(R Z7393 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4676,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1738,(R Z5717 u103 103),Z1738,Z1738⟩,⟨Z2715,Z6966,Z2715,Z2715⟩,⟨Z3737,Z7641,Z3737,Z3737⟩⟩,⟨⟨(R u23 Z935 23),Z5159,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1957,Z5998,Z1957,Z1957⟩,⟨Z2898,Z7099,Z2898,Z2898⟩,(R Z4132 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4381 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R Z5445 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,⟨(R u111 Z3257 111),(R Z7261 u46 46),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z464,(R Z4560 u106 106),Z464,Z464⟩,⟨Z1487,Z5559,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6886,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3585,(R (R Z7449 u46 46) u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z706 15),(R Z5073 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1813 u103 103),(R Z5749 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2741 117),(R Z6999 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3792,(R Z7678 u46 46),Z3792,Z3792⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5318 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,(R Z6132 u94 94),Z1984,Z1984⟩,⟨(R u57 Z2927 57),(R Z7131 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4254 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),(R Z5323 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2003 u47 47),Z6142,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2932 121),Z7140,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4388,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5453 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u60 60),(R Z6738 u94 94),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 (R (R Z3289 u32 32) u60 60) 64),Z7281,(R u64 (R (R Z3289 u32 32) u60 60) 64),(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4566 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1499,Z5566,Z1499,Z1499⟩,⟨Z2585,(R Z6897 u46 46),Z2585,Z2585⟩,⟨Z3594,(R Z7457 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z713 15),Z5080,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1818,(R Z5762 u106 106),Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z7007,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3803,Z7699,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4290,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u87 87),Z5362,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2076,(R Z6334 u46 46),Z2076,Z2076⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7178 u94 94),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4472 u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1310,(R Z5481 u91 91),Z1310,Z1310⟩,⟨(R u111 Z2323 111),Z6770,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3413,(R Z7322 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z557 4),Z4606,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u23 Z1568 23),(R Z5664 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2639,Z6920,Z2639,Z2639⟩,⟨Z3675,Z7513,Z3675,Z3675⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5103,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1859 68),Z5797,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),(R Z7049 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3866,(R Z7754 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4329 u91 91) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,Z5385,Z1121,Z1121⟩,⟨(R Z2131 u106 106),(R Z6496 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7198 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z353 4),Z4500,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,Z5523,Z1347,Z1347⟩,⟨(R u111 (R Z2448 u103 103) 111),Z6809,(R u111 (R Z2448 u103 103) 111),(R u111 (R Z2448 u103 103) 111)⟩,⟨Z3489,Z7362,Z3489,Z3489⟩⟩,⟨⟨Z595,Z4650,Z595,Z595⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5694,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u124 Z2697 124),(R Z6942 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3719,(R Z7589 u94 94),Z3719,Z3719⟩⟩,⟨⟨Z901,(R Z5140 u103 103),Z901,Z901⟩,⟨Z1925,Z5842,Z1925,Z1925⟩,⟨(R (R Z2857 u87 87) u103 103),Z7073,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3889⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4353 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1153 23),(R Z5419 u91 91),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2215 u47 47),(R Z6658 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7234 u46 46),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4536 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1435 124),(R Z5543 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u111 Z2489 111),Z6857,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3550,(R Z7424 u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u14 Z655 14),Z4692,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1763 u106 106),(R Z5727 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2726 53),Z6976,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3763,(R Z7647 u94 94),Z3763,Z3763⟩⟩,⟨⟨Z970,Z5171,Z970,Z970⟩,⟨Z1966,Z6042,Z1966,Z1966⟩,⟨(R Z2909 u128 128),Z7109,(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4146 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R Z5330 u106 106),Z1018,Z1018⟩,⟨Z2038,(R Z6196 u94 94),Z2038,Z2038⟩,⟨(R u121 Z2936 121),(R Z7148 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4397,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R (R Z5458 u91 91) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,Z6743,Z2275,Z2275⟩,⟨Z3333,Z7295,Z3333,Z3333⟩⟩,⟨⟨Z517,(R Z4574 u106 106),Z517,Z517⟩,⟨(R u14 Z1508 14),Z5572,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2602,Z6904,Z2602,Z2602⟩,⟨Z3620,(R Z7470 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z722 15),Z5087,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1828 4),(R Z5768 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R Z7018 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3809,Z7718,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4296,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R Z5366 u103 103),Z1090,Z1090⟩,⟨(R Z2080 u103 103),Z6372,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2956 57),Z7182,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4478,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1316,(R Z5487 u91 91),Z1316,Z1316⟩,⟨(R u111 Z2336 111),Z6780,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z564 4),Z4624,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1572 15),(R Z5668 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2649,Z6925,Z2649,Z2649⟩,⟨Z3684,(R (R Z7527 u46 46) u94 94),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z845 65),Z5107,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z5806,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,Z7057,Z2806,Z2806⟩,⟨Z3875,(R (R Z7764 u46 46) u94 94),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4334 u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1126 u94 94),Z5392,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2159 u46 46),(R Z6540 u94 94),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7211 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4513 u103 103) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1361,Z5527,Z1361,Z1361⟩,⟨(R u111 (R (R Z2452 u79 79) u103 103) 111),Z6820,(R u111 (R (R Z2452 u79 79) u103 103) 111),(R u111 (R (R Z2452 u79 79) u103 103) 111)⟩,⟨Z3528,(R Z7366 u46 46),Z3528,Z3528⟩⟩,⟨⟨(R u14 Z609 14),Z4656,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1698 65),(R (R Z5708 u103 103) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2703 124),Z6953,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3726,Z7599,Z3726,Z3726⟩⟩,⟨⟨Z913,(R Z5147 u103 103),Z913,Z913⟩,⟨(R Z1946 u46 46),Z5856,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2878,Z7080,Z2878,Z2878⟩,Z3938⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4365 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1186 23),(R Z5424 u91 91),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u111 Z2221 111),Z6715,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7243,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4549 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5547 u106 106),Z1447,Z1447⟩,⟨Z2498,(R Z6865 u46 46),Z2498,Z2498⟩,⟨Z3570,(R Z7434 u94 94),Z3570,Z3570⟩⟩,⟨⟨(R u14 Z663 14),Z4705,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1779,(R Z5733 u103 103),Z1779,Z1779⟩,⟨(R u53 Z2732 53),Z6985,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,Z7654,Z3780,Z3780⟩⟩,⟨⟨(R u4 Z982 4),Z5178,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,(R Z6086 u46 46),Z1971,Z1971⟩,⟨(R u57 Z2916 57),(R Z7118 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4274 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z5334,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z2055,(R Z6254 u94 94),Z2055,Z2055⟩,⟨(R u121 Z2940 121),Z7158,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z248 14),Z4404,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1288,(R (R Z5466 u91 91) u106 106),Z1288,Z1288⟩,⟨(R u124 Z2287 124),(R Z6754 u94 94),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3341,Z7299,Z3341,Z3341⟩⟩,⟨⟨(R Z543 u91 91),(R Z4587 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u62 Z1518 62),Z5580,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2609,Z6909,Z2609,Z2609⟩,⟨Z3641,(R Z7484 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z5092 u91 91) u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1836 4),(R Z5774 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7037,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3833,(R Z7735 u94 94),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4310,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R Z5374 u106 106),Z1100,Z1100⟩,⟨(R u57 Z2086 57),(R Z6436 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,Z7190,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z339 4),Z4484,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1330,(R Z5493 u91 91),Z1330,Z1330⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6784,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3454,Z7344,Z3454,Z3454⟩⟩,⟨⟨(R u68 Z580 68),Z4632,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1637 96),Z5674,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2663,Z6933,Z2663,Z2663⟩,⟨Z3691,(R Z7568 u94 94),Z3691,Z3691⟩⟩,⟨⟨Z864,Z5111,Z864,Z864⟩,⟨(R u53 Z1885 53),Z5818,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7063,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3879,(R Z7819 u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4342 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1134 23),Z5398,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2189,(R (R Z6556 u46 46) u94 94),Z2189,Z2189⟩,⟨(R u124 Z3092 124),Z7219,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4521 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5533 u103 103),Z1394,Z1394⟩,⟨Z2472,Z6827,Z2472,Z2472⟩,⟨Z3534,(R Z7384 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4672,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1729,(R (R Z5712 u103 103) u106 106),Z1729,Z1729⟩,⟨(R u124 Z2707 124),Z6963,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3732,(R Z7619 u46 46),Z3732,Z3732⟩⟩,⟨⟨Z917,(R Z5152 u106 106),Z917,Z917⟩,⟨(R Z1950 u46 46),Z5966,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2892,(R Z7091 u46 46),Z2892,Z2892⟩,Z4128⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4376,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),(R Z5430 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u111 Z2233 111),Z6725,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 Z3218 64),(R (R Z7253 u46 46) u94 94),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z440,(R Z4556 u106 106),Z440,Z440⟩,⟨(R Z1472 u61 61),Z5553,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6874 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,(R Z7445 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4718,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1789,(R Z5742 u103 103),Z1789,Z1789⟩,⟨(R u117 Z2738 117),(R Z6995 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3787,(R Z7663 u46 46),Z3787,Z3787⟩⟩,⟨⟨(R u4 Z989 4),(R Z5313 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z6106,Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z7128 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4282,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R Z5352 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2070,(R Z6280 u46 46),Z2070,Z2070⟩,⟨(R u121 Z2944 121),(R Z7168 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z277,Z4418,Z277,Z277⟩,⟨Z1299,(R Z5475 u91 91),Z1299,Z1299⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6766,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3355,(R Z7303 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z548 4),Z4597,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u23 Z1564 23),(R Z5658 u103 103),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2623,(R Z6913 u46 46),Z2623,Z2623⟩,⟨Z3647,(R Z7502 u94 94),Z3647,Z3647⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5096 u91 91),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1851 68),(R Z5785 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7042,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3840,(R Z7742 u94 94),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4324 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R Z5378 u106 106),Z1108,Z1108⟩,⟨(R u121 Z2123 121),Z6469,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),Z7194,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4493,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,(R Z5499 u91 91),Z1338,Z1338⟩,⟨(R u111 Z2428 111),Z6793,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3463,(R Z7356 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u68 Z587 68),Z4645,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5681,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2692 u60 60),Z6938,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3710,Z7579,Z3710,Z3710⟩⟩,⟨⟨Z888,Z5131,Z888,Z888⟩,⟨(R u117 Z1914 117),Z5828,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7069,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4348 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1141 23),Z5407,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R Z2210 u47 47),(R Z6588 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7223 u46 46),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4529 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5537 u103 103),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u111 Z2482 111),(R Z6842 u94 94),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3540,Z7400,Z3540,Z3540⟩⟩,⟨⟨(R Z650 u78 78),Z4677,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1750,(R Z5718 u103 103),Z1750,Z1750⟩,⟨(R u53 Z2721 53),(R Z6967 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3738,(R Z7643 u94 94),Z3738,Z3738⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5161,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1959,Z6000,Z1959,Z1959⟩,⟨Z2901,Z7100,Z2901,Z2901⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4382 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R Z5447 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2243,Z6734,Z2243,Z2243⟩,⟨(R Z3259 u128 128),Z7263,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4561 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1495 u94 94),Z5560,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2560,Z6888,Z2560,Z2560⟩,⟨Z3586,(R Z7451 u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z707 15),Z5074,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1814 u103 103),(R Z5753 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2742 117),Z7001,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3795,(R Z7683 u46 46),Z3795,Z3795⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5319 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1990,Z6133,Z1990,Z1990⟩,⟨(R u57 Z2928 57),(R Z7132 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4256 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z5326 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z6154 u46 46),Z2030,Z2030⟩,⟨(R u121 Z2933 121),(R Z7141 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4392,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u60 60),Z6739,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3317,(R Z7283 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4569 u106 106),Z493,Z493⟩,⟨Z1505,Z5567,Z1505,Z1505⟩,⟨Z2598,Z6899,Z2598,Z2598⟩,⟨Z3595,Z7459,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z716 15),Z5081,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1822 4),(R Z5763 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z7010,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3805,Z7700,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4292,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z5363 u103 103) u106 106),Z1076,Z1076⟩,⟨(R Z2077 u103 103),(R Z6336 u46 46),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7179,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),(R Z4473 u106 106),(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1311,(R Z5482 u91 91),Z1311,Z1311⟩,⟨(R u111 Z2325 111),Z6773,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3417,Z7323,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z560 4),Z4608,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1569 15),(R Z5665 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2645,(R Z6922 u94 94),Z2645,Z2645⟩,⟨Z3677,(R Z7518 u46 46),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z814 1),(R Z5104 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),Z5798,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),Z7053,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3868,(R (R Z7755 u46 46) u94 94),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4330 u91 91) u106 106),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1123 u94 94),Z5386,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,(R Z6534 u94 94),Z2145,Z2145⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7200,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4509,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,Z5524,Z1349,Z1349⟩,⟨(R u111 (R (R Z2449 u79 79) u103 103) 111),Z6810,(R u111 (R (R Z2449 u79 79) u103 103) 111),(R u111 (R (R Z2449 u79 79) u103 103) 111)⟩,⟨Z3493,Z7363,Z3493,Z3493⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨(R u1 Z1663 1),Z5697,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2698,Z6944,Z2698,Z2698⟩,⟨Z3721,(R Z7591 u94 94),Z3721,Z3721⟩⟩,⟨⟨Z903,(R Z5142 u103 103),Z903,Z903⟩,⟨Z1931,Z5843,Z1931,Z1931⟩,⟨Z2859,Z7076,Z2859,Z2859⟩,Z3890⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4354 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1154 23),(R (R Z5420 u91 91) u103 103),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u111 Z2216 111),Z6666,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7236,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4537 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1436 124),(R Z5544 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2491,(R Z6859 u46 46),Z2491,Z2491⟩,⟨Z3563,Z7428,Z3563,Z3563⟩⟩,⟨⟨(R u14 Z657 14),Z4693,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1764 u106 106),(R Z5728 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2728 53),Z6977,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3775,(R (R Z7648 u46 46) u94 94),Z3775,Z3775⟩⟩,⟨⟨(R u4 Z973 4),Z5172,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,(R Z6064 u94 94),Z1968,Z1968⟩,⟨(R Z2910 u128 128),Z7112,(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4149 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4269 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5331,Z1023,Z1023⟩,⟨Z2044,Z6197,Z2044,Z2044⟩,⟨(R u121 Z2937 121),Z7150,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z225,Z4398,Z225,Z225⟩,⟨(R u121 Z1279 121),(R (R Z5460 u91 91) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2276 124),(R Z6744 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3335,Z7296,Z3335,Z3335⟩⟩,⟨⟨Z523,(R Z4576 u106 106),Z523,Z523⟩,⟨(R u62 Z1509 62),Z5573,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2606,Z6905,Z2606,Z2606⟩,⟨Z3632,(R Z7475 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R Z5088 u91 91),(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u4 Z1831 4),(R Z5769 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z7020,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3823,(R Z7719 u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4297,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R Z5368 u103 103),Z1093,Z1093⟩,⟨(R Z2081 u103 103),(R Z6412 u94 94),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7183,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4480,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1317,(R Z5488 u91 91),Z1317,Z1317⟩,⟨Z2346,Z6781,Z2346,Z2346⟩,⟨Z3427,(R Z7339 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z566 4),Z4625,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R Z5671 u106 106),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2659,Z6926,Z2659,Z2659⟩,⟨Z3686,Z7540,Z3686,Z3686⟩⟩,⟨⟨(R u65 Z849 65),Z5108,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1865,Z5807,Z1865,Z1865⟩,⟨(R u53 Z2807 53),(R Z7058 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3876,Z7782,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4336 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1127 u94 94),Z5393,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2160,(R Z6544 u94 94),Z2160,Z2160⟩,⟨(R u124 Z3086 124),Z7216,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4514 u103 103) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,Z5528,Z1363,Z1363⟩,⟨(R u111 (R (R Z2453 u79 79) u103 103) 111),Z6823,(R u111 (R (R Z2453 u79 79) u103 103) 111),(R u111 (R (R Z2453 u79 79) u103 103) 111)⟩,⟨Z3530,(R Z7373 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z615 15),Z4658,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1706,(R (R Z5709 u103 103) u106 106),Z1706,Z1706⟩,⟨Z2704,Z6957,Z2704,Z2704⟩,⟨Z3727,Z7600,Z3727,Z3727⟩⟩,⟨⟨Z914,(R Z5149 u106 106),Z914,Z914⟩,⟨Z1947,Z5859,Z1947,Z1947⟩,⟨(R u64 Z2879 64),Z7083,(R u64 Z2879 64),(R u64 Z2879 64)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4366 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),(R Z5425 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2222 111),Z6716,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7244 u46 46),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4550 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u61 61),(R Z5550 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2506 u128 128),Z6869,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3574,Z7438,Z3574,Z3574⟩⟩,⟨⟨(R u14 Z664 14),Z4706,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1782,(R Z5734 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2735 53),Z6986,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3782,(R Z7656 u46 46),Z3782,Z3782⟩⟩,⟨⟨(R u4 Z984 4),Z5179,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,(R Z6088 u46 46),Z1972,Z1972⟩,⟨(R u57 Z2917 57),Z7119,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4277,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5335,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2056,Z6260,Z2056,Z2056⟩,⟨(R u121 Z2941 121),(R Z7159 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z264,Z4406,Z264,Z264⟩,⟨Z1291,(R (R Z5469 u91 91) u106 106),Z1291,Z1291⟩,⟨(R Z2290 u106 106),Z6755,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3351,Z7300,Z3351,Z3351⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4588 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z5583,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2610,Z6910,Z2610,Z2610⟩,⟨Z3642,(R Z7491 u94 94),Z3642,Z3642⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5093 u91 91),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1837 4),(R Z5775 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z7038,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3835,(R Z7736 u94 94),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4314 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R Z5375 u106 106),Z1101,Z1101⟩,⟨(R u57 Z2089 57),(R Z6454 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3010 57),Z7191,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4486,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1335 u94 94),(R Z5494 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6787,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3456,(R Z7353 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z581 68),Z4633,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1638 96),Z5675,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2665,Z6934,Z2665,Z2665⟩,⟨Z3692,Z7571,Z3692,Z3692⟩⟩,⟨⟨Z879,Z5114,Z879,Z879⟩,⟨(R u117 Z1903 117),Z5819,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7064 u46 46),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,⟨Z3880,(R Z7833 u46 46),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4344 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1135 23),Z5399,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2191,(R Z6564 u94 94),Z2191,Z2191⟩,⟨(R u124 Z3093 124),Z7220,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4522 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1396,(R Z5534 u103 103),Z1396,Z1396⟩,⟨(R u64 Z2473 64),(R Z6829 u94 94),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3536,Z7386,Z3536,Z3536⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4673,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1734,(R (R Z5713 u103 103) u106 106),Z1734,Z1734⟩,⟨(R u124 Z2709 124),Z6964,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3733,(R Z7633 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u23 Z924 23),(R Z5153 u106 106),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨Z1952,Z5970,Z1952,Z1952⟩,⟨Z2895,Z7096,Z2895,Z2895⟩,(R Z4129 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4378 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1223 96),(R (R Z5443 u91 91) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u111 Z2234 111),(R Z6727 u46 46),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7259,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4557 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1473 u61 61),Z5554,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6884,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3581,(R Z7447 u94 94),Z3581,Z3581⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4719,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1790,(R Z5743 u103 103),Z1790,Z1790⟩,⟨(R u117 Z2739 117),(R Z6996 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3789,(R Z7669 u46 46),Z3789,Z3789⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5316 u91 91) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z6110,Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z7129 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R Z5353 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2071,(R Z6310 u94 94),Z2071,Z2071⟩,⟨(R u121 Z2945 121),Z7173,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z279 u78 78),Z4420,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1300,(R Z5476 u91 91),Z1300,Z1300⟩,⟨(R (R Z2320 u46 46) u61 61),Z6767,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7305,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z551 4),Z4598,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1565 15),(R Z5659 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2633,Z6915,Z2633,Z2633⟩,⟨Z3671,Z7507,Z3671,Z3671⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5097 u91 91),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1853 68),Z5791,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z7043 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3841,(R Z7743 u94 94),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4325 u91 91) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R Z5381 u106 106),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6470,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),Z7195,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4494,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1339 u94 94),(R Z5505 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u111 Z2430 111),(R Z6796 u94 94),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3464,(R Z7357 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u68 Z589 68),Z4646,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5687,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2693,Z6939,Z2693,Z2693⟩,⟨Z3712,Z7582,Z3712,Z3712⟩⟩,⟨⟨Z895,Z5134,Z895,Z895⟩,⟨(R u117 Z1917 117),Z5834,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),Z7070,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4349 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1146 23),Z5408,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R Z2212 u47 47),Z6596,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7228 u94 94),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4530 u103 103),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1431 96),(R Z5538 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u111 Z2484 111),(R Z6843 u94 94),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3542,(R Z7401 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R Z651 u79 79),Z4678,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1760 u106 106),(R Z5721 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2722 53),(R Z6972 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3739,(R Z7644 u94 94),Z3739,Z3739⟩⟩,⟨⟨(R Z967 u91 91),Z5165,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1961,(R Z6014 u46 46),Z1961,Z1961⟩,⟨Z2904,(R Z7103 u46 46),Z2904,Z2904⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4384 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1231 u87 87),(R Z5448 u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2244,Z6735,Z2244,Z2244⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7274 u46 46),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4563 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1496 u94 94),Z5561,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2576,(R Z6891 u94 94),Z2576,Z2576⟩,⟨Z3589,Z7453,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z708 15),Z5076,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1815,(R Z5754 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z7003,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3797,(R Z7688 u94 94),Z3797,Z3797⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5320 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1998 u47 47),Z6136,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7133 u46 46) u94 94),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,Z4185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4258,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z5328,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,Z6170,Z2032,Z2032⟩,⟨(R u121 Z2934 121),Z7145,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4394,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R Z5456 u91 91) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2268 u60 60),Z6741,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3319,(R Z7288 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z500 15),(R Z4570 u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u14 Z1506 14),Z5568,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2600,Z6901,Z2600,Z2600⟩,⟨Z3596,(R Z7464 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z717 15),Z5083,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1825 4),(R Z5764 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),Z7016,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3806,(R Z7701 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4293,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R Z5364 u103 103),Z1087,Z1087⟩,⟨(R Z2078 u103 103),(R Z6364 u94 94),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2954 57),Z7180,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4474 u106 106),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1312,(R Z5483 u91 91),Z1312,Z1312⟩,⟨Z2328,Z6774,Z2328,Z2328⟩,⟨Z3420,(R Z7333 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z561 4),Z4617,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R Z5666 u106 106),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2646,Z6923,Z2646,Z2646⟩,⟨Z3682,(R Z7522 u94 94),Z3682,Z3682⟩⟩,⟨⟨(R u65 Z840 65),(R Z5105 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),Z5801,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2786 117),Z7055,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3873,(R Z7757 u94 94),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4332 u91 91) u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1124 u94 94),Z5389,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R Z6536 u94 94),Z2151,Z2151⟩,⟨(R u121 Z3036 121),Z7204,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4510,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1355,Z5525,Z1355,Z1355⟩,⟨(R u111 (R Z2450 u79 79) 111),(R Z6814 u46 46),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3495,Z7364,Z3495,Z3495⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4653,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u65 Z1689 65),Z5701,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2700 124),(R Z6949 u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3722,(R (R Z7593 u46 46) u94 94),Z3722,Z3722⟩⟩,⟨⟨Z908,(R Z5143 u103 103),Z908,Z908⟩,⟨Z1937,Z5846,Z1937,Z1937⟩,⟨(R u64 Z2876 64),Z7077,(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4355 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u23 Z1155 23),(R (R Z5421 u91 91) u106 106),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2219,Z6668,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7238 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4538 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5545 u106 106),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2493,Z6863,Z2493,Z2493⟩,⟨Z3564,(R Z7430 u46 46),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z658 14),Z4694,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1765,(R Z5731 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z6978 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,(R Z7650 u94 94),Z3776,Z3776⟩⟩,⟨⟨(R u4 Z978 4),Z5174,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,Z6070,Z1969,Z1969⟩,⟨(R Z2911 u128 128),(R Z7114 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4150 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4270 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5332,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2052,Z6202,Z2052,Z2052⟩,⟨(R u121 Z2938 121),Z7152,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z228,Z4400,Z228,Z228⟩,⟨(R u121 Z1280 121),(R (R Z5463 u91 91) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2278 124),Z6748,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3337,(R Z7297 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4585 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5576,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2607,(R Z6907 u94 94),Z2607,Z2607⟩,⟨Z3633,Z7477,Z3633,Z3633⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5090 u91 91),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1833 4),(R Z5770 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z7025,Z2753,Z2753⟩,⟨Z3829,(R Z7723 u46 46),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4298,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R Z5369 u103 103),Z1098,Z1098⟩,⟨Z2082,Z6416,Z2082,Z2082⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7184 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z334,Z4481,Z334,Z334⟩,⟨Z1328,(R Z5489 u91 91),Z1328,Z1328⟩,⟨Z2376,Z6782,Z2376,Z2376⟩,⟨Z3451,Z7341,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z574 68),Z4626,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1583 96),Z5672,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2660,Z6927,Z2660,Z2660⟩,⟨Z3688,Z7544,Z3688,Z3688⟩⟩,⟨⟨(R u65 Z851 65),Z5109,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),Z5813,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 (R u23 Z2810 23) 53),Z7059,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,⟨Z3877,(R Z7799 u46 46),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4337 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1128 u94 94),Z5396,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2161 u46 46),(R Z6548 u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3087 124),(R Z7217 u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4516 u103 103) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,Z5531,Z1364,Z1364⟩,⟨Z2454,Z6824,Z2454,Z2454⟩,⟨Z3531,(R Z7379 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z644,Z4660,Z644,Z644⟩,⟨Z1712,(R (R Z5710 u103 103) u106 106),Z1712,Z1712⟩,⟨Z2705,(R Z6961 u94 94),Z2705,Z2705⟩,⟨Z3729,(R Z7601 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z915,(R Z5150 u106 106),Z915,Z915⟩,⟨(R Z1948 u46 46),Z5865,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2882,(R Z7085 u94 94),Z2882,Z2882⟩,Z3970⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4368 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1219 96),(R Z5426 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2224,Z6718,Z2224,Z2224⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7248 u94 94),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4552 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u61 61),Z5551,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6870 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3575,Z7439,Z3575,Z3575⟩⟩,⟨⟨(R u14 Z666 14),Z4708,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1787,(R Z5737 u103 103),Z1787,Z1787⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6988 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3784,Z7661,Z3784,Z3784⟩⟩,⟨⟨(R u4 Z986 4),Z5182,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z6096,Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z7123,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4278,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5336,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z2067,Z6262,Z2067,Z2067⟩,⟨(R u121 Z2942 121),Z7161,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4408,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1293,(R Z5473 u91 91),Z1293,Z1293⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6760 u46 46),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3352,Z7301,Z3352,Z3352⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4589,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R Z5653 u103 103) u106 106),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2611,Z6911,Z2611,Z2611⟩,⟨Z3644,Z7492,Z3644,Z3644⟩⟩,⟨⟨Z758,(R Z5094 u91 91),Z758,Z758⟩,⟨(R u4 Z1838 4),(R Z5778 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),Z7039,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3837,(R (R Z7737 u46 46) u94 94),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4316 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R Z5376 u106 106),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z6456 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),(R Z7192 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4487,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1336 u94 94),(R Z5495 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6788,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3458,(R Z7354 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z583 68),Z4634,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1640 96),Z5676,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2666,(R Z6936 u94 94),Z2666,Z2666⟩,⟨Z3707,(R Z7574 u46 46),Z3707,Z3707⟩⟩,⟨⟨Z882,(R Z5128 u106 106),Z882,Z882⟩,⟨(R u117 Z1905 117),Z5824,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),Z7066,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3881,(R Z7838 u46 46),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4345 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1137 23),Z5402,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2197,Z6570,Z2197,Z2197⟩,⟨(R u124 Z3094 124),Z7221,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4526 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1418 u60 60),(R Z5535 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u64 Z2474 64),(R Z6835 u46 46),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3538,(R Z7388 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4674,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1736,(R (R Z5716 u103 103) u106 106),Z1736,Z1736⟩,⟨(R u124 Z2710 124),Z6965,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3735,(R Z7639 u46 46),Z3735,Z3735⟩⟩,⟨⟨Z926,(R Z5156 u106 106),Z926,Z926⟩,⟨Z1954,(R Z5990 u94 94),Z1954,Z1954⟩,⟨Z2897,Z7098,Z2897,Z2897⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4380 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1224,(R (R Z5444 u91 91) u106 106),Z1224,Z1224⟩,⟨Z2239,Z6732,Z2239,Z2239⟩,⟨(R u111 Z3256 111),Z7260,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4558 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1485,Z5555,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6885,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3582,(R Z7448 u94 94),Z3582,Z3582⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4720,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1799,(R Z5746 u103 103),Z1799,Z1799⟩,⟨(R u117 Z2740 117),(R (R Z6997 u46 46) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3791,(R Z7674 u46 46),Z3791,Z3791⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5317 u91 91) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1978,(R Z6130 u94 94),Z1978,Z1978⟩,⟨(R u57 Z2926 57),(R Z7130 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5354,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2072,(R Z6312 u94 94),Z2072,Z2072⟩,⟨Z2946,Z7175,Z2946,Z2946⟩⟩,⟨⟨(R Z280 u78 78),(R Z4469 u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1302,(R Z5477 u91 91),Z1302,Z1302⟩,⟨(R (R Z2321 u47 47) u61 61),Z6768,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3359,(R Z7310 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z554 4),Z4602,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,(R Z5662 u103 103),Z1566,Z1566⟩,⟨Z2634,Z6917,Z2634,Z2634⟩,⟨Z3672,(R Z7508 u46 46),Z3672,Z3672⟩⟩,⟨⟨(R u96 Z803 96),(R Z5098 u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1854 68),Z5792,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2780 117),Z7044,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3854,(R (R Z7744 u46 46) u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4326 u91 91) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,Z5382,Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R Z6478 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),Z7196,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4496,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1340 u94 94),(R Z5521 u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u111 Z2433 111),Z6801,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3465,(R (R Z7358 u46 46) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z590 68),Z4647,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5692,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u124 Z2694 124),Z6940,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3713,(R Z7584 u46 46),Z3713,Z3713⟩⟩,⟨⟨Z897,Z5137,Z897,Z897⟩,⟨(R Z1919 u103 103),Z5838,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2834 117),Z7071,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4350 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1150 23),Z5411,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2213,(R Z6614 u46 46),Z2213,Z2213⟩,⟨(R (R u124 Z3101 124) u128 128),Z7229,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4533 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1432 96),(R Z5541 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u111 Z2485 111),(R (R Z6844 u46 46) u94 94),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3543,(R Z7413 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u14 Z653 14),Z4689,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1761,(R Z5725 u103 103),Z1761,Z1761⟩,⟨(R u53 Z2724 53),Z6973,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3741,(R Z7645 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z5166,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1963,Z6034,Z1963,Z1963⟩,⟨(R Z2906 u128 128),Z7107,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4385,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R Z5449 u91 91),Z1235,Z1235⟩,⟨Z2246,Z6736,Z2246,Z2246⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7278,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4564 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1497 u94 94),Z5562,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2581,Z6892,Z2581,Z2581⟩,⟨Z3591,Z7455,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z710 15),(R Z5077 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1816 u103 103),(R Z5757 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2744 117),Z7004,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3799,(R Z7692 u94 94),Z3799,Z3799⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5321 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2001 u47 47),Z6138,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7135 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28861 ok28861)
