import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s25776 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 981896874993221660) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 8322285646) (lf 11879653541) (lf 11879653541)) (node (lf 5436448785) (lf 936826793187852302) (lf 5436448785) (lf 5436448785)) (node (lf 3178785) (lf 990910677626060856) (lf 3178785) (lf 3178785))) (node (node (lf 1171595) (lf 86868130119710) (lf 1171595) (lf 1171595)) (node (lf 1071953480082833550) (lf 1022413882503069718) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311441649815) (lf 122055723302932) (lf 119311441649815) (lf 119311441649815)) (lf 3375457)) (node (node (lf 1220629) (lf 837765193437495342) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 15571116254) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108608413863) (lf 990910675344359446) (lf 128108608413863) (lf 128108608413863)) (lf 810734797835190279)) (node (node (lf 34636831121431) (lf 1035926878664048692) (lf 34636831121431) (lf 34636831121431)) (node (lf 1646665) (lf 990906276626694156) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 1044936279626022948) (lf 2007219) (lf 2007219)) (lf 117656670666838))) (node (node (node (lf 1335443) (lf 116556554731548) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 981902372954128470) (lf 12550791339) (lf 12550791339)) (node (lf 14698586323) (lf 675621312126959636) (lf 14698586323) (lf 14698586323)) (node (lf 3244337) (lf 122060556173372) (lf 3244337) (lf 3244337))) (node (node (lf 918828891648401540) (lf 86869740879902) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959840803) (lf 127558583844896) (lf 3959840803) (lf 3959840803)) (node (lf 5973401673) (lf 6493974572352735019030) (lf 5973401673) (lf 5973401673)) (lf 3391851)) (node (node (lf 118208171548823) (lf 7896161322331974303790) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570810909) (lf 990873291277369356) (lf 68723570810909) (lf 68723570810909)) (node (lf 811051) (lf 990883188224344096) (lf 811051) (lf 811051)) (lf 94566926254124)) (node (node (lf 53328528793629) (lf 8043744288718243676218) (lf 53328528793629) (lf 53328528793629)) (node (lf 15638143177) (lf 999880490666328078) (lf 15638143177) (lf 15638143177)) (node (lf 7852564565) (lf 7674674288259443916838) (lf 7852564565) (lf 7852564565)) (lf 918821190502694940))) (node (node (node (lf 1171591) (lf 774706002561171486) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 126452159529056) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 6493992585651732906004) (lf 119311307530437) (lf 119311307530437)) (node (lf 3547567) (lf 1044949475913236548) (lf 3547567) (lf 3547567))) (node (node (lf 3288473615) (lf 837764093925867564) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 124809335144496) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558312547387064394) (lf 7674593214670058078230) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3449251)) (node (node (lf 5972959257) (lf 95665833934894) (lf 5972959257) (lf 5972959257)) (node (lf 1450145) (lf 1044923083875680268) (lf 1450145) (lf 1450145)) (node (lf 1024109) (lf 1044936279357587488) (lf 1024109) (lf 1024109)) (lf 981883683739484212)) (node (node (lf 12013854883) (lf 112156897558604) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301387) (lf 7305631307199385174030) (lf 121510062301387) (lf 121510062301387)) (node (lf 14020088513050675347516) (lf 127558114132006) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 837765192095219740))) (node (node (node (lf 1253509) (lf 837756397344473118) (lf 1253509) (lf 1253509)) (node (lf 26941189349391) (lf 1022413881966198798) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117540287063797563540) (lf 7969786154746709934100) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3473749) (lf 127558248759384) (lf 3473749) (lf 3473749))) (node (node (lf 14027071633) (lf 963864884968865836) (lf 14027071633) (lf 14027071633)) (node (lf 3825623079) (lf 127558584139844) (lf 3825623079) (lf 3825623079)) (node (lf 193520556769360) (lf 7674692293861860409366) (lf 193520556769360) (lf 193520556769360)) (lf 95666437472284)) (node (node (lf 14698143883) (lf 7896161325630509187124) (lf 14698143883) (lf 14698143883)) (node (lf 7822338331541218279556) (lf 999900281741705228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927727) (lf 999907979665391648) (lf 7449927727) (lf 7449927727)) (lf 6443089927)) (node (node (lf 783718705347707014) (lf 981901273039798350) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707800064226900869260) (lf 1044926382544830478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3293449) (lf 846777889176649784) (lf 3293449) (lf 3293449)) (lf 98962489376796)))) (node (node (node (node (lf 286739) (lf 116553870327836) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 963886874932985940) (lf 15637815465) (lf 15637815465)) (node (lf 14027423944) (lf 127552878788622) (lf 14027423944) (lf 14027423944)) (node (lf 3178789) (lf 127558248497208) (lf 3178789) (lf 3178789))) (node (node (lf 1663115) (lf 8043735266125826129950) (lf 1663115) (lf 1663115)) (node (lf 3288719401) (lf 124809469149206) (lf 3288719401) (lf 3288719401)) (node (lf 122609976533143) (lf 7674737328758622568468) (lf 122609976533143) (lf 122609976533143)) (lf 3490145)) (node (node (lf 83418980732527781374738436) (lf 918829986730311726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107379) (lf 6789041407241773760524) (lf 12685107379) (lf 12685107379)) (node (lf 9076870067985174806694) (lf 127558248218646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 86870344859678)) (node (node (lf 1288063580368977934) (lf 8043699252721969889338) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 5436416069) (lf 1044953870201716748) (lf 5436416069) (lf 5436416069)) (node (lf 1859795) (lf 936838887815757860) (lf 1859795) (lf 1859795)) (lf 119853210615815))) (node (node (node (lf 106501) (lf 1035945568885194780) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 1035945568885276758) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 1044917586854330388) (lf 14430134467) (lf 14430134467)) (node (lf 3473719) (lf 972891874627551294) (lf 3473719) (lf 3473719))) (node (node (lf 81605370651179753903570950) (lf 7527055302971760164908) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170899) (lf 936838890701586468) (lf 12148170899) (lf 12148170899)) (node (lf 103971162662587912732344344) (lf 7674566193072293806102) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3408241)) (node (node (lf 963853893275631750) (lf 954858786836348974) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685058221) (lf 6051207673089068548108) (lf 12685058221) (lf 12685058221)) (node (lf 1941731) (lf 7305703374689027883040) (lf 1941731) (lf 1941731)) (lf 810743599364210734)) (node (node (lf 87046200935750735069642768) (lf 963872583160873018) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5302214723) (lf 6789077437138304417806) (lf 5302214723) (lf 5302214723)) (node (lf 16443408564) (lf 990895283255083046) (lf 16443408564) (lf 16443408564)) (lf 86867861291036))) (node (node (node (lf 204817) (lf 774706005648179230) (lf 204817) (lf 204817)) (node (lf 130304007577741) (lf 1022405085738827788) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 7674584206371291693076) (lf 117112149942421) (lf 117112149942421)) (node (lf 3342661) (lf 1044949476047454278) (lf 3342661) (lf 3342661))) (node (node (lf 5435957261) (lf 918828888426643500) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 1022425979412856888) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967070931) (lf 6936768487716607623190) (lf 14967070931) (lf 14967070931)) (lf 3219847)) (node (node (lf 12416393367) (lf 8043618184630142189620) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 7674584201973245181964) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 1044938478380875808) (lf 7315693645) (lf 7315693645)) (lf 98964972798004)) (node (node (lf 88253503491431971867082756) (lf 954875277631717452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793849485) (lf 999887087736193038) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023663) (lf 846773491130138672) (lf 2023663) (lf 2023663)) (lf 963865983540641820))) (node (node (node (lf 1384593) (lf 8486340030305348829214) (lf 1384593) (lf 1384593)) (node (lf 34637770743823) (lf 1022431474152505358) (lf 34637770743823) (lf 34637770743823)) (node (lf 9003002018649834291348) (lf 7969822183543728963604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424599)) (node (node (lf 1543675923) (lf 981879285088993324) (lf 1543675923) (lf 1543675923)) (node (lf 4228177943) (lf 124809335406672) (lf 4228177943) (lf 4228177943)) (node (lf 827491) (lf 1044938477709787158) (lf 827491) (lf 827491)) (lf 102263641554972)) (node (node (lf 102265185779850) (lf 954862085371232308) (lf 102265185779850) (lf 102265185779850)) (node (lf 1630279) (lf 999902480764993548) (lf 1630279) (lf 1630279)) (node (lf 1958063) (lf 1044949473497317408) (lf 1958063) (lf 1958063)) (lf 9060712526)) (node (node (lf 1035923583015338118) (lf 116556554731598) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523106831) (lf 7674638246268285353998) (lf 44535523106831) (lf 44535523106831)) (node (lf 3293453) (lf 1044938479991488568) (lf 3293453) (lf 3293453)) (lf 918836583665713180)))) (node (node (node (node (lf 1335429) (lf 6711525404) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 981901273710936148) (lf 3154485291) (lf 3154485291)) (node (lf 14027391120) (lf 990906276760911886) (lf 14027391120) (lf 14027391120)) (node (lf 3457325) (lf 127555965796412) (lf 3457325) (lf 3457325))) (node (node (lf 81000833945388945089052676) (lf 954849990743326750) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 1022413883174158368) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571222) (lf 1044949472692011028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424613)) (node (node (lf 810731505810817156) (lf 918829989817319470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504365) (lf 990869992742436876) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108541313192) (lf 738678303980027936) (lf 128108541313192) (lf 128108541313192)) (lf 86870345089054)) (node (node (lf 88521357582479) (lf 963872580610670650) (lf 88521357582479) (lf 88521357582479)) (node (lf 14027399367) (lf 5534689832924518449166) (lf 14027399367) (lf 14027399367)) (node (lf 2007157) (lf 1044953871812329508) (lf 2007157) (lf 2007157)) (lf 9060515936))) (node (node (node (lf 1155205) (lf 1035947767908483100) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 1035945570361720918) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 6789122476433113088020) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3440955) (lf 120960775290942) (lf 3440955) (lf 3440955))) (node (node (lf 6420178585566483398790) (lf 783720899605282860) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 1022431475763118118) (lf 1482805) (lf 1482805)) (node (lf 977398781112287384) (lf 1044923084546768918) (lf 977398781112287384) (lf 977398781112287384)) (lf 3359091)) (node (node (lf 1677910037) (lf 963865986091106350) (lf 1677910037) (lf 1677910037)) (node (lf 34638576082975) (lf 1044917586317459468) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958091) (lf 999895885037305888) (lf 1958091) (lf 1958091)) (lf 95666437881902)) (node (node (lf 10805829777) (lf 102262903668794) (lf 10805829777) (lf 10805829777)) (node (lf 14698520779) (lf 7674521152677973508110) (lf 14698520779) (lf 14698520779)) (node (lf 25233883224) (lf 127554489401382) (lf 25233883224) (lf 25233883224)) (lf 783720896249823260))) (node (node (node (lf 598041) (lf 7822203200455068467230) (lf 598041) (lf 598041)) (node (lf 130304812884109) (lf 1022418279878557708) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771141) (lf 747678906165018644) (lf 134704738771141) (lf 134704738771141)) (node (lf 3359055) (lf 990910679236673616) (lf 3359055) (lf 3359055))) (node (node (lf 9731956877) (lf 94564443078700) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 127558584041528) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832845012) (lf 6936804516513626652694) (lf 14832845012) (lf 14832845012)) (lf 3441021)) (node (node (lf 14563877013) (lf 7896125296833490157620) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 990883186882166796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 972865486348337184) (lf 7315497005) (lf 7315497005)) (lf 102263507648570)) (node (node (lf 6641602578041397330052) (lf 963882476886474828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301325) (lf 6789149494732342476814) (lf 121510062301325) (lf 121510062301325)) (node (lf 3162371) (lf 127555160490032) (lf 3162371) (lf 3162371)) (lf 1035923578652311580))) (node (node (node (lf 1646761) (lf 7896125284738862252062) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 1022407285298987028) (lf 97318524510351) (lf 97318524510351)) (node (lf 1540279456911474758) (lf 7674692292762348781588) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 3277145)) (node (node (lf 1220755) (lf 94566322307116) (lf 1220755) (lf 1220755)) (node (lf 3825639465) (lf 127557308473424) (lf 3825639465) (lf 3825639465)) (node (lf 1859779) (lf 122055857520662) (lf 1859779) (lf 1859779)) (lf 6442680327)) (node (node (lf 119859250872458) (lf 981883681256456244) (lf 119859250872458) (lf 119859250872458)) (node (lf 98531217821735768226848774) (lf 972854491232059404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958547) (lf 122060555943968) (lf 958547) (lf 958547)) (lf 116554675683335)) (node (node (lf 3825541159) (lf 1035945568885194830) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 828740400922951694) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 127555697360952) (lf 3260687) (lf 3260687)) (lf 981886979388424220)))) (node (node (node (node (lf 1597575) (lf 981901273039798300) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 116556554829908) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 127558113935374) (lf 6107603027) (lf 6107603027)) (node (lf 3440943) (lf 999913479102660668) (lf 3440943) (lf 3440943))) (node (node (lf 112711552868493) (lf 981871586628550686) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 1022431475360464928) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 127558113984532) (lf 1777753) (lf 1777753)) (lf 3424615)) (node (node (lf 1237015) (lf 95663954706478) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 6051198665889813790732) (lf 68723570860077) (lf 68723570860077)) (node (lf 893027) (lf 6494001599448057430048) (lf 893027) (lf 893027)) (lf 837764097616855084)) (node (node (lf 14966579351) (lf 102262903521338) (lf 14966579351) (lf 14966579351)) (node (lf 14564270277) (lf 666610814337318926) (lf 14564270277) (lf 14564270277)) (node (lf 958517) (lf 990888686185218086) (lf 958517) (lf 958517)) (lf 8926494820))) (node (node (node (lf 122887) (lf 8322285596) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 119855089746010) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 7969714097152671875092) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244351) (lf 15571058750) (lf 3244351) (lf 3244351))) (node (node (lf 783713206178758790) (lf 7896017206044386557996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 1022425978875985968) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1044925283570057238) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 2214797333) (lf 981880384600621102) (lf 2214797333) (lf 2214797333)) (node (lf 1548465) (lf 6789122472035066576908) (lf 1548465) (lf 1548465)) (node (lf 1663147) (lf 7674674284960909033504) (lf 1663147) (lf 1663147)) (lf 95666438111278)) (node (node (lf 11208532131) (lf 954875276826361932) (lf 11208532131) (lf 11208532131)) (node (lf 981896882577490058) (lf 1044917586451677198) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1024123) (lf 1044949473899970598) (lf 1024123) (lf 1024123)) (lf 963864884028997660))) (node (node (node (lf 1253511) (lf 7822230222052832739358) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486540) (lf 124809469067276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330671253) (lf 6789194534027151147028) (lf 121510330671253) (lf 121510330671253)) (node (lf 3490127) (lf 127558114476112) (lf 3490127) (lf 3490127))) (node (node (lf 10805715085) (lf 954857685445673004) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 118753900298302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070879) (lf 990893083158052886) (lf 14967070879) (lf 14967070879)) (lf 3383707)) (node (node (lf 7969822190145161576596) (lf 98962489589812) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926090784102505085681668) (lf 1044931879968833548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909415) (lf 7674728328156437577760) (lf 909415) (lf 909415)) (lf 116557158711374)) (node (node (lf 810742502202318980) (lf 1035940071327137868) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130305886822541) (lf 7674593210272011567118) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178761) (lf 999917876343930928) (lf 3178761) (lf 3178761)) (lf 98961281417244))) (node (node (node (lf 9597722763) (lf 954849988058923038) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 120956211978260) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 882786895388983316) (lf 119311441748119) (lf 119311441748119)) (lf 3473755)) (node (node (lf 12013723795) (lf 7822230230848925761582) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 124809469689944) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076771388835266596) (lf 999907978994302998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 8926494748)) (node (node (lf 33537319477261) (lf 98962758172724) (lf 33537319477261) (lf 33537319477261)) (node (lf 1035937878814244998) (lf 999906878811570188) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13651140117477859147826) (lf 6936768495413189017636) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 116557159039060)) (node (node (lf 11342766245) (lf 1035947767908483150) (lf 11342766245) (lf 11342766245)) (node (lf 6510223439) (lf 7674692289463813898254) (lf 6510223439) (lf 6510223439)) (node (lf 3277077) (lf 999907981276004408) (lf 3277077) (lf 3277077)) (lf 102262903357468))))) (node (node (node (node (node (lf 548871) (lf 112156629106716) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 8322318414) (lf 12416524453) (lf 12416524453)) (node (lf 6510223433) (lf 972855590743687182) (lf 6510223433) (lf 6510223433)) (node (lf 3211553) (lf 999917876880801848) (lf 3211553) (lf 3211553))) (node (node (lf 11476787339) (lf 1035914782559551518) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 1022425977131155478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415255) (lf 127553281441812) (lf 135804250415255) (lf 135804250415255)) (lf 3408225)) (node (node (lf 29139004497941) (lf 837765194645454894) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091634) (lf 5903597691702104670220) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 131407143297191) (lf 999917874599100438) (lf 131407143297191) (lf 131407143297191)) (lf 918821194328277022)) (node (node (lf 34636831121423) (lf 918836583800078394) (lf 34636831121423) (lf 34636831121423)) (node (lf 4899528773) (lf 999913475881435148) (lf 4899528773) (lf 4899528773)) (node (lf 2023651) (lf 7674692301558441803812) (lf 2023651) (lf 2023651)) (lf 117656804884566))) (node (node (node (lf 1597587) (lf 981902372551442460) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 981902373222563926) (lf 11745452171) (lf 11745452171)) (node (lf 14295916739) (lf 7674521155976508391444) (lf 14295916739) (lf 14295916739)) (node (lf 3309873) (lf 127558114312252) (lf 3309873) (lf 3309873))) (node (node (lf 1171471) (lf 86869740912670) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 1022418281489170468) (lf 3959840787) (lf 3959840787)) (node (lf 5973401625) (lf 6789122477532624715798) (lf 5973401625) (lf 5973401625)) (lf 3457387)) (node (node (lf 118208171532435) (lf 954858784957300782) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570745373) (lf 999880490532110348) (lf 68723570745373) (lf 68723570745373)) (node (lf 614443) (lf 1044926383752790048) (lf 614443) (lf 614443)) (lf 94564442800135)) (node (node (lf 53328528793617) (lf 963872581281824826) (lf 53328528793617) (lf 53328528793617)) (node (lf 1663051) (lf 1044916486940033038) (lf 1663051) (lf 1663051)) (node (lf 7852564533) (lf 990893084231794726) (lf 7852564533) (lf 7852564533)) (lf 86866653331484))) (node (node (node (lf 1237127) (lf 7822194193255813709854) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 126452159529060) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 6789140490831622602772) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195205) (lf 1044953873959813188) (lf 3195205) (lf 3195205))) (node (node (lf 5435957263) (lf 837764095133827116) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 124809469362224) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610379350227) (lf 990883187553255446) (lf 122610379350227) (lf 122610379350227)) (lf 3473785)) (node (node (lf 5973155865) (lf 1035923580129165358) (lf 5973155865) (lf 5973155865)) (node (lf 103366442483872) (lf 6789140486433576091660) (lf 103366442483872) (lf 103366442483872)) (node (lf 893005) (lf 7674692299359418548256) (lf 893005) (lf 893005)) (lf 98964972765236)) (node (node (lf 8338730055520019054755) (lf 112158508171340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 7674566188674247294990) (lf 114912724082829) (lf 114912724082829)) (node (lf 1711436586065756220) (lf 6936804530807277813808) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 918829986595848220))) (node (node (node (lf 1384581) (lf 7896044219945569435678) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 1022418280012775438) (lf 34637904994343) (lf 34637904994343)) (node (lf 9003002018649834406036) (lf 990888684977258516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3490133) (lf 15571075292) (lf 3490133) (lf 3490133))) (node (node (lf 14027202705) (lf 8486466138791496826924) (lf 14027202705) (lf 14027202705)) (node (lf 4228325415) (lf 124809469542470) (lf 4228325415) (lf 4228325415)) (node (lf 193520556769312) (lf 7969840199041750106134) (lf 193520556769312) (lf 193520556769312)) (lf 95666571690012)) (node (node (lf 14698373279) (lf 8043735278220454035508) (lf 14698373279) (lf 14698373279)) (node (lf 918844288368394372) (lf 1044936278015410188) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449731119) (lf 1044943975939096608) (lf 7449731119) (lf 7449731119)) (lf 9060483150)) (node (node (lf 8486285992611741450374) (lf 116554675683406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132620) (lf 6789194530728616263694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3326217) (lf 7674692312553558081592) (lf 3326217) (lf 3326217)) (lf 98962757812252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117653516173340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 963886875201421396) (lf 15637881001) (lf 15637881001)) (node (lf 114912656949392) (lf 999907978457432078) (lf 114912656949392) (lf 114912656949392)) (node (lf 3195173) (lf 936852081955291196) (lf 3195173) (lf 3195173))) (node (node (lf 1155085) (lf 954849988864278558) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 127558583762966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116066455) (lf 1044943975133790228) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 83418980840614172431630340) (lf 7822338317239982850094) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107371) (lf 639588117061419020) (lf 12685107371) (lf 12685107371)) (node (lf 15638249672) (lf 6493992592248802672672) (lf 15638249672) (lf 15638249672)) (lf 86870479077406)) (node (node (lf 10805829783) (lf 918836585008037946) (lf 10805829783) (lf 10805829783)) (node (lf 5973286981) (lf 122060555780108) (lf 5973286981) (lf 5973286981)) (node (lf 1859763) (lf 127554355183652) (lf 1859763) (lf 1859763)) (lf 119855827910746))) (node (node (node (lf 172037) (lf 117656066375708) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 117656066457686) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 6051252713483388846100) (lf 14430134419) (lf 14430134419)) (node (lf 3522871) (lf 120960238354494) (lf 3522871) (lf 3522871))) (node (node (lf 81605370723237347941498886) (lf 783720898397323308) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 124809469263908) (lf 12550824099) (lf 12550824099)) (node (lf 119311441764553) (lf 7969714098252183502870) (lf 119311441764553) (lf 119311441764553)) (lf 3441009)) (node (node (lf 963857191877664902) (lf 8043744282121173909550) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916332548268) (lf 7674521151578461880332) (lf 103916332548268) (lf 103916332548268)) (node (lf 1941707) (lf 7674638256163890004000) (lf 1941707) (lf 1941707)) (lf 837765197128482862)) (node (node (lf 10625756950164884619280) (lf 981886979791339578) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6107553867) (lf 6936651389728249266190) (lf 6107553867) (lf 6107553867)) (node (lf 2023655) (lf 936839987327385638) (lf 2023655) (lf 2023655)) (lf 86868129726492))) (node (node (node (lf 335889) (lf 6641611579735509680158) (lf 335889) (lf 335889)) (node (lf 103915460010125) (lf 1022407284762116108) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237829) (lf 990882087907393556) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211591) (lf 999917877820325958) (lf 3211591) (lf 3211591))) (node (node (lf 3288604689) (lf 918828890305691692) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 1022435875017654328) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070923) (lf 792716001950433302) (lf 14967070923) (lf 14967070923)) (lf 3375485)) (node (node (lf 14563877015) (lf 837768493180338228) (lf 14563877015) (lf 14563877015)) (node (lf 14161584323) (lf 7969732107153134878732) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 882793492458749984) (lf 7315693613) (lf 7315693613)) (lf 1035926879268028468)) (node (node (lf 88255274414891845003001860) (lf 8486457149184428113996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301381) (lf 1044923084009897998) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023647) (lf 990895283926171696) (lf 2023647) (lf 2023647)) (lf 981880382318559260))) (node (node (node (lf 1646737) (lf 837756400431480862) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 124809334865934) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761367) (lf 990893083023835156) (lf 1761367) (lf 1761367)) (lf 3473751)) (node (node (lf 3422724115) (lf 94564711661612) (lf 3422724115) (lf 3422724115)) (node (lf 1396149973103820838) (lf 124809469624400) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 843875) (lf 936831191234363414) (lf 843875) (lf 843875)) (lf 116557158711324)) (node (node (lf 119857371824266) (lf 963869282746941492) (lf 119857371824266) (lf 119857371824266)) (node (lf 56630151028807) (lf 1044938477038698508) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317522370640) (lf 990910676015448096) (lf 202317522370640) (lf 202317522370640)) (lf 963886877416013908)) (node (node (lf 1384489) (lf 981902372551442510) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551622) (lf 990888684574605326) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 3162383) (lf 936849882932035640) (lf 3162383) (lf 3162383)) (lf 102259816349724)))) (node (node (node (node (lf 1597573) (lf 126450682937372) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 981901275321548884) (lf 3959791659) (lf 3959791659)) (node (lf 114912656949392) (lf 999913476015652878) (lf 114912656949392) (lf 114912656949392)) (node (lf 3506477) (lf 990899682778054716) (lf 3506477) (lf 3506477))) (node (node (lf 81000834017446539126980612) (lf 963857188119035934) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686313) (lf 1022418281220735008) (lf 11879686313) (lf 11879686313)) (node (lf 9076770979996205891734) (lf 990910675210141716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457381)) (node (node (lf 954846693886673028) (lf 954858784151945262) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064504349) (lf 999877191997177868) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108541313192) (lf 990882088712699936) (lf 128108541313192) (lf 128108541313192)) (lf 86869740339207)) (node (node (lf 122606352326807) (lf 102261024473146) (lf 122606352326807) (lf 122606352326807)) (node (lf 14564270279) (lf 6124985643284297842702) (lf 14564270279) (lf 14564270279)) (node (lf 1024117) (lf 127558114115620) (lf 1024117) (lf 1024117)) (lf 8926494816))) (node (node (node (lf 1220741) (lf 119855089664028) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 119853479100506) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 6936696429023057936404) (lf 1744981) (lf 1744981)) (node (lf 3473723) (lf 122060286918718) (lf 3473723) (lf 3473723))) (node (node (lf 711647915559436422) (lf 783720901484331052) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638579237) (lf 936839990213214246) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311374647448) (lf 6789140491931134230550) (lf 119311374647448) (lf 119311374647448)) (lf 3391859)) (node (node (lf 2214797335) (lf 981880382721572910) (lf 2214797335) (lf 2214797335)) (node (lf 4228243487) (lf 6051252709085342334988) (lf 4228243487) (lf 4228243487)) (node (lf 1958059) (lf 1044931881311010848) (lf 1958059) (lf 1958059)) (lf 95663954444295)) (node (node (lf 88521290481808) (lf 1035930175722520634) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758980235) (lf 7969669057857863204878) (lf 13758980235) (lf 13758980235)) (node (lf 25233883192) (lf 1044942876830105638) (lf 25233883192) (lf 25233883192)) (lf 810742494416699420))) (node (node (node (lf 598057) (lf 783713203023888414) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 1022425976460066828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307415701) (lf 7674593213570546450452) (lf 119311307415701) (lf 119311307415701)) (node (lf 3408207) (lf 999917878491414608) (lf 3408207) (lf 3408207))) (node (node (lf 10805715087) (lf 94564711514156) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 127558584074300) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832845004) (lf 828744798969462806) (lf 14832845004) (lf 14832845004)) (lf 3473789)) (node (node (lf 12416458905) (lf 918833286473154612) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 7674638245168773726220) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 120957016981536) (lf 15906480301) (lf 15906480301)) (lf 102263507681338)) (node (node (lf 774711505958748292) (lf 963882478765523020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306155323533) (lf 6936723447322287325198) (lf 130306155323533) (lf 130306155323533)) (node (lf 3416479) (lf 990906279042613296) (lf 3416479) (lf 3416479)) (lf 95665833492508))) (node (node (node (lf 7379454317793767374980) (lf 918821191845249054) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1022418280415428628) (lf 97318524477583) (lf 97318524477583)) (node (lf 1540279456911474710) (lf 990895282047123476) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 3359067)) (node (node (lf 12013707411) (lf 1035922480617537580) (lf 12013707411) (lf 12013707411)) (node (lf 466997) (lf 120960775381080) (lf 466997) (lf 466997)) (node (lf 1859747) (lf 127553415659542) (lf 1859747) (lf 1859747)) (lf 9060483100)) (node (node (lf 981886983952547978) (lf 981883681524891700) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 118210990497987) (lf 120955674804236) (lf 118210990497987) (lf 118210990497987)) (node (lf 958515) (lf 127558114082848) (lf 958515) (lf 958515)) (lf 116557293027412)) (node (node (lf 3288670245) (lf 117656066375758) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412365) (lf 999900281875922958) (lf 53331750412365) (lf 53331750412365)) (node (lf 3293455) (lf 990899682509619256) (lf 3293455) (lf 3293455)) (lf 102261024309276)))) (node (node (node (node (lf 1204363) (lf 116554675683356) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1035944469373681748) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 127558248153102) (lf 6107619411) (lf 6107619411)) (node (lf 3457327) (lf 1044949475376365628) (lf 3457327) (lf 3457327))) (node (node (lf 774698310208405636) (lf 981871588507598878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 434227) (lf 1022435873407041568) (lf 434227) (lf 434227)) (node (lf 53332287348821) (lf 127558248202260) (lf 53332287348821) (lf 53332287348821)) (lf 3457383)) (node (node (lf 5838725143) (lf 95664223141934) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860061) (lf 6124985642184786214924) (lf 68723570860061) (lf 68723570860061)) (node (lf 893003) (lf 6789149504627947126816) (lf 893003) (lf 893003)) (lf 918828890909671468)) (node (node (lf 14966579343) (lf 954865382027067450) (lf 14966579343) (lf 14966579343)) (node (lf 15638012101) (lf 7674512145478718750734) (lf 15638012101) (lf 15638012101)) (node (lf 8389566565) (lf 999895885439959078) (lf 8389566565) (lf 8389566565)) (lf 126452763689062))) (node (node (node (lf 188423) (lf 126450683117596) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 1035947769384976474) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308436063486623812) (lf 990879888884105236) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3277119) (lf 15571075134) (lf 3277119) (lf 3277119))) (node (node (lf 1187857) (lf 8043591158634331406380) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 936845486160740400) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558312547387064394) (lf 6936723451720333836310) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3375481)) (node (node (lf 3825410069) (lf 95664223289390) (lf 3825410069) (lf 3825410069)) (node (lf 1548449) (lf 7674566187574735667212) (lf 1548449) (lf 1548449)) (node (lf 1071986468854513834) (lf 7969822190140798730272) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 98964972617780)) (node (node (lf 11476967587) (lf 963882476215320652) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 6125039686479826386958) (lf 1679437) (lf 1679437)) (node (lf 1007707) (lf 990910676418101286) (lf 1007707) (lf 1007707)) (lf 981879282806915100))) (node (node (node (lf 1384583) (lf 810734800788160542) (lf 1384583) (lf 1384583)) (node (lf 8707709974640019669132) (lf 127558583681036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206549) (lf 6936768486617095995412) (lf 134705007206549) (lf 134705007206549)) (node (lf 3244369) (lf 127558248693840) (lf 3244369) (lf 3244369))) (node (node (lf 11879456909) (lf 954857685714108460) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 14764761150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038111) (lf 999900282412793878) (lf 14967038111) (lf 14967038111)) (lf 86870344319004)) (node (node (lf 12550660243) (lf 98962758025268) (lf 12550660243) (lf 12550660243)) (node (lf 112713432342723) (lf 7674674273965792755724) (lf 112713432342723) (lf 112713432342723)) (node (lf 909391) (lf 1044942876427452448) (lf 909391) (lf 909391)) (lf 117656670355534)) (node (node (lf 1368103) (lf 112158508318796) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 7969741115451901263886) (lf 130306960629901) (lf 130306960629901)) (node (lf 3211529) (lf 122060556075056) (lf 3211529) (lf 3211529)) (lf 954862082686615580))) (node (node (node (lf 1155211) (lf 963857187447881758) (lf 1155211) (lf 1155211)) (node (lf 792729753094504590) (lf 124809334915092) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122610110881991) (lf 936830091722735636) (lf 122610110881991) (lf 122610110881991)) (lf 3490139)) (node (node (lf 14161207443) (lf 8043591159733843034158) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 127558584303704) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 990906277297782806) (lf 1892455) (lf 1892455)) (lf 9060712476)) (node (node (lf 33537050976269) (lf 1035926877187604532) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 1044942875085275148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023669) (lf 1044931881579446308) (lf 2023669) (lf 2023669)) (lf 117656670437462)) (node (node (lf 11879653543) (lf 119855089664078) (lf 11879653543) (lf 11879653543)) (node (lf 5436465169) (lf 990895281644470286) (lf 5436465169) (lf 5436465169)) (node (lf 3293461) (lf 990906279579484216) (lf 3293461) (lf 3293461)) (lf 112155421147164))))) (node (node (node (node (node (lf 155659) (lf 112156897542172) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 126452159529038) (lf 15637749925) (lf 15637749925)) (node (lf 6510223377) (lf 120955809021966) (lf 6510223377) (lf 6510223377)) (node (lf 3244321) (lf 1044953873154506808) (lf 3244321) (lf 3244321))) (node (node (lf 13624270987) (lf 86869740732446) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1022431474689376278) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 7674728321559367811092) (lf 122609976631447) (lf 122609976631447)) (lf 3440993)) (node (node (lf 46732801187861) (lf 8486340039101441851438) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104750433446281258) (lf 6124958620587021942796) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9076870068535266394310) (lf 122060555862038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 86870344712222)) (node (node (lf 34636696838159) (lf 7822338323837052616762) (lf 34636696838159) (lf 34636696838159)) (node (lf 5436416071) (lf 1044949472155140108) (lf 5436416071) (lf 5436416071)) (node (lf 2023635) (lf 990895283120865316) (lf 2023635) (lf 2023635)) (lf 119853210615813))) (node (node (node (lf 1597603) (lf 117654187327516) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 981902374833176662) (lf 12550758563) (lf 12550758563)) (node (lf 14295916691) (lf 990874391325884436) (lf 14295916691) (lf 14295916691)) (node (lf 3424565) (lf 127558248529980) (lf 3424565) (lf 3424565))) (node (node (lf 43433863667727) (lf 1035914784036143134) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550840499) (lf 1022420480512458788) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 720658407912374294) (lf 6510288981) (lf 6510288981)) (lf 3285391)) (node (node (lf 711652314142883974) (lf 954858785225736238) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685107381) (lf 1044916486805815308) (lf 12685107381) (lf 12685107381)) (node (lf 109412288176133264657432618) (lf 6789194540624220913696) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 94566926286892)) (node (node (lf 53328528777241) (lf 963872581550260282) (lf 53328528777241) (lf 53328528777241)) (node (lf 5302231115) (lf 6124994650483552600078) (lf 5302231115) (lf 5302231115)) (node (lf 7852433461) (lf 1044936279760240678) (lf 7852433461) (lf 7852433461)) (lf 963857187447488540))) (node (node (node (lf 1368199) (lf 774706003769131038) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1022395190134030348) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785989) (lf 6936714443421567451156) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227973) (lf 127558114377796) (lf 3227973) (lf 3227973))) (node (node (lf 2214731789) (lf 837764097012875308) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 127558583975984) (lf 103915996995749) (lf 103915996995749)) (node (lf 14967087323) (lf 999890386807996438) (lf 14967087323) (lf 14967087323)) (lf 3539321)) (node (node (lf 10268893333) (lf 837768491972378676) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 7231862344203410636812) (lf 1597507) (lf 1597507)) (node (lf 892973) (lf 990895282852429856) (lf 892973) (lf 892973)) (lf 98962489376775)) (node (node (lf 1351717) (lf 7896161338824648720460) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 7969714093854136991758) (lf 121509793849541) (lf 121509793849541)) (node (lf 1711436586065690684) (lf 828759092620623920) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 95662746484764))) (node (node (node (lf 1646725) (lf 8043618172535514284062) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 124804099719182) (lf 26941189316623) (lf 26941189316623)) (node (lf 9002984002601856041108) (lf 1044931880505704468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359063)) (node (node (lf 7674638256168252850316) (lf 963864886579478572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228325399) (lf 127558584156230) (lf 4228325399) (lf 4228325399)) (node (lf 193520556703776) (lf 990895282181341206) (lf 193520556703776) (lf 193520556703776)) (lf 98964972404764)) (node (node (lf 14698373267) (lf 954862083492184116) (lf 14698373267) (lf 14698373267)) (node (lf 954873085387358340) (lf 7674692288364302270476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958119) (lf 990906277968871456) (lf 1958119) (lf 1958119)) (lf 8926298190)) (node (node (lf 1035920284480454790) (lf 116554944118862) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 6936768483318561112078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3195149) (lf 990895284463042616) (lf 3195149) (lf 3195149)) (lf 1035926877187244060)))) (node (node (node (node (lf 1138821) (lf 119852807864348) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123428) (lf 963886876812034132) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912656949392) (lf 1044943974731137038) (lf 114912656949392) (lf 114912656949392)) (node (lf 3309861) (lf 120958896029756) (lf 3309861) (lf 3309861))) (node (node (lf 42334217805837) (lf 954849989132714014) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 1022407286104293408) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571270) (lf 990906277163565076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375461)) (node (node (lf 83418980840616371656237060) (lf 7896125293534955274286) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103366643826858) (lf 7674485122781442850828) (lf 103366643826858) (lf 103366643826858)) (node (lf 15638249640) (lf 6789140497428692369440) (lf 15638249640) (lf 15638249640)) (lf 86870344892446)) (node (node (lf 10805829775) (lf 918836586887086138) (lf 10805829775) (lf 10805829775)) (node (lf 5973352521) (lf 127558113918988) (lf 5973352521) (lf 5973352521)) (node (lf 1728691) (lf 990906278237306916) (lf 1728691) (lf 1728691)) (lf 8926298208))) (node (node (node (lf 303109) (lf 119853210615836) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 1035945568885309526) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569923) (lf 6125039689778361270292) (lf 14698569923) (lf 14698569923)) (node (lf 3359035) (lf 122059749982270) (lf 3359035) (lf 3359035))) (node (node (lf 81605370723245044590043142) (lf 7822203208151649861676) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550824083) (lf 127558583877668) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 990879889018322966) (lf 119311441764505) (lf 119311441764505)) (lf 3457393)) (node (node (lf 963857191810515078) (lf 963865984212058158) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228341807) (lf 990874390789013516) (lf 4228341807) (lf 4228341807)) (node (lf 1941675) (lf 7969786161343779700768) (lf 1941675) (lf 1941675)) (lf 95666437734446)) (node (node (lf 10625756950164750401552) (lf 981886981670387770) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5302214667) (lf 675618013592076302) (lf 5302214667) (lf 5302214667)) (node (lf 2023639) (lf 120957419634726) (lf 2023639) (lf 2023639)) (lf 1035914782559158300))) (node (node (node (lf 598033) (lf 6862972508620426952734) (lf 598033) (lf 598033)) (node (lf 130304812884133) (lf 1022408384273760268) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007239381) (lf 1044925283435839508) (lf 134705007239381) (lf 134705007239381)) (node (lf 3342663) (lf 1044953874094030918) (lf 3342663) (lf 3342663))) (node (node (lf 5436088337) (lf 954857684640317484) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 120958627897400) (lf 103916265447573) (lf 103916265447573)) (node (lf 999920078253867210) (lf 7674638250666331865110) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391869)) (node (node (lf 10805780629) (lf 837768495059386420) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 1044925282898968588) (lf 13624729795) (lf 13624729795)) (node (lf 8389501005) (lf 891800691847708704) (lf 8389501005) (lf 8389501005)) (lf 98964972994612)) (node (node (lf 99517413499043) (lf 954875279510765644) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323589) (lf 7674584203072756809742) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958111) (lf 120958090723376) (lf 1958111) (lf 1958111)) (lf 95663954444316))) (node (node (node (lf 1384601) (lf 918821190637289502) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 127558583697422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587207) (lf 999900282278576148) (lf 48934106587207) (lf 48934106587207)) (lf 3490135)) (node (node (lf 5570207763) (lf 1035922479141093420) (lf 5570207763) (lf 5570207763)) (node (lf 1396149972701069334) (lf 127557308276816) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 811075) (lf 972859988790198294) (lf 811075) (lf 811075)) (lf 117656804573212)) (node (node (lf 119859250970770) (lf 8486466143189543338036) (lf 119859250970770) (lf 119859250970770)) (node (lf 56630687948871) (lf 882782497342472204) (lf 56630687948871) (lf 56630687948871)) (node (lf 202317522370608) (lf 999917875270189088) (lf 202317522370608) (lf 202317522370608)) (lf 981901275925528660)) (node (node (lf 2751782949) (lf 117654187327566) (lf 2751782949) (lf 2751782949)) (node (lf 12322920481182758551566) (lf 999895883829346318) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 3211535) (lf 120958627594296) (lf 3211535) (lf 3211535)) (lf 954865381221548060)))) (node (node (node (node (lf 1138823) (lf 8322138140) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 116554944217172) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 999917874062229518) (lf 1728595) (lf 1728595)) (node (lf 3522861) (lf 1044943977818144828) (lf 3522861) (lf 3522861))) (node (node (lf 81000834017453136398098436) (lf 8486466131094915432478) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686289) (lf 124805307678752) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 999917874464882708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359079)) (node (node (lf 954862087049461892) (lf 963865983540903982) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723570860085) (lf 1044913188270882828) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638003880) (lf 999889287967440928) (lf 15638003880) (lf 15638003880)) (lf 86870479306782)) (node (node (lf 122606352326799) (lf 102261292908602) (lf 122606352326799) (lf 122606352326799)) (node (lf 15638012103) (lf 6493920524759159963662) (lf 15638012103) (lf 15638012103)) (node (lf 958565) (lf 127558248333348) (lf 958565) (lf 958565)) (lf 8322285575))) (node (node (node (lf 1351813) (lf 6711672860) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 1035947767908532314) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972369477) (lf 720657308400746516) (lf 48933972369477) (lf 48933972369477)) (node (lf 3506491) (lf 127557845057598) (lf 3506491) (lf 3506491))) (node (node (lf 783705509597364358) (lf 6862999537914772619308) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 124809335062566) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311374549144) (lf 6936714444521079078934) (lf 119311374549144) (lf 119311374549144)) (lf 3424627)) (node (node (lf 3825410071) (lf 981880382990008366) (lf 3825410071) (lf 3825410071)) (node (lf 1432179320012783646) (lf 6125039685380314759180) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1859787) (lf 6936804522011184791584) (lf 1859787) (lf 1859787)) (lf 95666437914670)) (node (node (lf 1335331) (lf 102262903701562) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 990874390923231246) (lf 14698504387) (lf 14698504387)) (node (lf 206715971371064) (lf 990906278371524646) (lf 206715971371064) (lf 206715971371064)) (lf 837764092583575580))) (node (node (node (lf 79791760605869320014184452) (lf 8486285987109820284958) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 1022431474018287628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134704738771093) (lf 990883187419037716) (lf 134704738771093) (lf 134704738771093)) (node (lf 3440975) (lf 1044953874765119568) (lf 3440975) (lf 3440975))) (node (node (lf 11879456911) (lf 94566322126892) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 124807857881150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832795852) (lf 7674674279463350894614) (lf 14832795852) (lf 14832795852)) (lf 3506557)) (node (node (lf 14563942553) (lf 954862082686828596) (lf 14563942553) (lf 14563942553)) (node (lf 55531042054213) (lf 7969786150348663422988) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906472108) (lf 122056528609312) (lf 15906472108) (lf 15906472108)) (lf 102263507877946)) (node (node (lf 810740302977712260) (lf 981896877275037772) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306960629957) (lf 747675607630135310) (lf 130306960629957) (lf 130306960629957)) (node (lf 3514795) (lf 999913478297354288) (lf 3514795) (lf 3514795)) (lf 837768490630152220))) (node (node (node (lf 1138699) (lf 918821192113684510) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 1022420479438716948) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 999902481301864468) (lf 122610110882003) (lf 122610110882003)) (lf 3391835)) (node (node (lf 14161191059) (lf 6862999539014284247086) (lf 14161191059) (lf 14161191059)) (node (lf 466969) (lf 124809335472216) (lf 466969) (lf 466969)) (node (lf 13134604257418382426180) (lf 7674737329858134196246) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 9060515868)) (node (node (lf 18143888187405) (lf 8486484157588052852788) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044291) (lf 122055186432012) (lf 127008023044291) (lf 127008023044291)) (node (lf 811091) (lf 127558248300576) (lf 811091) (lf 811091)) (lf 116557158842452)) (node (node (lf 3825541157) (lf 119853210615886) (lf 3825541157) (lf 3825541157)) (node (lf 5436465229) (lf 1044936278149627918) (lf 5436465229) (lf 5436465229)) (node (lf 3178773) (lf 999906881764360248) (lf 3178773) (lf 3178773)) (lf 102261292744732)))) (node (node (node (node (lf 1335435) (lf 116554944118812) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 116556554862676) (lf 11611234443) (lf 11611234443)) (node (lf 5839151171) (lf 5903633724897170210836) (lf 5839151171) (lf 5839151171)) (node (lf 3506479) (lf 990910677894496316) (lf 3506479) (lf 3506479))) (node (node (lf 918813498284261508) (lf 86868130267166) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 124809335013408) (lf 3959857203) (lf 3959857203)) (node (lf 5973401685) (lf 6051252714582900473878) (lf 5973401685) (lf 5973401685)) (lf 3539303)) (node (node (lf 84023517438318590189256710) (lf 1035923578652573742) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661785629) (lf 7231790286609372577804) (lf 33538661785629) (lf 33538661785629)) (node (lf 892971) (lf 747685503234785312) (lf 892971) (lf 892971)) (lf 94566926106668)) (node (node (lf 999887088878010510) (lf 954865382295502906) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14564335817) (lf 7969660050658608447502) (lf 14564335817) (lf 14564335817)) (node (lf 8389566549) (lf 1044931881713664038) (lf 8389566549) (lf 8389566549)) (lf 783713199668314140))) (node (node (node (lf 319495) (lf 8322318364) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 126450683117664) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623764) (lf 999887088138846228) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3309887) (lf 7674737355146901635140) (lf 3309887) (lf 3309887))) (node (node (lf 1140973581) (lf 810742497369554988) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 1022431476434206768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 190223699632210) (lf 747680005676646422) (lf 190223699632210) (lf 190223699632210)) (lf 3408249)) (node (node (lf 5972893717) (lf 1035923578652721198) (lf 5972893717) (lf 5972893717)) (node (lf 1515697) (lf 990879888347234316) (lf 1515697) (lf 1515697)) (node (lf 1941613) (lf 990893083829141536) (lf 1941613) (lf 1941613)) (lf 954862085975212084)) (node (node (lf 12013838499) (lf 981896874993238092) (lf 12013838499) (lf 12013838499)) (node (lf 12249124497688531386380) (lf 6493974567954688507918) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007675) (lf 999917875672842278) (lf 1007675) (lf 1007675)) (lf 94564442800156))) (node (node (node (lf 1646727) (lf 810734802667208734) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488437388) (lf 1022405085873045518) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134704470204565) (lf 792714902438805524) (lf 134704470204565) (lf 134704470204565)) (node (lf 3342673) (lf 122060556402776) (lf 3342673) (lf 3342673))) (node (node (lf 14026940557) (lf 954857687324721196) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 15570067518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610177982622) (lf 1044936278686498838) (lf 122610177982622) (lf 122610177982622)) (lf 94566925828124)) (node (node (lf 14698143891) (lf 1035926877187457076) (lf 14698143891) (lf 14698143891)) (node (lf 117111747289283) (lf 7969822179145682452492) (lf 117111747289283) (lf 117111747289283)) (node (lf 909359) (lf 7674737335355692335136) (lf 909359) (lf 909359)) (lf 117656804573262)) (node (node (lf 6912598055) (lf 112158508351564) (lf 6912598055) (lf 6912598055)) (node (lf 8707854109071898132676) (lf 990883187016384526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3227913) (lf 127558114213936) (lf 3227913) (lf 3227913)) (lf 963869282075574300))) (node (node (node (lf 11476770955) (lf 981871586225799198) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866342) (lf 127558583746580) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135804653084887) (lf 972858889278570516) (lf 135804653084887) (lf 135804653084887)) (lf 3539291)) (node (node (lf 1466515) (lf 810743596881182766) (lf 1466515) (lf 1466515)) (node (lf 101716906541208) (lf 15235530972) (lf 101716906541208) (lf 101716906541208)) (node (lf 1612349146651181126) (lf 999913476552523798) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 774706000279355399)) (node (node (lf 1302559) (lf 98964368785460) (lf 1302559) (lf 1302559)) (node (lf 1035945575462789254) (lf 999907978323214348) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2007267) (lf 7674674287159932289060) (lf 2007267) (lf 2007267)) (lf 117656804655190)) (node (node (lf 12416524455) (lf 6711672910) (lf 12416524455) (lf 12416524455)) (node (lf 5436448841) (lf 999902480899211278) (lf 5436448841) (lf 5436448841)) (node (lf 3211543) (lf 999913478834225208) (lf 3211543) (lf 3211543)) (lf 954875276826345500))))) (node (node (node (node (node (lf 286731) (lf 112158508154908) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 8043744303011894837332) (lf 12416589993) (lf 12416589993)) (node (lf 101553310987325458780586000) (lf 122055320649742) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277089) (lf 127558114279480) (lf 3277089) (lf 3277089))) (node (node (lf 1400971) (lf 7896161313535881281566) (lf 1400971) (lf 1400971)) (node (lf 3288719405) (lf 124809334931478) (lf 3288719405) (lf 3288719405)) (node (lf 118211661586583) (lf 1044942875622146068) (lf 118211661586583) (lf 118211661586583)) (lf 3473761)) (node (node (lf 83417800140907063963435012) (lf 837765196524503086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909034) (lf 6493893502061884063756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266394278) (lf 127558114000918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 954849991347306526)) (node (node (lf 1288063580436160526) (lf 7896125300132025040954) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 5973286983) (lf 990910674673270796) (lf 5973286983) (lf 5973286983)) (node (lf 2023603) (lf 1044938478649311268) (lf 2023603) (lf 2023603)) (lf 119855693693018))) (node (node (node (lf 7158066364012550996100) (lf 117654455762972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 117654455844950) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 999881590580625428) (lf 14698602707) (lf 14698602707)) (node (lf 3522869) (lf 122059078811710) (lf 3522869) (lf 3522869))) (node (node (lf 81604190059559036492267526) (lf 6641611587432091074604) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170915) (lf 936838889090973732) (lf 12148170915) (lf 12148170915)) (node (lf 6510288969) (lf 7305631311597431685142) (lf 6510288969) (lf 6510288969)) (lf 3375473)) (node (node (lf 7895918115861830975622) (lf 8486457132691753697326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107373) (lf 5903633720499123699724) (lf 12685107373) (lf 12685107373)) (node (lf 1958125) (lf 792721499508572192) (lf 1958125) (lf 1958125)) (lf 94566926483500)) (node (node (lf 10625473221738958618640) (lf 8486466146488078221370) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6107537483) (lf 6493929531958414721038) (lf 6107537483) (lf 6107537483)) (node (lf 16443416757) (lf 846767993571999782) (lf 16443416757) (lf 16443416757)) (lf 981871586225405980))) (node (node (node (lf 1630343) (lf 8486276979910565527582) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 1022399588180606988) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330785941) (lf 7231862348601457147924) (lf 121510330785941) (lf 121510330785941)) (node (lf 3260741) (lf 999913479773749318) (lf 3260741) (lf 3260741))) (node (node (lf 3288473613) (lf 7896125292435443646508) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 1022420481854636088) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832853195) (lf 6789194535126662774806) (lf 14832853195) (lf 14832853195)) (lf 3187075)) (node (node (lf 10805780631) (lf 7822257255745224917044) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 7305649320498383061004) (lf 4765294659) (lf 4765294659)) (node (lf 8389501029) (lf 999902482107170848) (lf 8389501029) (lf 8389501029)) (lf 98965106982964)) (node (node (lf 55528894341157) (lf 8043735291414593568844) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 990879888481452046) (lf 112713566560397) (lf 112713566560397)) (node (lf 14020088513050675347516) (lf 1044936280431329328) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 954858784151683100))) (node (node (node (lf 1253521) (lf 837756398552432670) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 1022425976594284558) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002017000365523092) (lf 7674674278363839266836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408215)) (node (node (lf 1204243) (lf 981879283209945132) (lf 1204243) (lf 1204243)) (node (lf 3825524759) (lf 120960238510160) (lf 3825524759) (lf 3825524759)) (node (lf 1585320401054597152) (lf 999902481436082198) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 98965106622492)) (node (node (lf 14698373259) (lf 8486457135990288580660) (lf 14698373259) (lf 14698373259)) (node (lf 954875284410613892) (lf 990895281510252556) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911023) (lf 999913477223612448) (lf 16040911023) (lf 16040911023)) (lf 8926494798)) (node (node (lf 1035923583082487942) (lf 1035944469373550670) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854109071898083468) (lf 792711603903922190) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3260685) (lf 999902483717783608) (lf 3260685) (lf 3260685)) (lf 98964368424988)))) (node (node (node (node (lf 1204357) (lf 6443089948) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 981901273442500692) (lf 1400875) (lf 1400875)) (node (lf 14027423888) (lf 7969930266636251168782) (lf 14027423888) (lf 14027423888)) (node (lf 3440941) (lf 122058407657532) (lf 3440941) (lf 3440941))) (node (node (lf 80999653353768227677749252) (lf 8486457123895660675102) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702697) (lf 1022408385615937568) (lf 11879702697) (lf 11879702697)) (node (lf 8191327264458147414166) (lf 999913476418306068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391845)) (node (node (lf 117110136283283) (lf 918829987938271278) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 7969633027961332547596) (lf 1548349) (lf 1548349)) (node (lf 128108541313192) (lf 6936714450018637217824) (lf 128108541313192) (lf 128108541313192)) (lf 86868129726471)) (node (node (lf 14966595743) (lf 954865381221711930) (lf 14966595743) (lf 14966595743)) (node (lf 13490512069) (lf 127558248136716) (lf 13490512069) (lf 13490512069)) (node (lf 1108019663920054450) (lf 1044949473765752868) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 6711672839))) (node (node (node (lf 565253) (lf 119853479051292) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 117656066490454) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 6493974571253223391252) (lf 14698569875) (lf 14698569875)) (node (lf 3391803) (lf 127557308121150) (lf 3391803) (lf 3391803))) (node (node (lf 96216999387275) (lf 7895990184446622285868) (lf 96216999387275) (lf 96216999387275)) (node (lf 837768498751226002) (lf 1022425978204897318) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311374647496) (lf 999887088273063958) (lf 119311374647496) (lf 119311374647496)) (lf 3482023)) (node (node (lf 1253401) (lf 8486466139891008454702) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 999881590043754508) (lf 4228341791) (lf 4228341791)) (node (lf 1958115) (lf 990888685782564896) (lf 1958115) (lf 1958115)) (lf 95663954444293)) (node (node (lf 10805829785) (lf 1035930175722487866) (lf 10805829785) (lf 10805829785)) (node (lf 13758980291) (lf 7305586271203111387150) (lf 13758980291) (lf 13758980291)) (node (lf 16577781975) (lf 122056931262502) (lf 16577781975) (lf 16577781975)) (lf 86869740339228))) (node (node (node (lf 335897) (lf 783713201815928862) (lf 335897) (lf 335897)) (node (lf 130303739076749) (lf 1022413881831981068) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 6494001592850987663380) (lf 121510599237781) (lf 121510599237781)) (node (lf 3490125) (lf 127558114394182) (lf 3490125) (lf 3490125))) (node (node (lf 5436219409) (lf 963864884029276204) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 124809335210040) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733455565) (lf 999895884366217238) (lf 121510733455565) (lf 121510733455565)) (lf 3416479)) (node (node (lf 12416393365) (lf 918833285265195060) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 747674508118507532) (lf 14161600707) (lf 14161600707)) (node (lf 8389500973) (lf 936836688792502304) (lf 8389500973) (lf 8389500973)) (lf 954865384510095418)) (node (node (lf 99517413531813) (lf 8043744298613848326220) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960662733) (lf 1044925283033186318) (lf 130306960662733) (lf 130306960662733)) (node (lf 16510730462) (lf 122057602351152) (lf 16510730462) (lf 16510730462)) (lf 95664222879772))) (node (node (node (lf 1646745) (lf 7822338308443889827870) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 1022405086275698708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106488855) (lf 1044936278552281108) (lf 48934106488855) (lf 48934106488855)) (lf 3227993)) (node (node (lf 10134659219) (lf 94566322274348) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 127558584238160) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 120956345892886) (lf 1892579) (lf 1892579)) (lf 6442680325)) (node (node (lf 119859250970762) (lf 963869284625989684) (lf 119859250970762) (lf 119859250970762)) (node (lf 98530627489893313900199942) (lf 936825693676224524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657385143260282928) (lf 1044953871543894048) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 116557158809684)) (node (node (lf 3288670247) (lf 117654455763022) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758518798) (lf 1044931880103051278) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 3244303) (lf 122058139222072) (lf 3244303) (lf 3244303)) (lf 963872580610506780)))) (node (node (node (node (lf 1204359) (lf 963886874261880860) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1035944469373648980) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 122060555796494) (lf 5839167571) (lf 5839167571)) (node (lf 3359023) (lf 990906279847919676) (lf 3359023) (lf 3359023))) (node (node (lf 112711552835723) (lf 963857189998084126) (lf 112711552835723) (lf 112711552835723)) (node (lf 797232803100295312) (lf 1022425977802244128) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798001593970114710) (lf 122060555845652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408231)) (node (node (lf 954862087250813060) (lf 981880382318821422) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064438813) (lf 5903624713299868942348) (lf 33539064438813) (lf 33539064438813)) (node (lf 909421) (lf 1044925284241145888) (lf 909421) (lf 909421)) (lf 783720902088310828)) (node (node (lf 10671546511) (lf 1035930175722340410) (lf 10671546511) (lf 10671546511)) (node (lf 14027399365) (lf 6789068429939049660430) (lf 14027399365) (lf 14027399365)) (node (lf 958549) (lf 6936768496512700645414) (lf 958549) (lf 958549)) (lf 126452763508836))) (node (node (node (lf 1613957) (lf 126450683084828) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 119855089713242) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 7674566191972782178324) (lf 48933972369429) (lf 48933972369429)) (node (lf 3522875) (lf 14899970110) (lf 3522875) (lf 3522875))) (node (node (lf 783713206245908614) (lf 810742496161595436) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 33538930286613) (lf 127558583894054) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311240331416) (lf 990882088041611286) (lf 119311240331416) (lf 119311240331416)) (lf 3506547)) (node (node (lf 5972893719) (lf 8486484154289517969454) (lf 5972893719) (lf 5972893719)) (node (lf 1548473) (lf 6493974566855176880140) (lf 1548473) (lf 1548473)) (node (lf 1859755) (lf 828750296527601696) (lf 1859755) (lf 1859755)) (lf 1035923580733145134)) (node (node (lf 2617548835) (lf 1035930177198932026) (lf 2617548835) (lf 2617548835)) (node (lf 14698504331) (lf 999881590177972238) (lf 14698504331) (lf 14698504331)) (node (lf 206715971371064) (lf 999913477626265638) (lf 206715971371064) (lf 206715971371064)) (lf 94563234840604))) (node (node (node (lf 1187975) (lf 783713204902936606) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 124809334849548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134705007206597) (lf 1044926382947483668) (lf 134705007206597) (lf 134705007206597)) (node (lf 3457359) (lf 122060556337232) (lf 3457359) (lf 3457359))) (node (node (lf 14026940559) (lf 8043735273822407524396) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 124808529051710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070935) (lf 7969822184643240591382) (lf 14967070935) (lf 14967070935)) (lf 3539325)) (node (node (lf 14564139161) (lf 963869282075787316) (lf 14564139161) (lf 14564139161)) (node (lf 55531042086981) (lf 990888684440387596) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 127554086748192) (lf 1957999) (lf 1957999)) (lf 112159112298572)) (node (node (lf 810742502000967812) (lf 112156897706060) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793800333) (lf 7305658328797149446158) (lf 121509793800333) (lf 121509793800333)) (node (lf 3383707) (lf 990910677089189936) (lf 3383707) (lf 3383707)) (lf 918833285130780700))) (node (node (node (lf 1006739467) (lf 918821193724297246) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 1022425976996937748) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 1044938477575569428) (lf 119311441748167) (lf 119311441748167)) (lf 3440987)) (node (node (lf 1237139) (lf 810743595673223214) (lf 1237139) (lf 1237139)) (node (lf 3825639449) (lf 122060287008856) (lf 3825639449) (lf 3825639449)) (node (lf 13134604257418382426148) (lf 7969885235038023893014) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 126452897726492)) (node (node (lf 33537319477269) (lf 981883683135504436) (lf 33537319477269) (lf 33537319477269)) (node (lf 963880284776317062) (lf 127552744570892) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 679987) (lf 6789194542823244169252) (lf 679987) (lf 679987)) (lf 1035944471454072916)) (node (node (lf 3825606697) (lf 119853479051342) (lf 3825606697) (lf 3825606697)) (node (lf 5436465225) (lf 846754799432466446) (lf 5436465225) (lf 5436465225)) (node (lf 3195157) (lf 1044942878038065208) (lf 3195157) (lf 3195157)) (lf 1035930175722176540)))) (node (node (node (node (lf 1597579) (lf 1035944469373550620) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 1035944470850093140) (lf 11745452195) (lf 11745452195)) (node (lf 14430150867) (lf 6789077440436839301140) (lf 14430150867) (lf 14430150867)) (node (lf 3211569) (lf 999917877149237308) (lf 3211569) (lf 3211569))) (node (node (lf 918828891447050372) (lf 1035914782559698974) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 483379) (lf 124809469231136) (lf 483379) (lf 483379)) (node (lf 6510288983) (lf 6125039690877872898070) (lf 6510288983) (lf 6510288983)) (lf 3359083)) (node (node (lf 118207768879251) (lf 95665833754670) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570810925) (lf 7674512144379207122956) (lf 68723570810925) (lf 68723570810925)) (node (lf 811083) (lf 7969741125347505913888) (lf 811083) (lf 811083)) (lf 954857687928700972)) (node (node (lf 1318945) (lf 954865383906115642) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 990873291411587086) (lf 15638077641) (lf 15638077641)) (node (lf 8389566517) (lf 6936804525309719674918) (lf 8389566517) (lf 8389566517)) (lf 837756396002066460))) (node (node (node (lf 581639) (lf 126452159528988) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 8322318432) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237843) (lf 1044923084412551188) (lf 121510599237843) (lf 121510599237843)) (node (lf 3350935) (lf 1044943978355015748) (lf 3350935) (lf 3350935))) (node (node (lf 2214731791) (lf 810742499248603180) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 936845487771353136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 190223699632202) (lf 7305658333195195957270) (lf 190223699632202) (lf 190223699632202)) (lf 3424633)) (node (node (lf 3825475609) (lf 95665833902126) (lf 3825475609) (lf 3825475609)) (node (lf 1515681) (lf 999887087601975308) (lf 1515681) (lf 1515681)) (node (lf 893029) (lf 999900283083882528) (lf 893029) (lf 893029)) (lf 963869285229969460)) (node (node (lf 11476983971) (lf 112156629123148) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 6789122473134578204686) (lf 114912724082885) (lf 114912724082885)) (node (lf 1711436586065756268) (lf 1044953871946547238) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 94566321848348))) (node (node (node (lf 1187973) (lf 7527109338470707314718) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 1022408384407977998) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 7674638249566820237332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3424597) (lf 127558114541656) (lf 3424597) (lf 3424597))) (node (node (lf 11879587985) (lf 963864884700430380) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 15571116094) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287299617) (lf 846759197478977558) (lf 53332287299617) (lf 53332287299617)) (lf 94567060045852)) (node (node (lf 12550660235) (lf 98964368638004) (lf 12550660235) (lf 12550660235)) (node (lf 117111747322053) (lf 990893082486964236) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927759) (lf 990900780410650656) (lf 7449927759) (lf 7449927759)) (lf 8926265422)) (node (node (lf 96218610196643) (lf 963886874261880910) (lf 96218610196643) (lf 96218610196643)) (node (lf 8117504253868195217548) (lf 999890386271125518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3260681) (lf 127558248431664) (lf 3260681) (lf 3260681)) (lf 981883680853491740))) (node (node (node (lf 13624254603) (lf 86867861684254) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082866318) (lf 1022405086409916438) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122610110881943) (lf 120956211675156) (lf 122610110881943) (lf 122610110881943)) (lf 3318163)) (node (node (lf 1728659) (lf 810743598760230958) (lf 1728659) (lf 1728659)) (node (lf 1531963) (lf 15571116252) (lf 1531963) (lf 1531963)) (node (lf 1612349146651181094) (lf 1044949472826228758) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 810734803271188510)) (node (node (lf 18144022421519) (lf 98964368818228) (lf 18144022421519) (lf 18144022421519)) (node (lf 1035945575395639430) (lf 1044943974596919308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007251) (lf 990893084097576996) (lf 2007251) (lf 2007251)) (lf 117656670470230)) (node (node (lf 15637749927) (lf 126450683084878) (lf 15637749927) (lf 15637749927)) (node (lf 6510223437) (lf 1044938477172916238) (lf 6510223437) (lf 6510223437)) (node (lf 3408159) (lf 1044949475107930168) (lf 3408159) (lf 3408159)) (lf 963882476215304220))))))
set_option maxRecDepth 524288 in
private def p25776 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ae320862a8c4f190431346158c821852336c68b0cd9198e34586628a4b1abc29246918d5e1ab233fc6c10d7d189636086248cbf1b0432f46498d821a4231fc63f0c91197631f865c8c9b18fc326463d8cfe18f2311c67f0c45183633f860c8c871b24321400b8d8e002a2bcc6b70af1178e358857880ab178c02a45e18bc201522edc5db00a917662ec80549e53156427fc4eb09fd19d6367867509810c062de8300860f16f418343038b7a0c0a182c5bd060917162dc85c4897f16ec25f44bd8b7612f2260c5bb098113de27484f6992f13c464b4efd80863bf2773c0411dcd3b1e0228ec69d6307e47584eb3808a3aca757c0471d5d32f60218cbc9d4b07e47524e9980663a6274dc0331d353a1e1058e869e4301ec74641e1808a07820f1c04503c5079602281e483d301140f4437b808e0dea1bfc04706fd0de6023837886ef011c1bb437d808e0df20f3c04503cd074e01a81d2813f00c404f409d806202720e1c4f303850d462788350822b00cc08a41138066044a088c033022102d602080b48173010405c450989de1422093c043024d04a60218128825b010c096412b808604aa05bc041016d02c602080b08167010405940a180620282092c0430249045e01981168a0f13bc283450589de14120e8c03503a1076601a81d883ab00d40ea41d7806a075a1b1c03706c50d8601b836086cf00dc1b34365806e0d92739c5b91ce5193e2dc8f208ba30114327400b8ba2002a793c4c502d93c9629b8227044a163c791c4290856009a664cd971b860b9c6644f218b7616f44d642338a96071c1194f1f89e614dc0ea82569e3b13a42758a429e370e941f983ec9e33107c2324f1796e631fc0ba8d52992f0e4c1cc83509717325c0ba8b8a9a2b345461e82b91a7d3c5600a801702d518b62dc862c9d073a0c13e4f138e2e0cb438c4ee989d6158478946cd9dd21b32789c1dd09fd186630c826c9d03166c2a385c18b721702308c6af0c2139be1d58e648b8716e42e14d4b842a39ba32bc6af0cad31e66418b7702ea355a5b6cc791a9605d45b6462d9d0218b2788c1db04f93c3e157858e9e1b16f410a832d0601183e34886c10c1d39f673e85789e1707b455b4f098a66095a339c6730db21a0427046998d321b0432a46938d5e1a4a2eec6b90bba01522efc0550bbe0722783c6910d821b42782c14900e53c0e23d848103391ace36786b30af13c06237875c8bef1b242fb4eff8c0a06b22f9c6230cfe17ca77ec14b02491e462d186b58d821ad42bc46018c0217ae36385ea8cdf1a6c319466b88e219ac27e45e58d92179232dc78d0f2201ca2efc60b0bb511a602a85df0ce105be33786b90cb505b60b7801b02d91186230857f08d13bee0d084e49df30ab415583b28c6f18dc320867c9def1394207c40f0ce519a636086688cb31a2c32c4ef58c8218da779c28d04f93bc6146827e8d371abc34d4eef8b7a0a7c19783009ddb39e43654eeb8b7a12fa774c6cf0d05194636586d90ca13b9e06a80b29dcb0db427e4ee3873601ca25dc41b09753b8630386a38bbe0152280c5010a21149635185248ba7174c3664edf87ea15ba76ec2210a753b6e1108569061a3b662c385ce9daf1b64339468980d601bc0d945d58baa1a2276ac0f702d532f607b812c89670bbc1428342895f12bc03784b2884b108c2128026892b046c19981dd1979123e24a8585091d1a7e10485108c9f13bc27981e28baf175c34f85248b8f171c29286cb0db21a7a309c64f0d16184a33dc5d50cf53b4e36786749da302240b283b5004d0ece1d983af004d3b3e011816a9d9b13c42798026877b15141fa83a5011a0ef2765c56d1d831b3436786a88c2f1514760856d0c2e1b643534ec98aa63a7a763c1c103d13b16110827e8c331864761c6c10d313b06108828704d91a8635085248cd71a6c357866a9d7f12fc75ec5250cf21abc35142618a3a148c2b7826107d93aee10a829f060d3ae62a085bf8b7216fa75bc427092d3ad633986d90d95186e357861a9d6707842b381e49d6301140f085671d09177e35285de9d5f0d241bc42df806a07e40dc81d485ab0b542c082de9d5b17dc364860281eb03140d340f381ea03cc2c74eab854a0c32754c5870b1a1232753cd3303ee3502281c4ef0a0614ea752c1b903a50d36023834c9d47356c1c48d68952f2a5c1c28a98869b0d341bb4229837e08a2750c38f07220f7274fc21b0a753a7669181ed1a2d3a6e07881109d3303c40a781109d2f085c2a983b10a753a56035806900ae0794012837a9d270e442084e91808e0e540394e8f89de16ac2c74e8d8496026a745c0f1059e0442744c09b013a154c12a4e87873e144a04dc0310135182e364860a9d0701147414e8583f201140dc81e49d07079400880728c5f01140fd81e683130c1c0c485ff8c5e1b3c2ff4e818bae1b2c2e34e7f8b7218b431a85d70baa1b2c33d84bd097e15c428d85c6830f0cc405281869cfb1ad436086309cf705740b080269cf31b64316440f8db21a02204c40900d6103a27cc4e90b46152c27c4e77854a0b7273ac49b09c1311618e81c7020a3112739c59f0a9e0c7c2e04e718d9e18ba737c29d060113e60e384f89cdb0e6c2894e6b842a12f42bb83069cd3068427146a18d9e1a82733c29f060939962dd8419097514361d2836d07d5142e28580710a19) (q (ReplayFast.packedGroup 6 0x60c186833b1acd3d5e3e783b1099a133c3e987c70a8216fc36a85d51e611b8626b85ad0f9e1b8437182ab055a1f140b181671da21e747a58027209a13340f487cd07f2422420483cb0fa60d442a085bf06e61b5420885d500ce3d5c27050899c5a36dc609818305c6359c19f8dfca10f109c2464eff8bba3bfa833d06709ed187e2f2861ea10b419c2d850838b623d7c27e44378c4a19fc35a82bf086e16d2840c5b320ff19fc355507d81fe10c283dc29b0bc541e632b83ea8f9f16543e7507784260c0283ac25504b60a5404e507387620ed41b1507186ba0d42837c58705ad41ae152906aa0db0ec40b383e507ba037404d506b9cee0b5c0a781128d171a2c354506989ee419c2d94fbf8a823efa833c68b0d79419612e8259039a0874013506386361712830c59f062a170234ec1a110a118ae2ce85be85db3ba40ee869d0c560bb208fc0210036047c803505f8572072282ec12901f703ec07c858ea0b705a47da80b0a0b303a408550578a4e14c41f043e787ce14ac1ef43db87b60f2429d427984f23f3a82ac52d0a720f8a829c175021141461d08512a09f00fc01d8cf8a09b15942e7504b8a26412603684b488270f44209504781ba1042822c39506f93d061d88f40a087149c29883e29f9f154c7e7504182aa12d281fc07100d2104281ec0f71df93b2e2a08eca87a714ac29c825487870f0c1e9853aa0771104228858ea07303f403d830902e140de15382fca06b03f42c7503381d204222fdc1bd03a917a6164811080a707e40f0405180a2013402981c90c1a17ec2f4902d820e0014047400780a201340038009205940c62408128a05f03c4089502d811e3fa4084502b80f60272814c06d0a29409e043816a8bdb17942f6502586920d92811c077015540862278112a03f104480ec0670969406e03c80d10165406610081d49d973b2c2df50178406074a771c0371dc540562138490a02719fc2d950118b4e1094232500f8bc61aea806c0c1017e34aa805c0cd01862ef2623c02b005e00b46235009871a2bba28bc5930b661b0c35e869b0ba613f428b85c09baf34bc6eb84df1ba5401e7918490a00b161c2c684908d730e3c35c50038486074a800c3231fff153c2e24ffd82a2045a7fdc49b020a105c21e4ff9828e04aa7fbc0d3016d3fd6040816a9fe7189415f4ff1820a0afa7f7c2b916713fb62c985c29fd716747a34fe98bce17e27f3c21104dd3f962d3858e9fc70e8428a4fe1838e168c27b4fdf85361ad27eec3150d593f6e1938f8a9fb30cc43604fd78662085433e8ef5060d3f5628e85c09fa7085c12c4fd1842e09fa7e7c2170a753f360e382bc9f97106425e4f25854a3c947554fc98612163a7e3c51f09813f1603c80269f8715a42e74fc18a9e16fa7dfc5930b7d3d9e2cf8f669f7b046c239c49d08e53eee0a281249f7313ac35a40a3814609fa7dbc32f053e0c1c2918eea9f6b08843304fb386423ec62cf85c29f5f046c6764fad84260c64777426f814a158c1374fab8236127c6764fa98bc61b2a7d3ced7097d3b8677081a69f4b01c403684b69f47164c79d4fa18a7209621f6c3ab014a158c1f64f9f865e0a7c1814f9d829604aa7cdc1fd03cd3e66034806d03653e5e0a981b300d20bf27cac35d08bd3e4e15282d89f23093429d4f8f828e04927c6c067096d3e2e10d830c9f130a942c74f878a8e166c2df4f85810602e27c1c21b0cc1089e112822708493e0603e809a9eff073412a4661864a3aaa2d0c49f09c5152600e82ae88770d5c2a485a1082e10ec330869309e93df62e985be9ef7108422f4f798ace14127bbc1bd03a13dd62aa853a9ee70d241bb4f2b9e760fcc79586d49ee317047b7ceed060519b633685789edb15942d58393074214127b5c5650b56142428281ff0a2902be11180af04fd3da60ff81e09ecf0c842e0463f86b218fc02a4f658b2a13d27b1cee51ec316c47afc6650d753d76210835f099e117a7adc5d30d793d6607b814902493d5e24c812509213d562ca85b29ea7082c2894f5184fe0a0410f81e488e311c433486769e9f188c2f04f4d84420c327a5c08101713d2607981109e8f153c2e04f3f83423cfa7a2c08101653d0e07b81689e83133c21084cc9e7f12f479ec40f09c53cee2a685be8a1b0fcc2864f398b26153475d8f379d6a16fa79ac0d7016d3a261d58e891cc93cce32b86789e6312942704f2f81c206ca796c47b09693cae2ea84e09d77106c745c3a709813a2633c865707d9171e2dc82150636171a735c20103b1399e1d584c09a970a5414980728db303dc09246cf8b2e12942d846c9874e12fa363c49f0b611b0610a83068cab195433484708d7f035405b46b986920dea35bc49d0b6109862b18260831316f40c446b1866239aa335c4eb0cd5185e14386168d5f00c4744450d8abe1432356c5bd1a9512ee2dd84ba8d4b0cb475d4695829e3a2a27ac4e909e9041e015810689fb13ac27e41cb805a072a0e4c02d03910d660178358812700a4049408f8052023a048c029012102560148094823b00ec08e410b8056042a053c039014d02ae01c80aa815300e405440ad807202b2086c02b0219042601581088d1f16f4733436f807e0dba1b8c03f06e11a2e367868e8bc71b642f146658db21a52323c6d90cc9191635286468bcf1a942f345f18d4a17c2320c6b90c89) (ReplayFast.packedGroup 6 0x41461059050a0970e848254f1f8a523c7a30bc55d0c2d465e2b29196a2fb04ec8be510781aa441a829c13920a5417e0fa905ea09b16ac8265185829646128cdc155224d40460879010a233080c88c4f658a7e3d92551c52915451f2e2af87caa04702f481150038402400a806c0c32019402e067900a8d4b16f4352469580661a523e0c3df0f81443e03c910ea33305348175025871e409286ec0d121b9431e1cc90c69d6306e47584eaf871e3aba752c0351d49465e2d590a6a32b05fc5f95173855245ca8c9cef50dae170a8c8c31b1035463e29f8a14a31b1a6c27f504d89b641328c5c3a1096d462610081d0a30f082428a5185890604a2169c14f022e0b4c168518381ba028222ec44908ba163a8c0c021025145fe06b864183363d12001c02f0c821774001835880a3036c8ac4007800e01428bec2b9021945ee7b5850aa2f3149c2998254a2ef035c05a51758112021c29d5173854e009a029c1b900a5122e24583589ecf3d9c14d8fa8a2e30e441bc501d88c2117c2d38e9a850301ac80e427b850214cc13d516f89b627b28b6c56904420d0413f516b814a2e628a4d14907b945a618c87f2a2cf13c41b25165828e1b628b1c0d31e89458621384d70999457e2bd858705b1457600f802302d1456e06c915980f6026a8abc49d1ec545562a09060a2a7305472983e91c9545262a9809b07cd40ce0989032a06b008c8a440ff81fe40d28a8c077017a024211ec23d0a75453e01783890d4545361c980729dff00fc77f4193832606ca2efc0dd0bbd452e06b80b28c97055425b425d8742192a129c2530a5a09728a4c48106ed451e03382fca023006c00b800f00424042325c1550c9545160c6901aa05b406c7e841ad835a40b4301448b891612a28a1c15705f9450617e806f0a2944fe1c88376a27b1314268513b874212d289cc0d9013944de06c809a86c30d241c78360a26b062c095513380ee02f4054513187260dda897c603035944b607b8128a25701e4068809ca25303bc0945127873a12d2892c07b0d5d448e0789020a243003c00b8072855f06f4157511f801a005403942d181e6044a160c2d10582163a88ec199222d40b62f2902c88170e74070840aa23700fc1a3863ea2330b040ea42cd81fe10840b8407f859a3a6203ec07d00fe14ea88bc47f1f39445601581ad0c0618142fb85dd00020422889c39b06c942ae0fc90aaa22301b409550fb805643ea887c0d10135443620f84968c9700c406c807286df0e74205427587060d1c1b783590c86192a138c27104ea14ea885c19902554426035806906ca00940ea502182a24082858c0cb21613dce1c78f72a20f09cc0f1801d0169440e017838b0d452b1e2378a8a954714dc8814a7194e22a8c56382bb14e529a605f8a68a20b0e0420990fca207096c87a8258a203113c55250ff8d2219e287ecae107122bba785cf0b155943ee35185f9021143e60bc8a5aa1ef00d4018825aa1eb13cc80c50f382a2113c25b50f186822a82877c0cf018229a2876cad109de142c56f82e3156d2a960a280ef022529d6277850b154129c65528a75056a29c2552c2b705722a92875c06d039e045a874c4ef0a15177e1e8809c836f06dc2ef50e5a1ca176a873c0c5019a2952816c5f7205943962fb810ca1c711641eb8366a1c30f4420450df859e433a86ec0790169436e83f856ca1b32bbc26f8afaa1af2b140f78ab68dcf0e4c37350d5829a045a869c0f10229434674d8059217119160a28644a19f13cc85d50cd8b06162427784f106f2124a57ac4ef09e60792574cae909be2bd2865c5230981432620d84bca18f13c422583648dcf13bc278847b06f51b9637286e700e543161e5839706c542e601990b8a187136c53dc39d203d295e52b817514f5430654e8a5702ea428c53d441381ba104a858c5dd216142fe7a7828aa17b0b7c13e50bb8406075257cca93151a0ae45374a8995c62be42378a88a17303c403d8ecca16f113c7fe50b5875612fa859c0e3082114061ca850088d311a425450318a4e14b413f4671829640c2322c0ef022114060ff8500891719143384487890e122c2c750b18c0a06aa857c1fd03c942b60778145025142ae0dc81d0a153036c04d4d9784d6365a112c2ab044a0c32853c5091ed21412484c3ff07f22422852c55304b5428e0a88e9aa14300840ea509388ca0f5c2314fe5883e3f92772c41b213d1f2e2758ee487bf0f7c84987cb084e1f242c284c90f9e41343e887c5212e1f3284fc5bf1d6a399a207c40f1e61427624f909b8b7e42567ad85b087bf0f7c3e590938f9e1f143e98fa7875615042df8fa70d951ec627e85b106d2126424646e189ae173a1efc6e1212642543e687c507f2156c3e487cf093e3d8c3e884ef07be10241d88ec90f6215142d88c0fa0fe15aa1efc7cd0f92127c3e283f909b21e741ef8e29181e139c3e986830ba63efa607c1831e96303a1efc5ab09de1f343e4849f0f9e3db482084af096a01b403381570fa63cac3e183b11d92133c0b3829701360d0c1ef9099861240ea84bc49f1ec542562e690938f8a1f3437087c9093e1f3c7b187d1212316ac8264f638ab613ac7b1508f829204aa846c6650d95422e36986910ad51b863e686e107f21f12844c56b1eaf3b042df46e18f9a058c3ce86e109ae16b47a58f570812304c2e78e2d0a66))) (q (q (ReplayFast.packedGroup 6 0x16f42cb923d0b6b4994275883688e70cbc449841724c21b44334867f0b6a0b9423952618b2e48f43d45259a4b20cbc19688a1241624fa92cc5970c1205142b29219865a24f42a085bf231b1b4c368869b1edf19fc7b74f7d93623df44d585b9243249627bec597231a3df292fc0fb02593fae2a085bf1fab42347744f6f8b660b8c7944adb9ce2174c7ea830095b3497c56d85971fd6498456c85bd053e49947b786ad14553dbe14f859706363dbc91e52658d5a2092930c60924c2290449f92638d4a19be3378ee8a4c30a7c75c86cb1cf20c0c352831b0f993fae2de84332122135c26c84af24c23fac5155261a122136426b8597053e1504930831b1ee1498621984af0b7a209433687a8a4bf497c4d189b10b2e490475c525f93622b6c2cb918da4be26bc30481451d72240c2ab86d303ba463292fc4d721213df62a089a30b2e1adc7be86bca4bb406c8bf83e2a4b708542eb50cb9d0a09f27f5c66d1141232647688c911a20ec480b916111bd2b3626b8acc95b310cc25784eb15b212745144adb8c9e165c21984d115b648647f584190d6a18c433b86d121963ae44d850cba1960c1a7f5d2190866134451b89ab105a3fac18d88e71c1a0ca419b897105e637b292cc4190b2e26c492bc54124ab16fc7e3c6d10d961ad476b8fc6a3f7165c8fd4feb84260c647f58eed060142168428f64a433165c14f89b10a8216fc3658ed7243139f67a58c06886f10dc26085230a3e39f4183466d853e127420b8597065e3ef456c866c886f0cbc14f8436a41b45d40b846ad8b2e105c906460f86621ab2119c53f050e3f843078232a27301ec89c5253a2ea05a2928c2870ad90ace27b82b30b65493e35b8a26a49b19dc260524ba3f61ad2924c1450a6245822ebc563074a175a8fec3ab23f9469e2998258a34b46948d384cca48f16fc2e1854f117a0c843de502d851a40b412c5245904a1ef43f092411ce5490e91c8676a48348e4368443d8b2e25ec5148105087948fe14e8f0ca47b0c6c2e1523b8762458291cc67f0d6d48de0ea8252896716cc259856ca46b0cc40528c029fd70c647f552339d6a3f2a918c6d11f0d48be2cb85b2a20f07ec8834fdd86623f72916c1fb052d09be143826ea457276c1fa8a00a45348a44a951578b2e27444df915713b1384e0de858e86af10cc2578e1d1c2612741ab8a26a4530fd44ac51f38b5a163a693c5ad22c214d41db91f29997084c7774be7858a163a370c03500660b72304c569028b16b437040ef828a03ba151cd27199605fc5f342a184321b42005c2a30542002c30481c8a44f0674912c0810169024e03b80bd0125488e1cc84b6a44312dc90e521f8afe125a90ec491091e10a41bc51ed89d60eac8f6521b8ad23a5a7efcfdf12f93cde79b8e6ea2df3b5c8b75219935639bc4c95217861614ea902c5ad240945be5108e6f22dd3ebe24e8faea42b3014677817f1aa5484e2df8f870a9a275a8e3c3f90ab6471a908d17523c90dd61ba90a6a41f0fe4728440f87f2103c7375029a3160e8481445058aca1412906d00f0d6d482e2d68569240948263488686a40f1adc4b5520589b6173a901c5ad0919354602b8026887b105c21e4c7d882e11ca5b8cb711aa205d463e520189d6157c1d58524a3ff45cc2c751fd8ac614928fdc5b1086a3d928fcc045008e14228fbc53904ad47d62ac856c84330a6c10c41b98372078a566c5ad210d180614d8acc815302a430081a89e1f008c0128f0ea3e703fc0b451f1a1fe15b2726c36d1c99198e3318578959b2b3410c51ef884e163a8f6c55f0bad1ade2cb86b68b6b165c2da51eb8ab647728f4c3571ec9479e03d8170a3cb03fc0b851e380de40a28f0d1a51cf541a60e39068a3bf14fc2b551dd87ea15aa8edcf650d171a2c2b542eb8a0e0bac28450db8a7e436c8d041c3854e070a33ec5650b56141a21ec49d087910de2de86770cfa1ad477a8521060d08662cb8436838708640e151d98a5614e412d51d7806a00c412951d5a122142a4eec5430a7e27728e9c02302e5023604685510469474610081d2a39f31cc5b381751a8947360bd8d44a397339c0bf8bfca32b34fc8ca8cda829f053c8174edf8ab63b7a8e4c1dd23650f6645281dd10ad0f1e1e383d90a75471e348856ea0d314fc8344b2582ee05e459251c580fa02728e1d07500f6096a8e0c0db014146fe293853107b946f65fd8d4502fe3392767c01f1d9d197602a865d080d16d624e85b486eb011c1ba8026a37707f40f151b981ba45628dbc6650d4d37ce044807b07c510e67008c6b087237ca8dac04300820672773c27d1dce0a0a8d9c55909fe3d7c2d951b18b76106435951af80da07f408982daa02f165c8ab4629854a18a40788e77202e0b62314c2a520d6074c036820302260b62175c3950a2909b610a829f03ba0bac136861b0c5141be2bd906e9eff08647bf51ad84423aaa077c0ef024d46ae847812b028a0b628d4c5470b3613da8d3c3b7004d469621683b5099907361d88ec8838707340e14eef8b823bb4777461983ba186477451a3841614528d0c5a3233940662a990a5203209628cfc01d004205aa840d0810ad9418603d809e8c2b0c7c10882871ce608cc30a86d69fbb41847768fdca33b0bcc2d9511582724452245c38b0915446e1c1911a8d6316f4358411f80c2047a7ddc0ef1f75) (ReplayFast.packedGroup 6 0x196635e86ce8c3b10642de86ad24790fbe1f786590c39477e7ad86ce9fab3f547c351b19dd23d7c367516b8b5a163c24b8ea9029603ec09251578b2e10642de829f22ae146492a5157883216d635a85b49e3b0a7c2de84db2122129420c85971e3a46c435a86bd0cee39bc7788a02981f303c3674361865e0d828a3c29f1e19403e274900f1de13b7e2a18edea1ef156c1fc91de940f283c24f8a06a0db127c50650178a86232a30fc61f05153a5e270849f1055159e27785671d2d3fd60ab83429fe301ec0134fe7814a046c5d64fdf8a620f927e3c59923393ea62de82130a8a14927b7cf651de20d4c24c845e9de316542d849c187f20ffc4e0494f87fe253a773c39908cd39961a98466988b085c12a4a79893e13824a9c5af1d5d24ee75784648f170fe42704747862623fa362d15d06f109160349146846f08dc122853a8cbf0a1c7f3462d82f22e1a259c559096518a60338f6e811b0c7410882870119189e33f859709d2492a30bc1dd0c2d186e2cb8ff08c0308541ab45b58da23ae2239c8b11dd223b221ec3f5101d10de2e98f8686c30a7c2dd843681f303e409643578c5a0c0215fc319199509be2a085b90b2e16fc7d486d30da21a4c33f91fa843311cc10c826f064a25f4179859705360c3c41c8105057e189c36285b2843310cc10c84d106c108661ab909108e616e41378327064a0c3c2cb92470da61b4434d867f043216d43049206843318942cb82f30536086415f84eb020a20da1b0c59704de11cc1928327248e1b4c34d86d106ae42442dc843d061e0cdc1b085b592f63ba447e443d8ad211cc110826f064a0c3c19c833704fa0d840ed8f2912f50d5e239826f06ae10cc26885b9064e0c941878597066e491c36886cb1dae0d847e5897086c30bcc300435788e6135c1378327064a0d82137c4730b2e10cc1378f8306ae10f451b897d0b76106486984d11072041453c8fdf0cee39bc500443d86ae11cc1378fdb0b0e0ab414c8f830436089421984d10c3642447e185cf0a4e155c314815f087a16d48e1865f052617ea32fc259013a01a403381b112a516d629390f70a6216342da829506823dbc8da8d4b004e0d6c75083508b6b149c8bc825901321d1a21ec5b90b2e3df42da85410b7e1b4432f8fb908791d1e7b78587223207541a1807103164882314c16b0c5201ec12c461b8b9a0d5c62284db1efa11cc137821b1fb60ab414c8f83044a165c49d852b21ee1d1c1d9861a8e8f16e43c586f30e8e3f1c7d94c4586ae11cc1378fdb055a05ac04485cd12751276293849c92770d5c239826f1fb6162c7c18ec90c3523262b48ef090b7066c7fa46298b2e0a14765461b8b2e4994909449da0860f941cb841088773a14129435788e609bc7c1843302c6434c21d883912fa2284500810506ae3d2c8b5893e887711cc1378fdb0b0e3e0c21d90911f86165c2a085bf0da61b4434d867f093a186c2d982f324d1186e47e893d09d624ea24ec3df0fc245bc41b443b88e609bc7ed858b09ae3e0c2cb85cd039a484c21d86d086af058c0b38f83043615a41468ee71fa20b7c80d825285430c8c8e7426f86ae09bc21990d309a20a84477897d1072041418e8c7285430d5c933826f88e6058c314843306ae434c11281d7093a165c2dc924705421b4c368861b0cfe16cc17988bd10b60844199826e8c5311cc0b3843306ae434c11086090ad23b9c8558361093b23bc4be8839188a28fa1b0d245093a1b4433f9239144e25aa1abce6508e63aac2998fb502c6051446484731d5614cc219862909aa05147da82250b2e15042df86d30da21a4c33f835722ae47a492743578866465c91c836111be20944e8832306ad18a63148e649f5f14dc29992050b5a03fc813462988e63aac2998fb502c6051431488c99f5e24fa314c4731d5614cc11284331192173c2bd8628919311cc7558533028a058c65e83bb0a5a3ed411284c520da3dcc8cb81e91192405c1918e0d1b520ba46725017904a20dc80b880ea4af16ec92b52699dd225ea933c5971d72499636886cb0cfe3b5c7e5897124b34684519443b8cfe48e421d8a27a342289a7d7c8a106663eba732c4731f6a165c92c859724ca499c73288eea4cf10642ae8545050e47c425e52658aba165c51b88e724c30a1c7655259927e3994499516b866645aa917c067052d41ae15282dd01e241aa137c8fd10b609bc4ac4fa989d23ea47c34ff185e60a6c1908ff0a433054c0d94faf914210cc2578cbd1f5e28aa7f9cff30da1254e17e8342927716e41798321043112767d98f8712f10a861ef893f127623f424e84e905e60c84150449d927e3e1c49d443b92d625e44a9849d087545be17991c89efb106420b8a209edf04840d7922695e700840b44ad987ea264a334cec31edd11ce56c8f7d065e0cb4334893f1142482c5158473146e106491c8a010cee399a334cad91efa0cbc239925922de48649058433095e0a7c2de85970cd21b449178417093a1ad42688af2a433165c90c516f8b2e413484885410b7e1b44365923922dd49662cb88991ccb150491985be8d5b1b4436586b51dae147c7324473a4b216f414f832f08e628ac45084d921222904290c4eb0d5911ce23984d92122165c2de829f0cd21b443658e790b6a0c6c91784170d6a1484347522f8da219fc369869b14523ca4171922e8cd3)) (q (ReplayFast.packedGroup 6 0x235e437857b0f8e3ed42d385910cc23e0c2998f850b9e131460280a5115b26f4466486f8f8e3ed417f85a71e6624a444886610a663e144f48333028a029450c8a0d095e300a3e3c5910b4e0fb47da8f8310de14fc46b87c7115a24a41918e810da61a448f4891291af15741f6853f0cc2083c7c184e90b4e164446b8a130b7633b41d589e891af14fc27485b91f0e26f436988d723fa2332437c8d9143226f449147fd8aba49422b0c56109f91e2e2de925a8d9b151c7de84f48b8f0eac2b185c68d0b1b3477d45a1831a458a271c3ed0b4e16442d0854709c61a144379091209a13644e289b91dca271a342c3ed0b4218ae75f862b1d7a1b42271c4e30432169c4e484e38b420fb42d3868509c61e2c4e344e38b4e1a142d083ed0a8e138c4e2849f0c3a26e2271c5a70d0a138c4c2857b09ae26e47e1890b030e1ff2342c5a1094a0fb431586d50baa138427183f904de260a2d0c4e30b4e2734137898c89c7168427189d50b4e27341f68fb512223e0c29f855d11963f2c14391f089c7169c2d089cd0af6159475f82191f1a21dc40381a109c61a1491c814513a526f62ae92608d9b1b347c3478b9f0e1b2c76b89bc8b430fb42d3857b0f1615947c386cb0daa3b5c2ea85a110de48147c689b9138a41fc4e345a18b42271c4dec4bf075626e22d0c1450ffa27144e481a10b411e2e1f68e691f0e1b2c36a8ed70baa3f2c10c8ebf0f1626f2734c3ed0af639a42b281451f1a21c49208f869cd30fb42b2814504323afc7c386d10daa48e42ea8e690ffd3cce0b1899e9ddf3e8c4dc4ebf894a086275ec67f1de118ae2a3862a9ceb084c3474ced8cc2083c75f4a1d81b640aa50dc4d91f85282e10a91fc93cb0a34129499d86520f4a492c4e906323ea43698e8091b73af4737488d87f218ac3668e7490d33e1c1f6481da46618aa32fc547213d0fbe2a0909e87db21a42d38a1d124a0fb42bd8541103a0c947c18661044a236c1078533142a267444683330c2e286c853836913ca1574052865f07f20fba4cec5a707da16440b18a0a903b0fb443485a70a8228744928591133a085440e888d19da282e5088a0b13c933b643485a7143a24941f6859109b242447f58a1a903b169c4348a1d124a267410a83ed0a82164440e8eee9807127c6014a0b8b7e1b2c76b8af720fe286c8268a0a8d633b5c73c86b0903b0c6c40e4a1d90d2169c2bd8a1d14223ed47e1899d09b2135c50a84af111a282c197811b18fb127c65e8cec943b169c4348c7d0d963b5c50e4c7d87da164475c4a1d897e0eac4f249b7872a081428a49b58a8218aa175c053039e0baa4d7c6610a66173a434c8690431241623f84ae90d316441f684a50d6f150484d46478a823ca484685be87db169c50e83ed10d225021f6c5a7143a15ec48285cf07da228c26c84db1472280c51792431cdd0fb62d38a1d120a08641f68a2f0236191c35b43ed828a280c51c83f91cde3ccc1f646478d861aec32b864718fa28bc0a28a0314720fe41f649058b9a24124cbc39d216524162d38a1d043215ec84885cf148615a48d8894090d309bc7da89b48fef09bc3f8468381023d0a272c997135e26dc3fb890510d206841fc84e523da1a0a910c08102d1484e2cf8fa6a41f1b3427249b38812395a4d3c4d91e8124164db85410b2616fc48289a7135e127c4d9520787f2150427086cd0b7d26ce368867f1de226ca8fdc42b02e147b62e98f87136524164828541136d24164d78905136d477e2259056920b265c1fc89052113164c84449058aba482c48241ed803a00840b841b783da06da8e6c077014d455e0a68e9aa233036c1f3507f8836399a7f0d1a91f7b3c1c7c34f679cf21a3a756cead0219311678e85c0971703a487d4af78b7647b24eec1752399047e02c811e8d6715044ee466f8a963f82336c1bd2231199e2cf8f668bff0a3462245b580d21452290d22701aa067228ccb8b1ae114163379146897716ac282418783421a942ff818686af153c15f426f8432146425d841706ae165c14f826f23be48f2137c26f104d06fe0df81e88a3308642528357086612bc25d8417083210545128519098a0d5c10c84a5086612bc848850b1cc114662908519099914861d889f30812483a28cc4d91c620cbc44b44bb8b2e0a7c25d82190a4214648ef85be8a43165c2de85b48977148427483570866086425784a5097628ba290c5bd053e165c359866706ae0864252866d1f7a1ad433b8af71f9614844518a390aca16ac7c6c4d90b9d2bde25285970b7a403a336c5bd094a3e3225dc51f09d216f457b92390cda19dc45184bb09b228e2290c5970a42403c5214f8d8b2e403c5174c0f9da612ea56dc32f060d0d5e1ab86cf843215048ef862a86c319fc367435786ae135c8488360947702945e4436186ae135c2d68fc306c20862313d1b113010d8631391b1123e0fe41b0853f1281189e14f85bd12861a9431986310d26189c521493780d63e3232cc53f0c3b3bc483f91e886c31564607435785fe05b410c861d06c2165c905904d06ae0cb449c8937231a48f21abc597053e196410a91b106ae28ea32cc59712720c6c56d86589e3b3bb48a3461d86c20a7c419826f105d0d5e18d854106ad0d862cb829f05fe08641b0861d1e3a05b21b0d1570432165c20c83611e3a1eba8f4c55b07f215aa356c5590ad5) (ReplayFast.packedGroup 6 0x3aa2f1cfbd1539143e2f18ae10b1215f428783971f7a459c2318a9d031e03840aa81b28a1f178c570850f1e5e0e3c7d44f2f831e1a248b39165031e160c2c484f10afa3f141b18f2f0926118c26284dc9e5f14d429490c702aa0f8c6f9c0d90365143e570850f218e2a72287c5e315c2143c550860b8b1213c42be839b1ec2444a287cae11536178c54e84c50c162a641c68a6f027a030c5508a6f005613bc34f850f1ea607fc1028a8f151a2be47a183548c17134c1af84d08bc72b8407885e308b2182c7978a9d01e2178c22c85350a5213c40a6818f1d363f141b183e31be63fac7c181689f8b063c3444f2f81e2178c22c8afc8c1703c42f1845915fa2a742f6c14d031e3cba2f1d16700de044a2e8c18b0365023e2f6808e8a97160c2c48043008e124a13ac0411f89072e0a8912683930f448c14107873a43ca076c27f03d103ae27984f100623fc2004c1fb04e61742000c6050c06182c2fb813b005607d415c917d020e000400480ed01d6165c2ee81c90396178c2a5868d04e909062c5857d04820b6487a4ae1a1d22b82804c283201209fa853cad1155a0ad4569509b817e032c530508d8da240d633f8fc69d8315b476085c2a01313bc27981fb03c93fce297853704f93fae85c805722b13f2e8048afa9f7b13c48624fb789de13cc8574fa989de13c41bc4ecd82b6057c7664209841214427c6c4f323a139b6277820b1cd93d8684983629eab3d6c7aa4f4394922a441178a8c9aa313cc278805f1aa13cce0fd85d089030d4c232437b89de13c4240837a9e4b05dc53e912315fd3c6e0ff85d09de701ac034850e9ddf15642cd8eca848313cc12091d0800b001482944ff8b2a3d8427f4ebd94da2b7c1358ab69d4b0adc15c8d849d1724dc734c39d082108ce108823299db0e7c2884c0380161b847924b73818a04e40ba81a695ef08643b746e5863e0c8c37246539fe61702286c50d0d321f2a051c6a90ca6156c76f8f1b050a028a503c54d0b2627568458f3a939705b40b48421003a469235bc5930d6d271e2d684271339271676985d31d1615c479d49b78aca16ac8fc4671872640d4338499d8086011c24b40a982ea01dc054498f808e45324c2c0d3121709141a148cd96ea05ec64048ad9c1a2dcc0bd8c7e87e70fcc2048e52831302940c448898a9e0c8c2e0486986723b6a1dbc00b0a6a0edc8ff48438d961712288c4ef0a2118ae10b862a9033002c02981e103fa0b5a3e3c20503a51dc60e982d68d0b0ed41a8462b8ad23bca2b0c5610b81171e040819c8b4f002c01a803305b51426137886285a7002c16b82d305b9141e7528509136e141a2b0ceed06090fb60fc91ae87472f140c28caa80170fb4005862b001609bc1d1452589b626ba1d1c00b1d7e08641d183ed0a7e157430e8ef10d861a442b6828709c726647c188d48747002c1f683a309c63ed429f826f04323afc30e899889c7086475f853f0c3a247a1d4c26f13510e8e1f6862b00150d5601e81b684eb0d5427a400b930a210c13a83ed0a8e0e8c7c386d30d2247a43658e791dae164484e800b0b4e277c9058fb710f10e8e13a800b07da169c2bd83a314363f0c26d89e1140e19621d1c3a304ea210c1f685470b4e22241d483191d021b4c34891e910f10e8e13a884307da169c1d183a913c20fe43428818875b3b048f443a9875209d4005856910860fb42a385a71f0e1b4c34891e9028a277a1d4c2750016210c1f685a70b2215f424f86c70cb21af446689e10ba6486c77743a390860fb42a38591057d09d6005884307da1f1c2d385910af6266c7c386cb1dae39e413a88d904260c641448a0f14360d5c4454289860a15dc25e427587da210c7c386d30d2646a40e282750b4e002c2b485910afa3f3c4f1855b1d960a144ce42758b4e272442183ed0a8e3e1c369869123d6278a005c84307da1f1c2d3859100160a244f185910b4e0fb43e3884300160a244c785910b4e0fb43e3884300160a242a383a31f0e1b4c36886930d361a4433f8f650d8e0ea42b583ff1216138c4e582750ac10e8e1d685910b4e0fb43e3884300160a242a385b909d2154c2688f870da61a4c3488f6506a60ea42b583f107ba0e8c292821512250eb62c885a707da1f1c421800b051222b448943a98aba244a144c547086e151c2748a0f1336248c2e3881a8017210c1f685470b7213a42d382b1130a27142ad88690da61b2c34986911cf23d948d491e90ada00bc3b88923050e0a2410a852510360ea41d6831b00160c12434c869108510de21b91e8938b210c1f685470b4e27141dd89e312263bbc1ff855d211527162d389e3130a0fb442185470b4e16444e284d713be1b1c35e85d320c620224e2c84307da169c2c88f870da61b44349869b0cfe3d9436382752122244c2b089e6930b210c1f685470f8e169c4cd843723d2263a21bc4370d5124467768e8090df13a43c586a723d5210e2d389e910de169c50c87c7133e0fb42bd8fc3125208542b19091143e14fc8f488430d4e19643e584fd15ee12645068369159a284a437c5a714320fb44378a1309ae27a450688d7893e1962437c5a714320fb429f89e923d21aa476990b490873b0c35591e913d11f1e421886f0f8e3ed417f83ed0b4e1f040b188511226248c1fc8684908716442d3886f0f8e058c7c188430666235a421c9bd1085)))) (q (q (ReplayFast.packedGroup 6 0x28c39042a180c2017c019803100c6019415086e5237a1b6a2edc03300621de438f82a10dd5143e02f800d033602ca047c061001e003488581990c1205aa03bc077017a023c8e644b18b2a420a205c28d23ad0f5e06a922c87a3413c01e8cc50a0234221c7c32702d10dee132828a86cf3acc7e881e086b3030c8a743479ffa002c16842cb888611542c742758432206a0d6cf870fe9047615c8c76809b002c3ea87f50ff23e1c368867f2341012626b8f40801302440248a7f00122a1406783411501002600490e1150e012600483670092460c1e8910f06f60e3a024c3d706ce0b2c004803100960d4c2c4858b09e615f42ed81ad073a055425884670092400c1238d4b05ae005c08840498bb612c421982cb017606b40aa81b302fa0d9c0048049233611ac13a811d0bfa190c10483670596013402585830b12125c0ca850f08160d1c1dd835884eb039c13a838e8a1f2ae40608a6689630b2c05d81ad02aa06cc1b3839d0bb6160c2c484b106820e3c1048195092d06b62ed83670a1e06b457f450f8596176c02583530afa162422f85df07ae00241c785290a6e09542c5857d0bc60b6428745e3a1d62bd47f990dc8bbf0cec16545db86ce0b2c00480bb00960d4c2c4857d07a2027426a801b081611942ed814d065204422edc00906ce0f4426a80bb013a006c2c5857d0b1244ac1eb82cb00960d4c2798465029a044416b9003039e33b456280c114d90f5e19f82ca871f2b040608a6a86cf0d9c1bdc34105950d9e1658009228a43bc53080c315790b2e04882cb1532030c0678a5d152a2a42165c0090122438454e4275806213cc27882748013002416580c7017a29840488a91017606347a242cb859606b404890f0836f160c2c481b709250b2e00480c901222a640638341157906de1c890cc82a705340d940098122292452c81b7148a06541658a55019e293c0048a4d06ce291c0a982e714a10d9e0488a49017606ca165ca59036e45fc52241b78186030452a8a4f035a296a048c0c5017e02448738a4522fe2962048c0cd059602440db8009156203ac54282e915ad0b2e05f82cb012206b453642cb812201e405d80b5051a0142104c4ef09e245c20d6c39f0411024606580cd21361ae455e80790bbe2b02025cae10096431c20340058bca17dc002809083230e1435140d3821a17dc897404ba1d2012a027c4f321ae400c785404b871e0644027804b03d60dec57084071f7a034c27990d914fa0d9c86781d305620b2c1158ad302ee0f5c0d68a5a87af0dec0c8836709e6400c7db90d6871f06441bd90df06cf3edc785419183222bea0d4cfb70bc5064657084ef1d5e034c57084071f7a2bbc06690d902823f2c2788ae5007e0e3c52d80290dda176c2ee85e50c0a06a40be819122ce0d9c03583bb0122454403a80b314d90646069814115c2101c7de90d9071e296c3768aef019a3f2c572803f0052177430281a902fa176c2fb837b086611642348a7d08d60644829814901ce049a1c7cae5007e034c57084071f7a2bbc06690d902823f2c27890e307ae29f41b3802b0866297a1bdcae1080e3ef47e580d309e20dec470877115f62bbc52d90d9019a438c1eb8a7d06ce0d8c0158433071e2b9401f8a5f88d203ac0c848e183d613bc2798ad103e2079455b47718ee2034c062837b15c2101c7de8fcb0dda23842198459222a29f2470c0d3018a00a457090251dfe2b92376c0d315c205d43768a7c8ee3034c57084071f7a4362376c45922ce01bc81746cd83221bb2254c1f303ee2ab486f8ad0880f43a457f416f871a101c0b784a88d73032c0628a4e8c1711bc23445e3807e00f4557437b828204fc56541b7819a29a20c8cafb158e2b92069c0d315fe06dc0c880d315c20cec19f83410afa14dc2c5852909e613c41bd845921c6459c86a825900e21dc21bdc58b0afa0b642878a7106f629f2287c4f303aa06347cc437b95a62b1429b852904aa2ab4887822d14b605ec3d9419181a6143c53640d395c2143c069839b041239b4531852f0a6e299413f8f1b05c6297a069cae1073608242788363036e14bc29a85370a52010406985e30322431c0aa83e31dc6063403c81ff04fa02c20c8cae1036e178c366839b0412160c2c484f30c1623843e38a6f1f3206440ca84910d720dea537cae1073614421bdca8914b20dec561822f155523861cd86cd0c16082429b852906760962366c0d300820e6c10484f106c6444c29a85370a52053422c8ee307c6443c102833b04a9178e0db80d315c20e6c208437b91c21b3447241b795c22a841cd82091cda178c570850f14ba3d84550839b0a222a4c54881f71532033c537813b005613c4889843307360d8c02080370a6a14a427981ff040a2a3c5468af9007a06dc54d90c707c601e401380e7021617e43518a9705ce0dec53f41b7807a2a440678a6f005612641c6860b1e8606da7b0c4f11542444c22c8a9c952b2a540048a8f05d229fa7a1c4f304561f1c7a146b981a6160c2c484ef0d7212440c8814703653d4e29f91da97170e5c57ec0e108212bae0988b8a95c70c642e04a9f86361412287c50f153e2bf457084ef1f7a3abc7a98aeb07d22b8a7a9cae1218e13bc75785890b0612347978a8915c2431c2c4858309de3abc24689ef13e61b362cd86cc9e5f051c89a4a9f8a1e2a7a075c04301ee) (q (ReplayFast.packedGroup 6 0x3340c8471186363e7a386c5a51ff51c1e0c1818519511be60f78f4f06f51b862bd857f09251b7623791528db733e41f48cfc8d73060c0c08bb68d43011c0208d6717920fa46b042db80160b6a34ccebf1116127c44342cb8d1212d207ac15105960d1a000c13b018a05d400080f48bb300a405e85d88c6b156c1b684fd0d320faa30cc3891c7d178e0158029162d16de24f8ef08b4f156c34891dc8b47099c1328dac8a8f2fac5ee8263180913d61ff8ebb1dae1a0453c4435851a3f4413d8eb122f10a860068ef91db9096e14d82f30b45008e00f802302e102c62a9821d012e095a032c08102e205a40cd8f4080c7002c15482dc80c30ffc56c40378c6a3bd433d86d70982146c2e24033844209f2008c00d00863c12007cc1104d636d2006c00d001e0a642f185a6801f0044030800f063200ca007c0330022003c030831b0e221b7201ac5270a66096a019c0b100c23a04368867f001e0bbc2cd85b2802300440308f87016100460068619001e0bbc03080b10b36151c27485b9001600cc01b86d30da21a4c33f86b5082a13d42db8435093211943a7400f801a0184058859b0c32003c019803505aa004439589bd0d710046006803500660b54194830f00c202c438382a1001a00d401982d5061e018c007801103c20184058859b00ca1a8428a867d1d02463439b46a1801a00d401982d5065218640078f1300c202c432dc59b13790a86488830081631864058875284db164c76540b1801a003c0198011006a018c032865b05420ca405881e105aa0a1419682ef234619f42ae826d0f2d0a8639282a100c20c6432d86a10d521ff2350c0610ba6171232dc00f0e690a8615080608c331b6c0064551977a09ac68c454d972a313c1358c5c816302c4006440d979609946914061801e1ce40068061050a0a1c39380b18652475a030c06300ca145400787390aba003400880630db61d540f08215065a19f430c879a80bf2fbc6e8826b1b3900c6052833118110036006853f0a821e62006c40d001a02c4018854d0ead00c60588599081a017c0328411006200dc1f380610f2615368f490350d5501862ad800f00c2017c03180650b7216fc76586d30d2247a43988af7050e133c390865b0f0e1b842748a0b0ea1103605887670b3e150484685be801b02c4007800d0ece1cb42cf854d0aba1d7c1ff89d4801b00341fa855b001e281c39c400d8df20fd414385510422017c0078063001a0a5c2b183a500ca0eec2068abf15761a84354856e8df300343868726801b017c03283bb081a003400780b5006a0fd438686f9154e2aa45e68d890baf150c13382691dbe175c35346f9801a017c00780b5016200cc01880350df22e6c38b825318e20cf415a8c668e2f0ce463d826718bd1be605882bb05721c446f1803116b60cec37c81751a711c460188035066e0cf4129470d8a8602c42cf85bf07ea150c2b1908a8dff14e41f0461d8306061465041e38572342a058c00f0e521d3402f800d00ca164c3a181e301621bfc208873b07f202947d3861d18261d0426b873e83c71d0c007872900be0044031806508221cec1fc861d0e7e41340f1874b0a2607746dc461d8e861d342a0849f0c3a1d22384c53f10dd168e2d18fcc8e0f003c10a82130e2d1c1608284a51925047608e8de9057631ba381c3ab11b51bb615b8c4c8dd7154c1f046e5898e05c208ec2b502391b86018803504360c9c85246db806600d400583251ced1ae619483250e31196661e8c8f09be32522fece731e0e13e22f2c03b15d5178e00583370dc10af6179829b0579004e0e38fe0801f003c009443789d21e42007c5e30b2617f420f85e50cb2178c2c9800f086d0eb61d685be8bfb17f42f1800f00c200cc01b806508ca126425a920b0e0a1c2432fc593240d17f62f285e3001e16442fe920b086e19663bd87870ebe1e3420d865e886f17f490584370eca1dfc321c49f240d10de7c386d10cfe10dc363875a8bfb1c14384870d086f151c21b45e58bc6003c0198037084217f423085e508ca133c38287090b221c0c79d854d075917f603080650c1212d22f1c00f0e221e4c3b3920b0f02127c2f145e5806600dc2108a1b0af611922f1c6590f31003e0be856900be00342f18221001e0ce4059827e801f178c0be8033001e003401b8f4d1db605ac2c0858d098a119a2f1c17d001e00340b442899dd6148c14445df9a1a0aec69a45db8b1a119a287c57b0b0a119a21cc5411119102e09f8c6886c316b480a40138026102c10c801308160d8436889b504de1d521b0c36108170184032874f096e1dbc3bc84390da21b2c73c874f0ef2143c33f840b0bb61c7c194873d23421dd22edc29f0a82164c1098fad06021c1c334920b0eee1dac84884d90eb23b943b6440b853e143c2c98061001e102c38f82131f5a0c04383920b02521dac24f901305ca338a287c031006a0c3c18c89e50e3d10e62a090630dd50a862a3854f0e49023e2c9909c8027004c2b4822100c2017c0318065212221a4741401380c63ed42b48221001e0034008801300ca143c8b6828304fe07944648339011e05ac26d80a386ee3daa047c06100ca12dc00880630ad2143c14181e50b56023c17e8af5006600dc50d84c5099614ec29e85db0872028c179874c8147167401b805f00ca104401883e70b7e174c150871d0e36) (ReplayFast.packedGroup 6 0xa1c4774911986e308c0bf8b9a915322cc4848a07115124264848911121d2a5e0608bc2952b144c4db807295272cac1188ce09523275474282dc951f47cc29785ce951b06047704a8999222e1467f8e2f030229420c8c19119152a1672c84df1cbd2a066148c5705d2320a53fc0cb185231346438c8b026607cc38d4a7180722eba003cb41018e001a537c0c1018e2c0a003cd1719622d040f9822f000e17921a7cf7306ee0d3c2334a6d9f8602d2305c03b0c1529ae0bf8d0894d305fc6134a6782fe060c6104a6583022ee2531c17f030633ca530c4f30b16074c16d4a5182723ab45b94a4f83022e624f3c26304ce2e4a492c4890259244e61f85e51961205e294853507c11fbe01e8039177507c60f887ef03de36923f7cdc703e307c40fb8d9c8e93348c0f88d40890b12143a447c3833212323e0c1fb03c11e9e4f38ee912251be66448c850df2314a339c49f0ce641fa3cfc26f101119464098ee90f8906b615281ad0ff1190e1ae8026835b0a9432187f10fd606b473385711f4d06b633d86d50359190e15287eb0ca218243f787f30b26190a328c2a50fd60fbc15487c10ca21e7c05287a709ae1fcc09687ef02362eb479a83f919d51e9e15382a5212213940f48f4b03ba2f52328c7c1054a205a1f7c2a50f4e0fbc32887c10ff21f0c3f8881789b242443e8c4e50f9f077432347c38fe615043f585931dca0fac90387ef06d2126426d8ea88ca30a941f786510b2a1fd2328c3ef054a1fcc1f782a50ff20fbc1528a5124161e9a1f7c7a70f86482c1f78815107220ac46b883c87df161c3d383ef0f86482c50d8569054e0aa42c58651101e2094379882d0ab60eac79c880307663f3c41a89250f7919462c9858705321944406880b0836495a328c5930a821f3c7bc836907d6208c46b87d087d70fe42ad83ab07d6194475c47d18b263b9441747cf8a82164c8f486ab0cfe19a436388288f871e9c52787c3209a0cb43e787cd0f8a1f442a086690f931aac8f447c3949e0cb43e787cd0f8a190c3e443ef8f4e0fbc3e1826f1036205c404859b893e197c41043ef8f4e161c3e185bd065a166c3e6880f104a286c41688390836164c1f747c3a09a142a2cdc5870b36286c26c87c50f9242447a0849f20960fcc3e1459b8b36297e405882b14bb164c1d6c5410759166e2cd880d14b7235c417459b88360a6424f8a5b102220542cd900e94b7235c52a883c94b30fe432a4a4f865a1f4a3d3ca4f0f3a29643d3832f0f5d296619787a88f3b0cbc196879c8f4f293c2c385690b9e0cbc2c98a590f4a135c3d38fa70f4529662c9849f240e1e8a52ac5931d721b4433f86c6949f0a942c3879f06661f047e187f30ff2164c5278a518fde127c90387ea949f135c3f88fa70fd51a160b88685004d1ba637483190df511c620d847120fd29361d98ec88543162c1504a4980162f9a523c5810b1a117a09ec13d0282050c6184a45888e1342505c081010e09fa0a6d15b01e2053474d8f830f0d2796036922e93ab07040f248d187fe23422a4c0ff0a91272e2e3817083ff01140ff8072938f1a4435649bd837a075a4dac0ff0b1e15262a48170931f15742ad8559123926160bd8179187924461fa8918887b10f440148f1853e084c18348d187ea2342475cb6918ea05d46a348e187f21f6246dc06b00e20a5a030c06113160fe44c148d3805e00b40148b44919334dc68882b918691be61c186f89183447c8908170911b35d464d8e0900022e3a437cc83057237c2434c2a703a51e6e47588f10b263ae436986910a8247a4469466b884e47ca1dbcf630ae219aa1dac3b5076d1e662d68fc28f2f3abc90147938b1e117c1a9804a85a70b4c005806d04060b4416c446d9d8619fc7dc84fd08da16c23c8c1a11dee12fa3c6cc2d02f22c6a3a1c55d0ad51ab62a183ff0d591c3677384628b4b156c1fc85a48cc70c943a141f984020b5a0dcc1f90371169627092090ad5105e38685a5082e198a3c3c07b02d11e06014802d168e2d2c2378b288eff036c14b477b81e2066c0b4477983ce07a4038802506f119561b6855f0756106c32a83ea801b003476643b7801a0eda3bbc00d131d1dd600689ca8ee300348f04375801a0dd23b7c00d1cf51db600691a48ed700348b94767801a4192113c00d044d1d9600690068ebf0034791475b801a3c7a3acc00d1a951d5e0068ef88eab003476843b3801a0eca212c00d08491d4e0068e90804f00340134073801a01ca305c1370c151d460f781f71b411d3e09a871a8e9b230446a831b0f6d0ee604483b88e971624732804a8e3b3f1c38e86ba86df0a041b747498b1216142bf925e87e70eec1f940d581aa2612292c5ad0a49064601f819085970554165437b81820dea002c0c500090d1e0a883468e870a946014355805a0d523a0c53f23d51cfe2ca8f628b3b167479b43ed80160fb21acc03906b117460a385d08e7b153c5714193828e064a323c5930c8d0f5e13983d686c3135c1b0473b817a473239cc00b1f251cde0058f8885af002c16b42dd80160b7216cc00b05b116a600585a887a300ec1e84735831a3fda398c4d7138d1cb610b902c8ccf16e4333449d8a621272395c19b24b91ca62cc90688e4f002c8d54725801641aa390c59521091c7e2dd91fc8e3b166483d471b805e446a38cc21711911c5e12180508323))) (q (q (ReplayFast.packedGroup 6 0x8ec7c84031806235945e7835995e20d62126c2810c822ee4734817d09b2008c65c823b049a14ec90683b901fa330681d83e699730a0473486f91952193c82582811cd235cc1ac8c191972377265fd11d010d32e6069890904ce21ba3bac1511e910b3684885692195021e140833b064e021c11f807b20563d040b6817101e203dc5dc92270ad23f0c1e3850e810f0ca4851832706720cec19482811972021c3868cbf096a161c07e805902963f0c9138774810f0a042c28421059a3f0c2e7816d010e149c9138c3104ad32fe194833b06720c9c65c8bb905021c34233858f096a10442e4806d197e14ac37c90732142483265fc4cd1952008c1b14cb9850215ec2bf8fc30b9e149c299853104ae133465bcc31244e05b265ac07b059932ce81d83dc8a0719f425d834d0a0532a62a983e2962305d45884ca18a4e3c2264fd12d0339325629f859520ce3bc2644cc4f23a931fe63f84ba990b32147174c5b9af2370c15c8c5a8bcb07c45d780d3080a07642f24c859bfe0b9467f44e78d0e139a63fc47b212121be4378d8a849f33446f082e91b3d08f6127823c973723dc1fc88fc8df314ac8fb45eb8df22e6a2f2c11d189a179465c40318d6617ac0698061121200c47ee8a0118eb0ffc4e148a9931e22a2176c32d05d9319e75e8908884b009c212835098bb04e46194c49921237c46e3826717e930ce09f8c6e9863052c25a807123020752615c95f13021f2c4b745df8bbe30ac61882b518652bde6248af718e20ae46c14c57829644b2617cdff1b1e0ae464841e3985e078c6924c4995ee0adc15a8c488ddb1bb46c04c43823a361a5ebc5410a8a405a58ec54121163ec232ac91f1262250c32a893895ef35f463382bb1bc51d2601f803d00722f5a064c749019234e46a782e5195103260648af6960700ac0178029163917de0ea85fb1605031606285f6983b0e1472483831c8130060c0817f180129c601f8a7095db11ec1408e92955307dc0f98c4295032aa460e81351861253e436887291a3034c0308909053a0a1c10a88d1119616642b04403807e00ec67a40d3a4520fe44a740a989760a0425a806d0c82001c4ea81f0800f001c62984bb15da03144ea8afb150202a40698403157d314e6488a891bfe0ae46c74c4f874214548bd806d17a90d3e7b6834e95d73a745754a6b94d6306a575c5f715d52da628582de963707ac0f381f085bf0b7c6e382df16352bb6099813f19b9031606580c48bef031406780c716750d666ff8c9115da2e140008d8e821b03341c28b68817f2abc05f81a70c06181c2fb810d05e232441ac8c86800b17dc002903316612c66015802d00522c62611c1811901001e68b8d411a6630fc15c8006957b142c7538d33160e031c55e8b3a9843007c8e94c1f80c248a42cc85b10d861af434885d323ea45545204c03851a14825f8cd5717df32c45f5c2e51a812fa6002860295632ac46984631a06a18c25f3c15717bb080c17e4619979618646584a7f94fe31925eac3931e592f3e67f81811c5d18660c28d56870b0e1430c4bcd94c63062571cae31c0d2f0e87d8c25030231fa5b4caaf1dc2069c1788b690c052ee62be874a975f2eb46f58ceb05ce36aa5d6cbad19aa0b8c6604bad85ca0ba46d04ba985ca0ba46d14b9585ca0ba468d45db8b02176a5c9c50b00c224242f583311aae29ac6044b91873a411a5b9c43f089a42440ab82fd00e212d42d6910d09e20de2570c50b15c117ae030890910da17ac439870910fd2da62fb810c96c70ddc25d44f189e23c3a5adc8db13ca12d2489c433152e142c4894a6d81a201e4536435986b22e8a086d03302192be601d8af892273a8c753891296972ec43838cea95f700ec57d4aab81962aaa5a3d091168b15a47a84abd819e2af256bc2e3193d2a5e54b8aaa821b2b5c0864b378b5a424459b4aaf82722aba59bceaf092d2ac65588cce960f2c1c6b44b3383e607dc6864a97819e2a5a594c08122950b7e0f981f705be360258dc2df10e92c1e48983851ac52c0e279858e85bf0b7c0f8487583ea35ea2f5c87507fe22722ecc5d90bd6408a57dc03f007a32fa57cc03d00722e92570cae11a812bde1f88aeb9d46244a571c1f51b2503260648b4095c307d468b4ad9a1ea080470981d495af2b5c65982bb19a1179e7f78b328bbf177c15b82b91a1d0bc663781f5189902a6178840307ee179c15c8b6319ba02a45fa45e7969a2f3c65c80a982fe02a2178cad905e233748198bf502fe179c5af4ad98bca2b6415c8cd895b3179465b4ad7856e0ae465a4acb97e206045d44ac789be37623e1c7c309252b0e01a85ce958324246418ba304d6315a55fc02b21c9102e09e840a957b03346994abb98f606046114ab98086052c89684ab00e52aa609d81390262328a4dfc1cf05f20b522fac201040e0b522f3c5f50bf217ac2f3913307ea45421a7c34f09751016202840107f626fa062caa9018a03345a94aa9966e032469540bd95522ef405e8b36817f02fc55d8ab890db0ffc1fc886c956f2adc5e14abb8192030c5814ab9967602f45e140bf818a033405f8b0c956f1c1c6a74ab182fe2fb2557c13f0266307a556c04101a201ca555d00d20162fa2533c1391d5a069a069c13901a5293e5338a4f172115be2a0856f0d52174c7f64aa9818a02fc5834aa78a82164c7604a99927e) (ReplayFast.packedGroup 6 0x43b2375c621048617dc1a1876b00ba4102373c6e70dd61adc4bf46eb85aa1b9c2ca85b10d861af434d85d31f7e30aa373c11d0dda310a123c03105021134227843f046e10cc123823f04a20cec1948337064e01ec81583bb0792133c81c81711d1e03dc5b48a810d4614bc2c185cf0dce0902351c0ff0b9214ea1e3c0ff069a05ac2b4912d244d0d3674f921084830024025871b15aa2b241728a82846f08dc8488241006208dc1e383551eda10fc2268e8f0896154c146834d07c22bb47b5434da3b20d340de91968c4730dc0bd8b3a878f09044fe8236848300c411b8329064e32247b6843f089a12ec2d584f106ed08de018844b089e0f1c12082810c460cf411b86a305b2161c2e78e6920ad1a8e31180310c420f1c5518241046e3d042a9844b0d4610fc22686eb23b2265c1f046eb8aa62b640ea85c90042483211bc3c70062412c12086210c461a8c14687750502113c219836f046e0ac455c8521016e2e4c446423780620dbc1e3904b0482188431186a3051a0cf43ba8281089e10cc11b8ab917e2131c6018c53016e2e4a263cb2516d605d463b4237878e2a8c01884d30c4610fc2268ad90b92131c11b46a384363f6c75585870bf62b0a311c77500620904225904b078e113c2198253038a188c310834302ae0bf425a82b1073a1bac25a839d09321a8c896888d9c32359c54487a582ee05e458f47758062188412083c7089e12641a0919b067e094c28181c50b9e3a142c382d903aa30c40dd82590aa61d9e5d786a3992a2702120c03108960f1c21f844d089e172c2e682810d460cf41aa85530ece3e0c16a8241197d1d9e2a985cb15b2476437cce6907c11a8e01886210b960f1c21f844d19c6188c129858f0cda17dc15483432082017464b83550aa61d9a310c07120910f1e19c8329078d0f4e0258a7714e604fc38d43c7850239a41e3803107a6112c7a0832705020cec2a983e10a721be41668cb68bd340fc82b43d386520f4a2d1c5270a6614bc524825687a70f1c1e984058a5e160c2e7410b82ea2e3a074cc3f1d462a046a08cb1007603a435185f902160b9446443d38062113421f83c709a60cdc825833b06de0a04193844f0932168c25a807107a6172489684c70809168e018844d087e0f1c269904b06de0cdc19d8281064e113c24c806d0296131c1e985c9080b08ec20285a31e8a3d445c981e7175d168e0be8359138201842748c950b7a2232202cc3f1ace034c6a082b91a2d0f4e2e785f719410f1e018844b087e11342e583c700e20e7419483390bee1be43758354878f407c2e5803108960f1c2a983e1067210fc22685350b1e14e42a98257149206f482481d4878f00c41aac4c509a50b3e16780f485eb13bc2d58e8f059f0b1c3ba42c3965a05d461241c38fc220e418a87f2832b168c2a341939d560752087c5dd0c420a2c04bc26304ce2eea018c9dd00620a0473485cd0b9608ac62783c708aa110c229815117aa12d425d805d00e20e0467683d30562043c7c182c306860b2c0c981951fa2275c0f381c3012e396463382cf0bd2364a167c4051212312403082f5065a0d546d84097812e0ecc8a442c3859e0b0c07a85290a6e09521e9c1110bee006c12983d30f4933b64ee8c4f078e05445ea84bb00620a04734849906820a3467686bf09ba03bc74d80f109963e0c3c38ca919ba1cfc1be8cf3979e1862676c9dd00620cf41a083c709b2054462782811cd2447474d80f11f0605c4044807b195233741be8c8493fb3db48208ff509690f1e4ee83c70bb7063c16543c7878e27746278031050239a41a18157096a01c41cc8b210bb61374210870d00160bf22edc5db1fb613644fe4cd1906a20f452a8826996b002c82e49fd80e201ec65a87a502e21c341e98021001607521e3c9dd00620cf41a085cd0b960a341498c4f078e3db47b5867d06ee00940f043c7a23a2ee462782811cd210cc1e384dd099608dc4fe82398472092429d49fd810e35cc654837d18a50f1e88e824d1772313c1408e6913fa0e64228903b096a01646688239078e40aa668c087190a0df42a983e30eae32fa4fec17d051a18bc21989fd0486311c57d875b190a043466849fd810e0f9c66a49d78396126412983e7038a325464289c1938227f44e083f513ad338e294853704b117a60a880f30bd203d266ecd73171a05e47114cd586fa2eba590c3e7010e2abe1be8e5893bb42448258e628f5b14c42e747a5a292027239fc7ad0f561e9439f87a28eb735cc71181771931188e2958fa08a07149c8d340878a06021c61d4503a39e05e40bb8b20810f277459e407d9a9230fc0bd8b408063021c2e582811cd200c422a845302a212d403883290222006c07985290a6a0f7404e83390eb500c60188251047e021c627807d1eda140a03ecbb9010e1734018823f0502094403e809d078e092c1268c4f1cd2091c3208fd10a760ec426e818f223a08ac19b832702e200840f48a81183a188a540caaf1501188e0f88af9188e3344555837b8bc2188c60c8ddd06f63702668cd57172a32c265fc0ff22ea483426c81689973172c578c14b20b90df621e83ff07f21fea018c0870b96173419d8337067232fc018424d87260df2018c32706520a04320871900623db412684d922ba028a126c023014500c61408641177239a4825824d02da132c65480310477)) (q (ReplayFast.packedGroup 6 0x16ac2778005050239a41f3843f099e1cdc7b58023226102a612680c9077605f400282b1086600c41408621209639a405483e720ae205c21f80bf0c862a4419f8157067a03140748063025201f45758a6714fd03a616081d30b9600840948190817f00141408e69019202a440b83e7099e412c1268c1d160600c431083bb02fa10cc19d83370672031417882db0b0e275408681f1017e03a45408afb1dc229fc0ba89d685e30c940f681d2815300c400280c9050239a4310835308960e640259055096a41040ab814b0c860ce4054810d244e161c16682da81530e6482082811cd200c400280c92096188425a81570c860ce40a5835300961104225824d001610cc2e5874b149202a40ddcd73193205d45c64191a44e46b413e821f236a171c34240c981920544227836f227606440dd833f19ba2aba0ddc0c902a244ec22791291c72341c1728e06832303240a8913b089e064473141a7845e36320c8c005001603240a8913b058e113c22185cb15fe163a085c97f1a5d0326002803105021884064810b034e190c0ab833d0376161c0c882dc83773f0c2e792270a5e32d20d3c10b000a0324310828100620cdc19c8a61021a161c16d819183a600840dd9185059a489a086c00b0b9e2bc411e410b800a03241b7817d056210cc2e584d90216134c5dc808706fa04341f782d92076055c25a8f6d20a2134c590410d98f6353c5288b6e821713642e685cb000a03241b784d3066e0ce4627800b069e0c945dc86210502002c88e8641197e40c40f380cd99aa35cc78b8ba9058503263108031067e0cec3214005a14600c41ac83d7000a0324066810b0c42450a085cf4102da3b6c5ad8342819b0d640648f41000a0f5c3108031066e0ce4848919f209607447ce90910502126406688d10e7d0336848824d050239a41dd8433019a2da458c80c501d2042c53f40cd88961462064c00507ae0a047348359006212642e584dd099e2ee41f38c4f223a19041cc903b096a17940ab80c9010e1cfc30c8bcf14c6293c4468bff056e2b2a064c3090655001662b8004817f0f9c226881719710016002817d07ae0a04734862106b210cc0188499017e3d0484892270b8e412c1268edb02e207640108b1903ca2bec03e8cd1019a112c5b980c9021a3212066c3e706a61c8205fc00502fa0f5c3108359086600c42e58191019a113421f844b2286313c31082811cd2205c2c78f7705e2190405f40cd80620d641eb817d000a06441408e690c420eec21983e7129e0e647b98a8122f607641788c53111a033408e81a7169a2fa462642f19ad2177c4464191989e01f6263807c800b315c1eb83370ba20a04734833900620cac0be83590dce2a041408e69018a18841dd8433209609340ec8abd163232140d386030c0e001417881908ba3315c018862106b21744848904b03b22c6412683d7050239a419c80c5066e0eec2198a811cc6112c5b489d701d205d453f49d796f61c6c5bf46e79eda17941f3844d087e0c2474745e59ee63daa2e8c5cb050239a4018832b06b21744226843f0896205c7e445d1977242641f343d78c4200c424c81550676410419f913b1eda076437343598c42450c1ac9091209617444eb828106de00c424c834317ae0a145ad8edb18ae0f5c2f287a111a33d144fe45e58932179470c87a51acd0f5e1428bd7033a0f5c24c8baf0bcb307c1ff83f90d6e270a2e8c9d706b20a041b7803102aa0cfc1a0913b0ba241047b683990702188416585e509a6058c2d08b4703ce33545d78bd701a6018418988d11991179631084330a1e3f0c0f385e5171a32640bd8e2293af0d64310828106de00c419d89d709a60cac0b18337067242448258f9d2122058c7a28b4703ce27764ee89fd94d618624eec3c7175d275e19d835906de42448258519155d0d661aa83588bb72f3c6b4435986b20dbc01884990bb6021c1be894f068639ac57b87d70fc21f644e087e68f431ebc3d487a30f4227062c98f2a929f055c89d84b507322c821acc355050219045dc8339066e0cec018832b0b9a0dbc185835909ba132c7ba435986560c2c13f862102fa313c0ec894f06b235924a7c37d01a6242478b894f12fe099c4cbcb11173d25fe5ab817518c5253e0f18267178d2386294853507b921a6294853507c9190e43482d8884b0ecc32184248e971d2c660488d91c21f82434c86905a921b66b28e1702f22e023bac53720111bae1358d988d5f1dac16c46a398b60aec15b8d7687eb164c7b143c790da253c1fa887e869b05448174247807629c211ec569244d08de15382da835300fc01d8ca6806300c425740eb96a605d462f4077970201dc608404f949217da018c4330062113c226843f089608dc1408621048e01ec8158553047a13bc29b80eb2096002488286af067e055c19e8a750eee09540d490cf05622a440278a7d15a604e47928abe847b00c414082372056133c1e4855300f6091c22686a3067e055c11e85c90b9a0f1a11ec07b089a113c74f823d069a05c42e5806301ee2dca351c031050208dc81584cf0792154c03d8247089610fc22687750a6617242b285cd0d46163c126817102d60d4411286eb084a45e41a091b48eeb00c414082372056133c1e48553048e1884226844f093208f41a682d50b563f8c37346af8b0614dc2c582d90bee1abc376c28d1e66) (ReplayFast.packedGroup 6 0x38bc1718db8859f19c423f8479059e0bd6226916a859f24dc07b915900f60e3a145c44b244503d607a84db09ae11d401885ad09a2113409040f5806231fc2d6833b059e29b40ce80f5072611dc1bc82f5089a0a2a07ad10d01ea125a17ac01f126e026c193915c859f00c42d685cf20ae112c59b80f5884e134205bc299035a0fbc181407980960d4c8238869081100c6203924900620cec05b85ad00f20b3c17a8c89037601ec80d816b01ee110203ccc89059e02dc018833b01ea398c19b8c7f0b5a0bd4256841f095610cc23f847b0b9a2a048cf816d02420c9c39b83090616114460e81d7077214ac2aa82f100f601e40b58359048e180c07384c687733b3c29d83b905e2406c5e68912859f40a449b80b700620cec73189051e8a110205bcc8900620cec07a84990b4612ac20f85ad066e31fc16782f5086606ec30e901b00f6467c767816d08a205ac3518379064e03dc04f9159077601a40f280e915c602da2d1c03101ea16b41a389370676168c0dd816d064e45622d1c7a90f460fe472c40f581ea40fc7f140f59d1603d4018833b0b5a2e440d3840911e216042d185cf08fe1102478c5ad083e048207ac031067623c42d68b9101e923c624c82cf8d6e1eba07ac1bb059e03d2468d1cb1a8d0b3e2c082ce8c0f3e6c303445582b61152205c139081522a62dd9200911b0cbc47846e581121b923fec5450ff91dee040877a845315048f44083810608a243ac13120b11dd6297877490ab07dc43a47a1865226fa386c595201d194e2cf86528b5f156450343758b5e0dd230ec28b037517ce686822f16710a8e151861d174e06045de4441979a1862145c58f01fe1102090cfc902d9034630c8a6314c900c619b803080f301e40688aad21ba443c7468279041903362bd921e815b099c06080ad0be60a2a018c031033606340cb8081024212ac2d68fc32122173c9248a6d221a069c05a852f20860de40348ef30046079c18480f50199069e06b8e68824300c4040819b0b5a3f0c49b80b480630cec01881511d360d3400582c7083e11f426d8a8e806349240908bb908fa1c340d3858109b6173c644819d006203dc55781bb00f641841b7c32702e1069e0908bb908fa107c23381a7207240ea0d3c12117721c34072841f08fa3f2426d819d01ee3f0c84885cf23e63b1c1b782af0a9229240ca89091152374c0d38b808e9f125c3a5c39306f10486090847d88fa120c0ce41218b521c3439f8043024203dc23c800d096e462c0b8839900f60f9c0dd837d1c5e2bbc2c783ef0a911cfe26d819c8e1b136c204839d208e3a2c0ce84830e1a16042d185ce8e1b136c0ce8483207e3a2c7f1839d208e05f420f8bb91f92193c8f98549058a1464000c3ef1b162ddc6f88d5715ba0004641400d861200342c746ff964e08bc64e46eb85ca0b8c661468b84ca2d3a167c58b059d13de34584f684ef2ccc68581f51a4908a613b82288dcf00e460646a384963a3403481d28d3f149c296827c821304e4084460780a607a415382d68bbf08042ef42b598e631ac15a8c4a8c073a9c1ac8b068bcb14fc2a2879a8bbf190c0ec40c381e205c205bc0b7018630622edcf4102e117460708e6887430e8434f45c99e8211348f245c793620c4c4be45a38a5e40ec2268364819705d45a140bd819602f2075c0eb1a550fa61f48c5a8a8f05d458a450f9ab6358c570871a898f2b8c5e142af8a66149c12b85a3055d11560af84438556009a220c07b061205a20e5c1cb1a9d10fe1d884dc87d31a8c62c82b518810f5e2ac855d10a9032e0658a6e86df477c24e43658a4e3f7a1accaab152d0d3e6f88e11056e320a17ac455059d06560ca85470dd63732178c2f1089a10fc22588170b1d0bc65dc8cc0859735946468175170107c66568185178d04360868c7883972dbc0ba8c7a821b2fbc5c78175193503a667d8dfb05ce36d2064c52d0dfd02fe1f3801f06c9001600284ae816f39146838e070e9e393a054cbff07d23852018c5270a6217246594005800a00c41409158800f15642ad8812800b032400280a914f602dc05f844b20ae188422780071e8200c42e7858701d20b72064c005015202dc0038f41064a05b205fc0b7017e03242c38585000a002c38680a9000e3d040188621096a055c16d80e9a33e074a05fc453017d032605b8007050212742e74007816e02a41658005001610cc01885cb0b9a13741408621099e39a41f39055189e4474320845307323dcc3a585e5096a0a9c4ea815703a60a0c5ad81bb03e2001a05bc0b702a212d47b6913b019202a4077844f06de0b2c24c8cdd01d20df42ed40e999ba1cfa064c0b7000a113c221800b05ea412c57f82cf0b96398a05bc005006202dc7b680c90c4212d40ab86428193001405b8031064a42442d584ef0aaa043205bc36f01520b2c24c8281209602dc7ce807d06fa1e847a28cf2816f03a4825862105020dbc05482cb000a00c419b83251f3a03241aa81cb05b6161c7e180b68397074c0c8c01d15e503a6074904b06de02a41658b21066e02a407480050016119c21084dd1f3a143c825862105020dbc1658fc3019202de05b89dc81d318840028031073212d40ab80e90c85043600585cd197d03a60028325073202a48ae836281933a144ea82da815303240548453089e02fe0e583e6815303240548f6d0bca))))) (q (q (q (ReplayFast.packedGroup 6 0x106c2dd86f309de16ac2ce881b044e1f8414d924d086e20d2067c20f0606209441c8541106e203c2ad87f30de21bbc2c987cb1ec61a5c761869b094612842e986ab0d8617042b6856b0b660c3c0e185c706320a1421e80cf03ee154c85f8f7f0a16097c19681dd03d236c2181c20f101e20e484884d9105a1504412841b0b26427a119c93312e2239c1198a3285c313b428d84be841f08641818163041e282450c918f141e164c77289e2841f0c0c20e820f14820b847c188ef1f6a24fc23acee9236e1ff2170c4eb02c628dc2dd8a2b08361c744be420f883a0c0c0b185410b2611d451e8f830b7219847da820f146a13a475c86d30da21a6c33f89d70b663ca445482e113d913a651a88e712660c8c260c287154d11d68468fb2883b0c0c0b184ef0b5626dc113841d145628dc500897d083616ec83f829b0cee10dc51f42278cc2089c39b441d8a82164c51e8fb30da21b2c33f8ed724b2289c20d84c120fe147c333895886070c0c10c899b1412286418d85930b861b4c365869b1dae39e420e8a0f08ea1304291868e883b086426c9091142e1f2c4f1430393b20c0c20e8a2b136228dc20d829f13ce28fc33d84e90b2a15e220ec3030b26150420e831b137d10762a0859313b226fc2a085930b821b44369841d09db17043658ed7097e12f429185770ac1107633f86910d2610cc51087850f1227d414f855b0b4e15b42b585b10b66033c0fb83f70946107431f8f6514651076276841d0d69275e2a0859313ae28a477289fe860713647a083031456276c2a1909114821564500922b0f96268e8db856a860713647a089d90606268c4c590910b263cec27286d10ab2191c33f874188da0b842d94303863613642a085930b821b4c36886cb0d2239e4848829f0b260c6c7a083030cd21d024f6c9ed08da27fa4b2c21912c929264d8897d127e18c48a34a3d92d625c47728958937f268c4df8992946b15742ac893c93b316e42de89b08e8327644ff87411479281e2d784e493cf28ac51b907f140127762118f948b4f150c2d349d7944228d43e589f491bb160c46e49bf9dca26aa4cbc569006526162c3905c92ff3bd436b8fec92c32e0c64781751acd23ae4758985167e05dc59149139bde244c678494f859e05d417a494b9e8240aa490c0390bb1244e1738dae8afb099c1358d9a815f3acc05744a5894a277a240c57d0b121204025481780960d4c40b490595d22a6a15ccd3d18760ae468948f1894a41b246ec57d0b1616243c948c3893e277a45acc8d1bf60adc70b4887894a127c4b048698e7230843574217842e42f23a8c1f303ee1d448558d7c8747168c1d147d5807e00e45e0474994d22e822efc5df0faa1d22428cc0719e205fc6aa466d851a3d341a1866d04a5030e03d80c2909b461c66e47d58bbe0c8419188bc8b8f1f542e383230636230a2e3c8ef062e26c20f8c1e9032906d60da81f12429070e0e185c703860c6c190894a8fab20e48b487bc8e931f8418f87bc8bbf23bc41c831d12f90f0e12185de826f04dc3a440dd81ba0f0c8c147498286328a3a3cd3b19560b9c68f4133827e04cc66b46a384ce098c5ed43c39f020f0a345c40908810c463fc87e706221efa301c06f0c0518763c382528c1b15042a287be8c07019c20845eb862626622dac06b0b6917265428d728b4706040c18bb28a1314244434135826a32aa2a4c4a5093e2482295c8dd062e267a287c39707220d42263c323116911fe18c831f0fa911ee7188e2b09be354a23bc7d30e8e241a23ac41b1efa2822228ccad1abe11bc6b5444b9c3a351426f8e16888335c472b84df1cb9104e078925287c72f240c28cae87732144137884c871f415c90842c3858632b21c1c997178d0d665a88c5502ea348217ac2f504c6099c58242f58d162c2a167c9e718a209945cc424185e625f20dac1b5030205fc60241b599de060c5da41a799fa060471641399846309a086cc2d04c630d207ac04b07062b9205dc5990b2e25a2056c4ab095a447a027c5310a4e0f8c82b844b09a100c66b88d0502fe305a000c339000213bc018850b0b0614bc19b833b1542448c62e804f240a05142e784d302da134423d83bb064a10cc16f8240809f160c297847f0b9d00066448031015a0e748798413066e0cec2d68c7f08123a2c208903f034e0eec1e58433089a107c26780bb009e47cc07a817d2186482c7818b1b1f9215243278001021a04e46198c3e8273322c38d8c86821b04e4287817516f21c6c5be40f58b5a0482056c2cf021a19c423f8043006203d4227844b083e113405684d3240a0cdc19d8609209a058c8f9853116363b1c1a8819702c21d2460e876f0ed60d640da81bd0656311c11582f5187e2b0462f8c5d0bd50bd617a8139827204ec6a042f586b21d242f0860d1c12417c6ca410d859e00c407a844f083e113405684d3066e0cec30484db209a47cc0ce9227225601a44ea810d19a90b3e167867108fe00c407a841f05e90b3e01880f5015a107c255844d09a616b426b8c7f092e0de47e4915c81eb02b426a8030815b00c419b833b0b5a31fc07a847908fe052c88086710b9e3f0c145905714da0b3c03d838f02fa02b21c7c44d1f921722056cb1b051624dc25b8f2122b201c41c08c470456079c3a4838f0772306c71d80ad1bbd0ee61fc8ddf1aea3174858438f9bfe) (q (ReplayFast.packedGroup 6 0x1d6a125c17100f6084624e8ef30375078e19c8327032a456403481e682bb021c78b83830672148a006c2b30b5a136c2e78557241618a4826818d001a058c7a083131d3610240f1833706720cac0ae894b04963bcc000908706d208441208fb3149230bc157c3f918e908464848c2e82bb057492484db1e82107c2d685cf0a5e155c299852724160abc12b866b038a3ac42c8844d0922142c0cb821104b7017c4a7840c84831b4c365869b1cf248fc27e84e484231acc4848b1d09ee25020f1c2b309b600347a0818d03c641841de894a83c70acc26d920b0c523a6c0c688ea801b0acc0c684db241618a4826800d03b23a6c00086b483b30acc26d91b5241618a482685ad1d361ad4043807b14da0674781812302e208942128103a0c20ef4815400d8566107c219818d09b646d4826920b0b5a11ac26983bb0ce20c3c19b833911ce048c32280b1064e00340cb844d08ae480c28583690ef2078c04590e122b201ac034837903b20d14108886f0482017c16786a304c6040c2458db2848324fc49e82f30a2d0846285824104223ecc617805f07f20a1c46a42118da61b44308867f042246843cd42418a1609047d9891f07f230ba120c6d10d96189433f8ed709d242d4455825b1235078e159904d2416107c26d818d0ce20ce426988e7024602c48da85ad0c8a003422692030ef2115c0cb832705fe0cdc18785cf0aae05f482b83f1207e0e440ec8379068a078c58e8a3f11de090439441e38a160eec219836103c6253c02f41e39192078c1338bca86c302f458d846705e60d82233c8c917960cd431d85f10e76179c58b436188162c0c1b08467094e18fc6fa45e9883e24ec90140b189a6107c2d684db0b9e14bc19581ed02e226d403d80b108ae17a40ea48e7883e16b426d85cf0a5e46d4248819d089a03fc00680648ce3134c159841f0b5a136c2e78533031a46d49058629209a239c112815b02be0c342128e9b0b023abc23286711e06035491348e789a60acc20f85ad09b6173c2978533209a063490588e706861484091802303da05c44da807b089a480c80c88db06f1239e26982b3083e16b426d85cf0a5e14cc9058629067a0bf4122903f040626d4892845720ad230e47e88fb11ee103c47c48a99b5238341358bfa905b34fc0ba8b608f93413490585ad09b6489c035893724391c7632290b70921119e69d8c6902ea2d7222ac38d08d10d8601e803917a1047e2d6849106c247ea08ac117022a3ff408f418d8566482c2d684db08aa413431481b106820cec2338785031a109c0c5871c831b0acc90584d1031a06540f48797844a07b23c2c8fd11fe297447b44678566136c1a0833f0362482c314904d08aa062c23346c78606257a278c97911fa25ec7ea897c88cf0acc20f85ad09b6173c2ab819f24164434278849106d21de40b184990eee142c10681c508ce1b1c3c28f3d21691e164af8fe112b51b1e4ba84b112e5119e35b897c88ab062c19d8341067e06c415984db241618a42d685cf0a664134363816302b60894186811103d206342c0858d0922267459b84970ba20e4c3bb84550a1612dc0f583450866119c26983bb0f0a1e5c15b834f05ca30a23cbce110f130b94674478595f2371c6378df717ea37fc01581030712030431f46c783620acc26d920b0c5241342d6831309e21b1c26884270e3b0d84379c4970de33e943bb46c79bca38341728ce489e316b426d85cf0a62413420f910d09220e4c1bc84f1089a458401146b5883e1e5c23046ad8842118a34bcd9717c91a3e48b892b11ae24d2070c0e10a1e104228dcec30a361f2233bc3f907fe26ea33ac9670ccf09bc272464992c609bc4a446138812386224dcc931ad605d45c344718936230a159c0cf056611c44ab8a5d12dd15be3698691045111c615980cf0ade257c309898106da19244bb849f08e119264af898106da1364002849f1c9641147304613a122136420b89768b3b386426f8d468aef1b1c04786bd0a36303a2b7ca55019d0ace159856f0aee033c2ce8a250b7b42d433c869121ee28ba2cec4d9212228c40b183a91f8e269c36189c713a515de159856f0aee033a2caced7216915de190855b07f22c722b7c9f306423fb4368867f234227ba159c2b30ade033c20b80cf0aee033c2cc849f11ae3d8c5214577a1221364236c8d71471105e1fc8672856715bc067841713f6106c2dd85770c920aca20bc4d902c642444cc8a050b7a0a7427585590b32105c23689e90d56269c35689c28adf033c7d986d10cfe127c1fd44a3850e15ba23bd1b1133d0c4e190831308ee128c272457980a618bc7cd825322720d0a263c31b098d15de33b90c88a7f11dc190831b11e910de18e843712990c7618e831306422312291c2670215147e6358d3d02ea2d7a274cfc711f5128e2cc916e8943257c18e88d485670acc50143bd852a242a11ac02320f908462a28287042208d2046c08d0c260ef221ec9290a0a287a1d4c3a9141910de1898317117d0fee2c985b08293052482e436b863615042c985c3154e1b4c368869b0d2219fc79484fd0ad616cc2d881ef06d60fec0a1826f08d110762a0831b0b2613b2196c5410b263112159c67f0b3214fc159843686070c8418d8944819f083c0678825101e058c41683ab08360c0c41b87cb0cea1a5a181c8390a82203c0b1882d0756) (ReplayFast.packedGroup 6 0x43c17b40138cba1e543c7874500261c8a1cacd69192205d45c2438d83e60b7c09e859d18f20d845e5838912422d021b0c1830a8e2e8a1a2cc790bce060430c42f787d60b0c17b8183030a328a087caf9027a031458c82a305860bdc1d1838d0cba068408782e50dfd0bde09e8b1916e22db41c691030cba17e40d08c35194a232443a42c3839624443838ab702ea2c320ffc3cf0782485a0ddc23901b60c9c19c83370b9a0bdc0ff800d1e8a16d40dd41ff8596042c28f81f701b63c5c006830b0706039413f82670c4604f40ff836107f20d120ffcf17001a118426e81bb0736478c8bd81ff09120b0a1a2c03909360e342ec8b3d0306137c42942f78216036c78b800d233e0c2c8bf838304fe099c31182f708c20d8481f88c303a20ae4382869c85ef036c20483cd077e485a11cc0db06120c9c26284c90996059c2e584d70b9a3f2490b82391d36434c22e80670c0645242aa4239847216a42aa83e706be3dcc8bd81ba8473180c2049127079a11842d441599a6e0b9c68e4153893e19da06dc00d02b2036c7938e9b0c4e054c11c91e319b908fe6048a631aad036e0ac834102b2186c11c823f001a131402884d70b9a036c2778344847f13140434239867205660068159047e08e474c82f685fb01bc03882fc86f711342d442f782b20cdc30d84c504161d6a123c21913920d844f1899b0e12285211fc159001a3a64793851684770f1c19889088447135c00241598c36135c006915d099613140c8823b1f321a242d08377047e17340ac822303c2465c28981950a7e388a0acc5a122ae056425d82470282388a123c00d0d122bf47cc87191952079c0ca8785121222d211fc33b04770d0c30d84c5099608ec2e6832b080e08fa11dc397018a00340c8861b098a132c8ae84d7065608ac65485cd05ee191486990a31d361dec46e806f00da04bc11d8377048e45ec1b18f6b05be07cc46981e506f50bde65480c5001a042c28f82cb1e2e034c17b81bb00c2147c0fb822b0c7e01ac0378381072a0e6c7a2910b1606091c308463fa2ba0ddc8bd4397801a064430d84c50996135c81f860308123a6c195917f0e32154c1f283971ee6465c28981ba82b300343448f990a2904de3448afc826b12b40ac4133826e04cc09a8d3a8c77065407488528c4f03c43c34623800200120a9c0df02a50926268848107b508e606c921881b7092406d91c5087e08e2111c71904fe088c89b461b801a05b2308d0bf06620f1a2f8c15f004d05760ae86968bd7107c88687770921179e1c58cb089ef099c13184f686070c0c696459d96b231940ba8d3289671e340bd8b3486b332040ba8d5485d303fc8f342c385860ba41ac420b84164502253c21b1f01093e0af8225061a161c259418d849e063221bcc7116ca05d46a140cd894e1bc406643678b02107c49d8ea8822b045438e424f849e0b941718cba81d303a41b384368a472ea43758cd88a2f0cdc19f808688bf107c24784a70922254c22f44f7929e2eea1b3c4df1a0236ec1738e0083fb07f41b34115883e0452278c82d18d90576131815c831b06346f044e99b4e37241328bf6898f167470f41a5826e06943a343d380960f4c38d817514a50c0e630817516a9094618185eb0d8d08fe11f82510a75043e3f7810e8967123c0238764894f15ec2bf8490891737b467782e71b5911de3018e9a88cf021c74c8342887b0b9416144379a4232b41738d3c871f00fc3734385960617741c2838f1ca910367a68f8b052d0e2e598817518510e265e5826718f107ce1c48e4107163952065c1f3155207dc0654389871a0e22205cfd11d6209ea1f5cb09172e05d45df413d881604f41f5431d83d2079c00e80690169050621b831d098d04de0a0813687d734ec09d813f18710ace58782b317890e261c48e42871f0e1c1c58e3c86df014c7588ec4862700ec01c8baa856705d45ce424b95ae328a06bc0d71d2509068c3807c84231e9431141d98c0640fc17e418d99be0b9c6d3415d84ce2f4a082c02306f20e44757838f0163082440b400d8566482c826800d0162259408281630cea1e140ae91b112d105764b285930d9e0eb44aa410585662594826920b118604143138968820b164c75c86d30d961a6c76b8ee912ba42d44ba40b1801a0acc2d684db0b9e155c905904d0162058c7a080d3020a23fc4a69263130104162a0908881630acc20f800d209a482c2d684db020a0ce400084912406048c32283690ef21ad42f480b10b220c9c278850b032e057402f8287117e22ec1f588b682bb23fc1d688f6820b063433881d8801b0acc2d684db0b9e155c826818d2416003408a87c902ba109c0b18313032e084412083390002421c1b4877902090906189824b14920dbc137843c820b09047d98a4906de10f40828ebf059e31821b7c47709c9092e2cc8fb30a821b4c36886cb0d2219fc73c84b3247e1392108c59903c63ecc36986d10d36189433f87b10c36249a0f1c92904de241a0aec2b3031a00343e4812309b616b408a904d241613440cb81e3081205744848d65191a0b2c0bb807b20c20dbc70b415d84220574830902b064e0ef2108c31303da07a40ca83391151078e159818d001a1f2426881970246136c2d681150b9e4134905824b042205740f18344842313441088345064e00048dc844106c3086449143458a16))) (q (q (ReplayFast.packedGroup 6 0x1364107833700f2066c076804b06a603a426884d32022479c40b407989de13cc31084af03ca29842278ab5150e0b9c567405580060c9402a807589ae05b202ac00300260024192852f0a6e188c02a877504fa2bd40348f4480ab13bc2798003001607a4793804b06a6160c29a85890b1614a41ee87931e96091c0ca85491209002600984ef0a16000c19484f30812180c81f8209077601d40f2833714c2136c893820f21ae002402581a5205e10cc02a40758026000c194903f0c060c9419b8a6100f206dc03a8e8a80f3449c02583530b123c9c80e902e80eb0e74227807880a703bc194858b09e60b6c88881d280270cec009403f807e00ec20181a909be33da009c00300a60b1c192830f00161dec078807509b2136c05381ed02e2083c05183390b9a172c505920d0b1e14f420a8235002611241f383f1207e07840ca868f097a19ec76b86d50d021714270849f1261028e02980f100060c9403a84d9014617342aa920c80eb014c0018325058e002c0b684c90191014e029800300ea0c94053c4d90006002c2e582e880eb014c001832500161e1c2e580fe80a70cdc19c80db0b96173400180eb09b2134426984db041e05f405483250146002c0cd8199004607b465f80ff017a09fc54083cf07aa05c403a805315f2037c16281d30a0e1f1c17881eb06fe0e142f78c790b3a02f427b80a7175e2f2c26f82b281bf002c16d858d01bd014e0f0805303d201c45b140eb81b6066419b851f087a3c5a06fc62308c9036e00183251e4e036a029c053046e3da206dc003064a002c0b68f170672042c2e685cb09ae03fc65e81690102282c1c181b504ce0ee431186ac8197002c4c240c98b96163a058c5330a5a104a054c003064a14cc29680030016172c65f40a38652000a010c4710949004e2618a448007036c009858b0a6e0c34009804b06a614bc29b800301b6008403d90d120c245648dc8d5111c20594311824880430c9c06d400180020a02009c0db0006004c8ad83272272154c06c84a7001a37cc02c8f8b0eae173429d40138006036c006901b0b9a02a4830805122b246e4762806b00d2019c12286d906860c2c1ed80210c46004a010c1e103ce0094010919f0112458405140a9864e3e2c08180fd1d92022604484cb02d5004e0da863a8007036c001858b0a6e0c3419d80030b1614dc06d830d00260d5440b917f077644f4219833909de142c19b82df154202f405886031d3612041e9911d1501015638d8ae480270cec86088dd21a6295c54e400381b6000c00984c500aa0324006919f06aa3e5c05480df0366032c8b689e48197086c80c40c981961cd2054c00d00aa3e6400984c5233e036c00185cd01561a241aa913d0a2a3b3c8b681e10cfa13741bc841f01520f541e284571f5e14ea054c00d0d122bf42f28f990a2a455c06d80c9061a16042328499223a03ac2d285df0152386a075c18d015b12841908323116d015600680db0006004c262805501d60cf405640eb8d7e032e42d82ad1e9902b606d8003002613140068055227a0d548cf8f150b961734056864501e23a6c851845b08b2111c23b8a4d00de04bc2c789bd13ca461c12f80cb01d6177c1fc80e481d738443c48de8819707cc06585df01ca2fc40bc84df171103966b481791709032e1898de916d62ffc6c381f50bb102b6001800d01b6004c2e684c500aa44f41aa8f1501963d3414782910b02163407e82a102d60f5423280ad0009032e2e6913d06aa0034262919f1e2a036c26e80cb061a03f452688db0481032e10d8faf11b6115c85980c880ab000c1a18e99041601f2009c00300260d042d0800d1f32036c11291570156074419f916d115a032c2ef81e100a9032e6f28dcb18e62d9c5fd8d851d4a08bc13388a680ab0154006813681573f6c2fd825280ab065402a8b9b07f20c8448f4055991a05ec5c040138006021c2338e9b00de2132001c33b001a08e400190d30026116c22385cb0241004e0018e9b00da08e400680f102d6216c74c86450202467c06d830b061e0ce42e6827f22ea078429e80130916065442b884b0dd60a6c32940138c8a06d2001c00d0472467c06d830906160c9c18782ff03760d5489e83bb0866075c58c8339066e172c2e681ff018a0bc409e84dd083e47cc22b801310b63d2c7a280f704be16d416f81f300aa31e419a86390bba000c38086fd0e2617f4387405598f2179c0c08bea802744f422b800d09ba107c8cf827f00260154065848901560fe40728f69072903965d681ca819704f4062800d0926032c16f838f072a0e1430283f910a606ac1c4859c819700348f186d88157214c45088450cb6227202ac84f110a210432d8880802744f422b800d09ba11ac09e80c5233e0d540eb8b1908660eec07280f7091205ac03a801305be0e341c7839518f20fe422a83611add004e2f2850b22f613ec1c080130ab601541fc8233216a19e433d86910daa15b47f68a9880ab156c075856b0d523b4c2e990b51fda23a41438938802704f40628b19021e004c13b80cb034205bc1814013802606843ea85dd00aa17bc3268371178234a46a682670155043e09e80c5039603ac3a8810f1aba1c6c6ac410f83060684159876108d10396072846b027a031458c84330dc204d416183450ea614040f58af9021e0fdc1fc846907462dc2087caf9018a) (ReplayFast.packedGroup 6 0x1cc40d9804100861cfc78a41b38e62011402c805703660034005805b00ba23041928faf1d550dc684585c486b3016402b817d03660dc41ac817d098a3c521c1c05700ba10421b8c041008606d21acc05700ba104402c804502fa06cc02380430706123c1b881a10efa1d8c1c180470082010c8a982c308de302c0c28358870705f402c805d1e2a1cc425a4371808e010c6b08caf1ada1a847804361841e03ba1acc0470086389c678846f1c650d5e52a8a5d0eb90d1e36e8e46808b1bec4db86f70ab2011402083470dc618ac2b4827b05061b7c14282210dd22a9a1a3c9b70f9e1bda1a2c0fd088605a2196c60703190c86005876b027d0c4e18d8f1d20c50c06109831912fe0c02188c1ad0351023e2a0859307be3ae4369869b011e3ba44144237864608da181c5690e590bde55b8c0116950506035806f00e20502178c391208d0bbe04088d085d3408424842e79f1e3fe407dc5ad01f50a6e14d84831f3903be3d480ef00060a4438582e710ce3e0c7da8227108a214c2d58475113d0b9e45087a901de000c00582910a82164c18d85c109da1b4c36888990d2619fc210887f0b4e21cc2678f6f11390b7e2a0859306361802077c7a911420b7c433831b01de0cb442940ef91423f0c84885ad113e03bc44940559f6a0a3421a8225203601547cc923685bf0b7c19388a11db6424442987cf113d0b7e45087a9108a0c8c848889f0ab22a9c3238285050e076c4cb885285a7033c3d442d1801a091210bc2530a06085a163c0f703163e3a162c0ff23cd037e26280de847b08f470142c38db62eda160c4df1c050ace2ae89a31dd10a86137888e828304942f5410f8282043a14dc0fb1df90a4610c8278850303bc49e427984f20a44445427985022364150899b1f0609e2148c29112460a844cd833302fa0a6c4f18f4b141232f47f342819432206c191881b14320a844cd85930502170a148c29105423ed44cd42a18542222c197829f231e28642c991911ee10a8650c80cf241641344918a1723221412140c6d10cfe1b4c34d85930432278c14d82a10502282410784dd00160a943e584c91d1e285a150c2190536424450487cb142d0a6e10c87730b5a198c148ca1904ea25942c982811eb63eca140d19d12c909e6006881a84ef076c124c285132d02e63ff89d3017200341248163130e0c6c4e88279118e0ca426c827684f3274c2a780b9049226ec3ff8163130e0c6c7ff86d30d2247a44e842778cee184a124c7ff13a6273c124841d130d092626987ff017200344e98325054a3ed43cb8f83121a231c1918e210336206445440b990e202e44e987ff12a20c843ff89d113a63fb436a86770baa3bea05cc0b9118e21c43ff89d304923e0c4c3831b04e3464c7cf40b9817221c2124c59313a502e64e980b9130e164c1ab40b99f6a24343ff89d30646157426040859f0a021405c424784de207a122c7cd0f8a29743e941c7838e325204bc0970aa1043e087831084830f341df8142847b11bc6fc4239a15a0b6211bc55d094502160428142846b02048bb42338f3e1faa118c86b04de2242058c41f2405004e00980b08197004c065414980260522113c013044d037600980dc845f004c65f422d80262932105c0130cd5082600982d283ff004c8f941f580260d1a0f9c01323dd07be009916a83d7004c8ba41d78026486a0e6c0130399072e00987368393004c13840ff802603fa0ddc01305a106de00982c08357004c24341a980263f9207dc01301f50696009827882df004c7e740f3802603ca0a1c0130a7504fe009858e827b05d4589413990c209bc43c4137863613b209ac9f10b2619a2097c3250e7104860c18cd2821f11fc3da83150f65042e11285f0820720fc23a87d28203164c075ceb90b4e1b4a01ec5931d721b4433f86d30d22150435b86470b5e47d42d9803d03de100407540f5823632f465740ef8b263ae4368867f0b7215643a0864681db16042c381151e3103ae0a1845481d3164c7d340df81e2216a06dc749187903262ac84fc815f020482d40a1814627f2034c0a1238201a405740bda1221b12057d12b013e028413d801d015d02ee09c8c3c81530d645ba40a781f21c9a048c29f15b50156193866c8097164c05d403b870e182a017c5cd0479004e277850b15fe00bc01d8013160100ee01d802f0df61bd402585931f0e126484a403b805e016402b805b00ba14dc2c58009061a00ea025c54b0026011c02186cc80771314460402f880a029c017803b21d2012c0488054814f43a4017803b0b16000c02582d701231bb47c64055850a162c16b90a70151012e19e802e80770ce4017c0c9005e17b401d402f805e0d0c874802f019214dc29482ef21be095401d81c9158a2b4c053879b00961efc7aa8f86809702f4569403b819242e440b8354805f0324004804b06a613bc2858ac5154212a419b8adf15a204fc01790fd041203d2017c091009600bc01d8a8b0c8a0c9402a403b80762a32064c0c901b6162c29b830d1e4e136c00240db8c460326240913c817b43e455040a989de1f8c3f28eef0fcd029e11682311495028e07b878680f3348c1358bca80a705b48138eaa80130cec004401380ba016c28840098012066400183370012004c192807500a501560cc8f2680130ce400183250652004c297853709de13cc004805509b6)) (q (ReplayFast.packedGroup 6 0x424407b816b00f601ac2c0829b06cd01ae2d6841f02da072c00185cf0a6214cc29390911d9e0c340ff833b0a32134c1bd8457016245c41f0403d89ae0a447a0841f0b5a173c293853300d600f450e894b00f644e4830834320ea06dc1de403d80d602dc2d684d70b9e14cc148924900e202444758689007a16041bd830d017a2b3201ec5ad09ae424405b8291249201c4048806b007a097c7a588eb0d123e6428985cf0a4e14cc1a08259067e082c32185df1c223b1c0ae4071883e116c7dd80f305d101ae05b803d04be3d2c26b909105223d042d69249083e0244077833b06720cdc03581cb02ce0c9c08a809f00e225f40698237117901c628580712156096a038c50b1a2a31e40c18c1a80d70ce42d684d70b9e14cc2939091016e0a448ae819100ea0cac0358623159901ae1bc806b00e2252c0ea825680eb135c848841f0b5a002c07f81ef02820de201ec5ad00ea00f4048893f13623f0c7da8002807b00f403a85ad01220a4420f859304e23f0c00181cb13563e9c4c942718b2624cc7d38918807b16b423584d71f861cbc8488291127a10cc7a0803d121d01d62d68271127e3f0c05b82ff00e909c605b8091063603bc075c59304e102de2d6846b0122136c905800d209a26bc2e78557016e1cbc399893f127a24641b58902816f413400685ad09b626bc05b87d1136102de148800d016e498c52040b7842a16b40d482990a82164c18d8560812303ac04880b7048a04043f9904d24c620da048c1010fe602dc122821510720e2404881899dea1b5c7df40b7820220e42a081890b8e02da0c4c8390a82062405bc84301d616b413a8e79016e06a4148418981d6482c18783030192154c40140eb81d60c3c169827502021fcc41c854106521ef42c98cca81d70b4c08087f3107215040c480eb0f79062606488030aa62094169880f019e04043f983030f3a091414f811b042a0622080c1010f7a3e0c13ac8390fc240d49188834820304041228fb50fc20bcc3948834820309d423a883702020afe2d58226820320e43f08615106903ae2c982be819303241e983c501d6169c41c8687074a3a5c33c84d7097e20ca075c59301d60f4a064d09107720f141e9810108d610cc06488390dde00f441b40c9883e16b42a180c909320f7427591eb0d561a9c33f83fb0b6216442cc81ff0fce06b43c583da87bb270441f40c9874a156c0588369019220fc7d190790da50ee61dd840907a60e941e2800521220ee431a8e53093e20da064c543019246dc8f54101877613541e983dd0202165c13a8ebf081e3cac41943dfa09a0e221eec3d307ba0406080882087bb0f141dd84091d7e394492484ae87a70f4c40a43db9f8609121eac49f1c510f4e1e2880f1f461b2c36a8ed70baa0f5453c83d30d9220321eac3c50b5e204c2d58fa30da61a442a18fc30e8609121e9c4d710150f1e005818b05cd0f161dd837c8783297c41243bf885e009a085c15b02150ee6080882a874f16ec381422984520ee41d383bf1352127c00283f313310efe3cc83a7877e0ee41ff82290ff226b41d384f50f2226a4905886a877f135c2e58a1b07720ffc11489a910d626643fc849f0b4e068427343b9936208a61148101132508a61ff82291f461b4c36a85a70baa3bec3f5422987fe08a430483b910c6286c2d58a0684530ee41df89a1045226421dfd20b10ca2184114c9c50d5208a21dcc10113263e8c36a85d50776127c03084e0876b241c48185410b2616fc3698691045224021d9c7f11cde1faa1d1c0ff0f0d0e7619e906e808f011c69f439787f23bdc85a4279939a09e452e89b887230e445094395a38e1b4a1c8c5410b2616fc369869104f2278487b8a10871f03dc013438da036085a1c4c7af0a82164c2df87ab0da61a4407790f70f4505be039816e870f164c2bb4345895e110200ac01506890c8600a8320870b0054331410b802a042a113c015044d0e0e00a886886b300543574357802a1092116c01504590d1e00a8684862700541da42c3802a1dc2160c0150edd097600a876c849700543b541b3802a09720acc0150ebd04d600a8758813700543aa4073802a0eca013c015004d017600a807280b703fc029405980b22e540ac40598496329202bcac71ba9011e1608dfc808b38cc26f8e2c8087129c82a4041801616b410581a909a10066848800d00320104021891f24c611d4271404380320104022804313262a7c48c40438d6e127c02185ad0a82263c2c986cf0b7e1b4c368869b0cfe1e9c20f87b0808b0034292836114aa010e3e7891480830034502891d0a820c4c2c984e50b7e058c29286cb13f227c476b90c88033003490580cf0032281452a89f080333ed42ac801913e6266424f804111aa18ac0ed84ff1405010602086bb0b6e280a020c213062e3d9a00ccfb50a82164c32386b70b7e076c24f86d10c5604d44c888cf053e0c0200ac1b306b201141b081b3000a00643c180150ed100660d98356802b00541c180470082010c1fc83470585005e1fc8bae802b0e140c78385008a003426c805900ae016c02e88c1064a01141c2800d0b96015c02c805b09b2017446081b30032005c0e584311f06005404d82a5061a0e1c02281b306b20d841c1805900ae016c02e84b5152a17221c3c5390a5a0e0c1aa844507c10e1602281b306b20d841ab87148367) (ReplayFast.packedGroup 6 0x6040d1819f05ee069c80d8b2b19f6037c1aa913d098a2aec1dd8433011e216c11580e7012a3fa408440fd8712060426f8d030b4634047938355227a1314047885b01fa3f6a025c2e100960a4416f8ebf129a481c4a242e184de0b7e0d9894705c2251c19783530b5a0a7c4b483671f8623e416f829a86cf25a41a9804b09ae19247d3895486a7251c0d982e1065e0a4425788871c660ad6001829a818f031c15a43519f7606d2130ceb90da61a4432b854107f2427c13085750e3d0d3e06487fa868b006c7cc4201840217ea188d24906890c160368c9e85ff1ac43658eb90ae215cc7eb84bc8167136405941218242328c5df81851a6d0b86137885885a70e6c8bd4279819209e2161c9df04de2642121c2430efd05d60ba818303022cbc8958bb6806f170c2e285710ae6147401b830484cb304c26f8c1484b30584190422984520ed212bc00b1a4d05760ae84e8849f15041b8423d81e20b6a11cc17704c908362b48ec4840f08f466d417f9b9e2fb40c18d3082432b2c0bf812083e3406c8ac919500ce1b620e6c1cd233e08b2098c02b026242fa03fcd67170625840bc807f1c3106ee269808f09a1015e02b8d30835f1024436411f9e8205b2066d0b521fe43da04ec26f0721013e0648800803706ec0d9800d06760d040d884db2416424490282450a4e14cc027801b016a027412c80cd02c6089426981f0819b0a2c2a0859f021e17043658e79247e01c606487e88037136c02784090b5a42440dd81b3001a0cfc19d818b035e007c00d8071022213541be88b4809f06ec006920b048a062c0d781b1009e047c066404fa40a14cc26d833b03160d040b1805f22b6093c2e8804e823f16b490284db2122482c0c583410362007c00e80710582134424e8a6d03e103362d684db2122047c103802302e201c406680fe840f16b426d89a7084e1bca0ddc33f0676062c1a081af0362136c90590910b5a26bc30381bb083e17ac03884910a1612641068023038a269c30384090ecd06ee00581bb05b2163424b86f1092107e607e81f88197032c11c405d86e60172101c2fb05f201720fcc0f100c6080c16c41778afa2f7c1318bec81b7036c0bb817b167d06ae10381f88253009c09481ab04ad07fe20f81fe84f7072c8ae8320840b000c1c441cf80120e220aac0c103ee05520d9c00d0535055613390be81b3406c13d40c79d4a35fc15d8de480bf017c16180d9043644e489280c700da073c8ab8df302c63e2c2c0858d05a6424c26840c78586036410d91251f0617ec7c5405f8586036410d805f1f062f9c892405f8586036410d9125058606cc0aa91451f06031c205836f1be6003414d824500be0d3c131826717c106ce10281b285a70a9415582ad01b2086c89c9145224a37cc11684351d62065416842c38a063b647c542bf844a0642150c2a109c90a261a0833911d5084e16189ca808b01146aa414d836a0e22063d157233203c40a6915b227201ec0c78f830bb5024e06382670c3e024a01dcd6f1ac600ec65841c78992072a081c091038e1efa026c3f90f6d001e0038091011e040c3cd923b0f6e235c3dc40078206023c91d8005011e48ec048800705360afc2c88289009a059c109428986a60d7c7b98f6b05121b4c16984f90d1a1994739882b107e1f2c40a42d3904e204484b883a85130d4c349869b09f20b4c41342138762108480e80670c064522026c2bf011e48ec003829b08420244026810f06560f04109829d060a18cc349869b05a6118480e915705110b4e1a9835f1ee613e47b588110f9620ea15fc08f000e48ec04880050d5a3a6c8ab91e30c061722144c6030895001e047923b001602440028f7b1eba0d4c7b980051ed645ec0038289104e204441d849f1c990a263908f53093e0fe4405410390661eec2c981031046107c2d682890da61b2c3498e79057e0b4c14d866f105d0b4e20f81cb03521fc414c83ef20ed0afe18c831f0fe2072c14d42899ce63d1c14d83190621040e4068a5b0121023e267808f0f7620cc04885931f821b4c348880d21ee20ba047c28905fe0b4c0d68103012201047da82bf011d0b4e081829b0122071c73986d30d961a4c76b90b50cde20420e3ca5d0f6d040e3df8289038e0a6c7da82bf0205071e04882890f7e0b4c415849f038e20f2169c41f0b5a072c14d80910c1a3f1c361869105a50a26048828905c20c0e1e0841710290b86144881505120eac3df87f905c2482c826824505d3498c41f42e187123bac31b888c85130b8414480e90f6d0b863da87eb0122164c2b78fc08513084c18c8e7f05120c1433d85730daa1cf2169d1e910290a6e048829b0fba127c35b87e685371f643f380910192164c3eb829b0fbe135c7a087db057b3afc903429b8fce164c7d387d88517032440342659b5e373c1328c06803305f400c40d38afe034a13ac5990579033e1d79070816f02dc0674271832e1a0a0abc1570515096e18d82e084af05641a8423786660cbc1da41ef8a46122a0d2c8cd1c1d04ae1e182d481f7049407d812a82d715742ac89428283424407990dd1d0a17fa08ac1a521b903ce31590dc81a7161420f81ba813f033c077407585520b5a035c85120362dd201ec091016e0a4401e841f0b5a05b476781cb000642440388fbb00d501c620f8491092e12ac1bc406b8b5a107c0b681cb0006)))) (q (q (ReplayFast.packedGroup 6 0x339a0c5c8f1052102360c5808d0d3606b442b8ee911490236077808d07f206fa046c1ad10ae0714435803b03b6077421081cb10ba0e240df81f110ee10240468849064e062c2bc8f4b114a0f642758dab17b22acc2eb41f18842072c0018f4083bb226c33c90b5037d076e3438f311121071631981ad0d4a215a0dfc1bf110a3ae4369869b035a062c4278ee9110506fe2c98884835b15a404f418b8aca027a0a3c0811da9032e0a380ca828b0e6437c40379d6a00da070c0e1078104e62fa824305a903860708389023601c4197846b000a31f404840e1812204e40a285410b2603842e086d10cfe16dc408414582720244070855b07f2093a09cc815012204e41fc883f21221364339883282730db42af8091093e0eda038c09100e21fac3fc859302723e9c3f8413982720ec43fc859322c2133c15e87ec81c30244042829b0016051407081ad0fd61fc4105813983160f02070c319020603240a281bf0272164c042829b0016075c12280e104160a641f78eb91dda1b02070c091028a0c6407081bf078210e42cd41bf81920514003855301220c6407081c503ae06fc12241c58b2615044178f5721ed06fe1d884cf1e82269c91d872b07120f04002849f2469038606480850536002c3a6880d03ae08cc2678421134e48ec07083890f3a202c0028faa828b164c75c86cb0b2a08cc042829b0122164c75c86cb1dae05142ca83191cf21b4433f86d30d360324005830f0206154c40885b71fc20f040e281ff0bfe0a6412286511fb20f7a0a2c4b9001606b41c383b3078207fc3f641398fee0e42064c0c905160d3c2c98eb90da61a4404890f7100902160428315027213942b287eb037e484c0a287f0837f1fac1e080910317235c3fa4085827220fc158810f0ff202144198091060641340b640858122159484884d709b20a2c40a882b000a0e242b38553093e0914042923482730bcc158810f0b3246cc0ed862b03ba0912080c325044e1c9207ac03b135d033601d8fc2813f0e2404f85ad028a173c001838502d9027e066838901de027c00186990b9613740e381390cbe08c204fc0cd0b9e42442d6803b013d037615482a704960d241ab40cd81de03742d681450b9e03d41c48101110a226c06688a28203164c75c86cb1dae040412d8a5d10f9040652e886081eb089c10240dd81de037444b888511ae228a06eca5514ba21ea04fc6990542142409c83f5046100ee2d680dd013e172c01d833b02fa00ec7cc82490b0e3d3439a833f06dd00ee0be82490b0e3f6c06e8101031607c42d5803b1e9a0c340df80f511a20c8c4768495116103d62c38f4d1e9500ee0be824901ba040407a8499043207c42d585ad064a0c2c1358569066e0ce413f827d059a406c5948f45018a019c7798e951d36081c3c08855007631e40c0838a84d705f412485ab1e96142c4fe42498b5a32f20c5c0dd020203742d683610b5629040f885871fb6092207ac0dd03e216ac2d6858701ea3f6c0c58a41049323bc135832512fa0bcc2cc91b308ea15142ac908103b6092449f426b948205f47a6830d197a09d449f418b81ba164c2c38fdb0b560fec36186bd0d36174c0c58fb502022224239418b8b26491a07ac0dd0b5a027a070d0ad18ae118a031c1d300c5037606e8a5503e103762e581f10b5616b406e883f000a127c07081631066296440a40e18b5a0e2408d8cbd1a0503760f885ab0b5a16142c38fdb01ea058c0068fb5064a1984303810b0a6614e400c80dd07f2062c19f891301c22eb206ec00500320fe424f8e331ada387c6de86551ca609ac0bc823501ba2c4a07ac5871fb607c42d585ad04ee15a41108f4d1f6a0cec19c827d03b603d4452885d1e523d7c7e340f5834203d213bc5ab0b5a15ec13b811b0342001424f8d0305ce35b213bc8a5109211d442b4275837e12520f8c5ad0b0e07c413a8fdb11bd09d62c382751e9a3ed4110856903e216ac2d68a2b145225ac2c982f306723c448d9427583e216ac2d68a29125a027c199861684c3002408041f184c216ac2d685871fb607c447185930a821f3c4578f4d1f6a0c3c45c908d0b8107c613085ab0b5a0de40f8892f0cb628b20f8c5ab0b5a0de4130827720021b4431283230b0e3f6c7a68fb5001225b400682f304ea225419d8339066e07c40e281a106e10de6130827720021b4c34885ad06f229743fe891486f309842c3856904423d3419c827d03b6191a1b8c5f31a6109de2d585ad1052098413b8475048909de2c985871e9a3ed41878f4705361b44179901284c316b42c38fdb11ca09844b7859905e616ac2d68a310ab215148e491b3210209dc49842618b5a161c7ed88e50b5628c47da8475126102e63f480b910be26342c98eb90daa17544c580611df502e605c920b076a26340308541209a0acc27240b9817209844c484d91316127c0308409000a394a130c98d0b2615044c182611dca02e2130c98d0b26482c1da826113150dbe11281e112260dac66282e319b50dae0c282e517e50d9e59781851625014e0b6805301e204ba1a8c17d06a10d4e268909309a50bbe1df832085c3345c6c784df1b210b7e1d1808683d73384705818517f1069e07f8169098a0bba0d1c4c50339042622584c5098d03f61d090510685039e1aa913d011e3c9c2a984c51d9e17340f580151fb5025604880fd0712) (q (ReplayFast.packedGroup 6 0xde1d5831b006e12fa04ccf4100ee000c04840778076089a03ac01b00b90156193805480d3154c6548b8b07c9017626d801c80971904040832101a9010e01e84c7212203f4712401f9a8e2ff40c18e0e803b16b42e785330a4e424400e801f008602c41788eaf009600f4755830d01da1102025c5ad0b9e149c2998043083e124407b807b02d2479c4d3894b143a470c1de81b70685010e20f80b5095a0d0c12a81b717b9007e00e807b0b5a173c2b485310a66424402e8fa50086007c1128eab03d2450c1a18077029607ba00fc05d126e39a41488043062200742d6801f00f642440258173184203dc3a7404b80ba24dc734829100860c4400e80c31f4a16b400f807b0b9e15a42988629096e325c1cc8321237e450c02585a9015e031a021c05d003a16b4536801f0b9e15a4298909109a2010c0348629033a12dc0ee82fd001a003c1a14069814645743a74043803a134402e8fa5212203f42d68a6d0b9e15a429981631d56059477e914306860a144fe804280bb00742d68291003e173c2b485332122124490180f705e2131c0228441154a135426886590132017411281631d563d640f48343008e0a1415b850b00860a6c0d082e31a45017603d85ad0b9e15a43c3862900d20c843d0805c80d30034042804a803f163421584271f16479a00ec5ad0b9e42442818035052a01a400e80750522007c21380cf09a2127434540cf8b5a173c2b48503003e16347c58427052a489423c819d02d9007e84885ad0b9e140c01a8069003e007403a82950a62149c067874b092e052c09a8145154a13540438246819f0a442d685cf2122480c1098e931d5e415c26a4075852616b405a81d5001606a416485e880d316b42e7850305260cf401a85690a66424403480dd00ea107c24880f702d208940c9407581ba424428585ad0b9e15a4281833d00d20a5401a81b905260a442d480ff019e04fc90185fb1d263abc7c18045008e415c1718075047636e206ed0910b5a173c2b48503067a01a414980350a6202d42d480ff019e04fc0de80770b5a16a409f85fb02a208c2067c58d084e3e2c0b940b5895a12ac09a407782b20a4c14a81350eee325c1c7849680d3140c01a8295052618a409a8077052206e414285570a62149c2d480af028a02d47498ea91f1601a205ac55720ae0d6c0858068815f489c20480af09aa1102057c479192e0c842fb4077883e12ac3e1837306420034007407580c236e2034c0691d7e09b405f81e324c6267a034c50b1c0a38d41718dbe809f0cdc15f91ba808702341eb826c802316341d88339001e00341538011099e058416080dd0466013a008c33d0672003c00682a90086163419c800f001a0a9c16082a907620d042668069154a044c29080670672180c00840698672003c00682d50e2e0a22021c339001e00340b1858706821314057812b010d0046007800d002216342c3804300460cf4267801f051a42a4147800f001a0d043218aa5204244f40d1849104e6083c0848045008e01641728179165d0046007800d00220a3403484cf00ea080c8e882d680eb01bc08991d105b901a6146800f001a002c268842323a20e7409f4011803e02d4007800d0356007c039804300160d0403484d103462a9416c801105f60d6c0944069899e008a021d1ad1f060a940d58296801f0d040918163044a042c0ad801f019e003c26984d1037601cc1ab842306ba0a547ed822d046616042b29057049a00bc8568352801f048c0ad810b044a003c039804301c640fc119858d0819010e091822502b6003c039810b003e00ec027834b06ba072c08b829b00d2010c186820102a501a60339109067a01d2027d1192291003e091815b0216058c0be828b08120df40278e171cae003c12f828d235a01a442d829b063e01da007c34f08120df45738e2b051615041228563001e09e41d382691d11003e1228e2b003e00ec11282270536071408880670f8202d400741c59c2e323445a82bb21763632067c12302b6042c1128163016e0d0426d920b240a14942148629067a14c414d81110466033c2208c97026a12dc8c481fb0389033e26984d10376033c09a4123816e0a14091828b069e15042c983950b7d091e1be89b282470384905812300e2413412392630489048e070834109b6482c2908123240a18a482685ad134e107c124808f026a12ac1af80cf091a45c48f390568493142c73142138682110424680e31d2507ee00f90a9011e0d7406790b307cd070611684d2819f107c1b980ce822f056c8698113235a3e0c4f2407580ea0a6c08b80c682a70cf406340bf8cce287a03ac33d05aa01d416b906f0e4a02ba04fc5cd013d02be1538aa5068202bc31380c309b2084a057c11300de07d4153858d154a0d04057821309b2008c0b8829109b60384859837710da02fc225867702a618b422840af8226019c1a080af02da09742e68351013d06660fd80f70332161c0e087c113aa24947bc424387f218d428d87ca8467143c8594219803603820c6c081031a406c06f821911d5037e04080f101be05a40668f4a8463457c13d4219800613141c1418d832e066c8488343220e0632105c3cf0811051e0cb8146840f035405a42059a023c9c68141f182fa3c9c0da41dd884e40f423e814b096e325c12c41db8682063c02f41c586fa2bda0d6cc2702f6) (ReplayFast.packedGroup 6 0x1cd48a282168087007c02181911e5e028c1a29236805700e402982510072043c115801f0682455c029833f008601341e8802b034a37bc6408c0719e2373c0fb80c1014a38dc09890e107ee38b2015c3d10072043c1158053003e0cfc1a09157008601340278ccf19b62edc61381ad027607dc13380c100560d9c85f8d0521c20fdc67e404f86d6013201cc01f008601342d080391c1e339c0c28bfc80730b1c00fc0390086014c0268055003e043c0e181a1009e0a3435f853f14760942027c0530086013401c8055003e070c0d09091021e00741a18e99211e34c4033853f009e043403b817b00d501de0268263012e406c25940678086014c01c8055003e043c1c68718803f013400f9221203603c4475405f8142013202dc6030db100e602a805f00b6014c054805500be016c195822b00a6010c02680670072060c09e8ba080730ce40bf85e3167e2f2461e8039066e13c201cc039027607dc0aa809307760ff4204896080cf0154021804d04e205b4029805f065602ec7a5806703ae05d2033d1d51ae9017e021804d0c8a3a6c078922123c6017a02dc0432036028c045804d066e04840f8804d00d60f8c0c182e5176d0156001805381c2014c14d80710086013426b85ad1f86091404286310c1d014e0b68043801a038402181b3065601c4187829d015e41347868ef50dae3fb4174404380a60034007804280a70034087807501c1010e00680e100a6003410c834303b2010a029c00d09b60382028c287062e0ed2026c0ef037e2974046403b84520ed40eb80b880671a7c06c8fd2802b014c8ea8033009a005401d80510489014e01d804d006600541228051212203d4029893f007a0a04496405380a6023447f81a105e635d419f8e0880a7164c75c86d10cfe29747e388f680a30024001800b038e016a019c0331f6a0334028816700aa45b4029405581aa02ca029cfb5006601340288f4d0c1203e406684c500060532028c0cd1f6a000c026838900aa00cc7a682ad0b0208842b481bb10b645b41068283036a03ec8f18198806703347da80030ad2013419c833b0c460cdc1938261041a00cc14d90ab141645fc02881bb028e216c23d809501e20ae2028c0cd22fe0a6c30484c502ca02cc23d8067024e044404a82b8809b0144066804d03360832026c339067a0132028c053064a0142029c01505a10146112801500760b4408082a51f0601dc10481d2806b14c42938ea11d5e0d9482391be805f456c8dc8440802b00bc1428339067a013400a810901190056017833906820cf4026805304be1afc00a8165044a026c0b38027085a08cc01a90910076173c299830d04020144285862f0a4e007c0448079207a27f2044c291013241d42ef4079834201e402240518a160a6c048808f1f763bf408e82e0806b00bc19c8225002a026c0b28167004e10b4119833d009a014c1a08003044613141c48091066611ea00ac02f06720cf40268053044a0d0412f803b0d7e3b3c028821b1fb6080400a807b203200d426985cf00060e24044829a80a300bc19c833d009a097c35f80530682279446d80511d36461c04f8125011e000c475409f805e0ce419e804d04be1afc029834100760ab407b830d0a66173c001808f80be0e22044c351018d014e01d80f5038e014a02fc0d1047d0136007800d00ee045c39c402f819e00bc02f8f99009a0cec112833f022604bc00181d10536031c89e808f06a901360178f990d12017c19d8225067e0224143825f0076173c07a8ff715fa3acc089915b058e2ebc0ae80c305ea177c0bd804c80bf0cec7ed80bd00be0ab42e681cd22723e64055402f8112097c01d809f015a173c29980f5005e0374071830d1e96188c32280e681db011413382651791039e07b909104be04b4092803d00da019c30181e722b2011419984f70711038e7ac8309068503767ed8327003a03e2056c0cf0112027c14380ad1eb20d0a056c009064e040a04fc0ad013e089406e80cf039d037604f82ab015a42440448287005e3f6c077808d037e211c2a083f90565027e06e809e805f022407a802e81bb097c0678f4a813f02b406e8239019e027a06ec0ad04be037484881e881bb097c0678389000600241528818819f0224071802f816e00340d9802f019d025e04b81810306098c5d240ad815a0374199885081bb05f40da80e7227a01dc00140ad84be05f47a5408984be03740be8089015a03b47a582a281db05f412f833b067e3fdc0be8f9904be08940f0815d01da042c08987390569044e8ab80772331042e15882b722ae030a076cdc5198e06145f140ad81ba05f412f80ed0d120cec7cc833f01ea089402f8ff715fa07840e891571baa05741f485df05360fe405640ed811203740be825f1e962ac2044c0dd04be0b1c044817d1e9605fa044c5cd01ba05f4163803b090a445c0e58cbd0db203dc26b803d0112180c8138dd70286134c2a980030375037606e80ed021303bc2a085930b7e0e540df40ed81c615740d9859f1d9500be0b1825f00763f6c19380bd0b020aac156807502be0d0c1de820703fa05240ca802f0381037604680dd01c70a940b1825f064a03d403b8225103213440cd819481bb157400681b321b620f2067c2870f7e1edc2cc83ac81573e0c05540c3859e153205ec32703b502d626b80bc815f482c03a832905a1))) (q (q (ReplayFast.packedGroup 6 0xbe419e827d043e074c2c3800305ba013c07880650a1610240728e1a804b00f41fc8587000609cc742834305ba013c0788065081201fa00fc03d002600641fc855b02fa3f0c2d680050b5616142c3856904be003c004800d04e2000c18783370672007c0418e8505b603c437289cb028614f4015802503be0dfc105813300ae0114062804703ee00fc0148c850a2615ac1c086a90bc242fc738863d1cea0cd2014c02d00522d22015c1e507da133c2aa401f84e209f410f801f004f2eb4022401f8102000c06b8409207e0f2c1a381d30479004e7e185ab0b0e003c0048271000600f402681912442037c0d08013066e0b6c7428058802707e4031400f801200341388081007a000c00f800f009a05b48ae819101be00e401082ef06b2012c2d590af00663cd2007c01f0032014c84883f9000a003c315828d0875003e00f82350a42131c12983430d2a0842006d10f225603cc1e4811480130024006800f221e44ac2a9801f0281003600a801309b20024006800b0b960b12007c00f0012004c0118441237201540ce86032259008e00a803c8013004c006802300120c9401e4009805e009c01180090026110419c802b2122067471b8ddb0812180c81f912d168a16b4902924903ce00d43e180b101a6017427b83b4805f188c01140278026065c0118009004e1024220802e804f004c0cb80230012009c017c29108be083a013c0230012005404585188047004c04380f1002a003c05b80270046066c03280848047009c00980b7001e021c006800b004606748488441010a42b44ee91710161009e00980b7001e0054204886d089601dc18d80608047004c006800b002a172c2e6822f016e003c2a9802310da01cc22540238026003400580150b9617341178553010e03c400784d902e2008c3cb84db227e180c81f83cd205e074c52382d7067a282c8cb8e8719b9004e026802f004e021c0788fbb002a003c001801302da48840058021006221b42e685cb0992180c204813f205e09045234027801200bc02680150a3203c47dd9221004d00be03480090c46007c00a802f007901a680d804d002a189c05180690b9600c2042d1990109022e078877b00ca0212044c1f1004d021681786030881005e00b807080e70fe403840698006002c16f404b82fa0bdc0b6901b244203c416584c512c100f60348291007a02dc1b0807302da10840258409010a168480d922101e22582042c0b702da102401e8291084232f40259091004e1a247cc80798a26396a039c00900d20a4401e8003016e1374204822300e6002c262915d0d5a3dec313886d0d120d8a034c2910006002c01e80b7023e002421f80790842012c26782230d5a3dec3138f7305a6337403485ed0b8e386a03cc0b702d901de157922a80e3001c3a68323062e2662037cf03068d008600a8073004216b4024923b084e135c001803d00820fe403783c7092e40141c9864a80df135c2d680152476000c00580ff000e01240378623069a0064001800b000e01349108787207a036c0d3406f89ae16b400a80030016001c80a8acd003203ec03780b48043012c264802080970054001802109b2001c00480a7009a3c9c8ae80710b96012c0da40718042136400a8003000e00240538f99068200548ae81911e4e000c2e5833f0b9a0c8450581e103dd00860028073002a3d0414883f900420b0c038804d197a046c102407380e60ffc1fc89c31f7e1b2c73c801500c2001c388804d09b20062039c01500c248ac05b804d000e0c6c07540718032001a015c325001a001e064801501c201c40158079001601dc2e684d700ba07fc14c82a705520fbc003816f0602040a003c079002a0384005807100ee135c02e81ff054e0324154807309b601342e6802b048a0bfc003855302861f3c10e8375106101de00a80e10b5a01c4015854100f2002c7e1824500ee01742c981ff05320fbc300830f0632040c03a816c80ef005403880e10b5a3f0c1228215005601e400581f305320fbc0c48306805700ac122801501c201c403b904d05d101de00a80e1102a00ac1228071009a029419880771066135c73e4077897201da015c01501c2482c304802a80f30054001407782fa00aa033c05d00ce00ac20f85ad09b641349058a0502d6247c03b910d09220da424c84b1140501de08c829f05d9019e00a864f13e6280424f89f308360a7c3868a0280bb019c02e8291013a00541d4841700d709bc4f44067813a0174074826f1f7e1b2c76b90c913bd017602e809d00ce01ac148840f07560fe43c8882080d70a4403389e908323afc79f881480cf15042c98fa7103a04dc404405d809a4134905829100ba29747df86d30d3609bc3d3405da416413400a80bf24c6078a02ac01f00b9014e00f8074809f161c837814f05b9010e512831b134100e614686be804f009c428401f8652007a013c6b907c5003e00a80050072010c90584db0b5a188c00180b70016013c0f682c5004603fc01380812122173c00e89cb0a4e11e409f8053001e021c00c845307f20f940d7400f8006181c03882450206003c0ae831905d1014e00a8003000a16b431181f5010e0fbc71b404f800a00e426d85ad0f59010e2d69161084e0c4c0014039800a00540158257000500ae00a816c803f0c9c001c01f0676014c001801f068200e408780430056) (ReplayFast.packedGroup 5 0x466f38e0b05ca3382006c01502fa1a2457e80098b4205b401081ea800b002400680110026000400a803d2122005c1fc8075000a00640c5849f135201d48488a31000206c41a08015007a067c1cb8a251296498c12989311d0a18aa00cce531cc20e7c57e401787f21a247cc8afd00f1004e00a803d001200340088001033e0d0400984d900ea0e5c2368042802700540b680010d122bf400a800300160b9c026803d07f2135c1118013007626a412f80a502363fdc5d84013865e061c714849f0b9a16847e889308023005400089990022008400984d709b23fe44f9804d0d12046c1978afd19d5004e00a8011133201ac010800121223d0450289c30a860acc48f85a10e310036004831b00020d0400a80030016168438c83b50f9e13942d5856521220bac07f818f0c39002600a803d0002067c03883f90012483c7df4009802a00f4000807107f2456c163800d118a004c0b6801b0011004e1fc8341002a004c26c801b212226a412184e480270054026868915fa004c08d89a909ae16b405a8eb680272a4c666400d802a09bc2958317007a00040cf807107f20e5c474800d031e135c111804d0d1223941978afd07a900368488f4111e6232c931850d116618244724009935219cc4d64001801a000400480151e4d003600080150046136c26c800d00223efc2c986d10d9619fc76b801304b627dc2db89ea802726442db89948023266403389fa801b00340088a3911ae2892008c3f90ce616f2006cfbf0b26481c369849f0d2243dc4d280371445000600a800300160024000800f00260034870801721221024301903f079e327c0f380410b5a163400881050f86041c31180fd00f9004664f9091131e43840248011205e142c03e830f003205dc63c4019849e078a00bc04d001e0004009800d00b60222009c0031f8616b4009804d197a0222009cfc30b5616b42c3819d193e42b403682fb05b20ce45a2400f807a00841fc801902d90036000803d00060024006800f008e4244022801305c636dc76381e700820c12009c2370099003e00680030012448c311801702720d0a006c001007a000c00482f9066e0bec19e9091001a448c002815720a2005c020807b00be1634154903700dd00360228057098e03b402883b5063622cc197801d193e0132000c03d001209c4006800f046a004c00c90910a42489c1fc831d00fe000200bc211086d00061a18001004d004e138804d02da0084025400f801e00240068271007a000c7e185870b56004c00c801f004a00a416c8343031a03c400b86e508120f3c0e44029801200340078fc30b56004c00c801f004a00f41fc85690006)) (q (ReplayFast.packedGroup 1 0x419d80150006002c0008005001a006c34482e715fa0024026400d8002001419f80150006032c006804d068216840c79091001e004481f8b470659) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25776 : (runProg 6 (evenMask 217) (s25776,get4 s25776 0) p25776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u127 := (R u128 (R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126) 128)
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25776 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4841 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u56 Z2046 56),(R Z7003 u95 95),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3469,(R Z7723 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z5006 u103 103) u114 114),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R Z1180 u95 95),Z6186,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2224,(R (R Z7142 u47 47) u95 95),Z2224,Z2224⟩,Z3758⟩,⟨⟨Z440,(R Z5224 u103 103),Z440,Z440⟩,⟨Z1469,(R (R Z6702 u47 47) u52 52),Z1469,Z1469⟩,⟨Z2649,(R Z7283 u46 46),Z2649,Z2649⟩,Z4059⟩,⟨⟨Z711,(R Z5410 u126 126),Z711,Z711⟩,⟨Z1818,(R Z6870 u46 46),Z1818,Z1818⟩,⟨(R u121 Z2934 121),(R Z7520 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4614 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4866 u78 78) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z5789 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2115 121),(R Z7044 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3547,(R (R Z7763 u46 46) u47 47),Z3547,Z3547⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z5040 u112 112) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1253 57),(R Z6342 u52 52),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u60 Z2250 60),Z7190,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3803⟩,⟨⟨Z526,Z5268,Z526,Z526⟩,⟨Z1519,(R Z6744 u46 46),Z1519,Z1519⟩,⟨(R u53 Z2732 53),(R Z7419 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4162 u112 112)⟩,⟨⟨Z762,Z5551,Z762,Z762⟩,⟨(R u68 Z1864 68),(R Z6898 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2954 57),Z7582,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4739 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4910 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R (R Z5845 u112 112) u126 126),Z1113,Z1113⟩,⟨Z2164,Z7083,Z2164,Z2164⟩,⟨Z3620,(R Z7806 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z340 4),(R Z5104 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,(R Z6478 u46 46),Z1316,Z1316⟩,⟨(R (R Z2320 u13 13) u46 46),Z7221,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3861⟩,⟨⟨(R u4 Z564 4),(R (R Z5301 u114 114) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6791 u52 52),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z7442 u52 52),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z4282⟩,⟨⟨(R u65 Z851 65),(R (R Z5657 u103 103) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1952,Z6939,Z1952,Z1952⟩,⟨(R Z3180 u64 64),(R (R Z7628 u46 46) u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4968 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1132,Z6054,Z1132,Z1132⟩,⟨Z2184,Z7113,Z2184,Z2184⟩,⟨Z3712,(R (R Z7846 u47 47) u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u68 Z378 68),(R Z5159 u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1343 27),(R Z6622 u52 52),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7251,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u77 Z640 77),Z5373,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1760,(R Z6836 u47 47),Z1760,Z1760⟩,⟨(R u53 Z2819 53),(R Z7471 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4527 u103 103) u112 112)⟩,⟨⟨(R Z964 u91 91),(R Z5709 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1973,(R Z6969 u52 52),Z1973,Z1973⟩,⟨Z3357,(R Z7688 u95 95),Z3357,Z3357⟩,(R (R Z4792 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4849 u78 78) u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z5754 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z7007 u52 52) u95 95),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3488,(R (R Z7730 u47 47) u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z5013,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u56 Z1189 56),(R Z6222 u47 47),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2233,Z7152,Z2233,Z2233⟩,Z3762⟩,⟨⟨Z462,(R Z5247 u103 103),Z462,Z462⟩,⟨(R u77 Z1479 77),Z6720,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2665,(R (R Z7290 u47 47) u52 52),Z2665,Z2665⟩,(R Z4094 u112 112)⟩,⟨⟨(R (R Z731 u13 13) u47 47),Z5524,(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨(R u4 Z1831 4),(R Z6876 u52 52),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2942 121),(R Z7533 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4871 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,(R Z5797 u112 112),Z1070,Z1070⟩,⟨(R u121 Z2123 121),(R Z7051 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3577,(R Z7782 u95 95),Z3577,Z3577⟩⟩,⟨⟨Z303,Z5061,Z303,Z303⟩,⟨(R u121 Z1271 121),Z6379,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2264,Z7196,Z2264,Z2264⟩,Z3827⟩,⟨⟨(R Z543 u91 91),(R Z5275 u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1537 96),Z6750,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u117 Z2738 117),Z7427,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4190⟩,⟨⟨Z780,(R Z5557 u126 126),Z780,Z780⟩,⟨(R u53 Z1883 53),Z6906,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R (R (R Z2998 u114 114) u124 124) u126 126),(R Z7593 u46 46),(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z2998 u114 114) u124 124) u126 126)⟩,(R (R Z4744 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4919 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1118,Z5970,Z1118,Z1118⟩,⟨Z2171,Z7089,Z2171,Z2171⟩,⟨Z3641,(R Z7821 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z347 4),(R Z5131 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,Z6506,Z1322,Z1322⟩,⟨(R u77 Z2334 77),Z7228,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3868⟩,⟨⟨(R u68 Z580 68),Z5332,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),Z6800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2759 53),(R Z7451 u52 52),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4290 u114 114)⟩,⟨⟨Z885,(R Z5665 u112 112),Z885,Z885⟩,⟨Z1959,(R Z6943 u47 47),Z1959,Z1959⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7643 u95 95),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩,(R Z4775 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4974,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1143,Z6078,Z1143,Z1143⟩,⟨Z2188,Z7123,Z2188,Z2188⟩,Z3719⟩,⟨⟨(R u1 Z389 1),(R Z5170 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1358 27),(R Z6658 u46 46),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7255 u52 52),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R Z3996 u78 78)⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z5380 u126 126),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1765,(R Z6845 u47 47),Z1765,Z1765⟩,⟨(R u127 (R u117 Z2847 117) 127),(R Z7477 u52 52),(R u127 (R u117 Z2847 117) 127),(R u127 (R u117 Z2847 117) 127)⟩,(R (R Z4548 u103 103) u126 126)⟩,⟨⟨(R Z969 u91 91),(R (R Z5715 u103 103) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1984,Z6976,Z1984,Z1984⟩,⟨Z3378,(R Z7695 u52 52),Z3378,Z3378⟩,(R Z4814 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R Z5762 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z7023 u46 46),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3531,(R (R Z7739 u52 52) u95 95),Z3531,Z3531⟩⟩,⟨⟨Z250,(R Z5019 u126 126),Z250,Z250⟩,⟨(R u96 Z1216 96),Z6302,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2238,(R Z7161 u52 52),Z2238,Z2238⟩,Z3778⟩,⟨⟨(R Z487 u78 78),(R Z5256 u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1505,(R Z6727 u46 46),Z1505,Z1505⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7402 u95 95),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,(R Z4114 u126 126)⟩,⟨⟨Z736,(R Z5533 u103 103),Z736,Z736⟩,⟨(R u68 Z1851 68),Z6884,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2946,(R Z7559 u52 52),Z2946,Z2946⟩,(R (R Z4652 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4878 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R Z5809 u126 126),Z1090,Z1090⟩,⟨Z2131,Z7071,Z2131,Z2131⟩,⟨Z3593,(R (R Z7787 u46 46) u95 95),Z3593,Z3593⟩⟩,⟨⟨Z328,(R Z5066 u112 112),Z328,Z328⟩,⟨Z1288,Z6426,Z1288,Z1288⟩,⟨(R Z2290 u112 112),(R Z7200 u52 52),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3833⟩,⟨⟨(R u4 Z548 4),(R Z5283 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1567,(R Z6762 u52 52),Z1567,Z1567⟩,⟨(R u117 Z2744 117),(R Z7431 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4226 u112 112)⟩,⟨⟨(R u96 Z792 96),(R (R Z5570 u112 112) u126 126),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u117 Z1905 117),Z6911,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R (R Z7603 u52 52) u95 95),(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64)⟩,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4927,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1122,Z5986,Z1122,Z1122⟩,⟨Z2176,(R Z7098 u95 95),Z2176,Z2176⟩,⟨Z3680,(R Z7833 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5141 u103 103) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R Z6526 u52 52),Z1329,Z1329⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z7238,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,Z3876⟩,⟨⟨(R u68 Z587 68),Z5354,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,(R Z6814 u46 46),Z1706,Z1706⟩,⟨(R u53 Z2763 53),(R Z7456 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4394 u112 112)⟩,⟨⟨Z911,(R Z5673 u112 112),Z911,Z911⟩,⟨Z1965,Z6960,Z1965,Z1965⟩,⟨Z3317,(R (R Z7658 u52 52) u95 95),Z3317,Z3317⟩,(R Z4779 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4993,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,Z6114,Z1158,Z1158⟩,⟨(R (R Z2210 u47 47) u59 59),Z7131,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,Z3729⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5181 u114 114) u126 126),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u27 Z1396 27),(R Z6667 u52 52),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7262 u47 47) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z5390 u112 112),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1790,(R Z6851 u95 95),Z1790,Z1790⟩,⟨(R u57 Z2917 57),(R (R Z7483 u46 46) u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4563 u112 112)⟩,⟨⟨(R u4 Z978 4),(R Z5720 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,(R Z6983 u95 95),Z2030,Z2030⟩,⟨Z3386,(R (R Z7703 u52 52) u95 95),Z3386,Z3386⟩,(R Z4818 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4860 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z5772 u112 112) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),(R (R Z7032 u46 46) u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3539,(R Z7756 u47 47),Z3539,Z3539⟩⟩,⟨⟨Z270,(R Z5029 u112 112),Z270,Z270⟩,⟨Z1235,Z6326,Z1235,Z1235⟩,⟨Z2242,(R (R Z7168 u46 46) u52 52),Z2242,Z2242⟩,Z3787⟩,⟨⟨Z493,(R (R Z5261 u103 103) u112 112),Z493,Z493⟩,⟨Z1509,Z6734,Z1509,Z1509⟩,⟨(R u53 Z2722 53),Z7411,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z4134⟩,⟨⟨(R u77 Z744 77),(R (R Z5540 u103 103) u126 126),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u68 Z1859 68),(R Z6892 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7574 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,(R (R Z4686 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R (R Z5826 u114 114) u126 126),Z1105,Z1105⟩,⟨Z2151,Z7077,Z2151,Z2151⟩,⟨Z3609,(R (R (R Z7792 u46 46) u52 52) u95 95),Z3609,Z3609⟩⟩,⟨⟨(R Z333 u103 103),Z5079,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1302,Z6466,Z1302,Z1302⟩,⟨Z2295,(R Z7213 u52 52),Z2295,Z2295⟩,Z3854⟩,⟨⟨(R u4 Z557 4),(R Z5290 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6782,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u117 Z2751 117),Z7438,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4246 u126 126)⟩,⟨⟨(R u65 Z840 65),(R Z5653 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u103 103),(R Z6915 u52 52),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7621 u52 52),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4942,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1126,(R Z6018 u47 47),Z1126,Z1126⟩,⟨Z2180,Z7107,Z2180,Z2180⟩,⟨Z3686,(R (R Z7838 u46 46) u52 52),Z3686,Z3686⟩⟩,⟨⟨(R u68 Z371 68),(R Z5150 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,(R Z6581 u95 95),Z1337,Z1337⟩,⟨(R u127 Z2443 127),(R Z7244 u46 46),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3881⟩,⟨⟨Z595,(R (R Z5366 u103 103) u112 112),Z595,Z595⟩,⟨Z1734,(R Z6827 u52 52),Z1734,Z1734⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7462,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,(R Z4514 u103 103)⟩,⟨⟨(R Z916 u114 114),(R Z5688 u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1969,Z6965,Z1969,Z1969⟩,⟨Z3351,(R Z7679 u47 47),Z3351,Z3351⟩,(R (R Z4788 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5002 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,(R Z6153 u46 46),Z1174,Z1174⟩,⟨Z2219,(R Z7137 u95 95),Z2219,Z2219⟩,Z3738⟩,⟨⟨(R u65 Z427 65),Z5198,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1431 96),(R Z6678 u47 47),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2585,(R Z7275 u47 47),Z2585,Z2585⟩,(R (R Z4042 u78 78) u126 126)⟩,⟨⟨Z666,(R (R Z5397 u112 112) u114 114),Z666,Z666⟩,⟨(R Z1814 u103 103),(R Z6860 u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R u57 Z2929 57) u59 59),Z7502,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R Z4582 u126 126)⟩,⟨⟨(R u68 Z999 68),(R Z5727 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u56 Z2038 56),Z6995,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3417,(R Z7715 u47 47),Z3417,Z3417⟩,(R (R Z4824 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4842 u78 78) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5741 u103 103) u114 114) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u56 Z2047 56),(R Z7004 u95 95),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3470,(R Z7724 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z213 65),(R Z5007 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1181 u95 95),Z6206,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2225,(R (R Z7143 u52 52) u95 95),Z2225,Z2225⟩,Z3759⟩,⟨⟨Z452,(R Z5228 u112 112),Z452,Z452⟩,⟨(R Z1470 u13 13),Z6716,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2658,(R Z7284 u47 47),Z2658,Z2658⟩,Z4074⟩,⟨⟨Z713,(R Z5521 u103 103),Z713,Z713⟩,⟨(R u4 Z1822 4),(R Z6871 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2936 121),Z7525,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4868 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z5790 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2117 121),Z7047,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3550,(R (R Z7764 u46 46) u52 52),Z3550,Z3550⟩⟩,⟨⟨Z281,(R (R Z5045 u114 114) u126 126),Z281,Z281⟩,⟨(R u57 Z1254 57),Z6358,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u60 Z2252 60),Z7191,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3806⟩,⟨⟨Z532,(R Z5270 u112 112),Z532,Z532⟩,⟨Z1520,(R Z6745 u47 47),Z1520,Z1520⟩,⟨(R u53 Z2735 53),(R Z7421 u52 52),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4163 u112 112)⟩,⟨⟨Z767,(R Z5552 u112 112),Z767,Z767⟩,⟨Z1871,(R Z6899 u52 52),Z1871,Z1871⟩,⟨(R u57 Z2955 57),(R Z7584 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4740 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4911,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R (R Z5855 u114 114) u126 126),Z1114,Z1114⟩,⟨Z2166,Z7084,Z2166,Z2166⟩,⟨Z3633,(R Z7810 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z341 4),(R Z5108 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R Z6482 u47 47),Z1317,Z1317⟩,⟨Z2322,(R Z7223 u46 46),Z2322,Z2322⟩,Z3862⟩,⟨⟨(R u4 Z566 4),(R Z5305 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6795,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7447,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,(R Z4286 u112 112)⟩,⟨⟨Z859,(R (R Z5661 u103 103) u126 126),Z859,Z859⟩,⟨Z1954,Z6940,Z1954,Z1954⟩,⟨(R (R Z3181 u46 46) u64 64),Z7633,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R Z4772 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4970,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,Z6058,Z1134,Z1134⟩,⟨Z2185,(R Z7114 u46 46),Z2185,Z2185⟩,⟨Z3713,(R (R (R Z7849 u46 46) u47 47) u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u68 Z379 68),Z5160,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1346 27),(R Z6642 u47 47),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7252,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u77 Z641 77),Z5374,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R Z1761 u114 114),(R Z6837 u52 52),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2822 53),(R Z7472 u52 52),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4528 u103 103) u112 112)⟩,⟨⟨Z966,(R (R Z5710 u103 103) u112 112),Z966,Z966⟩,⟨Z1974,Z6971,Z1974,Z1974⟩,⟨Z3359,Z7691,Z3359,Z3359⟩,(R (R Z4793 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4850 u78 78) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z5755 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7019 u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3489,(R Z7735 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z228,(R Z5014 u112 112),Z228,Z228⟩,⟨(R Z1203 u32 32),(R Z6226 u52 52),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2235,(R Z7156 u52 52),Z2235,Z2235⟩,Z3763⟩,⟨⟨Z464,Z5248,Z464,Z464⟩,⟨(R u77 Z1481 77),(R Z6722 u95 95),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z7399,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,(R Z4096 u112 112)⟩,⟨⟨(R u77 Z732 77),(R Z5525 u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u4 Z1833 4),(R (R Z6878 u46 46) u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2943 121),(R (R Z7537 u52 52) u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4874 u78 78) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R (R Z5800 u112 112) u126 126),Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z7068,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3579,(R (R Z7783 u46 46) u95 95),Z3579,Z3579⟩⟩,⟨⟨Z304,(R Z5062 u103 103),Z304,Z304⟩,⟨(R u121 Z1279 121),(R Z6390 u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2270,Z7197,Z2270,Z2270⟩,Z3828⟩,⟨⟨(R Z544 u91 91),Z5277,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1551 u78 78) u126 126),Z6758,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u117 Z2740 117),Z7428,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4198⟩,⟨⟨(R Z783 u32 32),(R Z5559 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u53 Z1885 53),Z6907,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u127 (R u121 Z3036 121) 127),(R Z7599 u95 95),(R u127 (R u121 Z3036 121) 127),(R u127 (R u121 Z3036 121) 127)⟩,(R (R Z4745 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4921,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1119,Z5974,Z1119,Z1119⟩,⟨Z2173,(R Z7091 u46 46),Z2173,Z2173⟩,⟨Z3644,(R Z7824 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R u4 Z351 4),(R Z5136 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,Z6514,Z1325,Z1325⟩,⟨(R u77 Z2336 77),(R Z7229 u95 95),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3873⟩,⟨⟨(R u68 Z581 68),(R Z5333 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1694 65),Z6801,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2760 53),(R Z7453 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4294⟩,⟨⟨Z888,Z5667,Z888,Z888⟩,⟨Z1961,(R Z6944 u52 52),Z1961,Z1961⟩,⟨(R u128 (R u127 Z3243 127) 128),(R Z7648 u46 46),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩,(R Z4776 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4977 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R Z6086 u46 46),Z1146,Z1146⟩,⟨Z2189,(R Z7124 u46 46),Z2189,Z2189⟩,Z3721⟩,⟨⟨(R u1 Z395 1),(R (R Z5172 u112 112) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z6662 u47 47),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7259 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z4010 u78 78)⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z5383 u112 112),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1771,(R Z6846 u52 52),Z1771,Z1771⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z7479 u46 46),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,Z4554⟩,⟨⟨Z970,(R Z5717 u103 103),Z970,Z970⟩,⟨(R Z1998 u47 47),(R Z6978 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z3382,(R Z7699 u95 95),Z3382,Z3382⟩,(R (R Z4815 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4854 u78 78) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),(R Z5766 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7024 u47 47),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3533,(R Z7744 u46 46),Z3533,Z3533⟩⟩,⟨⟨Z251,(R Z5022 u112 112),Z251,Z251⟩,⟨(R u96 Z1219 96),Z6306,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2239,(R Z7163 u46 46),Z2239,Z2239⟩,Z3780⟩,⟨⟨(R Z488 u78 78),(R Z5258 u103 103),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1506,(R Z6728 u47 47),Z1506,Z1506⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7407 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,(R Z4115 u126 126)⟩,⟨⟨Z738,(R (R Z5535 u103 103) u112 112),Z738,Z738⟩,⟨(R u68 Z1853 68),Z6888,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7562 u46 46) u52 52),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R (R Z4666 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4881 u78 78) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R (R Z5817 u112 112) u114 114),Z1098,Z1098⟩,⟨Z2136,Z7072,Z2136,Z2136⟩,⟨Z3594,(R (R Z7788 u47 47) u95 95),Z3594,Z3594⟩⟩,⟨⟨(R Z329 u103 103),(R Z5071 u126 126),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1290,Z6427,Z1290,Z1290⟩,⟨(R (R Z2291 u112 112) u124 124),Z7204,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3835⟩,⟨⟨(R u4 Z551 4),(R Z5285 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1570 27),Z6779,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u117 Z2745 117),(R Z7432 u52 52),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4227 u112 112)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5572 u114 114),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u117 Z1907 117),Z6912,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64),(R Z7610 u52 52),(R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64)⟩,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4930 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,Z6002,Z1123,Z1123⟩,⟨Z2177,Z7101,Z2177,Z2177⟩,⟨Z3682,(R Z7834 u47 47),Z3682,Z3682⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5142 u103 103) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,(R Z6562 u52 52),Z1330,Z1330⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z7239 u95 95),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,Z3877⟩,⟨⟨(R u68 Z589 68),(R Z5356 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,Z6823,Z1712,Z1712⟩,⟨(R u117 Z2789 117),(R (R Z7457 u46 46) u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4398 u114 114)⟩,⟨⟨(R Z913 u114 114),(R Z5678 u126 126),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1966,Z6961,Z1966,Z1966⟩,⟨Z3331,(R Z7674 u46 46),Z3331,Z3331⟩,(R (R Z4782 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4995 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,Z6126,Z1161,Z1161⟩,⟨(R (R Z2212 u47 47) u59 59),(R Z7133 u46 46),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,Z3733⟩,⟨⟨(R u65 Z421 65),(R Z5185 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u60 (R u27 Z1398 27) 60),(R Z6673 u46 46),(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7263 u52 52) u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u77 Z651 77),(R Z5391 u114 114),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1793,(R (R Z6852 u46 46) u95 95),Z1793,Z1793⟩,⟨(R u57 Z2918 57),(R (R Z7484 u46 46) u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4564 u112 112)⟩,⟨⟨(R u4 Z982 4),(R (R Z5723 u103 103) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2032,(R Z6989 u47 47),Z2032,Z2032⟩,⟨Z3388,(R Z7708 u46 46),Z3388,Z3388⟩,(R (R Z4819 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4861 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5774 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),(R (R Z7034 u47 47) u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3540,(R Z7757 u52 52),Z3540,Z3540⟩⟩,⟨⟨(R Z275 u78 78),(R Z5034 u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6330,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2243,(R (R Z7170 u47 47) u52 52),Z2243,Z2243⟩,Z3789⟩,⟨⟨(R u27 Z512 27),(R (R Z5262 u103 103) u114 114),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1510,Z6735,Z1510,Z1510⟩,⟨(R u53 Z2724 53),Z7412,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4142⟩,⟨⟨(R u77 Z746 77),(R Z5544 u112 112),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u68 Z1860 68),Z6895,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2951 57),(R Z7575 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4889 u78 78) u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,(R Z5830 u126 126),Z1107,Z1107⟩,⟨(R Z2157 u46 46),(R Z7078 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3610,(R (R (R Z7794 u47 47) u52 52) u95 95),Z3610,Z3610⟩⟩,⟨⟨Z334,Z5080,Z334,Z334⟩,⟨Z1305,Z6469,Z1305,Z1305⟩,⟨(R (R Z2316 u46 46) u47 47),Z7217,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3858⟩,⟨⟨(R u4 Z560 4),(R (R Z5292 u112 112) u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6787,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7439,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z4270 u103 103)⟩,⟨⟨(R u65 Z843 65),(R Z5654 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z6933,Z1924,Z1924⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7623 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4945 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1127,(R Z6022 u52 52),Z1127,Z1127⟩,⟨Z2181,Z7108,Z2181,Z2181⟩,⟨Z3691,(R (R Z7840 u47 47) u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u68 Z372 68),(R Z5151 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,(R (R Z6585 u46 46) u95 95),Z1338,Z1338⟩,⟨(R u127 Z2446 127),(R Z7245 u47 47),(R u127 Z2446 127),(R u127 Z2446 127)⟩,(R Z3974 u78 78)⟩,⟨⟨(R u77 Z637 77),(R (R Z5367 u103 103) u114 114),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1739,Z6833,Z1739,Z1739⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7466 u52 52),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,(R Z4518 u103 103)⟩,⟨⟨Z917,(R (R Z5691 u112 112) u126 126),Z917,Z917⟩,⟨Z1970,Z6966,Z1970,Z1970⟩,⟨Z3352,(R (R Z7682 u46 46) u47 47),Z3352,Z3352⟩,(R Z4789 u78 78)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z5003 u103 103),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R Z1176 u95 95),(R Z6154 u46 46),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2220,(R Z7139 u95 95),Z2220,Z2220⟩,Z3739⟩,⟨⟨(R u65 Z428 65),Z5200,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),(R Z6682 u52 52),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2613,(R Z7279 u46 46),Z2613,Z2613⟩,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨Z669,(R Z5398 u112 112),Z669,Z669⟩,⟨Z1815,(R Z6861 u52 52),Z1815,Z1815⟩,⟨(R u121 Z2930 121),(R Z7510 u52 52),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4594 u112 112)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5730 u103 103) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u56 Z2040 56),(R Z6997 u46 46),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z3418,(R Z7719 u46 46),Z3418,Z3418⟩,(R (R Z4838 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4843 u78 78) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R Z5745 u103 103) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u56 Z2050 56),(R (R Z7005 u46 46) u95 95),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3471,(R Z7725 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z5010 u103 103) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,Z6210,Z1182,Z1182⟩,⟨Z2228,Z7146,Z2228,Z2228⟩,Z3760⟩,⟨⟨Z459,Z5230,Z459,Z459⟩,⟨(R Z1472 u13 13),Z6718,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2660,(R (R Z7287 u46 46) u47 47),Z2660,Z2660⟩,(R Z4078 u103 103)⟩,⟨⟨Z722,Z5522,Z722,Z722⟩,⟨(R u4 Z1825 4),(R Z6872 u52 52),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2937 121),(R Z7527 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4621 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4869 u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5794 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2119 121),(R Z7049 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3566,(R (R Z7766 u47 47) u52 52),Z3566,Z3566⟩⟩,⟨⟨Z301,(R Z5049 u126 126),Z301,Z301⟩,⟨(R u121 Z1268 121),Z6362,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u60 Z2254 60),(R Z7193 u95 95),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3823⟩,⟨⟨(R Z540 u91 91),(R Z5271 u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1527 96),(R Z6746 u52 52),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u53 Z2736 53),Z7423,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4166 u114 114)⟩,⟨⟨Z771,(R Z5553 u114 114),Z771,Z771⟩,⟨(R u53 Z1874 53),Z6904,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2956 57),(R Z7586 u52 52),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4914 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z5954,Z1115,Z1115⟩,⟨Z2167,Z7085,Z2167,Z2167⟩,⟨Z3635,(R (R Z7813 u46 46) u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z345 4),(R Z5113 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,(R Z6486 u52 52),Z1319,Z1319⟩,⟨(R u77 Z2325 77),(R Z7224 u47 47),(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3864⟩,⟨⟨(R u68 Z574 68),(R Z5329 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1659,Z6798,Z1659,Z1659⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7449 u46 46),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,(R Z4287 u112 112)⟩,⟨⟨Z864,Z5663,Z864,Z864⟩,⟨Z1955,Z6941,Z1955,Z1955⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7634 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R (R Z4773 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4971,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,(R Z6066 u95 95),Z1135,Z1135⟩,⟨Z2186,(R Z7116 u52 52),Z2186,Z2186⟩,Z3716⟩,⟨⟨Z384,(R Z5163 u126 126),Z384,Z384⟩,⟨(R u27 Z1347 27),(R Z6646 u52 52),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7253 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u77 Z644 77),(R Z5375 u112 112),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R Z1762 u114 114),Z6842,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u127 (R u117 Z2843 117) 127),(R Z7475 u46 46),(R u127 (R u117 Z2843 117) 127),(R u127 (R u117 Z2843 117) 127)⟩,(R (R Z4530 u103 103) u114 114)⟩,⟨⟨(R Z967 u91 91),(R (R Z5711 u103 103) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1975,Z6972,Z1975,Z1975⟩,⟨Z3373,(R Z7693 u46 46),Z3373,Z3373⟩,(R Z4794 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4851 u78 78) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z5759 u126 126),Z1018,Z1018⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7020 u52 52),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3495,(R (R Z7737 u46 46) u95 95),Z3495,Z3495⟩⟩,⟨⟨Z248,(R Z5015 u114 114),Z248,Z248⟩,⟨(R u96 Z1210 96),Z6294,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2236,(R Z7159 u46 46),Z2236,Z2236⟩,Z3775⟩,⟨⟨Z466,Z5249,Z466,Z466⟩,⟨(R (R Z1495 u95 95) u125 125),Z6725,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z7400,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,(R Z4098 u114 114)⟩,⟨⟨(R u77 Z733 77),(R Z5530 u126 126),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u4 Z1836 4),(R (R Z6879 u46 46) u52 52),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2944 121),(R Z7553 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4650 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4876 u78 78) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R Z5802 u114 114),Z1087,Z1087⟩,⟨(R u121 Z2126 121),Z7069,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3589,(R (R Z7784 u47 47) u95 95),Z3589,Z3589⟩⟩,⟨⟨Z306,Z5063,Z306,Z306⟩,⟨(R u121 Z1280 121),(R Z6394 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R Z7198 u46 46),Z2272,Z2272⟩,Z3829⟩,⟨⟨(R Z545 u91 91),(R Z5278 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u27 Z1564 27),(R Z6760 u46 46),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u117 Z2741 117),Z7429,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4210 u103 103)⟩,⟨⟨(R Z784 u32 32),(R Z5564 u126 126),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u53 Z1887 53),(R Z6908 u95 95),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u127 (R u121 Z3037 121) 127),(R (R Z7601 u46 46) u95 95),(R u127 (R u121 Z3037 121) 127),(R u127 (R u121 Z3037 121) 127)⟩,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4923,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1120,Z5978,Z1120,Z1120⟩,⟨Z2174,(R Z7093 u52 52),Z2174,Z2174⟩,⟨Z3651,(R Z7825 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z352 4),(R Z5138 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,(R Z6517 u46 46),Z1326,Z1326⟩,⟨(R Z2342 u125 125),Z7232,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3874⟩,⟨⟨(R u68 Z583 68),(R Z5338 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),(R Z6804 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2761 53),(R Z7454 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4306 u126 126)⟩,⟨⟨Z895,(R Z5670 u126 126),Z895,Z895⟩,⟨Z1962,Z6953,Z1962,Z1962⟩,⟨(R u128 (R u127 Z3245 127) 128),(R (R Z7656 u46 46) u95 95),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩,(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4991 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R Z6094 u52 52),Z1151,Z1151⟩,⟨Z2191,(R Z7125 u47 47),Z2191,Z2191⟩,Z3722⟩,⟨⟨(R u1 Z396 1),(R Z5173 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z6665 u52 52),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7260 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,(R Z4016 u78 78)⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z5385,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1782,(R Z6848 u95 95),Z1782,Z1782⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z7480 u47 47),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,Z4558⟩,⟨⟨(R u4 Z973 4),(R (R Z5718 u103 103) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2001 u47 47),(R Z6979 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3384,(R (R Z7701 u46 46) u95 95),Z3384,Z3384⟩,(R Z4816 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R Z5768 u112 112) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z7028 u47 47),Z2083,Z2083⟩,⟨Z3534,(R Z7752 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z254,Z5024,Z254,Z254⟩,⟨(R u96 Z1222 96),(R Z6314 u95 95),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2240,(R Z7164 u47 47),Z2240,Z2240⟩,Z3784⟩,⟨⟨(R Z491 u78 78),(R Z5259 u103 103),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1507,(R Z6729 u52 52),Z1507,Z1507⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7408 u47 47),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,(R Z4116 u126 126)⟩,⟨⟨Z740,(R (R Z5536 u103 103) u114 114),Z740,Z740⟩,⟨(R u68 Z1854 68),Z6889,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7564 u47 47) u52 52),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R (R Z4667 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4883 u78 78) u112 112) u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R Z5818 u112 112),Z1100,Z1100⟩,⟨Z2138,(R Z7073 u95 95),Z2138,Z2138⟩,⟨Z3595,(R (R Z7789 u52 52) u95 95),Z3595,Z3595⟩⟩,⟨⟨(R Z330 u103 103),Z5074,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1299,(R Z6434 u46 46),Z1299,Z1299⟩,⟨(R (R Z2293 u112 112) u124 124),Z7205,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3837⟩,⟨⟨(R u4 Z554 4),(R Z5286 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1577 u32 32) u63 63),Z6780,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u117 Z2747 117),Z7434,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4230 u114 114)⟩,⟨⟨Z811,(R (R Z5575 u114 114) u126 126),Z811,Z811⟩,⟨(R u117 Z1914 117),(R Z6913 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7619 u46 46),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4932,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,Z6006,Z1124,Z1124⟩,⟨Z2178,(R Z7103 u46 46),Z2178,Z2178⟩,⟨Z3683,(R Z7835 u52 52),Z3683,Z3683⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5146 u103 103) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,(R Z6574 u95 95),Z1335,Z1335⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z7242,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,Z3878⟩,⟨⟨(R u68 Z590 68),(R Z5363 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1726,Z6824,Z1726,Z1726⟩,⟨(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z7458 u47 47) u95 95),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩,(R Z4414 u126 126)⟩,⟨⟨(R Z914 u114 114),(R Z5685 u126 126),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1967,(R Z6962 u95 95),Z1967,Z1967⟩,⟨Z3337,(R Z7675 u47 47),Z3337,Z3337⟩,(R Z4785 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4996 u114 114),Z175,Z175⟩,⟨Z1165,Z6130,Z1165,Z1165⟩,⟨Z2216,(R Z7134 u47 47),Z2216,Z2216⟩,Z3735⟩,⟨⟨(R u65 Z422 65),Z5194,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u60 (R u27 Z1404 27) 60),(R Z6674 u46 46),(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩,⟨(R Z2581 u52 52),Z7272,(R Z2581 u52 52),(R Z2581 u52 52)⟩,(R (R Z4028 u78 78) u114 114)⟩,⟨⟨Z663,Z5392,Z663,Z663⟩,⟨Z1805,(R (R Z6853 u47 47) u95 95),Z1805,Z1805⟩,⟨(R u57 Z2926 57),(R (R Z7486 u47 47) u52 52),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4566 u114 114)⟩,⟨⟨(R u4 Z984 4),(R (R Z5725 u103 103) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u56 Z2033 56),(R Z6990 u52 52),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3412,(R Z7709 u47 47),Z3412,Z3412⟩,(R (R Z4820 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4862 u78 78) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R (R Z5777 u114 114) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2097 57),Z7038,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3542,(R Z7759 u46 46),Z3542,Z3542⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z5036 u112 112) u114 114),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R Z6334 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u60 Z2245 60),Z7188,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3792⟩,⟨⟨Z515,(R Z5263 u103 103),Z515,Z515⟩,⟨Z1517,Z6740,Z1517,Z1517⟩,⟨(R u53 Z2725 53),(R Z7414 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4146 u103 103)⟩,⟨⟨(R Z756 u95 95),(R Z5545 u114 114),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u68 Z1862 68),Z6896,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2952 57),(R Z7576 u52 52),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R Z5838 u112 112) u114 114),Z1108,Z1108⟩,⟨(R Z2159 u46 46),(R Z7079 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3611,Z7797,Z3611,Z3611⟩⟩,⟨⟨(R u4 Z335 4),(R Z5081 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,Z6470,Z1310,Z1310⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z7218 u95 95),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,Z3859⟩,⟨⟨(R u4 Z561 4),(R Z5293 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6789 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2753,(R Z7440 u46 46),Z2753,Z2753⟩,Z4274⟩,⟨⟨(R u65 Z845 65),(R Z5655 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1948 u46 46),Z6934,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7624 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4761 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4950 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1128,Z6042,Z1128,Z1128⟩,⟨Z2182,(R Z7109 u95 95),Z2182,Z2182⟩,⟨Z3696,(R (R Z7843 u46 46) u47 47),Z3696,Z3696⟩⟩,⟨⟨(R u68 Z373 68),(R Z5155 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,(R (R Z6593 u52 52) u95 95),Z1339,Z1339⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z7246 u52 52),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u77 Z638 77),(R Z5368 u103 103),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1743,Z6834,Z1743,Z1743⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7468,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,(R Z4520 u103 103)⟩,⟨⟨(R u27 Z935 27),(R (R Z5696 u114 114) u126 126),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1971,(R Z6967 u46 46),Z1971,Z1971⟩,⟨Z3353,(R (R Z7683 u46 46) u52 52),Z3353,Z3353⟩,(R Z4790 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5004 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1177 u95 95),(R Z6162 u52 52),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2221,(R Z7140 u95 95),Z2221,Z2221⟩,Z3741⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5201 u112 112),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z6690 u46 46) u47 47),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2634 u52 52) u59 59),(R Z7280 u47 47),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z4051⟩,⟨⟨Z705,(R (R Z5401 u112 112) u126 126),Z705,Z705⟩,⟨(R Z1816 u103 103),(R Z6866 u47 47),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 Z2932 121),Z7516,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4596 u112 112)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5732 u103 103) u112 112) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u56 Z2042 56),(R Z6998 u47 47),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3424,(R Z7720 u47 47),Z3424,Z3424⟩,(R Z4839 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4847 u78 78) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),Z5753,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2052,(R (R Z7006 u47 47) u95 95),Z2052,Z2052⟩,⟨Z3472,(R (R Z7728 u46 46) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z5012,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u56 Z1186 56),(R Z6218 u46 46),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2230,(R Z7150 u52 52),Z2230,Z2230⟩,Z3761⟩,⟨⟨Z461,(R Z5233 u126 126),Z461,Z461⟩,⟨(R Z1473 u13 13),Z6719,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2661,(R (R Z7288 u46 46) u52 52),Z2661,Z2661⟩,Z4082⟩,⟨⟨(R (R Z729 u13 13) u47 47),Z5523,(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R u4 Z1827 4),(R Z6874 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2938 121),(R Z7529 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4870 u78 78) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R Z5796 u112 112) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2121 121),(R Z7050 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3570,(R (R Z7779 u47 47) u95 95),Z3570,Z3570⟩⟩,⟨⟨Z302,Z5057,Z302,Z302⟩,⟨(R u121 Z1270 121),Z6377,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u60 Z2259 60),Z7195,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3826⟩,⟨⟨Z541,Z5272,Z541,Z541⟩,⟨(R u96 Z1528 96),Z6749,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u117 Z2737 117),(R Z7425 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4182 u126 126)⟩,⟨⟨(R Z779 u32 32),Z5554,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u53 Z1879 53),Z6905,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2982 121),(R Z7588 u95 95),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4743 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4916,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z5962,Z1116,Z1116⟩,⟨Z2169,Z7087,Z2169,Z2169⟩,⟨Z3637,(R Z7820 u47 47),Z3637,Z3637⟩⟩,⟨⟨(R u4 Z346 4),Z5129,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,Z6494,Z1320,Z1320⟩,⟨(R u77 Z2330 77),Z7227,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3866⟩,⟨⟨(R u68 Z577 68),Z5330,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),Z6799,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2758 53),(R Z7450 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4288 u112 112)⟩,⟨⟨Z882,Z5664,Z882,Z882⟩,⟨Z1957,(R Z6942 u46 46),Z1957,Z1957⟩,⟨(R Z3183 u46 46),(R Z7641 u52 52),(R Z3183 u46 46),(R Z3183 u46 46)⟩,(R Z4774 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4972 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,Z6074,Z1137,Z1137⟩,⟨Z2187,Z7122,Z2187,Z2187⟩,Z3718⟩,⟨⟨Z387,(R Z5165 u112 112),Z387,Z387⟩,⟨(R u27 Z1349 27),(R Z6657 u46 46),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7254 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u77 Z645 77),Z5377,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R Z1763 u114 114),(R Z6844 u46 46),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2845 117),(R Z7476 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4546 u103 103) u126 126)⟩,⟨⟨(R Z968 u91 91),(R Z5712 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1976,(R Z6973 u95 95),Z1976,Z1976⟩,⟨Z3376,(R Z7694 u47 47),Z3376,Z3376⟩,(R (R Z4797 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5761 u112 112),Z1023,Z1023⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z7022,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3530,(R (R Z7738 u47 47) u95 95),Z3530,Z3530⟩⟩,⟨⟨Z249,Z5016,Z249,Z249⟩,⟨(R u96 Z1213 96),Z6298,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2237,(R Z7160 u47 47),Z2237,Z2237⟩,Z3776⟩,⟨⟨Z476,(R Z5251 u112 112),Z476,Z476⟩,⟨Z1500,Z6726,Z1500,Z1500⟩,⟨(R (R Z2715 u114 114) u120 120),Z7401,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,(R Z4099 u114 114)⟩,⟨⟨(R u77 Z735 77),(R Z5532 u103 103),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u68 Z1848 68),(R (R Z6881 u47 47) u52 52),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7555 u52 52),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,(R (R Z4651 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4877 u78 78) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R Z5805 u114 114) u126 126),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z7070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3591,(R (R Z7785 u52 52) u95 95),Z3591,Z3591⟩⟩,⟨⟨Z310,Z5064,Z310,Z310⟩,⟨(R Z1282 u91 91),Z6422,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7199 u47 47),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3830⟩,⟨⟨Z546,Z5280,Z546,Z546⟩,⟨(R u27 Z1565 27),(R Z6761 u47 47),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u117 Z2742 117),(R Z7430 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4225 u112 112)⟩,⟨⟨(R u96 Z790 96),(R Z5567 u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u117 Z1903 117),Z6910,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3039 121),(R (R Z7602 u47 47) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4749 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4926 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1121,Z5982,Z1121,Z1121⟩,⟨Z2175,Z7095,Z2175,Z2175⟩,⟨Z3677,(R (R Z7828 u46 46) u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z353 4),(R Z5139 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R Z6518 u46 46),Z1328,Z1328⟩,⟨Z2379,(R Z7235 u47 47),Z2379,Z2379⟩,Z3875⟩,⟨⟨(R u68 Z586 68),(R Z5352 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1700 65),(R Z6809 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2762 53),(R Z7455 u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4382⟩,⟨⟨Z901,Z5672,Z901,Z901⟩,⟨Z1964,(R Z6957 u52 52),Z1964,Z1964⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R (R Z7657 u47 47) u95 95),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,(R (R Z4778 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4992,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z6110,Z1153,Z1153⟩,⟨Z2198,(R Z7126 u52 52),Z2198,Z2198⟩,Z3727⟩,⟨⟨(R u65 Z415 65),(R (R Z5176 u112 112) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R Z6666 u52 52),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7261 u46 46) u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R (R Z4021 u78 78) u112 112)⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z5388 u126 126),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1787,(R Z6850 u95 95),Z1787,Z1787⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7481 u52 52),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,(R Z4562 u112 112)⟩,⟨⟨(R u4 Z976 4),(R (R Z5719 u103 103) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2002 u47 47),(R Z6980 u52 52),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3385,(R (R Z7702 u47 47) u95 95),Z3385,Z3385⟩,(R Z4817 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4859 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z5769 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3536,(R Z7755 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z264,(R Z5027 u126 126),Z264,Z264⟩,⟨(R Z1231 u120 120),Z6322,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2241,(R (R Z7167 u46 46) u47 47),Z2241,Z2241⟩,Z3786⟩,⟨⟨(R Z492 u78 78),(R Z5260 u103 103),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1508,Z6733,Z1508,Z1508⟩,⟨(R u53 Z2721 53),(R Z7409 u52 52),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z4122⟩,⟨⟨(R u77 Z742 77),(R Z5537 u103 103),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u68 Z1857 68),Z6890,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7568,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4884 u78 78) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R (R Z5821 u112 112) u126 126),Z1103,Z1103⟩,⟨Z2140,Z7076,Z2140,Z2140⟩,⟨Z3596,(R (R (R Z7791 u46 46) u47 47) u95 95),Z3596,Z3596⟩⟩,⟨⟨(R Z332 u103 103),(R Z5077 u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1300,(R Z6442 u52 52),Z1300,Z1300⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7211 u46 46),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3840⟩,⟨⟨(R u4 Z555 4),Z5287,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6781,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u117 Z2748 117),(R Z7435 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4234⟩,⟨⟨(R u1 Z814 1),(R Z5579 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1917 117),(R Z6914 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u60 (R (R Z3076 u52 52) u59 59) 60),(R Z7620 u47 47),(R u60 (R (R Z3076 u52 52) u59 59) 60),(R u60 (R (R Z3076 u52 52) u59 59) 60)⟩,(R (R Z4757 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4935 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1125,(R Z6014 u46 46),Z1125,Z1125⟩,⟨Z2179,(R Z7105 u52 52),Z2179,Z2179⟩,⟨Z3684,(R (R Z7837 u46 46) u47 47),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z367 68),Z5149,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R Z6578 u95 95),Z1336,Z1336⟩,⟨(R u127 Z2439 127),Z7243,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3879⟩,⟨⟨(R u68 Z592 68),(R Z5364 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1729,(R Z6825 u46 46),Z1729,Z1729⟩,⟨Z2806,(R (R Z7459 u52 52) u95 95),Z2806,Z2806⟩,(R Z4486 u112 112)⟩,⟨⟨(R Z915 u114 114),(R (R Z5687 u112 112) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1968,Z6964,Z1968,Z1968⟩,⟨Z3341,(R Z7678 u46 46),Z3341,Z3341⟩,(R Z4787 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5000 u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,Z6142,Z1167,Z1167⟩,⟨Z2217,(R Z7135 u52 52),Z2217,Z2217⟩,Z3737⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5197 u103 103),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u60 Z1410 60),(R Z6677 u47 47),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R Z2582 u52 52),Z7273,(R Z2582 u52 52),(R Z2582 u52 52)⟩,(R Z4032 u78 78)⟩,⟨⟨Z664,(R Z5395 u126 126),Z664,Z664⟩,⟨(R Z1813 u103 103),(R (R Z6854 u52 52) u95 95),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2928 57),Z7501,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4570⟩,⟨⟨(R u4 Z987 4),(R (R Z5726 u103 103) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u56 Z2036 56),(R Z6992 u95 95),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3413,(R Z7710 u52 52),Z3413,Z3413⟩,(R Z4821 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4863 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R Z5781 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2112 121),Z7042,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3546,(R Z7760 u47 47),Z3546,Z3546⟩⟩,⟨⟨(R Z279 u78 78),(R Z5037 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6338 u47 47),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u60 Z2248 60),Z7189,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3801⟩,⟨⟨Z523,(R (R Z5266 u103 103) u126 126),Z523,Z523⟩,⟨Z1518,Z6742,Z1518,Z1518⟩,⟨(R u53 Z2731 53),Z7418,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4150⟩,⟨⟨Z758,(R Z5549 u126 126),Z758,Z758⟩,⟨(R u68 Z1863 68),(R Z6897 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2953 57),Z7578,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4896 u78 78) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R (R (R Z5841 u112 112) u114 114) u126 126),Z1110,Z1110⟩,⟨Z2163,(R Z7080 u52 52),Z2163,Z2163⟩,⟨Z3613,(R Z7801 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z339 4),(R Z5086 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1311,Z6471,Z1311,Z1311⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z7220,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,Z3860⟩,⟨⟨(R u4 Z563 4),(R (R Z5296 u112 112) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6790 u47 47),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7441 u47 47),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z4278⟩,⟨⟨(R u65 Z849 65),(R (R Z5656 u103 103) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,Z6935,Z1951,Z1951⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7625 u52 52),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R (R Z4766 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4967,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,Z6050,Z1129,Z1129⟩,⟨Z2183,Z7112,Z2183,Z2183⟩,⟨Z3710,(R (R Z7844 u46 46) u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u68 Z377 68),(R Z5158 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1340,(R (R Z6594 u52 52) u95 95),Z1340,Z1340⟩,⟨Z2472,(R Z7248 u95 95),Z2472,Z2472⟩,(R Z3980 u78 78)⟩,⟨⟨(R u77 Z639 77),(R (R Z5371 u103 103) u126 126),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1749,(R Z6835 u46 46),Z1749,Z1749⟩,⟨(R u53 Z2818 53),(R Z7470 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4526 u103 103) u112 112)⟩,⟨⟨Z944,(R Z5708 u103 103),Z944,Z944⟩,⟨Z1972,(R Z6968 u47 47),Z1972,Z1972⟩,⟨Z3355,(R (R Z7685 u47 47) u52 52),Z3355,Z3355⟩,(R Z4791 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5005 u103 103) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1179 u95 95),Z6174,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2222,(R (R Z7141 u46 46) u95 95),Z2222,Z2222⟩,Z3756⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5206 u126 126),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1447,(R (R Z6694 u46 46) u52 52),Z1447,Z1447⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z7281 u52 52),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z4058⟩,⟨⟨Z710,(R (R Z5406 u114 114) u126 126),Z710,Z710⟩,⟨(R Z1817 u103 103),(R Z6867 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2933 121),(R Z7518 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4598 u114 114)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5733 u103 103) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u56 Z2044 56),(R Z6999 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3462,(R Z7721 u52 52),Z3462,Z3462⟩,(R Z4840 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25776 ok25776)
