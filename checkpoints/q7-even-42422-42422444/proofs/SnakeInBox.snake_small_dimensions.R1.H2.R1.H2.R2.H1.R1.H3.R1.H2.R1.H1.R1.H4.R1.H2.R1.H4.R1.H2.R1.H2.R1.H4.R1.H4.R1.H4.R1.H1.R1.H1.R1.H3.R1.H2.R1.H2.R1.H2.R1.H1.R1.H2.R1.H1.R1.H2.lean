import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s26968 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794012) (lf 90117) (lf 90117)) (node (lf 15637881009) (lf 123151745466440) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 882806691430170636) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 8560199074089963962416) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 1144026463994478603) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9372063005305799114848) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 7453250299084138692628) (lf 123709085556881) (lf 123709085556881)) (lf 1153061708849987774)) (node (node (lf 1220629) (lf 1144019866924613660) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1044917583901540360) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034719) (lf 999900282413105174) (lf 53332690034719) (lf 53332690034719)) (lf 3227941)) (node (node (lf 6509830173) (lf 8486457135990288580660) (lf 6509830173) (lf 6509830173)) (node (lf 141300197630113) (lf 1044943972181000200) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004484) (lf 7453367399271520305184) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3440987))) (node (node (node (lf 1597573) (lf 1026915279751708683) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 1144050653250650184) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 5682272796012252938260) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 999913478834339920) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 139646433148939) (lf 647199) (lf 647199)) (node (lf 3557187603) (lf 1103463281961631756) (lf 3557187603) (lf 3557187603)) (node (lf 981901281160872082) (lf 8560145015501272629268) (lf 981901281160872082) (lf 981901281160872082)) (lf 3285391)) (node (node (lf 1237015) (lf 139646433148956) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 101165807435784) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862875) (lf 6125039693076896153626) (lf 140202833862875) (lf 140202833862875)) (lf 3391797)) (node (node (lf 2886000675) (lf 126455917625396) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 6493920523659648335884) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 882806693040783396) (lf 131407277777095) (lf 131407277777095)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 1144013269854748683) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 125358553464916) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 6125012668180596998164) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040055) (lf 8191291226307494019142) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 792710503452475400) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 7010456384819777716246) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293453)) (node (node (lf 85231410240267290920763402) (lf 7822230229749414133804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705583) (lf 909818389160312840) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 855785094605422618) (lf 123710025113761) (lf 123710025113761)) (lf 3408193)) (node (node (lf 11611185315) (lf 1026922976333447226) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276964839618) (lf 7453160222693544607756) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500738633) (lf 1044936279760633894) (lf 66527500738633) (lf 66527500738633)) (lf 3408249))) (node (node (node (lf 1237127) (lf 1026926274868150283) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 1117019159478976598) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 7231844334202947633172) (lf 16040730831) (lf 16040730831)) (lf 1810621)) (node (node (lf 1543675923) (lf 11543085084) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 999880487445102600) (lf 12819259543) (lf 12819259543)) (node (lf 122610245001371) (lf 6493992586751244533782) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 1279038238836817932) (lf 136350985551916) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028256) (lf 114361557975048) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 7453232291282698944544) (lf 15504007363) (lf 15504007363)) (lf 3260747)) (node (node (lf 1324114368627269638) (lf 1144019866924793920) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 98531217821735768159698950) (lf 7010501415318493364236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857051963562) (lf 7453367404769078444074) (lf 130857051963562) (lf 130857051963562)) (lf 136348502523915)))) (node (node (node (node (lf 548871) (lf 1105948) (lf 548871) (lf 548871)) (node (lf 127555698294950) (lf 14630469704) (lf 127555698294950) (lf 127555698294950)) (node (lf 50033081294923) (lf 999900281742016524) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 891820490707484740) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474381430800) (lf 136354877866086) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123159329751184) (lf 7674638249566820237332) (lf 123159329751184) (lf 123159329751184)) (lf 17249067233)) (node (node (lf 3557007381) (lf 589852) (lf 3557007381) (lf 3557007381)) (node (lf 16711688377) (lf 765696601867108360) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 7453340372176197894166) (lf 69825498701855) (lf 69825498701855)) (lf 3260711)) (node (node (lf 6509830161) (lf 1026919677798563892) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595480224) (lf 1044946171204288520) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892455) (lf 7453376406470775062560) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 1204363) (lf 864790088797028363) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 119860458373196) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448781) (lf 6272568606372032331796) (lf 5436448781) (lf 5436448781)) (node (lf 2007269) (lf 1071984267011932264) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 14630469643) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 1103492970118201376) (lf 1532083) (lf 1532083)) (node (lf 1531270608053633044) (lf 8191246162823429537812) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3449251)) (node (node (lf 10134634630) (lf 1035951066443415580) (lf 10134634630) (lf 10134634630)) (node (lf 846779546229620890) (lf 936836688792256520) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139653010940122) (lf 7231844337501482516506) (lf 139653010940122) (lf 139653010940122)) (lf 3359035)) (node (node (lf 11476967587) (lf 864793387868880954) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 1044936279626416164) (lf 135805726941383) (lf 135805726941383)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 102260353220619) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 9372062998708729348180) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 7010456383720266088468) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 8560226109981379395658) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 15436144742) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 693635708220506120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1835220) (lf 6051252714582900473878) (lf 1835220) (lf 1835220)) (lf 3244303)) (node (node (lf 102264984453258) (lf 105564659515436) (lf 102264984453258) (lf 102264984453258)) (node (lf 12953575611) (lf 101166478606344) (lf 12953575611) (lf 12953575611)) (node (lf 17248821457) (lf 936849887898239002) (lf 17248821457) (lf 17248821457)) (lf 3547567)) (node (node (lf 12148121765) (lf 125356808634426) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839556) (lf 828747003226963980) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257893) (lf 7674728331454972461094) (lf 15638257893) (lf 15638257893)) (lf 3506553))) (node (node (node (lf 4899020805) (lf 9060401224) (lf 4899020805) (lf 4899020805)) (node (lf 7449468967) (lf 1144050653250650198) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 8191075026037589147668) (lf 14966972615) (lf 14966972615)) (lf 1720444884563640414)) (node (node (lf 3422740499) (lf 1026919677798285340) (lf 3422740499) (lf 3422740499)) (node (lf 16577454231) (lf 720658405899026440) (lf 16577454231) (lf 16577454231)) (node (lf 999920078253801626) (lf 828753600967917590) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326235)) (node (node (lf 4228128799) (lf 864790089333997620) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421873) (lf 891817184522125320) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 7453277327278972731424) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 15503581351) (lf 123158187999296) (lf 15503581351) (lf 15503581351)) (node (lf 126457193447558) (lf 828753600296828940) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 8560199070791429079082) (lf 1957999) (lf 1957999)) (lf 98965375057948)))) (node (node (node (node (lf 286739) (lf 139646432673803) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 1144037459110920264) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 7453376395475658784780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1666396739890462770) (lf 1044942878038360132) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552835717) (lf 125353386082390) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 134700106678280) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 909828289731313684) (lf 6107603027) (lf 6107603027)) (lf 17248821441)) (node (node (lf 117110136283283) (lf 13690830876) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 909811792090447880) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451359) (lf 7453376400973216923670) (lf 69825364451359) (lf 69825364451359)) (lf 3195179)) (node (node (lf 12886220944) (lf 8265123228703135580212) (lf 12886220944) (lf 12886220944)) (node (lf 4765294659) (lf 1044957166320730120) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 7674755349754201849888) (lf 61029808365607) (lf 61029808365607)) (lf 3440993))) (node (node (node (lf 1597603) (lf 98965106901044) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 9371981929517390020684) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 7231799298206673846292) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523817079) (lf 8560199081786545356862) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 1026943867054456843) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 1103490773510832196) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 8781559987581718446100) (lf 117112149942421) (lf 117112149942421)) (lf 3211529)) (node (node (lf 2214764553) (lf 15301640220) (lf 2214764553) (lf 2214764553)) (node (lf 12685107373) (lf 792723697592205320) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 828753601236353050) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 12013887651) (lf 981886979388538938) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8559955859918876213260) (lf 55531042086981) (lf 55531042086981)) (node (lf 8781695141208057757862) (lf 828759099599880230) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 12483387450) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123788) (lf 1026943867054456918) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 7674539170375017906196) (lf 6375989323) (lf 6375989323)) (lf 25233924200)) (node (node (lf 10805715085) (lf 16643981323) (lf 10805715085) (lf 10805715085)) (node (lf 12416606359) (lf 765693303332175880) (lf 12416606359) (lf 12416606359)) (node (lf 1794139) (lf 7010483406417541988374) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 981886983751221386) (lf 1144008871808401452) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200686117039) (lf 1044928579017981960) (lf 140200686117039) (lf 140200686117039)) (node (lf 9445746397716005126304) (lf 8781541976481743814682) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227975)) (node (node (lf 15369412773) (lf 139650460008506) (lf 15369412773) (lf 15369412773)) (node (lf 56629748359235) (lf 7453178237092054122508) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040878283) (lf 7453277332776530870314) (lf 16040878283) (lf 16040878283)) (lf 3416479))) (node (node (node (lf 106507) (lf 139647037456456) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 9371972930014716657754) (lf 12819243183) (lf 12819243183)) (node (lf 44535523156041) (lf 7674584206371291693076) (lf 44535523156041) (lf 44535523156041)) (lf 141304358953183)) (node (node (lf 12013707411) (lf 12482723868) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270038) (lf 792716001010696200) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832853205) (lf 7453250300183650320406) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 6375596059) (lf 1026919677798449204) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 891820483057057800) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 909828290536620064) (lf 7047258149) (lf 7047258149)) (lf 3490133)) (node (node (lf 12416508069) (lf 136352327729216) (lf 12416508069) (lf 12416508069)) (node (lf 57729259987013) (lf 8781397853597086302220) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538181550126) (lf 936849889374634032) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 112155286536203)))) (node (node (node (node (lf 1106053) (lf 94567060389932) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 15435874376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698520779) (lf 8191264172823892541452) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 999907981276201030) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401546) (lf 1106006) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 864788446912544912) (lf 134703462531080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 1071957876316946452) (lf 14295916739) (lf 14295916739)) (lf 3195139)) (node (node (lf 116560313360530) (lf 123151745466396) (lf 116560313360530) (lf 116560313360530)) (node (lf 105016045559963) (lf 1071941381091704840) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 7674755344256643710998) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178801)) (node (node (lf 123158188531856) (lf 123157382692916) (lf 123158188531856) (lf 123158188531856)) (node (lf 13624713411) (lf 5903624713299868942348) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 8191291205416773091360) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461))) (node (node (node (lf 1409359877) (lf 12080021511) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 14227783764) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 8191029990041315360788) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800663) (lf 8560181070686570725444) (lf 8523800663) (lf 8523800663))) (node (node (lf 927837190414745734) (lf 1035953267681312868) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 169328347856916) (lf 693631310173929480) (lf 169328347856916) (lf 169328347856916)) (node (lf 9003002017000365523092) (lf 5903651740395191353366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765)) (node (node (lf 1269787) (lf 17046683676) (lf 1269787) (lf 1269787)) (node (lf 864795044787683500) (lf 1044925280483049480) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15101321437) (lf 7453250302382673575962) (lf 15101321437) (lf 15101321437)) (lf 3309887)) (node (node (lf 55528894341157) (lf 1116994970222919738) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 6272568601973985820684) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 891813892429758502) (lf 1908841) (lf 1908841)) (lf 3473779))) (node (node (node (lf 73735) (lf 105562176667712) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1035953265466703958) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 6125039689778361270292) (lf 7449862223) (lf 7449862223)) (lf 16712016057)) (node (node (lf 14027071633) (lf 810742494416699420) (lf 14027071633) (lf 14027071633)) (node (lf 12416508055) (lf 882786895388639240) (lf 12416508055) (lf 12416508055)) (node (lf 1558297154224209946) (lf 7674566193072293806102) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293463)) (node (node (lf 18143888187405) (lf 119858310889516) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287689390) (lf 104465953177608) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1876195) (lf 8781650062872800903194) (lf 1876195) (lf 1876195)) (lf 3457353)) (node (node (lf 1368103) (lf 112163071557696) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 7231844329804901122060) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973761226) (lf 936849888971980842) (lf 15973761226) (lf 15973761226)) (lf 3539327))) (node (node (node (lf 1155211) (lf 1026932871938015243) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 7453232284685629177876) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140204310257855)) (node (node (lf 14161207443) (lf 1008911876090232860) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 891795194289242120) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 882806692101259286) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 1318945) (lf 8412634130898297126964) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 1044942872669356040) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 1071957877122252832) (lf 128108474425541) (lf 128108474425541)) (lf 3473751)) (node (node (lf 15637880999) (lf 1117004865827602504) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 8560054939110678544396) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 7674728336952530599984) (lf 16040911023) (lf 16040911023)) (lf 9060401180))))) (node (node (node (node (node (lf 155653) (lf 123151744991243) (lf 155653) (lf 155653)) (node (lf 101166882275492) (lf 704584) (lf 101166882275492) (lf 101166882275492)) (node (lf 12101532530700077023300) (lf 891813890684928012) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1144045712428351662) (lf 909831590682116158) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 42334217805837) (lf 981901273039798283) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605713) (lf 126459138850916) (lf 35737416605713) (lf 35737416605713)) (node (lf 123159329751244) (lf 7674611227969055965204) (lf 123159329751244) (lf 123159329751244)) (lf 1153061708313116862)) (node (node (lf 3556941843) (lf 5771952156) (lf 3556941843) (lf 3556941843)) (node (lf 2039993) (lf 1071939182068416520) (lf 2039993) (lf 2039993)) (node (lf 53332690001999) (lf 1044936278686892054) (lf 53332690001999) (lf 53332690001999)) (lf 3162407)) (node (node (lf 53328528777233) (lf 116560312827956) (lf 53328528777233) (lf 53328528777233)) (node (lf 7121298999747529801888) (lf 1071965570347876360) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099005867797004452) (lf 7674728328156437577760) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490139))) (node (node (node (lf 1204359) (lf 11543085067) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 116561923440716) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 5903633724897170210836) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 1044949475108126800) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1008926169741606923) (lf 647215) (lf 647215)) (node (lf 1482931) (lf 1103489670912180246) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 7305793440084505690132) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 5838659603) (lf 1008926169741606940) (lf 5838659603) (lf 5838659603)) (node (lf 855787295844221098) (lf 882793492458504200) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862863) (lf 6272613645666841002010) (lf 140202833862863) (lf 140202833862863)) (lf 3424565)) (node (node (lf 3422871587) (lf 136351522422836) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 828743704692031500) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 891813892295540772) (lf 135805324288199) (lf 135805324288199)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 864793387331960843) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 126458065109076) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989720716) (lf 6272586620770541846548) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114783975) (lf 8560226107782356140102) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957261) (lf 1144039658134208519) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 101164465094664) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 7305604289999667413014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326221)) (node (node (lf 85232590831888008332066826) (lf 98967589650476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 936839987327189000) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305041) (lf 882806692369694746) (lf 15101305041) (lf 15101305041)) (lf 3440961)) (node (node (lf 12148056227) (lf 12482953274) (lf 12148056227) (lf 12148056227)) (node (lf 954875284410613892) (lf 6051225687487578062860) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1621353597059760200) (lf 1071957877524906022) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424633))) (node (node (node (lf 1368199) (lf 12885426187) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 1144040757645852758) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 7305631310497920057364) (lf 13893198023) (lf 13893198023)) (lf 140753864720572)) (node (node (lf 1812111379) (lf 837768490630152220) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 1044916484389896200) (lf 12013854871) (lf 12013854871)) (node (lf 120410684874907) (lf 828752501456273430) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 1279039888305586188) (lf 139649520484396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1441187619047604256) (lf 122058139484168) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 828755800662294560) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 10847144907794593103878) (lf 8412697187890150195264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486173379) (lf 7453223273088327909388) (lf 127007486173379) (lf 127007486173379)) (node (lf 827469) (lf 7453376411968333201450) (lf 827469) (lf 827469)) (lf 94560953008139)))) (node (node (node (node (lf 155659) (lf 229387) (lf 155659) (lf 155659)) (node (lf 127555698294948) (lf 1117012562409111624) (lf 127555698294948) (lf 127555698294948)) (node (lf 99739700883462732043010058) (lf 1044936278015803404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 909834889216999492) (lf 811091) (lf 811091))) (node (node (lf 81000834017453136398098442) (lf 1144030862041055243) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702701) (lf 139653412798566) (lf 11879702701) (lf 11879702701)) (node (lf 123159329734800) (lf 855785094202769428) (lf 123159329734800) (lf 123159329734800)) (lf 17249067201)) (node (node (lf 5704491029) (lf 136347495497756) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 101165404733448) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 7305793441184017317910) (lf 52232909938767) (lf 52232909938767)) (lf 3309863)) (node (node (lf 6510092321) (lf 1035926877187522612) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933327044768) (lf 1071967769371164680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616135) (lf 7674737335355692335136) (lf 61029942616135) (lf 61029942616135)) (lf 3318163))) (node (node (node (lf 1597579) (lf 918833289358835764) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 123158993305676) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 6493929535256949604372) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 7674737351848366751806) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 14630871130) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 134702523793446) (lf 1466531) (lf 1466531)) (node (lf 186922681532436) (lf 8560181044298291658772) (lf 186922681532436) (lf 186922681532436)) (lf 3514795)) (node (node (lf 2214780949) (lf 15033171996) (lf 2214780949) (lf 2214780949)) (node (lf 855786745484361882) (lf 999887084514967560) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621479630) (lf 7305631313796454940698) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3391803)) (node (node (lf 12013838499) (lf 7527136375461634375738) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 7453151215494289850380) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 7453340379872779288612) (lf 131407143297191) (lf 131407143297191)) (lf 3260783))) (node (node (node (lf 11074117765) (lf 981886982408585274) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1026940568519524438) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 7231817312605183361044) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 8560289163674697580624) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 720657306387382280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2031828) (lf 6125039690877872898070) (lf 2031828) (lf 2031828)) (lf 3260687)) (node (node (lf 119857170497674) (lf 94563771940908) (lf 119857170497674) (lf 119857170497674)) (node (lf 140200686117051) (lf 891806189405683720) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101206689) (lf 999900282681540634) (lf 15101206689) (lf 15101206689)) (lf 3342661)) (node (node (lf 11611185285) (lf 9371972912422530613306) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 7010456379322219577356) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 7453376409769309945894) (lf 16712016103) (lf 16712016103)) (lf 3539321))) (node (node (node (lf 4899086345) (lf 123154362794056) (lf 4899086345) (lf 4899086345)) (node (lf 7449600047) (lf 8412724223781565628506) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 8560009907512451268628) (lf 16040714439) (lf 16040714439)) (lf 1720444884563640382)) (node (node (lf 5570224147) (lf 12080021532) (lf 5570224147) (lf 5570224147)) (node (lf 16577257623) (lf 738672804676943880) (lf 16577257623) (lf 16577257623)) (node (lf 990912328639266970) (lf 7305658333195195957270) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375389)) (node (node (lf 6375612447) (lf 7527136372163099492404) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421857) (lf 909831583300042760) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258211) (lf 855785095008075808) (lf 7047258211) (lf 7047258211)) (lf 3375445)) (node (node (lf 1892519) (lf 9371954901322555981888) (lf 1892519) (lf 1892519)) (node (lf 126457663250566) (lf 7305658327697637818380) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826438291535) (lf 882806693846089776) (lf 69826438291535) (lf 69826438291535)) (lf 102258473926667)))) (node (node (node (node (lf 548883) (lf 810742494416699403) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 1035953265466703944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 8560181039900245147660) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 1071964475802632260) (lf 2023669) (lf 2023669))) (node (node (lf 774698310208405636) (lf 125351037157387) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 134700240912392) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 936849887495585812) (lf 6107619411) (lf 6107619411)) (lf 1157564758855778496)) (node (node (lf 117110136283269) (lf 981901273039798300) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814563866) (lf 936833390257324040) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364418639) (lf 7674737329858134196246) (lf 69825364418639) (lf 69825364418639)) (lf 3244331)) (node (node (lf 15033704592) (lf 8412697181293080428596) (lf 15033704592) (lf 15033704592)) (node (lf 5033730115) (lf 1071984262045827080) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 8191264183819008819232) (lf 56631493189671) (lf 56631493189671)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 98961818288139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288703013) (lf 136353133035596) (lf 3288703013) (lf 3288703013)) (node (lf 114912724033677) (lf 7305586274501646270484) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 8560226103384309628990) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 1103496271203270726) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 8191291198819703324692) (lf 14832804037) (lf 14832804037)) (lf 3227913)) (node (node (lf 153933775552532) (lf 1144039658134208540) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953559221) (lf 101166075904008) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818512) (lf 7453232287984164061210) (lf 193520556818512) (lf 193520556818512)) (lf 3211583)) (node (node (lf 15235113123) (lf 1008908577555415098) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 8781316788803793485836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 7453277330577507614758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 1116994971229945914) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 15033172054) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 8191048004439824875540) (lf 7449731147) (lf 7449731147)) (lf 16712130793)) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 792714901499052040) (lf 12819308711) (lf 12819308711)) (node (lf 52232909840411) (lf 7231844335302459260950) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 18143888236565) (lf 112161729380396) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 101166881308680) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 7674755346455666966554) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 15369281669) (lf 981890277923422272) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 8781343810401557757964) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040878251) (lf 882806693443436586) (lf 16040878251) (lf 16040878251)) (lf 3359103))) (node (node (node (lf 221195) (lf 112159246434380) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 6494001592850987663380) (lf 53331750395977) (lf 53331750395977)) (lf 141304358887615)) (node (node (lf 14161191059) (lf 105557948629020) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675349635222) (lf 101165136265224) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832853197) (lf 7305703369191469744150) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 4228112407) (lf 12080185396) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 909834881834975240) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139018789) (lf 936849888300892192) (lf 57731139018789) (lf 57731139018789)) (lf 3539285)) (node (node (lf 15637733541) (lf 112155958018120) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 828755799320117260) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 999900284157935664) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 116557292929052)))) (node (node (node (node (lf 1138821) (lf 94563771711499) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1144040757645852744) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 8560199054298754662412) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 1044943977549987910) (lf 2023635) (lf 2023635))) (node (node (lf 918828891447050372) (lf 704523) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 134703730999304) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7305766418486741418004) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 954862087049461892) (lf 125351037157404) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399583387) (lf 738678302235164680) (lf 103916399583387) (lf 103916399583387)) (node (lf 105785658228184424395685918) (lf 8191264178321450680342) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211569)) (node (node (lf 1335331) (lf 9371954894725486215220) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 6051198665889813790732) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 8560226086891635212320) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845))) (node (node (node (lf 2483101701) (lf 12080021515) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 1117009263874195540) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 8559964871516177481748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798679) (lf 8191291225207982391364) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 1035953267949748324) (lf 1187857) (lf 1187857)) (node (lf 169328347742228) (lf 720652908340805640) (lf 169328347742228) (lf 169328347742228)) (node (lf 47834326425623) (lf 6125012669280108625942) (lf 47834326425623) (lf 47834326425623)) (lf 3195149)) (node (node (lf 50029859676187) (lf 1144050653250650140) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 101166210138120) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 8191120065332397817882) (lf 15101321425) (lf 15101321425)) (lf 3326271)) (node (node (lf 55528894275589) (lf 1144016568389795898) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 6493929530858903093260) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 909828290939273254) (lf 66527500755045) (lf 66527500755045)) (lf 3506547))) (node (node (node (lf 188423) (lf 105558888153099) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 15301640278) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 6493974571253223391252) (lf 14027448523) (lf 14027448523)) (lf 9445854497302812360888)) (node (node (lf 14027202705) (lf 918828887084204060) (lf 14027202705) (lf 14027202705)) (node (lf 16577405095) (lf 891794094777597960) (lf 16577405095) (lf 16577405095)) (node (lf 1558295504352788506) (lf 8191075027137100775446) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326231)) (node (node (lf 10477894764999764770828) (lf 123156845821996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 107764488110088) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 828752502127362080) (lf 15369789635) (lf 15369789635)) (lf 3490121)) (node (node (lf 1324083581831888902) (lf 116561118134336) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 98530627489893313900199942) (lf 7305631306099873546252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15973761194) (lf 999900283755282474) (lf 15973761194) (lf 15973761194)) (lf 9060401163))) (node (node (node (lf 1269899) (lf 13690830855) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 9371972933313251541088) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 7674593213570546450452) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 140203773386943)) (node (node (lf 12013756563) (lf 1026926274868150300) (lf 12013756563) (lf 12013756563)) (node (lf 1515701) (lf 909809593067159560) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 891813891356016662) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 2214846493) (lf 112162266251316) (lf 2214846493) (lf 2214846493)) (node (lf 106115288670369) (lf 909835981346619400) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425509) (lf 7453340377673756033056) (lf 128108474425509) (lf 128108474425509)) (lf 3490135)) (node (node (lf 12416589989) (lf 1144026463994478664) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 828759097855049740) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718415) (lf 7453376415266868084784) (lf 17114718415) (lf 17114718415)) (lf 5771591691))))) (node (node (node (node (node (lf 286725) (lf 125351036682251) (lf 286725) (lf 286725)) (node (lf 127555161342116) (lf 139646433149000) (lf 127555161342116) (lf 127555161342116)) (node (lf 12101532530700077006856) (lf 909828289194442764) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 974947) (lf 999903583229689918) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 1035944471588290644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 136354743648356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 828759098391920660) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1148553160883421374)) (node (node (lf 29139004465171) (lf 119852807815196) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184565) (lf 720660604922314760) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701911) (lf 1071957876451164182) (lf 69825498701911) (lf 69825498701911)) (lf 3211559)) (node (node (lf 53330676293661) (lf 981883680853770292) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 936859778536783880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099004218327990436) (lf 8191237162221244547104) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539291))) (node (node (node (lf 1335431) (lf 1116987274648551468) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 13690912844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 6051207677487115059220) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108019663920054450) (lf 1044957171689521246) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 1026940568519524363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 1103492969447112726) (lf 12550840499) (lf 12550840499)) (node (lf 186922681647172) (lf 7453376399873705295892) (lf 186922681647172) (lf 186922681647172)) (lf 3318163)) (node (node (lf 5838725143) (lf 14630469660) (lf 5838725143) (lf 5838725143)) (node (lf 855787295844221082) (lf 891800691847462920) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612367) (lf 828750302701420570) (lf 140202699612367) (lf 140202699612367)) (lf 3506485)) (node (node (lf 6644097059) (lf 139650057355316) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 7010429357724455305228) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 909828290805055524) (lf 128108608413863) (lf 128108608413863)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 954865381221548043) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 136353669906516) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 6493947549655459119124) (lf 1695823) (lf 1695823)) (node (lf 2089207) (lf 8560289158177139441734) (lf 2089207) (lf 2089207))) (node (node (lf 2214731785) (lf 1144039658134208523) (lf 2214731785) (lf 2214731785)) (node (lf 103915996881045) (lf 909804095508938760) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950549) (lf 7453178242589612261398) (lf 16711950549) (lf 16711950549)) (lf 3162383)) (node (node (lf 85232590957989897410068490) (lf 837764093523214380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719620923834398) (lf 1044926379994693640) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101304993) (lf 891813891624452122) (lf 15101304993) (lf 15101304993)) (lf 3506497)) (node (node (lf 15369281699) (lf 119859250413626) (lf 15369281699) (lf 15369281699)) (node (lf 1026932878448541828) (lf 6125012663782550487052) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1621361843598311496) (lf 7453340380972290916390) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3449251))) (node (node (node (lf 1630343) (lf 1116998269764829248) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 16643981398) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 7453205263087864905748) (lf 14966972619) (lf 14966972619)) (lf 2089087)) (node (node (lf 5570207763) (lf 918833285130780700) (lf 5570207763) (lf 5570207763)) (node (lf 12819161239) (lf 1071938082556772360) (lf 12819161239) (lf 12819161239)) (node (lf 999920078253867210) (lf 7305649325995941199894) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083)) (node (node (lf 2214846491) (lf 7822257255745224917044) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 127555697704968) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859779) (lf 7453250305681208459296) (lf 1859779) (lf 1859779)) (lf 3178833)) (node (node (lf 1368227) (lf 119859653066816) (lf 1368227) (lf 1368227)) (node (lf 113263053914246) (lf 8781388846397831544844) (lf 113263053914246) (lf 113263053914246)) (node (lf 827437) (lf 7674755355251759988778) (lf 827437) (lf 827437)) (lf 98965106622492)))) (node (node (node (node (lf 286731) (lf 1138716) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1144034160575987784) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 1071957875780075532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 936856486981271620) (lf 811059) (lf 811059))) (node (node (lf 95117487743109) (lf 119855827861590) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 9372063008604333998182) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 882806691967041556) (lf 1728595) (lf 1728595)) (lf 17249018081)) (node (node (lf 5704687637) (lf 139646433034268) (lf 5704687637) (lf 5704687637)) (node (lf 34638576050203) (lf 855768595756695560) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 7674728322658879438870) (lf 69825364451415) (lf 69825364451415)) (lf 3326247)) (node (node (lf 87046201075363972919820304) (lf 12080300084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602263833815416992) (lf 999913472794427400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616103) (lf 8191246169420499304480) (lf 61029942616103) (lf 61029942616103)) (lf 3342687))) (node (node (node (lf 1335443) (lf 954862086109429812) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 125358016593996) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 828744804740546580) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007221) (lf 8560181067388035842110) (lf 2007221) (lf 2007221))) (node (node (lf 1695889) (lf 1117012563415990362) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 1103492970789290026) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 7674755343157132083220) (lf 14295916741) (lf 14295916741)) (lf 3383707)) (node (node (lf 1543675913) (lf 1144037459110920220) (lf 1543675913) (lf 1543675913)) (node (lf 12953559227) (lf 1044923081459761160) (lf 12953559227) (lf 12953559227)) (node (lf 139653010940110) (lf 7453205266386399789082) (lf 139653010940110) (lf 139653010940110)) (lf 3440955)) (node (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 7674512144379207122956) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 828755801064947750) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 981886979388424203) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123812) (lf 14630469718) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 7305604288900155785236) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 8781695128555888640080) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436088337) (lf 15436177510) (lf 5436088337) (lf 5436088337)) (node (lf 12819308723) (lf 738671705165299720) (lf 12819308723) (lf 12819308723)) (node (lf 2031840) (lf 6493974572352735019030) (lf 2031840) (lf 2031840)) (lf 3293455)) (node (node (lf 119859250946186) (lf 11543314476) (lf 119859250946186) (lf 119859250946186)) (node (lf 12953575599) (lf 909820588183601160) (lf 12953575599) (lf 12953575599)) (node (lf 17248821409) (lf 1044936278955327514) (lf 17248821409) (lf 17248821409)) (lf 3162439)) (node (node (lf 15369347237) (lf 126456320278586) (lf 15369347237) (lf 15369347237)) (node (lf 43435608825923) (lf 7231817308207136849932) (lf 43435608825923) (lf 43435608825923)) (node (lf 16712016101) (lf 7674755353052736733222) (lf 16712016101) (lf 16712016101)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 1105992) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 828752501322055700) (lf 16040845519) (lf 16040845519)) (lf 1720444884563509310)) (node (node (lf 10134659219) (lf 1144013269854748700) (lf 10134659219) (lf 10134659219)) (node (lf 855785096216887446) (lf 747680004065902600) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 999919527894007962) (lf 7453232285785140805654) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391773)) (node (node (lf 2080595991) (lf 105565196386356) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 936853181466918920) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806309) (lf 882806692772347936) (lf 6778806309) (lf 6778806309)) (lf 3391829)) (node (node (lf 15503515811) (lf 125357211287616) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 7453232280287582666764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1648378493358686254) (lf 891813893100847152) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 105557411463179)))) (node (node (node (node (lf 548899) (lf 918828887084204043) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 15301640264) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893214411) (lf 8781541968785162420236) (lf 13893214411) (lf 13893214411)) (node (lf 2007267) (lf 909835988728627270) (lf 2007267) (lf 2007267))) (node (node (lf 918813498284261508) (lf 125353654517846) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751766673) (lf 134701314785288) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 999900282278887444) (lf 5839151171) (lf 5839151171)) (lf 3162371)) (node (node (lf 98966046916740) (lf 1026937269984591900) (lf 98966046916740) (lf 98966046916740)) (node (lf 1414162721943142426) (lf 999883785980035080) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 8191246163922941165590) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260715)) (node (node (lf 15033958561) (lf 119858847760436) (lf 15033958561) (lf 15033958561)) (node (lf 5033746499) (lf 5534689831825006821388) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 8560199065293870940192) (lf 61029808136231) (lf 61029808136231)) (lf 3514795))) (node (node (node (lf 1089541) (lf 981883683873701940) (lf 1089541) (lf 1089541)) (node (lf 3288702989) (lf 139651667968076) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301325) (lf 7453160227091591118868) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147479) (lf 7674737355146901635140) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 15033171979) (lf 1695879) (lf 1695879)) (node (lf 29140480991253) (lf 666609712007053320) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832803989) (lf 8560226080294565445652) (lf 14832803989) (lf 14832803989)) (lf 3293449)) (node (node (lf 153933775552520) (lf 15435874332) (lf 153933775552520) (lf 153933775552520)) (node (lf 12953559213) (lf 891802890870751240) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818464) (lf 8191102050933888303130) (lf 193520556818464) (lf 193520556818464)) (lf 3244351)) (node (node (lf 8338730055520019054755) (lf 1026922976333332538) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 5903633720499123699724) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266164902) (lf 855785095410728998) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359091))) (node (node (node (lf 882795696851353733) (lf 918839882200645643) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 846773498580074636) (lf 1117015860944044118) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 8559982885914686996500) (lf 6375989319) (lf 6375989319)) (lf 16712130745)) (node (node (lf 14026940557) (lf 17046757502) (lf 14026940557) (lf 14026940557)) (node (lf 12819308695) (lf 101165002031112) (lf 12819308695) (lf 12819308695)) (node (lf 1558297154224275530) (lf 7305631311597431685142) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227927)) (node (node (lf 18143888236557) (lf 116559775957036) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 891809487940616200) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 8560199061995336056858) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 125905692565637) (lf 12885491776) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 828750301761896460) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040681643) (lf 891813892698193962) (lf 16040681643) (lf 16040681643)) (lf 3383707))) (node (node (node (lf 352267) (lf 981896874993221643) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 828753600833699860) (lf 53331750363153) (lf 53331750363153)) (lf 140204310388959)) (node (node (lf 10403111059) (lf 918839882200645660) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287171734) (lf 855766396733407240) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101305045) (lf 7453277321781414592534) (lf 15101305045) (lf 15101305045)) (lf 3178785)) (node (node (lf 6375596055) (lf 1116991671688036404) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 936856480001851400) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778560549) (lf 999900283084193824) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 12416589991) (lf 1026932871938015304) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 7305676342096147333132) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718439) (lf 1044936280431722544) (lf 17114718439) (lf 17114718439)) (lf 116553869918219)))) (node (node (node (node (lf 1204357) (lf 981879282806915083) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 16643981384) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 8781559983183671934988) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 1071965575314260038) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 136348502523990) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 134704133701640) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 7453340371076686266388) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 954862087049461892) (lf 704540) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 747685501624123400) (lf 105015911276715) (lf 105015911276715)) (node (lf 105785658223678075989245982) (lf 8560199059796312801302) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309873)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 6124985642184786214924) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 7453232293481722200100) (lf 131407277777123) (lf 131407277777123)) (lf 3506533))) (node (node (node (lf 4630585349) (lf 12080734260) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 119860995244116) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 8781325800401094754324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114800375) (lf 8560226106682844512324) (lf 17114800375) (lf 17114800375))) (node (node (lf 1140957193) (lf 15301640203) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 738667307118723080) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 6272586621870053474326) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)) (node (node (lf 50031738724379) (lf 810742495758942252) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 882796790993436680) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248821471) (lf 828759098794573850) (lf 17248821471) (lf 17248821471)) (lf 3350935)) (node (node (lf 10773132750418740527108) (lf 112162668904506) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 828744804203675660) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498697) (lf 936849888703545382) (lf 57731273498697) (lf 57731273498697)) (lf 3252619))) (node (node (node (lf 319495) (lf 981890277923356683) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1144039658134208598) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 828750302298767380) (lf 14027448519) (lf 14027448519)) (lf 2105565)) (node (node (lf 936845490254913676) (lf 954857684640038940) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16577405079) (lf 909808493555515400) (lf 16577405079) (lf 16577405079)) (node (lf 12765570287405265141786) (lf 8560009908611962896406) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3490073)) (node (node (lf 1279039888305635348) (lf 125355869110316) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356162593) (lf 108863999754248) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 7453223284083444187168) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 10847144907794593103878) (lf 1026926274868330560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 7453205258689818394636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973564586) (lf 1044936280029069354) (lf 15973564586) (lf 15973564586)) (lf 126452897726475))) (node (node (node (lf 1400971) (lf 13690830859) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 6494019607249497178132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1153061708850118878)) (node (node (lf 14161240211) (lf 1035933474257109020) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 936831191234035720) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 909828289865531414) (lf 53332690034775) (lf 53332690034775)) (lf 3178789)) (node (node (lf 2214830097) (lf 954862082821095476) (lf 2214830097) (lf 2214830097)) (node (lf 141300197695665) (lf 936857579513495560) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 8560145022098342395936) (lf 125909316706469) (lf 125909316706469)) (lf 3359067)) (node (node (lf 15637815461) (lf 14227767368) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 7453277316283856453644) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 7674755358550294872112) (lf 17114718383) (lf 17114718383)) (lf 9328836636))))) (node (node (node (node (node (lf 548869) (lf 126452897726492) (lf 548869) (lf 548869)) (node (lf 127555698213028) (lf 1008926169741606984) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663051) (lf 936849886958714892) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 1044939579503476798) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 14227767303) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369121227842879504) (lf 139653278580836) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912791199888) (lf 7305703368091958116372) (lf 114912791199888) (lf 114912791199888)) (lf 17249067257)) (node (node (lf 1946329093) (lf 125351037042716) (lf 1946329093) (lf 1946329093)) (node (lf 16711622837) (lf 747682203089190920) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 7305766419586253045782) (lf 53332690001951) (lf 53332690001951)) (lf 3227943)) (node (node (lf 4362346513) (lf 1008905279020646452) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933595545760) (lf 999910174259494920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099005867796758692) (lf 8560172043696106668064) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3162463))) (node (node (node (lf 1597575) (lf 837768490630152203) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1144026463994560588) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 6124994653782087483412) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 1071978769453793374) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 14630469639) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 1103490771094913056) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647124) (lf 7674737328758622568468) (lf 186922681647124) (lf 186922681647124)) (lf 3326211)) (node (node (lf 10256777031044682629126) (lf 1026943867054456860) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844155546) (lf 909815090625380360) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123160269373646) (lf 7010483408616565243930) (lf 123160269373646) (lf 123160269373646)) (lf 3522869)) (node (node (lf 11208532131) (lf 9372062981116543303732) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 7231790286609372577804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 999900283352629284) (lf 131407143526599) (lf 131407143526599)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 102263641784378) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 139652204838996) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 828747003763834900) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 8781695123058330501190) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 1144039659006836836) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759972) (lf 675621309442588680) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644833492) (lf 8781343815899115896854) (lf 16644833492) (lf 16644833492)) (lf 3211535)) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719070832476190) (lf 792726996127137800) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709890896033) (lf 909828290133966874) (lf 123709890896033) (lf 123709890896033)) (lf 3522881)) (node (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 6272586616372495335436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835916005) (lf 7453367402570055188518) (lf 136904835916005) (lf 136904835916005)) (lf 3473785))) (node (node (node (lf 1140924421) (lf 1144019866924613643) (lf 1140924421) (lf 1140924421)) (node (lf 4228243495) (lf 17046683734) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7674566191972782178324) (lf 16040714443) (lf 16040714443)) (lf 69826438225983)) (node (node (lf 1812127763) (lf 954862082686615580) (lf 1812127763) (lf 1812127763)) (node (lf 16577454247) (lf 693636807732150280) (lf 16577454247) (lf 16577454247)) (node (lf 999920078253867162) (lf 7453223278585886048278) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293467)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 130854232637448) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859747) (lf 828759099197227040) (lf 1859747) (lf 1859747)) (lf 3244369)) (node (node (lf 1433767) (lf 8412724209487914467392) (lf 1433767) (lf 1433767)) (node (lf 1035941177349128326) (lf 6272640659568023879692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 630829) (lf 8191264189316566958122) (lf 630829) (lf 630829)) (lf 98959536390155)))) (node (node (node (node (lf 548875) (lf 136348502523932) (lf 548875) (lf 548875)) (node (lf 25841543503907) (lf 15033172040) (lf 25841543503907) (lf 25841543503907)) (node (lf 12175256455500821782538) (lf 7453340366678639755276) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 679987) (lf 999906881764573252) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 123151745466379) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460911) (lf 139654620758136) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 891813891221798932) (lf 5839167571) (lf 5839167571)) (lf 17249018049)) (node (node (lf 46732801187861) (lf 1026932871938015260) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 891797393312530440) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451407) (lf 8191237156723686408214) (lf 69825364451407) (lf 69825364451407)) (lf 3162411)) (node (node (lf 123708011454609) (lf 1144013269855027252) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 1044949469739221000) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 8560181050895361425440) (lf 57731273252903) (lf 57731273252903)) (lf 3408225))) (node (node (node (lf 1597587) (lf 954862086377865268) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 126457528238156) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 7010438369321756573716) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 7674755366246876266558) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 1144034160575987723) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 134703731900490) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 8191264177221939052564) (lf 14295916693) (lf 14295916693)) (lf 3178761)) (node (node (lf 2214780937) (lf 1035953265466703900) (lf 2214780937) (lf 2214780937)) (node (lf 12685107381) (lf 765702099425329160) (lf 12685107381) (lf 12685107381)) (node (lf 139652943790286) (lf 7453223280784909303834) (lf 139652943790286) (lf 139652943790286)) (lf 3506491)) (node (node (lf 11476983971) (lf 918836583665827898) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 8191020978444014092300) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394278) (lf 7453250308979743342630) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 12482723851) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 1144034160575987798) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 7453178241490100633620) (lf 5302214727) (lf 5302214727)) (lf 25233924214)) (node (node (lf 5436219409) (lf 1117019160485757030) (lf 5436219409) (lf 5436219409)) (node (lf 12416606375) (lf 747678904554258440) (lf 12416606375) (lf 12416606375)) (node (lf 16644833492) (lf 828750302432985110) (lf 16644833492) (lf 16644833492)) (lf 3326223)) (node (node (lf 981886983751221386) (lf 1116987273641525292) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114341567) (lf 999892582073188360) (lf 17114341567) (lf 17114341567)) (node (lf 141302345375905) (lf 8191246166121964421146) (lf 141302345375905) (lf 141302345375905)) (lf 3211591)) (node (node (lf 12148056197) (lf 136351925076026) (lf 12148056197) (lf 12148056197)) (node (lf 47833655337027) (lf 7305604284502109274124) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093924) (lf 8191264187117543702566) (lf 136355080093924) (lf 136355080093924)) (lf 3219847))) (node (node (node (lf 1138699) (lf 1138760) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 125358956118106) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 7305649324896429572116) (lf 1712209) (lf 1712209)) (lf 141304358953199)) (node (node (lf 10403094675) (lf 918836583665713180) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270054) (lf 765694402843820040) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101305051) (lf 6494019608349008805910) (lf 15101305051) (lf 15101305051)) (lf 3440925)) (node (node (lf 4228112411) (lf 918833285130944564) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1044939574134423560) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258181) (lf 891813892027105312) (lf 7047258181) (lf 7047258181)) (lf 3424597)) (node (node (lf 11879637157) (lf 9371972915721065496640) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 8560036924712169029644) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648386740299874350) (lf 909828291610361904) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 9060286492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702001000833034) (lf 1117018059967332424) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13758980291) (lf 7674755338759085572108) (lf 13758980291) (lf 13758980291)) (node (lf 2007251) (lf 936857586492899398) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 126452897726550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 16443179016) (lf 12953460881) (lf 12953460881)) (node (lf 14698586323) (lf 1044936278552674324) (lf 14698586323) (lf 14698586323)) (lf 3187075)) (node (node (lf 116558232961156) (lf 14227767324) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559979) (lf 1044919782924828680) (lf 105016045559979) (lf 105016045559979)) (node (lf 105785658228184424664186910) (lf 8560181045397803286550) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3309867)) (node (node (lf 123158188531856) (lf 9371927873127721943092) (lf 123158188531856) (lf 123158188531856)) (node (lf 13356277955) (lf 5682263784414951669772) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 8781559994178788212768) (lf 65427854647335) (lf 65427854647335)) (lf 3539297))) (node (node (node (lf 872488965) (lf 981883680853491723) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 1035944469373567060) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 7674521155976508391444) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 8191246189211708604484) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 1144037459110920203) (lf 1695919) (lf 1695919)) (node (lf 169328347856932) (lf 675616911396012040) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295802005) (lf 8560289130689348747284) (lf 14295802005) (lf 14295802005)) (lf 3326217)) (node (node (lf 153933775536136) (lf 16643981340) (lf 153933775536136) (lf 153933775536136)) (node (lf 12685058221) (lf 909817289648668680) (lf 12685058221) (lf 12685058221)) (node (lf 193520556703776) (lf 828755800259641370) (lf 193520556703776) (lf 193520556703776)) (lf 3277119)) (node (node (lf 1351717) (lf 12482838586) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 6051207673089068548108) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 882806693175001126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859))) (node (node (node (lf 1105927) (lf 954868679756480523) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1144037459110920278) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 6051252713483388846100) (lf 7449731143) (lf 7449731143)) (lf 17249018089)) (node (node (lf 11879587985) (lf 17046683659) (lf 11879587985) (lf 11879587985)) (node (lf 16577454265) (lf 855765297221763080) (lf 16577454265) (lf 16577454265)) (node (lf 1558297154224275482) (lf 7453205264187376533526) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277079)) (node (node (lf 15944730714125) (lf 11543429164) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 909823886718533640) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 8781587012478017601562) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 8412526040113556504708) (lf 1116998268757803072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 7010483400919983849484) (lf 56630687899719) (lf 56630687899719)) (node (lf 15235375275) (lf 909828291207708714) (lf 15235375275) (lf 15235375275)) (lf 3506559))) (node (node (node (lf 614411) (lf 1008918473160097803) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 139652607492186) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 7305658332095684329492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204310388927)) (node (node (lf 12013723795) (lf 105558888153116) (lf 12013723795) (lf 12013723795)) (node (lf 1107989973884518550) (lf 882787994900283400) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101305037) (lf 855785094336987158) (lf 15101305037) (lf 15101305037)) (lf 3211553)) (node (node (lf 6375858207) (lf 1144013269854912564) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 999906875724562440) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134550210374361710628) (lf 1044936279357980704) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424599)) (node (node (lf 15637815463) (lf 13690830920) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 7453250294686092181516) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 7453340386469849055280) (lf 16040911055) (lf 16040911055)) (lf 116557561364508)))) (node (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 17046683720) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 8781695091172493295628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 936859785516154954) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 139647037456470) (lf 647185) (lf 647185)) (node (lf 3557187619) (lf 134705073340424) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 8191210134026410508308) (lf 14698569875) (lf 14698569875)) (lf 3252619)) (node (node (lf 116560313360516) (lf 136347495612444) (lf 116560313360516) (lf 116560313360516)) (node (lf 105015911276699) (lf 792721498568917000) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 8781559988681230073878) (lf 123710025195727) (lf 123710025195727)) (lf 3375413)) (node (node (lf 2885984291) (lf 9371972909123995729972) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 6272559594774731063308) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 7453250307880231714852) (lf 128108608643271) (lf 128108608643271)) (lf 3359079))) (node (node (node (lf 1409392645) (lf 1116991672695062580) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059301) (lf 123159530176596) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769868) (lf 6051225691885624573972) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130791) (lf 8560289157077627813956) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 15301959780) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 765688905285599240) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 828747003898052630) (lf 65426780905495) (lf 65426780905495)) (lf 3260685)) (node (node (lf 50031738740763) (lf 7527082324569524437036) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 891803990382395400) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 7453277323980437848090) (lf 15101321377) (lf 15101321377)) (lf 3375425)) (node (node (lf 10773348923200854310916) (lf 116560715481146) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 7305586270103599759372) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 999900283486847014) (lf 66527500755017) (lf 66527500755017)) (lf 3375481))) (node (node (node (lf 581639) (lf 1008911876090232843) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 15435874390) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 7010483405318030360596) (lf 14966989007) (lf 14966989007)) (lf 2105533)) (node (node (lf 1204243) (lf 1026915279751708700) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 936830091722391560) (lf 12819259559) (lf 12819259559)) (node (lf 122610379350171) (lf 6272631657866327261206) (lf 122610379350171) (lf 122610379350171)) (lf 3162395)) (node (node (lf 1279039888305635340) (lf 126455380754476) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028272) (lf 111063023042568) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 828753601639006240) (lf 1892579) (lf 1892579)) (lf 3244363)) (node (node (lf 1324114368157466630) (lf 12885606464) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 98531217821735768226848774) (lf 6272631652368769122316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15168258218) (lf 7453340383171314171946) (lf 15168258218) (lf 15168258218)) (lf 1105931))) (node (node (node (lf 1663115) (lf 13691347020) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 828755799856988180) (lf 123709085573325) (lf 123709085573325)) (lf 1153061708850118846)) (node (node (lf 7748434236364146507923) (lf 12885426204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 999881586956746760) (lf 1581241) (lf 1581241)) (node (lf 69825498701915) (lf 936849887629803542) (lf 69825498701915) (lf 69825498701915)) (lf 3195173)) (node (node (lf 4362346525) (lf 8412670159695316156468) (lf 4362346525) (lf 4362346525)) (node (lf 141300197695649) (lf 999907975236206600) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108474179749) (lf 7305793446681575456800) (lf 128108474179749) (lf 128108474179749)) (lf 3391835)) (node (node (lf 15637880997) (lf 119852807929928) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 855785093665898508) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452495) (lf 8191264192615101841456) (lf 140203773452495) (lf 140203773452495)) (lf 119852807454731))))))
set_option maxRecDepth 524288 in
private def p26968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d418682190e2e1e2c3608edf00060212388c2150e221f3c38d8f8505093b7e03a816f061a3b7c0a04ef59dea1c427c3c57f07893c2e018802f03ae3a6c08e43e7804600bc1f34dab80f2089c1148f0b1b553dfe0398f7e9e8f01d403c8219042e067c1138f0b1b391b96073816f018e0164186807504ba1b940a2850b1b9e04bc6b080d11f05142e2858ef1024e143c36c8735068d142e286850b1e8e0d1a372c0750dca1eb438a8217025e04b41138d611e3231e27c2c35b03213e0e29f81929bf737ec1f6c06507d93e0606c84889eff051476fcedf04313d2632c84cc9e6f3a1c2964f318a7e065276fcf370dc91ce606c84868e6b1e2c39c438b84ce01740b78f4907163b7a383c65d0cc20e121c5c7070f7a1cd21c1c38b0cbe0e0a3b1c73d0ec51b7e3e686de9e5b096c0608edf04563cc2385c0171e5a1c2a7bec07b1eed1a6e34d82189ef708c4795c0c11db9077602e81dc814b029479587888d971b2c0524f7981b6117405c4f7781b63dd622f80b88e071c0c0444f73851e02e2094c06502513dc603a8ef09edf1a8435746c7814a1d743634f6d872a1042777ceef01493dae1308ede9ed3036c7b24f678e9e1d763e7875c9ecb01f413680b89ec7034c05c46c580b2029436287cd0d5e01b40028ee09ebf035c0c9475186f60642364c0a50d8a1b243e687bd0d5e1d447af83da9ec3018c13780b89ebb05bc0398f5c9ebf001c0364f5d81ce3bc27adc03701113d662238059072a0fdc1ee4f578eca11e2772cee501491b3e36780a49eab199c1a34f53814a1b143e686af00d93d4635987669e9f0fe434fc0590d3d3d3636280a49dc33b840ee4f479e8e02923dbc7d10f6e1842798c0851e621c2a7a5c54b091139fe0278e7e9e930c341a14eef9dde07827a3c6cb0e6f1eb439b4f458f161c5a7a1c06102511d5e39e87568e071c0c0524f418d8e02920a7c07b01be053a79fcf2f06c93cf624984fd09ad3cee1388358842701d41094f39867e0d7a395c7d10e553cde3d687149e6b1da439e86c29e671c5c798c78b0d81091e03c80d3048e3c2a797c7c30e853cb63c586a29db33b640c64f2b8f5a1b2a76ac4911da91aae35587709e53122c29a4f278c6219323bfc7d10efd1f0e3e287c28d9b1b340524f258ef61e543eb476d8fa21db2747c29d05711c3e3878e8f05093c8e0f782ee9e433b2415b4f1f8c7214143364f1d853a0ada78dc7270e921f2c3274f1981a23b5a3e9c7d50fa63b3278bc46101713c56236852a9e1f0a74787469b814a1a6c3884f138f9a1c3a0f1c1a10b2a078a788c7bd0e0d1ace3de86b29de3016c0528ef1024d3c3e15b8ead06211ca63ea87289e1b1c4477a82869d970a74765864c8d771f3c35d4edb9db60a1a785c04b01253c0603a805d03423c0410a87051e131f3c3884eef9dde1c1a776c05d1e011c0e36287cd0d711a960608231050d1a5e381870b0d2e1a9435787551dd93c1e36480a48d3f029436286c90d2e1a7c35787511ddb3bb40364f058f7a1d42781c70b0f161d52780c1a103b93bfe1ca84bd07c13bf606c8efb8a96066277cc085050a3bde35d8ef58f9e1c6a779c07f08b602e236ac7bd0da93bc636a8eef8f7a1b2238ec6a50e393bb600383dc9daf01e476b46d18f9a1b42773c7ad0dc91d8677387028e9b1f3438146e18f9e1b82350c7cd0e991a6e3e786c68013050c37086e50d361a843638761014a00242054eeb86e20d62774c6e50f5a1d82772cee50d993b660528ed90de9053603d814c8daf1b5c3d687089dcf1f343574ee583b63b8e352870a9dc31c2c05286a50d993b7e0d081da9dbb0a1476dc0a50e323b663e686c49daf0124049415180f60542730c6311cc13ab675687289dab129c3b8864f0d571aac3e44ed38c623b34356c6ad0fa53b460c085349d9f04f40ae4ecd8c6219b2752cea50e513b2e15c8ec98f821c863e887209d8318b476046a98f861aa43a1835e8eeb1dd4356c6ad0f7e193a763c28106bd3b1624784a69d8718ec1eb84c09d830a8c1644ebf86b202dc2964ebd82020ae275dc60f05713ae6318864e9d6f061429a4eb58ede129a759c18b06c13ac63b687d10f1d3abe0c283608e471c8c1b086a90e853ab63ea871e9d571bbc3b7c7c50edd1df63be87d50dd53aa631e867e8dbb1aac36e476b8ed63a9e3ea877c9d4b1f543df4ea38faa1dd2750c6ef1d3f1f143914e9d84ee089274dc4f9077210e274cc4f3083210e2245c7c30f8a1e42241c483015a122a2c0c6290b013a5e343865a9d2b123c2524e93803a00bc1e14e91835208fc11242bd857a03c408a4e8f8f9a1c62746c33106513a2e3458e89866a198a743c0ad03250f9603283e48ea71d4c742c7ad0dad168e1f3859f8b3e168c3124e83865e0a9416341ad816202d401941ab835606b43124e8180ca118c1f24e7f8586045273ec659099d39ee4b08331139d39e623680b89cef13dc21f4e758586047a3c3c7cd0f0d39ce07681169ce313dc2214e6f8152065a2a0c5411cdb117c244454f84e6180a2a3c54f0a8e198a734c07f073239a2735c065072e0f9a734c42b08b6107a733c45d07c939960d782248f371f443cd4e6389ee198a730c64d0cd61efc72fc7d50fa5397631a864e9cb703f40a54e598932126c0194e578c9e182415b4e5589fa394e24984d49ca311cc727c3d70805) (q (ReplayFast.packedGroup 6 0x2b143b2c22b1e19151e59382170a8e033c5c28b5f01a20dbc77d454781a2085c21d8ef9166e012c7ad8227012e2d7c2108e7f153603441b781990a8e2e143b28f5d85aa2bea3b2c53100ba096403a816d0a7e2e1c22587950eca11ea7adc1a11e193d3622e83ec9e8f09fc799c46b01713c3612c8dc49df30684777c2590452371273fc04b01a2092c0494de7805a03dc16481d69b9f09fc05c4dcd8afe0f1a3bdc77b0c2110ee21d8d61042e2d046dd82d5025e33b26cec2c31b39372e06a8433012d371e2bf8397078d3676024811f022a024c04d802d01aa3a6c0eb47d58082067c3d3c0851e660852387c0750452067c387443b842e1f5421d8c79168204b46dd82d519d910ee6dd8bed1bce36741b782d519da064405680d91b9a2d045f68e7f0f4e065401784f5096e14fc6e3843b07ca373c1fe84271b9612f44f94de7818208ac6efc259033e371678682149b570e741cd86248fab36ec10b870986de1b960688190879b1c043894217842e0f346e246b182ae37da1e6c3cd042e1ac43728ddf1bae2fdc6b2835d1a7205543848d9f01822ab412d8b4d006e04bc09887d519e2320411382dd05a203b402782c3023612bc0d586250ab2075a384c25b0182010411887d48d63085c3728d39079a2fdc3848ddf169a375c01b80c102de01cc12d805d0d621c1477186bb0d6a1b3403684451bce367c6d58087084211c439c8de49bcf00dc06087050dfe1aec0ce8231037e178c3d746b182de096c0ed81e1033a367c6d58037018201cc12d805d0d623bbc7a046b1806e03046f386b11ddf1aec11a80849bcf3be40364dab82ae36ac64047099bbe0bb4678807302de2d3401b80c104b604b4640870903c21f147718eff0d6a01b426484cd096e19646f083ff1bd11c26060825b02de01cc0738b4d025a320401b8709033a367c02e82350b120304777835b1cfe06540178eff0a7e0fa47788de7097a378a777c0c11dba3bfc0ca830109991c2602e81db0e123b8c74286b50d9a049c222806d0d460f4c1c78eee9b5703b473f46e5842e068412d83cd0dca2f441158c0f842a1c4c7888f6a8dcb068412d86e504320854186822b181d0f3610b8dc5042e36ac69c8b4d079a3cb66b28131190204bc73a8cf09e17035404943cd9bbe05bc0398aad1dc2320407183cd033a367c5568f0180963e1277fc53f0a96379c2258de49df311142c483d507d6378a1e6caad1dc2320401c80c704b601740ed87051dc61ad4366844500da1a641c783cd1ddf0f946f14ee180923e226d5c2171b563b845b58d7b025e04c46848e7519391cce10c8f090e653b860d0825b1ed61c147848219061a2c4476fcd2d026204bc6278cc51ceb03b47a14dab8342096c0688e751ed61c147848dab042939d606881a104b63dac3828f09043208541868227045234bc02580929bef038c3de4dc59bee34fc6e882631a670c340d082190dcb1c4c17acf1103b50bb6176861d05e9085e6998dc51b5e36cc18682630dca2fb411580c11e1a085a372cd331b8a05bc6d78263061a36cc03c8b410dca33b40308edf1ac20d741a181310e6631e4784804901da086410b819b033e089c0198d9d1e8e026c06a8e75058636ea76fcd3302de0c34068826303223d1c1ad87150e6e0d0a285c1770a15002603b80088e1f0964387471784c61c5a73ac0211e151f560388ef88fa301c479647cf80e23dea381c0710e051f3602e8ee08f8b017477745a380ca168a34bc05f0d2d1ef61318ede8f7701dc7b647b984ce3d720f1c05f03c51ece2288efe8f6301947bc47af80e23d6a3d6c2611e011e9e0278e7480db0164036414180e605020edc05d03b502260388088842b01d410a414380e6050a0a2c07302890f7602f83dc810b01c4042440d80ee10321edc05f07b50f8602f83e087bf017c1ef41df80ba077a0f0c05d03c1049e02d8126881701dc205440f80ee103a043c071010d022e038808a843301d410c441180ee104210bc075042d1dde3e287768ddb1f44376469d8f7a1a723d1c7bd0f451c063de87008f2b1f347a646958f9a1a523a4c7cd0f4d1d1e3a487468e631d2439847278e921c9a379c7490de51e4e3ca87928f071e543c1477b8f2a1dea3b8c7950ee11d6e3ca875a8de31e5437847a18f661e823acc7b30eb11a9e3ea86a68f3f1f543cf473d8e7a1ec23c6c73d0f191da639e87688e971cf43a5478b8f161eba3d2c78b0f491e263d687888d331f3c34c46ff8f9e1bfa308c7bb0c211ed63dc86108d4f1ed430840178d4e005a351c6a3002d1a7634e80168d331a6400b46958d2a005a7c8c30d02de098c1a14f6b80ba3daa7c6c1651f193a7603e8e9c9d2f189c74b42bd809e0af2748c07d1d21399e0328e668a8303642a0441f80fe107a04dc0790135025e03c80968b0718a42c142cb8c5a0b2a112c07d0449399603e8e64812b01e404a409380f2024a04cc0790131161e31485868b0b18a42c244b98c5612e2164c62d05910b1e31682c68cb7189c32d4e5b80f6396a0a5c07b0295052603d814887d301941f443eb80ca0faa741c62d1d053a061cf8e809f1f1a24331470f8e1e08527c6c07301c6054c0a04f8b8aca00ca7c4c0d100f2024c0c88f85066a09327c2c0d100f2025404981930322092c3488e628e37037c0768edf0e3605540a98baa8e372f740ab8c648e2f) (ReplayFast.packedGroup 6 0x364a38dc445186a018438d81310d6236445ee844d00f2034c6cb827301711c6e2228c3500c232b42268cb11e8609cc0148f630e35324664881311ae131e664e81311af530d663c8cd7026230d263cc12d025e319259bc097166e37f47d047179dde1c5a59bc097166e2d0260ecd19089a347a5c5cc9d195e32940b784550d352cde06b8dd11f56380c06b81910e67068413087328ce734642258d1a8bd72d040d0809718f22c445938df716be2c4460e8261166e05942f58b6b1bca0db408e8dff153611143398b8b08b2115c5c38aaf16f519ce13880db1b660a643398eff8492198a2f5cc1d04c205940d0805d061a1a6c786821915f61c4c38a8f110e6e37940d082610bd6018422280db00f202e22f5c273171607742f58346983b2d7c5c28fa516d6098460e80d31bc930761308165183a379677f8ac4983b0db413081a100ba01d403c8c1d1e821b347848ee3042a089c1008f5b03ba2e242c68b8a966f01240278ac51bca2cda7d2cf0d1cea2bea786c1a104c20c3410c87150e6e039c3de817f1f2137de5938add1f4a04ac7868df69ad336546c48d930b1e05c46b44fb19dda0c347d6cfa90e0937960aa838e9ac3039c2858f7e99db191433e4733861a1ccc6f24c79812e3eac5af4b4196823eb46b08131025e31e473a8cec85a30b4416e83a387460e843124fad9f5a36ea7d7c37b1df93eb604b8fab86f63e8234dc07504c60c3434d4fa99e1208627d3c76103b91eb611385890f590e061c083790cc537de5b58df715b93e9656e8153164d3e8e04285e7010d3e8606b81909f3f1d840ed4f9b8c32196a7ccc2a3058d3e4e1cb8e669ef3034c76b4f5d86ea198a7adc27305313c3657d82d516bd3bfe0aa838f03f62cda777c22705313b862ac85809cf305940b68cd69bff09840d0807500ba3b926fec37b1a8d08be11787169bf7018405c4de982de05946bd4de586b63e426f1c4f90cc537461b881909b8b09c47bb43cd833e08541e681be9b67180c6cec55f0bbd10ee1c883da812f025c21d8dee9ad311543e64d3f9e8633d601783e48877025c21d8dd697fb36ac1e3421788da085a5fbc2e905c218925b9c46907d92d5e12d858d0bd92ab613f8e788fab15642ef45478abe16ca21dc0971a8e151c04b8b5f026204bc6488e7519f90dbe1cb846907c9085e33d8c0e812f085c04b843b1b660dbc6b48aad16ad0e3e11687d486df374469f807317fa0dbc5ab80bd006e0b5467a816d01ce0684130805d032a06442a5853f015a37f46ff8f9708961abc78387cd00da1a742c483d1071e37ea21dc097042e10ec5fb8b731b3936be0978b109b3b032c69c81a104b62f441158dc496e72dcc6d7812f1b39378614e830e9b5f096c0d08de1006e36ba6f0c2d5025e2f025b9cb4d1eba378401a81a10196096c0958ac515ba08ac0aa87d50086085459b8b731e8a0b0c25b86c10236022c0178421078537860d0825b1b5e2b12608cc110b1e306a6d7c0cb02aa08ac3d34bf78876025c5fb8d3917a206847bc4bf78876096c02e8097042e151c5fb8d6501822d346ce836f00e605b40968c811dfa2fdc01b836f1bca36bc3ca86af00da0ff420083f71bc237a46f18051072e12dc73e8e77078536be77f81949b3b0b54678443b887636ba04bc217012e2d5c3848d69155b04bc16a8cf4812f085c04b8aad169a367464082d519e23b840978d649b3b1c240988d6499cf1cbc3c184d4886b092c331411d81aa10d404a4097812e035410b8f991e1a025c06a8f99019610ec10b811d1f36012406a8f92812f025c06882171f3e3c3404b80d11f3e10ec10b811d017606847cd82d5025e3bbc6738f5b044e36727cfc5471a59025e10b8f99012e3c3658882d5025e331204bcf990876085c08e809700923e6a04bc0cb0342025c16a812f1dde07fc6734d1d8cb2132a60cc00707b5025e16a8097025e347204bc2d502ca032c0d0805d04b201d403c812f1a3210047868227012e10846e78445089211346888c191a3d3e7631386629f3704c409782d518693e6610b85471ef634b27abc4bd024d373e3ca8f56981f09fc30147658a76122208ec5470876085c3b28c0f015a03545c28049019605940d0805d04b201d408e86cd1e8a085411382291b3a2cda08ec1a104b2112c2268b87171619ec7b587051e120854297852d045213bc2758b3701e612bc161811c981f085c21d85470eca096402481a10126089c6074c1d888a11242268b7b171630660328dce955f14ec29383e5074213aa3b2cadd02563d72388c5df0ab2159c0eb4547887606842a380c7155e1c443b28bdc8e232abc2a3843b042e1c4405580d9018e068460c87651809306606381a104b20dbc16a87650342017403a8c17178205b47cc830b06b23dac77186cd0896113460e8c189f3301d410c8f091e82112c7988c189f2f0684780c74d03b5307633d8c1c8e2310ec0d08547042e1c445578f7b18091c46063825900ea08ac3884aaf8a8e031c21d8217155e3c046328d711eb6089c1148d9d1ab93e5611380929f27068412c8093044e3712780c12d19ae0b546b84ef9872236226d2cd91089a112c6cb867b1b252abe2a3843b042e1c240638aaf1df23c046d24f898356075a7c2c6b300d93dee1b781909edb153433145478876151c7b64f79845603047864f6d9eda03045624f6d8342))) (q (q (ReplayFast.packedGroup 6 0x3b127cec68f1f393e5e05880a700fe01e47cb4fb980fe01f43ea80790056006c7dc46118c221dc42524fc380fe01f43ea4fc198ba311c0aa8ba298bf13bc62f4fbf8aa6177a7dec7c11f771c847474fb9878e11027dbcf1b05713e8619a8fa09f6b1f043908f1c98bf01fc03d852109d120be24884a68fef01fc03d84f118bd1fa63f4810b021220ba3f4c7e9021a1fda7d9c491021a3eae2538fa585721c9c3b94fa180f201f41284c5f892e13aa5ebc07900fa094a5e5c68b0d011c6e227871a8c172f2c3058c5f02ae2f5a5e5cbcb1a4d34263168d089f2f122421f4d7b866a35ea5e5cc4902b22f2a305c15302aa2e92302c6050c16130211bc721046e0aea0d8c1b1036618927c5c77f0f1e14d27b3c44f072a0f847b384109eff14fc296469580ba067434a4f7588a60e542ca83e09edf01dc22887949ec7099c0bb8f069ea303040658aba9e8b06740de4f2d86420522786ce6909ce12cc2a184ce9df7035c05c4ef999260ff46464ef588d60faa11cc26d04723bbe0d4822487b3039c0b6805b1e823c1c77886991e220f640ee4edf8b82286276ac5bf0b7628523e9c7d30f7d108e2128423174d3ad606c80d1175939e6027811a9c5f1a343314dff9ea211e26fec07d04ee02e26fbc0fb02a137a602980329bcb1a2433e4dd78ac20a163238624842709641428ef50425369612c819f045208526cbc46907d50e7e231839e9b273a7c3a14d9186920aa41914d8988da153a6c0c5350f261f5a6bdc291071935a60e482c69ac313d4331411f8c623b5208cc11f003a04620b0c48f02c23aac25343c984f23a421cfc39f07d90f061e08021079135761cc83c29aa713fc29a4d3f854a0ca2699c50d09b9347e3b684a49a37125c25c4d19867e0c4a688c5050a693426199866299fb0a8c1654cd787721612396c72d1d3e3a3a658c21d1d1932be27d84e6993b15642ec4c9189e610642724c798f1e14ca632c4ff09b130d603980770f7a124475a8780983b09dc1ac4c17857218243274bdd892e13925e0c61b09c92e2e1988662970b3cbc1b04b6b821e05825a0c7290dd52cde10e85da958b15642c14aaf843a0c8a18ac29d06292aa61488384954b01cc0388a9b830a057a47cc7c30c9d1ef624884da8f6b01743aa8f051dc63c1c00681dc8f5b01e406880b88013134c00447a789e613aa3b2c39707c91d463d087b48e6f013404a47338d761d3a38dc39507f20f761ee8f6f00d91c5e06c8f748e27016c25e87b30ea6049a385c15901091c262af85d8868709741ae86cd0e6a0d0a360c07b0a46148405c86b18046052a2f5c0f502910f362c585ec85a303bc0a4424784c206843d3422f8186010c2138088831305240a680fd09c9025e1148dde80cf025c0338b4d1e5a3eac6eb417d8e16077208ec07300ba099c0b78ee480cf025c5a0822f0176047406280c900ce02f40be8d9117ba35c413081a100ba06240248261040207ec6ca8d5d012602541138433079a15cc6c041899a5a30d4632818905aa35ea0c4c0e3155201d418687bd0432042438982470e021a746ae81bd044e024c02682d11df236020bec17d1f5e06246a345a986e206620c4cfaf1ba2380c3998efa82fb305c0be8e1e830f15147b6417d9aa609843848d331c5d047658885a9045e2d0404b85eb0d622d7c05d826103422c9c05f818702fa0624562811d15f60b5438d8b6a823b012408e8a9b1e1a2dac1b688f90126152477f46b1834237da2f5c22f0bd603345c245eb964e16a6117809716be02ec3a8422f8bd62cdc1178ede85a30b44733422f966e17ac5a080970d6208bc36085a91cea39e413880db04c21c5c0978cfd1a360db47cb8dff0d72111422a8d110f620a642438079044e10843d78bc08e2f39e413880db04c2068403a8d7106da08046ff8d69088a1ec401583ed0f5a0a622d4ce7508be39e439b812f0a7637fc2d4867b1a3e115c38b8d108e6f37fc29d845f0a5a19ec6cb84571b121c5e55784b509911b0604b8b410bd62cdc11786b10e2e39d46f480db04c2068402e8b8b061a1a6c10c84451e8a1b0439b812f1a36116422a8d1f1a2209cc3d88079090e2f04210803702aa021a39bc30d04c2068402e807519ae35846c94717966e025c5a085eb045e036c38ac45f0ec919ce2b38f8a8b5314ec2d3c45f0a5908be358822f1cea39e42d3812f0ce637fa2d3cc9d1bfd08be3588e75045e1ac413081a11cf237fc13884450b5204bc67e8d19154a30741b684490cf60d6468882cd065214bc2d38661058213ac24b81188b53111473c827119ae36940738d7106da0d64297830b195d08be11786b08b4f00bc07880f307da142e2d385a90c4908be73a8de904c2068402e807517160c3434d822f0ce6039c0978f7f0a16364a117c1a1171637a402e869b088a0e2c1ad8715025e05fc68c8c1d089209cc688871701a608bc5e0471780ca02e403c871717811c560d08261061a086438a8737088a335c0738f7f068e1344332852e971735ec0978d088e370c3410c87150e6e3e42358cc3519221c6c16a8261034201746f48c790d36111418680db186a01845c581310d622f7465880791b2602e422c82731b2d2e2e6f48c790d3611141868c35196234fc5c54cb18a763d0c29380df195f13447bf471b80ba06841308c91186a0b546f48c790e361a6a64ecd910896) (ReplayFast.packedGroup 6 0x14f40318b3f00c22be4011833b01d63f7c3229009108e054458787b9061a111c5a585d516f503ae05a852e81d32b940328b5d1702196481d8b7f0a7e2c94066806115f2059c0318b3f00ae148478d88d5113a227c3188f270f821efc72f866d0cd2099c2268ef11e0e004407480eb1e221edc2c881dc91ab2b940328b5d20762dfc29f8b251702196446a8b5510ca05fc4074b5580ca0bfc5ae48d595ca01940098b5d20762dfc29f8b251702196426584b716e218d432587bf1cbe3a8c260849500ca2e040318b3f16ba235412d820116a92356032806115f2048c5bf903b0a42004c46a806516fe3c6c0668669089a38ea78dc06500ee01cc5bd84e1161d38ee032806115f2059c0318b3f16ba015c7838e3705862cd4023819d0d3938de011801902292b9681d806500c22b941fe83f31c6e3904689853f201538de03280610a76152c6c6cd15025e3632572c01315ca40ea6ccc023003240943158d85a036198a6c1cf1b1d1d343e6b983f71add32ce6bf83f71b0532a625b902495cb008c00c8ae5096e045a634cd9907ee3632572c06500c22b941fb8e371a1614fc77f4ae595ca38ec686853f025e360a572c53b0a96343c0978d8491833fec686812f2095165e2ac85848027165c009806515b60184619812f202e318a2cbc01300ca2b6c6548061186614fc25fc12f18c5004e00984bf1ff60fdc0548061186e324c0978c6705fe066225fc01307ee018425f853b0a7e403463344bf80c232cc61c854b18d112ee05a80a9090d068e2bf8acc80272b8481d8063159e01845638ad5016a14fc56581670a762b7c435902708920fd41f780cd0cb2004c1eb84bb097e068c0d2859300e201dc0398ab515ba2b242708fe4834b018c567825b04022b4a0d1cad50cb2018c567819d034a068c56687990f7e15fc2bb864b1181164e0b387cc834706940d186a68027018c5678061158e015c3ed889d20ae2b941338f071de23c1400980e901d60f842cb859320a92b968298ae4a0af16541348f071e0a0f840098ef0a0ab192c35387bea0a72b5c730867b113d41462448ade96eb0fc45ba504f8aae160a45cc5bf0b8222e2826c25b00ae3b92825c0a90326360a824c75d0e09411e2448cb48b6b1c8415d45b18b6a18642d84c7183fe31c2822c2011911410e70b904187e638326e6c027003237325edd0411a56055c5ed504182b2054c5e7503f8d563a5281ec60f0c12130281dc7ef09993bfe0978d7e99ab01940308cd5025a318a21bc4371dfd40e63188668a06f10642ec500780c6019459f826904ce2e0c33d8b68901306044044fff833a3fd27fec6c708153f3639082b69f7b3ef4328487190e22b2c55a8155159121c64388abb02ae2c12438c15902a62ae23f7c0a91ffa1fbc7e6865910da21c40cc8fff07ee0fbc5ad84b710d13ffe32c900690e30194013801910e22d747ff903090e3009c00c83f707de21c281ad03116b91c8e3918e8ea06701945ae83f516c9409e0328ae307ea2b6a7e6c3031d2e3f321eec015000a0f72808c06500c22c041fa8af89ff3019459683f516493a5e31e8e9690e33ffc5ad486b80ca21ac1fb83fd194521ae0328adb07de2b62434c061204d1fbe0308fd30cb2018c176833b1ff23ff405a852d202221ac43488711e3e1f5c3c98ed10fdd404680883f716c540c61fb83fd1c1140be35786a107b53f4e3208fd2a05b0fdc1fa8b90a0570fdc70c500586760bda7fec0b5200a14b47fe5027a046409c56a8061205304ac579502780c2408c59050258046006408b5023a04604bc0988c2ca04731740968ccea043077436b8126a03f2bf40958adea03b04b467f4ffd86063ff280dc2c1022940660978d74a02f02a40c94c69825a04bc634501380c22bfc8098b2aa02b0c240cc501382562b82808c0651c313f36059806300c20bb432082f31f9a0aa41ac500f8e420ae2806c12f026230da802c3032009402e0978d8aa013018c030835505520bda803c06500c233ec5ae812f1add401605a80a9091240147fc8198a00b018467f8b61025e35ca801c06500c640062ab85b29fff17341e3477b8c761dec7614ffd9c423fee05a80a909113fe60318061069e0bb27fbc10d1d893fd612d87cc8d2f1a5c0ee4ff38c3e188c0da4ff184d207727f7c4771f0a1d9a7f6c1ad07d93fae23583ec9fd302b40cc4fe78bee157c2d64fe5885e3f8e1cc841e9fc3038c0ab81429fbf191433f4fdd89a605127aac17704d63d526c8c16d01ce049a673c05b02ea1b325c2c0d1012525fe5c2865092bf28bc48ac5e712bd18be0c784810aa1181e34486330c6a18bc52f8607149a148467346078c6618d452f891506760d544e18d9109f619ec2af86090c0e25fa6c8c6890c5e339e2fa867c92ff1c242ed8407041a339c18749158c6a18bc3198a5f11d31a242fa867e905b0cb46c847f38fe6042408689148fe723a4085897e8fcb20b43f2810d0fe520b6085810910593f6e0308f43005202e27ecc4d70efb1df40af4fd7865a198a7eac6430cf93a263488e889f57181c3048faa979719141a78bca9fa70c247e643c98ab21f541e485d89fa310642204d5d8b0616040298d5c9f9f013404d4d9d80fe01f46ce4e139c262d9c1f98e1c8c7f18fc7e6c68f0cb53e9e7d3806c9f973774605822b1be93f2675184c29f8f14fc3404fc58216)) (q (ReplayFast.packedGroup 6 0x2cc3ab878d07c2146c2c485950cca180c5b340eb830e01940758adb05f638da432c5490cc51a8e35183d481d70b0c0c380eb057f008c00c854309ea045c16040eb80260b0c0c384bb01d60694331854910b212f415f485980c22bdc1f78afc90630fd45ba42bf8586061c0d28013097603ac3318691057d0b064358ade857f21640bf87f8834b008c00c862d0c56046c54840eb80c20afc0d280eb158d0afe1f88864834b069415f81ff1c6e2b8a0d2c4bd09f605e4330865f0aa211540548019058223041008095085a20c4075816b00ae06945698add019601dc76d4831815200647ca42c195c62ce42c382c10d46206441881b911212306460820101d62b4a460c0cb04b6203c023886581d62b62023c02310320cc419b8e3702922b3455a8ac9033a011c03883d8901f03a41978e37159a08c455a44bb830e0b0c03280630046006459f8b3b159e2cf41f78b430a86152480d8063152a198a0c3c4bb00ca01840c3880f0a86152c2a48865118204bc67d48c18a92150c03280611b3222b60978c3290cb0194011801918c635bc5538d84901f3fec0c3c18707fe0ff425d82c300ca385c65386c11c86196440784cd00c20194689900b10a703ac7b6480f8046006425a81168fb708c4044418789760b0c0328e0919462ac43ed880f10a635fc075818690a70194030812f1a15203e03280611a16405c0978cb28fb702d4054848900ca0b0c25d80611a16152c77f44bf8aae160225dc2c300ca01841f983f7097e12ec821885319f112ee1fc83f707e6004c22a82c300c6018425d8d0d1b9238f40ba84bd0fb6080443244bb897e0fcc16180610a9612ec618812f18c112ee25f8549097613dc6cc44bf87ee0fcc1618061118112ee16183f307ee02d405480610976121c68644bb897e203c1fb83f300261154161806302ea12f43ed820109763724432cab31bf1214e097854b1ad9203e1fb82c3016a02a40328487208512fe1fc83f707e60b0c05a80a9090e38f2161c02700320b0c1e184b7002612fc05a80a900c2203c1fb8487108e30da407c019004e0b0c1e184b710a612fa3eec25b0b2a1f743e6474f80c205ac0ba8ae8858732a400984bf101e21944568a9f05861d3c1fc8cb50a9604bc635474f88421154031805715be2b3c571842b0b1e2b743d983950e9e1d7420642c3802612fc4078865115a2a7c25e83a90b72196416184050eb21f1c44ec65111390b0e4078013097e21944568a9f097a05d422a806304020b0c59a8433085e31ec6448ae519592cd65d6854b153b04bc5cc42c388422a7c0ba8201153a152c0ff8b35017a00dc097806300ae31641618c56966b04bc62d4a9d953a322254fc42100c22b1c61b83f90866152c61d8b95184605ac54f820118552a7e0308ac7017a00dc1fc8c3b00c6309c02b82c311ab07fc61248ad90ca12fc0098061115a12f47fd8c36915b219400984bf08aa203c0318061115a0fe446a8ffb186e31ec0ba8a9f175a10bc656820119122b9603b8ab384b6031c82680111de12a7e7fd8421153a41121bec37d1eb92a7605e803700c631ec02b82c318e1235605a80a9208d22b605a80a920a1219625f83f710a7004c0308ac7108f12f444c44bf901e004c0328847195212fc653484b8966198a25fc06515b6018461984bf00ca2b6c2008cab109619640308c3302ea112c06480e70152015c4298f071e2213342a68865113f398c1bbc377032121960328adb080232ac0318c77004e00647c38c6f033a076a429c0a900ca006403880771752329421780949097018c0328c7704b6080464348479ff632a4032854b00c22b6c25f8c32907f1dcc39382ba901f203c4239024901f203c05a80a9107d211e40780b5015212dc41fc83f1e96317241fc061185a04bc56a480f80ca203c25b883595aa323c1fb8c92901f203c6548c92901f20d41fb880e906b01946548c8e901f409456a47e1830a14da3e9c1ff00822b32360cab307fa2ac2351c02300320cdc08a467984c23bb2302c7d31e4d164e27b83c28b230cc40a4449584623b6a161c25b033a08c416143d58152006404942c38e0602241ea86bd1e220772074c0b3004a089c11280e9157a08a455f40e9845608c459740e7804e00643158629078d004e81d801315ca039c29d85430a922d8c54f82c281cf2b9400980e701d22e341f78ca916ed03a6009903b15ca039c29c853d01d20fbc6cc8ca916b50b0e33180eb8046006480d40e9a07614f429c801315ca008c00c8a9d1b0a2d82073cae5002601945be80e707f632a45b840e781d603a4572806516ba2e0432c903b16fe14fc59280cd0a7a004c0318b3f00c22be405a84cb0a5e12dc8038b7101ce0b0c3f088ad107e124c322900910a63a3c14e871f0e523a8c76188cf092a17a4226867f0b260cec0d0830e892b01942fa8b82858718d432587c10f7e1c8475184c1092620d4747884b0c8a4022073c06516fe02d42979007019a018457c816700c62cfc5ae80b30152015c16186c1166a2c3c023819d00e6039c2c886350c961f1c3df87a11d46130424a869d0d463c1c771844d03ba18142cc4591901e05fc17c886481d703a4572806520762dfc032853f164a03340308af902ce02d40758b690a5e01940308af90046401c33d86790fb62e0c804844d02a23bc40738b0e81d7019429f8b25019a) (ReplayFast.packedGroup 6 0xf3c31a8ff503ba192c38287bf0f921a6475186dd01ca04d40b584c2834b03ac00b80e900c2011c009810107ee069415fd00d19b106961bb82be81d3018442c83f307ee3432070c4f90971005e009812d002e004c070804701d6040409583d101d2132c31584f50972125c2a382c10349151e05a80270a9614ec59586c1097a2c7c44686b1160a134c593841f085a2aec7a8865487a31334074c65901d211bc448866907e22c8a00bc3d1008e151c00980eb002e1a8c009812d008e151c44886590b72005c1d480eb080a1d643e390170a7e2e3425e889c8d5b124425246a381c2040405a80a900c604b458e8b2906f6080455d8b1f007e3d4432a848508422ac232ac063163a096c038853b202605d422a84bd1de1151e00b804701d6004c08080b50152018c1e8812d0cd2195435185470d5a2c74594858f119e22e41dc84850a76225c25e90128d5b018c4488b430b1e23222a3c06500c6191c2a34655804e00641e386ad2006195426546ad80c619a4356858f1686224458e46ad910a042c40346a3898a211c3f74669971e224459643d98eda1e3c29b43d18256004a17ac4911a3d05f63568668802f004c09580eb07ee011c00b90171e923fe200bc2f501d6011c0098377057e0fdc0548019157602541fb8ff9002e011454a401787ee2aec2178b27072a018c58e8ff90cb211bc070817d1d36005a0bec07700c62c741008b1f04b6018c58e80570b9e16240ff817d16350bd607583f708de004c0708047010200fc0618aa707b20f4437e8ff9164e109473b8063163a009c00c83c50afe2c6c17a86a28dfb009c00c853f0dfa0f1443985c911320f5c464487387ea0fdc5c4902d084a12f443946fd810211bc73b469586fe198a1e8c4b3004e00641e8808108de10fa1ecc01301d6011c01f83f707b21a5421090171ff2080458f83f71ff2018c58e80c315611a561ec8027002603ac023803f01c200641e8c3d107890dfe1bf8e6e87a315a403883f700c6405c58e8ff90afe080458d8b1f033a096c11881bf0dfa1d3434a83d103b90f660758047018601c41fa844907ee039c05a806300ae009c29883d91ff22d1429f902d02ea12f482b8b93113e107c26885d50a2a2d443c482610d950f660758047154e12cc1ec82bf8a9a039c15f43d9802603ac0238aa7004e02d425983f700322acc1e2841f0afe2c6c1ec853d108e2caa1ecc0eb07ee018c58e819d0186004c01f8071089211bc02385510402138458f8b0504b60f62559c3f700c62c74061803f0842080458f8ab183fe2c6c17ac19d04b60bd43ed4aa79a3a2a9a44fc0a9113d2a9e07383f7004e00641e18aa701523fe444fc54d113d2a9e2678659202e3fe254fc6a90ca1005e01380190786108422480e100ae2c9c7fc8077072a373458d8045033a005c3b1840c82fb06740be4a998a7613442934a9789c2052a54ac1ff1635230618b8e9090d301cc0388075004621a455c8abf06360522434c07300ee02a400c8591012a10b458848658c523a22360cb2307e2080459642c389421892023c013020221a40758061008e2bcc1fb88912039011e009812d008e004c080886901d62d6c1f7889116c1011e009810110d202a40c882c306b6004c096810110d22a5c4488b610d8203ac224806316760ddc2a6853f16c62a540ba8ac307023f5c0238b528d83004c080886901520644009812d206615fc6e684b3002604b454b810110d20b0c00c80250a9a3a2468481d68587004c080901710d103ae009806100ca0b0c67d812d01d50dee054801908660252161c2c301ce004c075886506f6019403088910d8207fc096806b1a2633cc67288c11a0e2a6454a8bbe953301840328063025a33ac01c80a900ae01c41188a9902123e0c7a28d150e02112c7b14a99833a096c54882f585ea1af254ac0a9003206440c980930a8a3a22548c231010923060548f7a8d8304b403280611a26100468b42c390ca02a40c980eb00ca219444886c10585224605a80a91e9521ae43583fd07fe390a435ce35080238e21bdc37b01520642432c01310ca040466a80ea90cb004c09880ea90a713cc21f47758c6a1dd4260480f9012203a2c8c0a9004600642c88092901f0564400478d8a8621922c9c12b15f112ee0ac80bf010d0c6618c814886ef009c00c84f50b2503ae03280eb0026018457c8b5d153204ac59282c38a8a0b062a682bf81520ddc33141878c3e12e2075c06500262d74032806115f202a4266812b202a2c92009c0b50152004c2448187058601940758b5d16b60fbc5b040eb8586061c07580131e9106960328b2316520fbc59240eb80ca03a45b88b7d07f62e02074c83116f20fbc5c7404780e2015c12d80c101d23b72009c1870586004c03284bb01d61e340d282bf008e2c944298ada808f0afc0d2804715b2214c591404787e20b042a58b2d008e1a8e1008b1e808f0184160854b15d212f456583f1165a152422a82bf034a096c33181ff0d46203c7a8804685830fbc15f81a50582214c594478d81d6061c161806516ba2d6c59083ef0a962d82075c4bb0a62061c161801300ca05ac0758a9715aa2d745ad845507de0e445b085430f1a21ac56186a310c921ae36180b50152015c0118071017e010c367826704c2121c5ac8b490842021c0aa8f2d16151e360328b5d00c22bcc25e8455016a)))) (q (q (ReplayFast.packedGroup 6 0x4c4364cc986762a4256cc29b15b132ce086882e995b13ec3404ca983160d92652c01f00620f0a142c6290aae0a12651c4650a5932267a182ec951b15740e28584932f3cf427e8a8c931f11942338b02930b26144cb84fd131d261628284ff13090c9e192832700fa31e2643c07b00fa0c9a63dc0ad0a4d31e615782b1006531de2e9862498e31a2c1a5868098b312343078c5898df143481c4c698b6616bc62dc46b07c9316675e84b88c7f172c31f4c5785520d54192432385520d541914c318e820d92616c5cd1d2d2c0e3438b02956f2adc15d4c2785ca0caa611c18102b9292e27f8a4a94ab143427f8a54977f0aa459fcb3f01de0ca25dac4730a6521660c2885894a314345284b898c420c8a5c1c05107892dde2ae81c50b052dd6154835306452d56278849700a6013c25c4b518c4e0aa432086248d531aa43264b4b85520caa252c3b109492d0e02983c695d707ac5754b41821a225a59fc2a902960ca259ecfa509552cd6320830105dd1e7e3cf87be96570cec7634b2783ce0bb258fc2a9163b191c1794b1b89c61892582c3030cb52c0e31e867c95ef012c04d4af382722a6a576c32d05520d241924aeb8c8e0f52574c10f112d2b960258094912f3eac44b43638de61d1c0c283311d1a0c8c09c833b15360d8c040828104a12b660db82b6959f127c0a384e6959b0d54322868089533aec2544acb82963a3255dcb6b15732d042954161821e0582418c33510611dae3b5864e956f3b243284ab38b8225ca2c8c07f006604542c84ab1830223ea245c5350916192a525c50514952a9e17f82ec95470cd47ce4a9589722a4e077811495231a1c3f24a8d8efe31e2509c02f0042046a467c6271c5d232679f864e8d0b0d54322868491830cfc7938ea51bc122e67478ec91e4d22ce32185b6913f0a6c177489d85e2226607a814a912f193c448c7c10fb71c843b687da911b3c8432844bf8b8e12fa442c65916411dae2da87c0894b12443de876b094921ce6348b2a90d3033c6e7485986ca3cbc326484b89161942423c3151d5a3c7241fc33f138520c6148825487b3043c0c283d91d89209609084c2903317242c1480f991632643338c9490130cfc7874807839a160a400c83f09551fbe0c2815c8fcb18f434047df830a27c23eec29304a91f6e75d84a68fa303247f747bb80a63e1a34dc16f0d351ece0768de68f5f01743e8474f80ba3d8a389c1750e250f3622b83cc834b11bc0d245a981ae16a2385c0410fb51c061fc88308dff05c47ee46fd89e63f422ddc5bb1dbd1b061388efa8d63124c6994265889e1eea0f1c26503c51aae02f87b2804f034c01344bb807e12ea351c4f71f711a660638f508d2f02f43d743d18d160f421bfc2a506fd1a5613b88c08cd31a1c754465584ea39922d6c04b03ad16461cc84b88a8f1654160452b80e601d418a448588da10c613c80b8885b1aac72e43dd9d4e136a1eac2a905dd0f461a78fde86ff0cbc191437b87ba077a1bbc0c705810c6606a809885830f7434b42bf8d121a02126c63b0c6a18e454641bd8c8e0fa20d2c3f710d503ae32385570b5903a650b8ed51425039e27780e5892e139a05ac563006502ce676835880af1194270852a808f159420b85d8808b08741264027847a009602680928033064c7448190802f16547f8401380c2005c02380eb004a004c022801915262ba4448837f01d22bf4808884b1cf9006603080b50152009c00c83f307ee02cc02b848501d233641e1837f1095015e05a80a909120fcc1fb80570166018434a8cd880af02a403080570326336202bc061112210c46694045804a20244594013804a405c030801701d6004c0228ae9002e0184009880900ae2adc2c88ae702a6200202bc80f0025011680b806102020fdc7fd82be804b005c02380eb0026009402283f300ae1e34059c06101ce2a8a02bc53b0a96015c09880610046336c0b8817719720c64668405787f20fcc01c853b0a96018403180570262334c6658cdd19b60dec1008455176a333403880bd04b63d0435d86ff03fe33240ce8231152204240de4045804a14ec2a58061002e03ac0098a9315d22bfc3a7878d016621a40228ab68167115403080a900320dec04a859115ee10842168ae707222bec071815309a6102c7748142808b018400b8025152603ac023878d0a9614ec57f874f08aa2ba42a18013004600fc05f8159008a2c041f88af70166089c19883370e161f940a486b9095a131457386df1e1a3f842698afa8167005c030806315da03ac2c784551526011c05980a901ca2bac7ff8af106fa0a62072c01700c2018c57680eb0b1e115402381fb15e2096c3e2404580c2018c576805704022bc412d8f410d762a440ff8aea804b018400b81a515fa011c07580e901ce0ddc808801304022bc4067806315da096c22480a9004607fc575819d0582198c01280451d120cc40c8814915d22b9c0a981650f8a0f5c3fc4045802e069407580e901ce0ddc0308afd07ea011c808865900260804578806315da07fc575819d0582198c0128045019e112402b83d5156e08c441280e5103106fe35e8701037d00960598061004a01d4038807315de2adc573824306360892160c0cf089201840318aed0a9a1a2429e8aff0e9e0b042c487df1fe90b06030806315da02d405986030fba2c0a072c25b07ae) (q (ReplayFast.packedGroup 6 0x15fc80b437583623a7211bc3690cc5053e25b814f02b205544c9414f89ea18ac1be869102f20dd4298817b046e12dc7c9860b203605641ad8389065a22b446a8847017e01c44a28ac715c22b4c22a825d029d25161fc893d825e30ea46acad719360fe465048ada0363e4c25b8531115a2b5c0978c2e915b211c80188ad08aa3fdc57048ad84ba017c0b480bf00e2053c3e788d4829f017c0b486cb0f1204bc57084bd0a2a3bc4268814e908f22b456d460b82aa0564040817906b6314c564860b189a05ac22a805907f231543538201188a1f3c0ff8c3e8d4f09741008c4486eb14ec0bd428582d2330211bc17b02b2055434884f50c5612b4262853b1fae3a246848237077210ac2728a1d140625344db8973142a282431a8e8f053a06e4249871f108e1a9c1068fbe846f056411b828506ea26bc6c1896e86eb020c4a28d83127908de4f98083129505ee27a862b098a12dc11b817a850b253c04189f882f705640bc86910aa20dbc0aa80bf00e23f5c3318e891a120a144bc901b029a1344270817b132627ec1ba836715b62b7c56e8ad315ae017c2248395084a09747fe495187ee30ca142c15902aa25d44dc894f13263a3c1ba871f0e520c541159026846f05e434884f5096e12b42a8836f0c5608dc7eb86631d1231440ac808102f2406c0a681491e6a138400e802f01f610fc1e2895120662b6c56f8add084a0a1451383d7146140ce0ac89fba01a0fdc456495192a2020c4fd4c5182b2055405f808100e205e46268c511592311c4bc8449006e0dd41b38c450c1609740b48f52a0530524812c01d204925e66268c5107ee2b2211bc63102b21a4427a81550c56193c3e087210efe3f5c7448d09205208dc4bc502992863a3c4a34993978e406c62349798102020c2f28979077225ea4bcc98912f239dc20c84070d62264a568c22515a1409e622901b2007400c5788ad2984330840978ac8978f05e475d421380ea01cc5e3419f833e08a41094c83990610946405025805e0f120d9c1b30bb9408e0958ba2a03b01d412c82291db924a6215848691fb24a40c588fca03703d47a149eb801e00543e648f78a0a062c0c088f69203406c4f581811201406e0c5817f125914ce22c844d0a6517ce22c85f2a03313bc29084e69d433a84767442d885a3a5280bc05303ad3e6e18381d1202e0b1c32f8f9b0b05405e31085829d8718b476147518ea2166280ac489082a1102808c333202120662ac8818a0270be4760501185f23e62805c0530e75332627d8cc906c1402681f8eb8864f018419380f500650dde12d837688f3033c23c4f5380b23d4a735c5a51cd5401e03e827501714016227839507b5038e0718165028506ce11281b30bb12a5e07a8a969eaf05d47ab5003826204bc6154fff8ab2176a072c4f101c932b619d8cac9ff7031c0364f299e5239727fcc5d10c49360e31a8d829fef04bc61c4ff585520bca7f8cd0120322d8a7f7c64909993f7620c87a69e7b04f479e4311853a0c42689cd131cb938f61f98e3c9fa304b40958b2c9f93188430c82f29f730a743534fb789e2198a557c331155d0dfe10e837e9f4b061c2c2404586620112385c0c10e151f9634387e49c770cbc71d434382d20d0a781c5951eea3c0c0f04c31846a08dc618428d852a0a3405c4f358d1213bc79a4cd59fee0a7466a4f9580a23a4c08b4f8b82fe12423f2c63d0cfa09fc3f24f8782123a3a6b4c3371ad1180632186010cfd3dee0878e8e9edb0cdc3314f6380a20f0a7a8c0d91e2d3d267678f459d423a3a755c29d1ac304247db44a78d123582248c4910216129c7558ece9e7f09cc77d4f358a421542679ccf31c693cce03c807f08813c9603d807f09d53c6e17881f105ed3c3e30d861d01fd16061dc858098d3191c0f58c689dff156c1db85809ddb1cec2754af1826204ac5784ee983ea0bda76fc6210c320bc276ac1e5036929863188a609d93191c2d94ec780a2046a531c24d14c53b0e1518dd69d7b0b743124ebba0462c848148ad49d5b037405c4ea988de393a752c3b7093212e26f0c2291bc139f603d807d06511cee03f873a9cdf186c6344e6584da09cc2ed4e4b80a6160271dc2a505911cee1cc8032801305bc00445ef8bde1cf439d43a5874a107a71cc4b90c36188c24d8e59034e38de7a182f29ba7374c5a483f31ba929861268a609947328c2754e35867e0d82687cd0f164138be3238dc90c4938261798df981f218926f3c0ab06b1373e722902d1c9537361fa840116b937261558dc89b9701346e54dc9855a00ca0bec63102f936662398536861f0cfc187411d833a04726c9c6411b0903c607880f30c49361615682ee8d37068434d4a638c66298a6c0c6310c6a299a530c63714c134ce1cb83e88f4316f454444c38c72130a23dcf3508f51de63d087789a3f02b42974d1d880e136a51dc491092628ea2b0c48108fe02e205ac5610169130e7518e5f09261434261866d0242401268bc3b50971345679284c29a273f243df4d0d8386073c01943b187620ebc4fb4ced8d0e1f9467685269a173604336463f861218fa683cf8b1ca933ee27f8505149933ce6c982b899db1a1c334846d0fc933ae0328f3299cb00c42504cdb89fa14d266ac10d1f492006086880099a7043459e4ccd815a14b2363c6c70819332e2f484fb160521b6321867e8027) (ReplayFast.packedGroup 6 0x247e03e807b065e34fa482cabf165e08c45a348bf9b3a22fa466c55f0c4922fe466886f0b7a22fa481cdb30bb9061e27c83b9030e335a209c4130a3e1392158c559005e08741588b370faa3a342338147083d23b610e8331008a094c471c0d3012922b62ae81c719ad211e0e68cd6820b0a8408282b8907f189c31584ca8ffb1e6c7e6860d0aed1fe6270852683bf06740ef47d3843a20b23e7ca790bc628aa3ddc4330e6d1e1e0d4900a8df713e47ce430986122aa237cc55f0bea176a37bc1011f791bd631586ab85e638247a146a78d160cd41a78aa88a8f0b443d3451b8092026a28ac5f507a112ee2368f3e88f717d458144778c822c12238c6430bea16ba1bec05906f9102614f82b886fb016c02f8af886cf18ac7db43419606371433442e18c72345433641bf89de052a071cb1b065102fe0df80bf01c5084607780f309cd083e17d8f98837f056407141b18c5a18920d1c4570a8d063605e806c82f711741f5414f93be20fc53341038206055c0a98bd882072f340ac8d2881cf2ea463181551899038e5ea8153179102fe0ab8d248083010411881bf0e15021625b8084811706c41124085811602fc0a7803f0a620d6c09580e700e218ac042853b06de038c80d810302ca063437b86bb1f45040e5878b0b1626017c22482d505b22c34583816904ce3b62071c0bf02f21a441ad853115fa2be475d844901c605a40b28af515ce0d9c0818afb084a11ec25d41039cc611942708fe281c700fc05f818d0dee1b8435d80870842109457d84651fc613442708fe115cd0216256808b017e053c01f853106b604ac073817900e21a4427a862b0aa23e4c0718aff15f23aec0b5805f08aa063437b86f50d761e54081808482830c840c44103844e3d747eb8af104ba08ac57a8aef05ae0dd2071c69102f213d42a88f93095a022c05f814f007e14c41ad80e7098a01c4315901b1e1a040c0b2818d0dee1bd437086bb01c63e34043808502f6068c02f879502822d7c2698b6283472dfc2698b7a82f710245c3845516f50506113830b04ae08440a08b4f09a62d320a0c22505ba06c2081c0bf2036022c073803f029e01c4348835b09ea14c43158b15161e2c2c588816b00be0e540c686f90dee1bd435d8f6f010a095c11381030d3a066c1078b091fae0892081d01b02060b545e58aed05f22c34471834111d9039e098808b82f202fc0a7869106b613d429880e70aa213141b7817b011600dc0d1818d0dee1aec043869102f215441b78037034602fc1ad8531031a1bdc35d8085028211c417f8c92834705940b389792036254461b4141844e108402c869102f215441b780bf00e20d6c298818d0dee1bd4370879504ae27ec80d8f4312f22bb401680df028208940a182111906134411b4123996a0fdc655408b8c5613d405f814f02f2039c34884c502f615441b7808100e20d6c2988adf15b6017c22483f515c6022c5638167024606343fc87fd0dea2f1c3ca825705c2109456e846506fa3ab2045cadf06de2b6c1fa8ae30892017c05f807106b6406c7a1897915da00b400e802f01be05940c686f70dea1b8435d8795028211dc0458085084201040d183c488ef095c113821115a1048e27a814f02f2039c34884c502f61544298835b017e059c0c686f70dc2048456f836f15b60fd45718123178e0b84210842515ba11947f184d109c2050c4bc42e18dee1aec3e9808682f71a440bc855109f60d6c2988903121605ec56f82e105fe2f1a170c36f15b6112405f901b1e862b2406f8165031a1bdc37d86e10ed2050c23b84d10842109456e823788ca3f8a0bdc0bf0a6200dc09782370c6a05e40b48ed3121a3cd448284931a25039e29d80e702ca05ac3dd901b18a5039e05f814f02f6039c01b835b0a6208de0c68f850df1039e29d8ae1098a12b47c9890315b612f4563901b1592039c786894b120905ee23780bf029e1a441ad83a909ea14c431582e120361314256853b0f9e1eec0c6817b0df21bd45638ae11e0a1e1c22a84bd0a36247c28a863109a2193c73487c715ba1d6435585bf080905ee3e783f9006e017c80d80bf00e20d6c0c686f70dea1aec042822702f604bc61c8455128a211c3ca417b87f2017c80d8f93017e01c41e9817b0f2a211c25e82370d4e327a423cc2f0d4e30ea3e7d01b1f26211a170cf93017e053c1ad85310c560b840b2818d0dee1aec45687cf15b522b61ad80bf029e14c431582e102ca063437b875d115a14ec0738ae11cd2115456e894f872a134c20848ad86b602fc0a785310c5622b4170494b89a62b72456c165031a1bdc35d87cf806e3e8a353c17904ba099c13186a704020e2463987cf18f91a9e0bc838303ee31d2170cf93017e01c40bc869106b614c45648c4d00b200dc1fc8c550a76314c0b58455031a1bdc37a86bb0f2a02141138c2105c23124353826704c60e1c6208c430f9f0cb432a42e180c23d0c16a82e505c20ba41a68029003a00bc70485610af20f123ddc16b02ce30e20bdd01b1f2602fc097817a846f32dc25e8caa82f701641ad8c3307f230ec0bd84e508560e6411b87bb185630943e7901d1159251680d8059017e01c40978c3902f6134427285150f1208dc3658c2b04b222b612f8c290baa30f20bdcfd70299053e0bd84b7029e05540ac862b115a264a46ac4d1029522b61b3878c8c17))) (q (q (ReplayFast.packedGroup 6 0x17ce01785f3089a115c5d68e67175117ce622850b01ea2e5c03980a3002a02dc01783e51752168e2ca87c48a17005405b80ab01ea2e5c07c80f7014600bc0118029013a02840b8816502de2ebc5cc8ba5155a1b0413d8bb3156a2e845ce850b1752068c57d8b791891142e5508b570b462ec2229c28703462ad200ac015174a0b545d1409f888a11ac236846717522ebc4a78baa802b2bfc5ce805d01ea2e5c03980a302de027c0c18015088a11ac23684670d9e2ea45d78bab0ec6253a00ac09f030603d45cb816f15fe2e7403980f901ee028c55084530b12142c5d4869b173e17cc2ea8baf1756115426980148d37028c0d08fb08be7174c2ea85f50c4a25e43a94453813e060c07a8b9715fe2e7407c80f7005e114c2f9873d175517ce017809f0be63fac5d4818301ea2e5c03980a302de2bfc5ce805d01ee03e422986cf0ec60e5402e8aa1082213443a986250ba61a6a3a9c6750a5d17ce04f818301ea2e5c03980a302de2bfc5ce805d005e03dc07c84530d9e1d8c5d787531756134c20883950be51d4e5cb873d80ba175434dc69b173d114e2298baf08aa17ce7f58ba888a72a847f58ba908a6113c5d544538c06174433a86248307008c01480bb18a602e42308bac813f03d45cb816f15fe2e7405180df004600a45d984530176314c05c8bad08ba117c5d48baf0b2a199c04f87ab0be5027e6298bad08be2ebc22d8bab09a6027c77387890286146429881831d0e2e62229cbb30e7a03d45cb8073014605bc57f8b9d00ba114c366878b005e1d4c5d788cd0b2a0fa45d448cd8cce028c2f9475388a600bc5b98ba915fe2e742ca80f5172e01cc051816f0f89114e22b8453170d1cf632380f901ee2a84466469f88ae2ad43a483f703ee1a7c2c58bb08dff07cc5cd436d9eae2ebc296853f17190a5675a8b8c8147028c61d8ba104ba30fa133c1270ea64012051cb9d04c22e7c1338ba5052a0c841b682691766028c5d7867b16f6127c29740a3973a09845cf8269176617545d58267174a0a541908b9706160db4011873d175a028c06f84d30dfe1ba43b18411081e0e546208422852b2e7412d8ba10052095c1b68ab504ce2e9401186c1173202e41308b9f04d22ecc0168aa11d3a0a5460e82ad0a1203e461c436d973a09845cf825b1742099c5d282691766095c5508b2f12a23bac1ac82ad17320db42e98e0905d2408c5ca495184d22ecc2338bab08d62ea41ca846d175e09845cf8267174a028c06f830b06422e5c26989510dfd2cbe13485fb17651cf61348bb308c22cba284c67718ed07762c6826903ba1c343b4873d0a112eee5dd80b897b309a425e859517b131f615680f91d7931ce1398f1698ab3b8c33c4c5381922ad2626c07500ee31345cf443b87de10ea628c12f1e962e62626c5d5175531262448bac988b031c55a4c4384be0a22620c765175130fe3e68ba4987b13d425c47a388ae114c3d18ba887bf12f41ef4b8d971a2e6261dc1f5174530e60978b9498431d945d34b5780ca22fc05c8dfd04ae09ec1388b9f173a2e840d08c2103ba1c3439e8b568a1309a4222846908ba118c2f88baf175a2eac20080c90d8a142423e4c3781923d4a1bdc3f90b1e0dea619c3371d8130be06b8dfa888f111c1c9840c985708045d14c2987fe30961f68397174d308645f858f0b1a2ea47a38bb2802305cc02d8c211e0e3bc4788801103b93086005800d20412f6e13d8afd17392f660ee86d71b212f365ca82e517492f1e07b8df88ec31d840364bbb956a2ede06b8a9c971b04bc55a4b8797560e7c5d44b7b8cf617544bc852e96f30fdc29d8bac969f05a412e8794968f01d41318f069663027c0508449088e112c2268ba917562ebc5d9807f073e12ec3d48ba0965f096c1308ba11ed22e7a58dcdab1bd12c565d182d917292c4e75a8ab5050e00ec5864b119f062eba586c0c900d92c16067847c850f0fdc55a422984520a1a57fc2d917451f361698ba2802b017436787cd0ec600542084afd956a2bee067826907ee068a2f6c25b00ba1b343c585ec95f33a045d44a97800200347d347a98b1201942d585a1173a2ec412d88bf0bf21c5c5d68ab508021b143d1ce8117551b1603b84470d891c6633d8f7e8b87085c5d2816f02e62e5c54b8b94879b097c2c58449079a1ea42f643cd84be033c1e682870b160fd43d185e50b850f3612f83cd0e311d265d0825f019e0fdc0d18b9d0e922bd60f88ba28e932e8457a8bb107ee097c0678b9b007601b435783cd8e920f3257ac25f019e0fdc0d18b9d15e307e45d14017802e2ea21c8c5950722115c1f04aef858e3b04027811695cf23642f287f2817f02fc7e04941928208b41148bba92832edc1158ce091bb0ce433148d99282237408688d892830424085894095c3189418e85de95bb03ec0a44ad787ee0fbc5bc4ad39aba0f02568cb8d07f23902564c1851d9d2b1e0f582089583074440c4abd89f20ee4799419f992631b46428c7f019e067a554c07f00f210fa518c07900fa197c12949fb865a39f24fccd6b025e33da4f9c29d19e521ae2dc83f910d526be05887f7098a149a4c9c07d00f60aa474640e797b6039a482c90513262af41148ac0932708ac1168b30917f3f0c45f49798a5a13bc275496f9b3a02bc058860300fe01f42ee49518dd21d8c208494b896e0f1a4a2c3351551) (ReplayFast.packedGroup 6 0x65c13d8b9d0be22ea42ca8f6683c3065c0c18baf002a2e5406f809d024e1b4c3ae8264832f09ec5ce8183175e17c45d4819718a631140f18bad174202dc29d827304da149c5d98b9f0b2a19e48248264832f17c45d48015172a09ec5ce8183175e008c01481e102ce05cc5cc8ba50a7e0f6c55a8bb3032e1c5c5d68afb17423bec1b88fe8832f14fc05580b71efe0d440cb41e18be22ea400a8b9504f62e7402d80a303c22ecc6268f070d663c441b683d707cf1d4c55a436d814609ec3e28b9c83c3078413d8b9d0be22ea405185950f8a17c45d4827b173a16542f48183175e005c5cb8023005201d403b88cb173e2eac23284e10172347c2eb88b283c309ec5ce8183175e005c5cb85f1175202dc0f0807500ee2e7c5d5827909c22ecc29785d70b2a22cc46541e184f62e7400a8b9500b6028c7838f1103c20f9c5d941e18be22ea4051859503c109ee00a8b9504f62e32132c017172e17c45d484d109c209945d5427b84f602ac0c18b1084f7060c5d78017172e00545ca80a301be008c01481e306da09ec5d98c4d08da02e4778816702e62e645d2867b1a3e14b40a3818f06b109ee13d8ab50be22ea461d874886db09ec0c18baf03c6005c5cb85f1175200545ca80a3024a0db45d98ab5025e2e6429f8345175601dc34f436d802a2e54092827b08de060c5d781e3002e2e5c07d85f11752016c05180df004600a4626846d0f2a1b2c05c86af1d0a0db433d86451e360bc45cd81f5162603721edc46d0e310d1623287f884f7060c5d78015172a008c0148bad0e2e2e320f1c023005202ec62980b908be2eb20c1c1e3173a0d1413d8015172a05d42f88ba9097a005c5cb80fd01f6028c06f8aa103063bc403a8077173e2eac2eb82e70c49060e2f88ba9188a060c3898ba107b62eca1a2c1e3173a17c45d4802300520d1405d8c53188a2eb45d08c7304de2ecc38983db8b1607dc5d84345974a0d142f88ba901be00545ca8175097a005c5cb80fb01463bc46268bb305e2191433388a0868b17c45d480df002a2e547ab86db0eae078c5ce8175097a028c0fa834517420f6c622800f1de10d160fc8bb107f22ad20f1c345174217c45d48411176616540f185f1175200545ca80df04da2e7c2858f5683c71c4c0f14411868a2e8400a8b9502ea17c45d484bd0146037c1398183189a3bc21f0c595013d0d1662281e3802a2e540ba85f1175212f4051809f0b2a2ecc6268015172a028c0ba85f1175212f406f8ef0813f1ed44f583e0802f00a40f18ba1002e008c6228345017200542f88ba9172a027c2248294813f01cc4668b9d002a2e540b681e31742311404f858901461f120f1c1e3176600545ca8023005209cc0c18bbb068b078c5d98015172a05b403985f11752016c051844508ce11b423086cf17562ebc5d68757072a12f414383da813f2e8400b85f1175200545ca802300521e2c5d0809f174a31140f18bb3002a2e540b680730be22ea405180df1de212f41a1c217175d027e00b8c4503c62ecc4668b9d002a2e540b680730be22ea402d80a3004600a42d18f410d9a1ee41a1875d0e6a12f45cf8baf013e02e42ea8bab072a10442688d1f0a4e199429f834506ba2e622d1c5f1175200545ca802300521e2a00bcc4503c62ecc4668b9d002a2e540b685f11752028c06f827f04f22e945cf830d002e0d0c0a28455089213445d78bad0bfa14ec78a41e383c62e8462285a283c7253c05b85f1175223345ce8015172a05b406f826d04e22e7c5d281a1061a2f640f185a3175e1c1462986e1175a2a640a245a38be22ea422b8015172a05b40518073119a168c5ce494f8be22ea422b88cd173a165400a8b9502da01cc05187c50e2717c45d48015172a037c01180290176314c05c8bad08be116c5d78713175523362f88ba9002a2e5406f80230052233405d8c53188a2eb45d0826f1ec231cc7bb845b17662ebc0fb8bab1762162c38948cd919a00545ca816d00e617c45d480a3129e2ecc5d181f917622ad42c58f4e92a3117c29d8526929f01cc00a8b9502da028c02d8139119a1b2c74286cd0e6a3c3c2f88ba901be0ab47ab80ff175e127c236836d0a4e199433d853f174a0bc45cc834503ea0d745d048cd8be22ea400a8b95004600a422b844917662eb413e8f5117190d0e2f88ba9002a2e54039816d01be028c77884bd175e016c3668735061a3e441a1835b1e622e623c5c44508920a5405c45f1805e0fa467a8469175e00545ca844502ea11745d68c5301be028c2318bab00ee3bc402d86cf0ed21b343c58ee308d62ecc2c48ab50be22ec42d281e1173917c6200847d0a0a17c23d5ce6b17611d4e36b806c8e7b3fec36bc00503b517ce54b87c48a171b5c33c41e998762e7200bc6e31e2206840ed4015802a005c5d9827d173a07a41f3c2791ed62e7a0f4c015002e2ecc13e8b9d01ea2e5c13f8ba504f22e7c18681a101463eb200bc01503d22e84136826f173e2e742858705002e162433c40178a161c1400a81e9174209bc5ce826d173e068400b8015016e0f9a285c0f5172e00540f48ba104e22e941368b9f061a09bc5ce81a101463ea20f4c50b175217cc5ce8015016e00bc0f483ec8a1717cc5ce8ab500b203d45cb801504f62e94622850b015601cc05184570d9a1c7439e835b06ba06445cc473d988a310a34dc03d1849)) (q (ReplayFast.packedGroup 6 0x15c5ca8173156a016400180bb0f2a1abc05680a9014e0044550846f187603745d182cf05b6008c5cd803b16263d4c030cba908021eaa011c1a71635005e02b8b95174a05cc00180bb015a2ad40978b991d6a035c5d08129174e1d945d483f7013e00040068f9f1ff5000e0308ba90146000c234827b175d000e0308ba90046000c5ce80a300c62e540b98ba5012e05b45cb807b00ca05d45d78aad17662d5c5d88dfd173e096c62280170d6a1c741148ba303fe2e6a00bc017175a01845d48ab501423082051c017175a025c0118003173a096c55a8c4501462e9c094c03d07fa02847a986af001a3c02051c06117520e5c0308ba907ca025c0308ba90046000c5ce8c4508d6118c5d98bab00ee0fa42c485ec814300f41fe8b0c802f01845d4819701422eac0308ba908ba019409480a31bfa2e7c0018b9d0342025c011825b002219e43828f090eba086418584870842103c268813f002d04a60508bab00ee04a40308ba9032f16240bd4129812e008c0018b9d04b631143e240a3974a05dc0b48baf0a822e62050c06115f1025e0318b95088a2ad404b8baf089631445d640978f462ecc0318b95014201845d48023188a2e343d48ef480c701845d480110251018600880610142018a030c1dd00c22eb455a8023188a000c5ce825b012e028c5d982c107e62e9c0928f031756116c4944125802204940cb41dd8022018e7a18062812f165404b406380c22eb4031809781462eca031c02300062e745ca8061175a096c622845707c212f438a8bae80c30f2c0118003173a096c55a8c4515f60a1c1fb844917660b042c48063173e01f413c80b900c22e5404b81e1013f01647838f531e221b5a04bc173013e2e92031c003173a2ad4011825b089231141fb82c10b122bec5d9801100c62e9404b8197013f05d41a1409780062e740d0807508922ad4011825b188a0164772406380062e740d0807508922ad4011825b188a0164772801102e6065a001c00304ea2e7c0118c4515ea025c5cd400380c6000c5d68ef31756077404f8ba883bb000c5d6806308ba02e401588bf176216947a6409f80062eb4031809f175e117c05c88bf01462ecc5d8845f00462ad42448b7903c61bfa04fc003175a008c0518bb304ee0e54227825f188a01dc55a80590d9e1d8c04f82651731027e2a5848308421032001c06300460a0455a8af1176222fc20080b904da2ea41e68bb308da119c5d78bab04ee2c5425e8267200a000c3ab86b70139008e0118ba0813b0fdc5864023813e07a401188bf0b1a163c5d98ba904e633aa011c09d156a01945d483f900c62e7401181dd173607ec5d141dd83be00ec3b0409d86a22ecc45f85b9156a0db41bb8b9d0b6209a40ee8f6501722e7c04e827100ea19e45d28f1106f6015c5ca81730f4617ca1bdcab507fe2e9c1b787a30e9e2eba1bbc36d117e2ad47b0837b175207bc5cd802306ed0dee222801107c60dec01a81ed03590dee55a826f117e1ec45d6840118a62c3435a86b70f4a1da42e2847d0c9214c4266436d86da07a21bbcab507f200ec222871b00da2eac35784650d422ebc1ef8b1486db0d445d98ab504d207747b28b9f013a19e43a686af06ee2ea422b836c86ef2ad46148ab50d3601b20eec269117e2ad405b8445013a0db45d487b108d2118c5d68baf1756100436281dd02e205dc0d08b97174a2e7c1908239033a2e6a1b6c3f905810d4645f8ab5002a09cc5d680b918a61114235846717522eac7ac87551dc61c6c01d8b9b03de2e741bd8ab4850f2ea45ce825b00be314c2228afd1766119c2368bab175e01dc143827b0d9a1e5477186af07cd09ee0ba8057172909b65d08c4504da069c0d78b9b012e2e7a136c463175611a45d7846b176631140088277156a1004136427782ea05dc5e6426d80b201dc12f844510d23d4c2118035072e06b2132c12f1629078e01d825f188a068c0368b9d0d5e018c789825f1b4a068c5cf9007173907862ea80771755065e7a18b9481472ad40518b9900ae30e20c1cb9f1e5a2e5a051c0d908c23d2a04fcc2b176102760118ab480af00447a14023818a2e646228ba118a62eb47d78ba2802f05445cb401581b631ca008caa10be22ea400b8b9701f603f4008845708aa113c2248bb3175e2eac5d685d10c4a19d429d8056802300545ca80230052060c5d78011013a2ecc23680b9052a00545ca8b8d013a2ecc0c18baf04f62e742f88ba90146008c01484bb050e2ad45d0809f0eaa1d5c77186b70e79027e2f88ba904f62e741438029004602745d98183175e12ec5d08ab506ee162400a8b950146016c0cb801103c6313436490050b862eaa04ec01103062ebc0118017172e02745d08f7d175a17c45d4827b173a078c0518452813b17c45d4827b173a16540c18baf0022078c0cb8015172a028c0118029013e059c5cc8717156a2bec5d64011832e09ec5ce85f1175200545ca80a303c202741328bb30b2a00445d2827104ee2e845cf8bdb0cf22eb438687571eea0e445d58e69174d02760cb827b173a17c45d48015172a037c04e8c45174209cc136812717662e7c36c859518a909960cb8015172a028c06f827f04f22e945cf81731ee107860cb8183175e005c5cb8015172a028c06f84e1175601dc0f08265176609fc5d281731de1099600b8b9703062ebc2708bab09a2) (ReplayFast.packedGroup 6 0x22ce3158de29097106c4254869889a21a2425c4ef0a3e13a2423c67f09761a02412c0db09111fe603a807117e91f7e21f802508711f662f285e312a51f360db8f1c8f8b086c2b38ed48f87191429082be8f7707342cb47b9811e093a3d9c1090f651ed62ac88468923060424847b39e8a2b223d8c4070fa91c2e0b1825d0d4b1c2c77b86a48c130d9446487410c12403a3d5c6810f261ea627d8eb68f47101c10687d48f1f1e3c3a0818b0f463aca3d2c08f04311e8e6568534842b23fc084896c834309840d082148f4301e4127475586620cd479d87548f2b00a408a478b937a178c4e445bb827a043c2dd47878bf21c223b4c0531b8d1d860e081cb00651d76747817f1d411d0e1b087410e861c843e18c168eaf042439e4755983a093a3a9cd0319c615cc67c474f9566268a3a4cc6b1fa2337239ec17f13e51cde6918cbd025e2c222ddcf450b751c762ac85cd100d1c6e75588f48e3329f43ef893682a7054c71a471592da269419f8ed28e2704e46574311867e0c42275c14909d51c36249850d09811c162828bb48d930fd456b4309866a0c2223cc44d08f119ee30f86c88c2b185433d454181b6150221dc44908751bfe06d8f5a8dd313e468b441389de104a353c2ff0d4d11c62af8470831b00dc0c646e184e23baa36dc66514c11afe32486be8c5f13dc31743cd8d120f3236cc4f117b9084e03882128daf17347cd46d381aa1eea368c4f51c711b3e1568e088d93127473746c5803a1eca35fc63114c518be348862e87430e5c1d084b88d6b27fc5068505140d10c62ec85df08d610c2350c0d10e6d0b8e17182eb07451a7e0268399085e0f1224ac0c109290dce1b483730cc51a6e81a8e168cf7186431082748cf3212c76846759c6a3cbc75c464385fe0f2e34583ca891b123441281428c27366c32c8d728bff07b40da45f389ee3e3a2f8c64518ae0aa41aa889c8bdb07ac553438989ee2e2a146c28d071117160bf8e5d1e5e38d22e1c62305520aac0a48eec8b77043c0ae45a587820f1c0268e768b4727e45ac45479af234140978b668a831184244450b85522b72270c16b02d2181223ec5f50e11117e20c8547093e045c02880490df9114e2ef85d904f2180a1c8c4b70721108e028894a86f70dec4a08bb88823088c0da440f80a212dc749811a881717347e943e79abe33a40978b3a87c7065475d43cb87961a021f0c34b079631c209ac0870c3e3f7202dc05b00b204d21efcfb51d710f6e3ec866c8763015c2d7435187f60d421d6c3b113fa0eb451140658ab2021c2cb86fd0096090403243cd8c86148c2ff867c87971a2c1c38385097619fa1c8c05114260f1a1bdc0811282337c1188cee86ef0e8c1f2436d815606421a8c4270ae627d21a2c05117f90d0e2e584768617034404c42f9809a2ff2160c6911fad0a564d9818b13510a2604e8449205d0a1e10e82b1159509ee1838d6884ef012404a427587460fa2136c5df04a6119c7f2400d801a09b42e085bf150509b63d08a8484cf00c41128279008d099610e833104a5096e24c8c6884530eec070420f82fe25fa0f1c1e30c6218d452741c9866e07241074219849e095433085d5087d07a619982a320220be4791838483c7181c53641e1805e008408a41df83be042c08688ea83bf245c084898283bb13f46834183926e04244d14129830604a20edccff192604b45b041a79452178c537419d89fa299a094c1291fa613320cdca6d19f629da0cbc32d070d060e348814b029a0ab419682f1070e0e143098545070104a609482a91bed050e30d862305e104fe80d84cd0c820bc2094c89905e20bb432081f7029a0cb41c28691099904963478fd3166a07dc1c240e989e602a63168f6c814717a47ff409f843a177a04bc0330ace088c043c4190bbd019604980d51d31018e32e806188723c2c22040578c4218641774023839a206200bc1191d75001e22580c3084a134c0a186e91dce1d8c35f840b000e021a008c3332025003607485bb1439002e30184670bbd001620a87088007015c5ca8ab5153a000c06b8ba1000a09745d2825b0f9a2e72002c057172a000c55a8bb7000a0194237800301522cc406e4005800a2e743e6800a800b00145cd819d1f3e00145cd8ab50076015c5ca8003015a04bc5cc8eb5014202746208ba6800b015c5ca800301522ad4008812f17323ad400686af01422e9c002870d1e223b8c3ab801700ea01dc5cf87871755005e55a800300ae2e540978b991d6a02845d380bb00b23c1c6738125175e0dbc5d483f718320272002c00300ae2e5455a812f17323ad400686af01422e9c02981db156a02845d380030152029c008819b000a00cc04e8397175100360058ab500ae2e5400180bb00b200443a6800d0f2a05b47b58182801b00340ed400b80ae2e545d28003156a005c5ce8023012e2e9c031801100ea2e7c0d780771756000c054900b173601cc5cb800b0002015c5ca80ad08de30ec06e80610d5e1b443b28ba91eae2ebc29f834480c32ad400180bb015a01b45898060812f015c5ca8003156a025c5db8ba0812f015c5ca8003156a018c140800301762ad423783fd01ba025c35a86b70e3a1da458282890a620d6c0ca409781422ad2011c057172a05cc00180bb156a01643ca86af00ca008c0508ba680cb015c5ca82950005018e75a8a9c8047))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc2af8a988e9f1d3c0e48b3482a303bc0a8467b8c0e36022b8cbcb08da0f4228ac1090ae21daa170c2a906922274576417d8bca2382090c5e512c500464da81210022145454340118242296c3238635126222fc2dc81eb05fe25c44e48eab133a0a8c00882e10cf629ba090ca5b0c8e24c40be89ed1cba05fc3e5874706c20cec47489ed126205fc52d8e5d0f961d1c1b0833b0f921b743238a870b8a272415481eb15d60bdc17d8121133a04240994b8d822200ca5c4c18f05fe0a5c1c141978692065a33dc67b1d852e1e4cf8eab13950b86286849305de0bcc19d812105c10ec6323827104e60ec250bd01b05ed28062af8b08936b1924006497186920bfc5754011854600444b8897981da0bca0bec6490b72003453c86470abe07ac2d785e908e22a1c52d850502f925c644f901080c7105c0314907883a027a446c6b509fe1434500477d89ea3a22384c4f7015119de0748a1e8bf317dc2fc80b88b3b17dc7f384630e110f661ec87088adf1df426d40e9942a15bc59a83350ade1a2c07488b3161915be50a856f13aa03a42ce8a15098a18f43438909136e283c59a848f11660cdc4b9878f02123eea2cec4cd120e19dc48489d5111a191407486890c5628740bf820f1aee0cec2e78fdf03d6167454c82ec920f0c0c266888d01d213d43448907136e2cd40548a1d12e625e44844907936a241c17d8a17021225c25c0c0ff045200ca5bdc28b052602e213ec27d040919de0ca80e90a7e2c345bd868906da14fc0598b730a9618ac33b81910e2e029c73b8e71073212b41dd88f91ff12dee32282be96f313140ca4b73815a06425b3c2df0405285e50b8fbd12e118061ab86008b5716ac102425b8c3e096a2cec59d0b9d2ab614b8aac93ff034c04c4013802627fa242c013090927e600989f8893b004c24e434b80260d2a423c013108d1d8600987608863004c21845c38026170a1e5c013079502d600980b49663004c7794b1b80262c6a597c0132015005600980149613004c7174aad80263dca1a0c013068112ee00984ba8e77004c39d46d180261b422b0c0130ac123e60098dc8913f004c686486f802631e22c8c0130b211eb60098f648e47004c6fe46c180261b0238bc0130f5919c600987168c2f004c556461180263dda05cc013017100ce00980328b77004c72c40e981d228542b7cb350ad70cc410e83228a4b406c17844c78ce62cda245ccdb09161e42247c5e313ed122e31a88f887b33a042db42f597822b22074c0e913f90a360bf81090e4503a617a8b0d09e60a340748aa316ad03a6586828d0d0e0bd42458a15141e19c459a89d5121213cc0748973021e280c76283d90ee611bc37981630832020421f448b85ea05045864189831213a2146ca1d0b760bd44fe84c70d16185c27d85210a4a283c501848f0c6a19141a7828d001a15ac17f81eb113d0a36009886f091617940bc894d066a0a322b5c56b0ade184230bc4c7161a16ec17a84f30bca253474586171921131e17a84c709f614845018635111a283c338848a898f0bd458684c700261a244ea886f0c8a2b2415f833b04fe158479a817912fe2acc00646438c8a190a2ddc2f50b7627d626381418a4213cc20c8af1192213a4043861b02820afa2ddcb0913e90bd64fe85bb05ea2c3450a8a09136e2cd43138335165d16ee4fe82f5161a26dc5048b3113aa25cc484817f0b752cc65988b57942a2cd62f2894c966328243138337165f17cc4848491141d190e009834f0c850bd64fe8a09142a26dc17a888d8b7211c400642f5943a17944a681c912e60a74328888d0f8215d417a447183d611c258ac02d19c92c4e19a838c962317ec5814b0d93ee2c262f18a14960b0ed41dd809695ff08745c4809e8137026c7e7804909712bf604d8fcf0096165a2d2c5a51d312bee10b83211fb9085e20c80870bba157c10b4af99922187c57ac4f30832021c0a084e895e313bc290861f0c3213942e88ac895af18f424b862b16062a4407286d90ba20c7c312409780260f147ee8147012d2b2e3128673802619ca564c5211bc92ad629f8b02814708340514ab38bea3f52117c4bd045d2a86009843b043a00542ee4a9d81b63d8254ccbc71e85253e134894e952f1a4427a8d08894f18ac2534a6789e2346a531c4d1083d298603b807319892946022835890db1a244364a4f88de3a624c8d0370c3e32424c2c49719210ca61118328925b0aa465843e1892e396a1a5c32d0696321c1f046c992ba179c516454f8a9e176a0d2c1a5171e38f4721408b8bb2177c13c808a834b06943648b80924735dc681812f16c9246649189190a1a24b24a5c98512962642060c0c1180e033c5fd40c18182030c6f84159981605646bb4a1380e201dc5e84a0d80ea01cc69d4a079aea30240aa8d4a93ff396425c49eb93d6149a300c6890c0127e6312849d893e127401949f38cce24024f5c52f0d1219fa4d9c0d706e20a623c3c5590f0e114a4cdc5cd08ed261e04f8467166d25e60848fbc8e67060c4e789f113461cf454740b381661a0a338c9d51212061450742858a7a02b4338852c82df05bc0b6816702e6349a0b7c28502ca05bc6684285850a32e221dc331043a0942117c43b0e6608ba242c07d09090c7e18f8adc929f02f40d1494b933614344c3494194a229ea494c4ff09fa2812466cfb50c95) (q (ReplayFast.packedGroup 6 0x1b7e36f8144928f27242f2894697830ec45e08ae2923f1b24031c32f123e044c031874e97eb05fc0ae4bc182fa06141534ae397822522091c12315c52f763398b8c8147028c7304a338bce28ca5e0c5e513d92dbe20f85de96b3024402a4b018bca2552482c61516b10cce25b833286f70dec0968904925f0244019415582aa2c04571492996de35f40988ca09237246c1eb892e8c3b3ccc5fa42a78bca256a0d6c5670359022e49486d7066e0cbc0f4862d098a0f0404582cb039e2f02045c337065e198432f862d0c46187431082a701152f065fe8bdd07811cee39d8e768117022c438842b082a10645e049298dae0cdc19784c507822b444944bf5913e12e25e0c36d17812f761e3861904cd2f6e073817d126129ae20c8c910b4e29aa5eccf790532036c22141ad835a19ca0d7c0b7015a002c14c81af04052f1e5908bc71ad923a631188e897a307442cb4ad18aca099e1338bba94f702ac056860294e32b44200902d16fd294e5b78e3307ee38b20d6c07d015e06b24a0c5df14a6176208fc5e512aa256408f896283bb0ec44a08a5d14e2077453d4bcd89ee233a5e3c3f31add2f062978550974702dc5d14063876a018c4594749805e13c420e84ea8d07120c1f745e18bf61a0a248c74911c2251c4aa895b09222562231c4630bc105d60ba8d4a835b159450881ad0c052eee20b85de976b11942ee4b939946139a53cca41105e29ba3ecca330bc62a12364c7d90d9124f64b085e5150921c6112800a8e9317944988a79139229042488a6e881b1034033469b9c8e1a6c5c943ed9b360fdc6c741558e9204c449e410387da0692073c0e710e20fcc0818003176a05546254bb79fc6114a5dacc6107e6318a5d9c439073e06925d6c02f078d2c067e88b00952f2bb41a4901b05d907a60f48bad152e13325acce8116b12ec67408ef519392d4e5a98b3a975f3a040d24bab89f2110213cc3c1078e0e64023802f0aca177c13c8baa975b07a42654bab844a045c71d4b91986e3d4c05e8c0696fb2df42c6858f1c392df66dc858b1b852dc62cb873b0fa908b64a686b51812369c1168dda96b33bd42f04b539b720fdc6de400b8016176a5a7ce810b423272529c279044928462ed85dd00fe19ca494c051078d223605e80c517a9201e6f68deb07e62d4a1d3cef5074d1ad644686b512522842380c039006e000a0d2c70103491a6e1fb8e4c87f72d3c34d840107f62d6a34dcb6507fa38420cec80703390fbe34d83ef20822d820cecb651c460fdc70d419b833a066a474c621074d11ce6cb8ef51605108e2398a328337294c53f850d0335067667d819d03350fbe81883ef16b50b268158e20858f0b1c164804f1ce50cce0288423005e045a182ce871f0107a67e98641054640443478305066607a40f988e8969f388c5b083ff1c1922164428b2c8f3f1e7c3264b098c8a2b22188c931027a29ba05acdd7016a2c220a9c31102a63a3a57fc13d068d1fbe3f78fa4915b061c1dc88ad0fdf075400947139d6e1c4c3f74ab192be18924f3c1c70b0924ae45a8aa5101523ee1f98b648ab7335c55e855b030d062e47f818b12550ec647d817f1562279a137c26f07611c3631c870c92bf18744af4aef86622bfa4d9c27113650c263478308942701cc50946e989321ba2180c4b5023109b613685da824b0c0409245c3855a170a493c2a315dd21a612f886885130fdc144426981962d3a003c171000d068e13481a2864f321c193486b8b9221aa47dc8fb0316249a3eec08f0fb92c6e71f8e4507e62e424afc62312be4062258c6251b5612c47b1489f8c46126c24c889f05951256038849494970cfc10749ef93de083c499422f9aea35cc5ea8d6d1ade08bc6674941949625024c5cb591ad604c4645495f8a420c7c15f48bf8c5613d4160486b8aae1602380c86b0e022dc41fd8b7c900f37345b083f91c2d19ae318866a8b7f1ab44ca447189de02a2008c8bf0b720044314895f0c8a11c42ac8ee11dfe0efc47c862516ee16ea2bec6290afa28da238c95f0c8a004431488bf0b7215642388ac51dc2201c5bb81b703a22c6c156862501f23c6c1aa898b0b7d2c6e2ac862916352ea680d8f1a8b7f16fc3b5864f0f821c8478e810d137d2e9e32484ca974b015c54c4ba3815a0a624c5c6350c66262a5d0cfff0faa17ec20f42d384160b4c10245bf92e616fc4d04a5f8b723b824afc0110b7215644038ee114be0ee44af85bf173725342f389f692bf00442dc8559100e22fc7708a5f1dfe2ddc5cd83b912bd2e7e2f3897a94bf2e7c52f8a430b7e27f252fca5f0b7e287c00885b91dc20ea48048a0294bf2e7c00885b91dc20ea4545900914bd2e7e00885b91dc2191c0f5859d8b3a1d948004b1b838a2cbc58d839b0552022a0e2c1d3038a00ca5cec34d05d9156e2ad855d0e9d2e6e2ab83bf15d52e6627a846d0322154256fc3f907ea2b7a5a0c1851b3128de25686248a0b141475b498b946e2d044c543df9d721f2c3a387c10e560cfc1ef8de11e712e5e7f9801294d733343ef4941928229aa5caca6720520392474c8e905e52e3631584970c492bae31585bb161124660848918936b0d5c05c435386a602e2474c2a305aa3d0c07682c88e9f044c5c6467799fe04bc5b042f988720be421f4515853a06dc79040118c9200442e08677121218c428a874e913b) (ReplayFast.packedGroup 6 0xc3e5138a5713c228145a0892081170c3c030808b079628e431a891713063aac4df430f811601840e7859707960ea432887c10e421db474a830e87970a9c2cb430f931a270c7bd891c81470c3c19f80a2877b124c7dc408b80c2165c1d481cf0ca21f043b6808a85df125c27882ef17190dd634884f51a3e15420e1c2ab0bfd063e6c28c88803f1924266801f03860bfc40c8597076e18a427a82c10d22198c3be8559031e27d45258375005a0da4644418f85fe0d3c0c7437585fe27d410141c385fe20642cb801f077e3f0c1db88f90c5213d416086910cc61df42ac8b8d0c8a27d40e183751cca0da414b8aa70bd6212c05c4375839e15642cb83bf1f860edc47c8b8d1032191417f8afd00c20e0c19d834d10e200b40a480e509f6181408a80bf1271007e3488597003e0a4417f833504aa1a841c6401f8c5215642cb88191d260dd41de834f0f86007a1decca505fe27d4438828f04050dd616081bf15d90d5e1a7864507950d160308310865f16fc4c14311973e250a183c10f1f56224432542fb87523aa2177cadd172508de084893e83870de4101418f923e1a2c11b8c9d0bf6063c1c182970f59063e0c781c2858f106481b84f3013e114c236818884db0cc410e826c854f23b4026826484f709ec4a942a5946a179c4b142a3883240dc2298a7b044b11843ef408b8116077c25541c9948628e41eb89fc803f165c2ac8ca51d2607242fe801f044a2dc20eec40703b909ee470895b12922d044a64279937a271c4e189cd1ca226da0eec5e91939073e2dc8ac483933ffc64e8225016e3f8a0e1cfc3022106be29d856106ae0afa090c55f07b1044e047842f0bba04462fe85fb0171022e51185e712a9019e27a8ea480c728cc4b0406180c2191c15182fb03d618b444e406180c6018403383071d060cbc163406380c20c1c0338e8303860a9413d8e3b00c606ba033c06701161322033c1af09f2022c030864105460c1c3168f9700ce0444089849080cf01840d784f901163e5c0e48ad107d207a4033864105460c1c36b862d1d8233f41de889f0cbe06dc0e181cf0752189432d8a6b0aa616e40f982ef1bce30741ac80b704fe12242ee840716ae048457185770f3a1e4c3cc819b054e3adc48e893909862492090c529032a0ec40ee8872811706bc0e481e900c20c1c36b84c506ea022c5ab812115c6040458083af09561dcc379894702fa2fec5fa4121921e2b8a045c0670392018418381af0dae1a3427b862d0cc6022c320865b15a20fa40f482a319fa073c0f982f305de17ac6f3819101262f6c5ab406784f2132413c8061060e0a8c0d7862d09f23e5c0908061035e09e427c8f97060e1b5c0748e970b7211cc15180f3039207a4320862d19fa0ef444f81b703e63bbc1d4862505e6154c2f58fdd068a1744571831100ce15dc3ce875b0de2108453c846f080a100c1ca844f081a1a8c3b186c30bca1a5a53cc43f01021a8e153894702fa2fec54d4345960617744c78526862306541d889c915060c4452d83d71a5509e60d78061060e0a8c07984c50d46158436b80e908e619040e4862d04f233f41a283ee84f3018418386d70386073c13c83ee91f713141e3461d8ac239da2c2c21d167d01860e48060877b13e430e41d19c3623ec70841b5877a1612030c061036a074449e41b5836a018449e41b5836a06ba52cc1a501d106be0e486c9039206ba163c64105460b1c17981f30cb61a342644a4b90e202dc5db49f583ca079c43849418c3e15941e284b8924f19147a182f0923f2e841cc87d4921f24c44e48a411f1629ba3a7d00d203d1d2630c866f0bb1007e010801f0bfa17ec1128b6e80c3072403045e191da012413244b18c92173a030c061158201840e88649035e06d62ad84ca835f18b415181d105f633f45e88559096219147e181e91f2a06d41db874f035e2eda161cdab058508de20f82370bc1087e1d583af121d06d667e8111022619cc1518e8303d2125c3a4874f03ca06d410f835919111bd60f3835884cf19cc13380328d5b179446d41218226044435640f38c8a0d5c0f382ee80c30a8c17d806101e6191c0f5855f0de903ce03082fb01e638ec74181c3123d03ce0f480f300222b8c4a38121124e2a1a090c17d0242083c2e2814e924f2724525893083632f6410540f385460bec0d8832f01e63a0a0d8c64505f6018400882a30c921b244a384f9124e2504165861d036e0ea42e786510f8212b43cd81b10aa615dc188814d1a99250603086c909f20a8c17d862d0226044435684b71e65249e0a084cc8fef18d43198a588d5b1914248c6730c4a1bd40f285ba823f1fdc5ee40f38c8a315c1aa8ba880c31ab400882fb0d9219443e0876d00c20cbc71d8927020203cc0778fdd023d018635680110ca21f043b686c905f6251c1ba849109ee01840e78cfd0202047e08f8a7886eb0a8c316845f08320b2c0e189410c3e18647ee8c910bd60dd476f46ad85460bec31686450d5a07ac44e46ad85f61ab400886490d92251c32887c113ea124435184f700c2073c67e80510092173c2218207041611fc54e49f58d9219244fa46ad865e17c462b8147124d0186364876d0efe1ab45208a6f06220182356c77f0eda17945fd895512b201863de86ad080e0ea40304bfd9e1610e2535c49d14d52fee0be85e5027a25621bac375042d))) (q (q (ReplayFast.packedGroup 6 0x167632385c903d6167477045578c82171c25f904f0aae189c0f590010d9e0e5c0e245258f663b7c37a8fc8864b0aa429283248e23159448385848bf3023c06e45b7a02a120a231c55f0bf202e423185b6874307841d0462f9af6151455145a58c8219d47e9863f0c4e17842d2869109ee1dcc33145a58c4e1a4427b86630c7e178409287cf0cc2190433a84c500c22b4441285a50a5e2064317801d0172075c3884225815a105411281b2913b002c4fa8eef0405224620c84f3192213a430d861f0c46406c57a82f090f707841f447638d9e00ca092c2a906920cb4092414989e20bbc3b182d1029200744a0440fa04a103c439cf431d752166278885905dd1b6e0f086e88cdb1b6c33647878f6621cc17642ab85561e1a439cedf13e921b66c98c8890b3187c7e4884ba0362e4a412c0ad082a11fc3ef48199e8614bc317881901711dce196828f06d207dc02b88708b4b1dcc2d24819869a2c9a3e7c61f13ea1f1632086270d57187c31186aa8f67406c3b147ad8992125c03086fd1fba0e4480d83e28dfb2b5c74c86fd01aa39b23b9c53b1921104624b877319223f743108ccd203639b417884111d7d16be32086270b960d0c32e81eb0abe16bc35586231d9211ac3b28061099231a40f084b88f430aa4557479d80963c2a351c6450d451e6653d8f5a8ec713c43b1442394fa108c50e478b866216123c3c1c10f891df627c8bfd17551dce6489037010e33342424763892e2e4a282c62b045214123add01b1fb917861a785711712178405c471b83d62c72388c1e704051c1602781d687b30aa41ec46d78122004a0d7c645035d1b0e2218441082a20921d3c01b00560f1c7994047876a011c20b83a68d5b16ec315803315960ed402384171dea23a2209c4f71e4a104c05c46a386aa0f52350c07d0f4119d601682ab03ca38da316c39103a118160eb81a90e21169620c85a482eb173c5d9417182e205d465f417182da05c468045ff819e031c5b04575808e176c111803289c32fbc2ca8c12892b09942ba809110dd104624b8b051d31100e2f2894286ff106404f8aef0c3e138210bc21d06fe085c57c41a7855e10420a9c061034e100c13d849513da0aa4008827b0d9201140a98aae892b09ec0d380110bfe24c424a86350c9a1f043908f87139112560d3827b14b50ede3448645022219f47ef85231369069e03083b7034e09ec30244298c8a17d40f58120834f178c21485ff1222178c201827b13b212543c587cf0f66069a24ac5e3076e004413d878b0f9e21ec51281850c6a397479488590f8223344bf84fb0a0e140c376833d01ca1254579442988520edc2f1827b0c0a09ec48885fd002219d432687c10e4218b233ac607146918b67c3878a88530edc13d84290c0b0f2c36444298bc60edc30280111e4e1f2c3a387c10e561c84201842912d626ac08488b88c0b179400884030c0a0f2c35643b780c2004413d83b70bf915d65578b2b008912a608782bb0aea12a2302cf270f961d1c3e0872111ea23bc4728f391c6a230478e80cb1bbd158e315849715e22ac2201c27b07be1a9c36443df88060f7c13d8a8687bf158c148840300c209ec2fe804507bd100e20186310c0a09ec2f186c912220a440228eab0f151816030830e8bff09ec2fec30f133917862fe83d08b8b0bfc2dfc1eb0bda36147a1456384f61b22208c5670821070e2b181c28a6715945dd451f8dd22e0228dc0ad173109f6139827c8a0b01847c444e195f62be2255c0b70f0d124625c8055172d103607282d1172910162fa886c8807178c51a43df8c621e2c7558930879723b415385e1003a008453383cb0c42052c65843cb813e261c20f43b78bc624441838a2286eb18ac3be4319843a2cdc2fc800a861f178c4bd430b9f9e0c64185851b0132299c1ba42a596660fcc6d1427b9032007a13ccc7b0909054e19d8281153d028e1548a170649022e28f841b0db1007e00f8645011618a47e185970ab20efc1db88f9146d007e0a985970d7e073c00f864d0f921e4c3e387590752028c1878a35143e2a2c7288a7e8147054c2cb86bf039e007c32687cb0e8e1f243c987c70eb21f0439586ed0752018413d8227079609e4152892b014619d419f8f39053a138473080cb04be266441c85331db50a964ef89e913aa1c144ec427b8d7e19343e48793080609ec2f38a2b13b2141448841538d7e01840a98939054a0f2c4d28eab13a10a9615281538b2e1afc0e7801f0c9a1f2c3a387c10e561c841d4806107be0f2c202840d12e626dc0a98908881b25a44d48eab11e5101632687cb0e8e1f043958721080a1034214c9bd12f6054c488440d93561c6c4b64405880a19343e587470f8e1d643e0872b0e421bb42068429139a26840a989348853393c2488429053a028a214c42911e112464b385c511d510364b688ff1d5626b2202c9c3123a3aac4c643df8b2e1afc0e7801f0c9a1f1c3ac87c10dda0ea40308403173612ac202840d12f6254c1ef89bc880b007c03081cf080a0c4424889148957073c030801f0116165c2ac8fc3076e0efc47c86bf1736100c27a83d9006619343df8ea30f8e1d643e086ed081a12ac4bd8a2f07ae1c344888a291ac22b3c27d903c89570c4448a83a90923393c2f388e1085305fc084842902c510364ec84058bce2522201ca250bce255a1ecc1e50821) (ReplayFast.packedGroup 6 0x6c621f85d7049d04fe6ad8bd51ada0d446b94085827e0214364413f899a3a5c09f84c8810b02140d84259833635d20d8c4cd03621322042c085099106c627c81e703ca007c12c8705066606c212cc6410cb6197c36d801f032a09641b48eba84b319040f583e903ce082c14c80db199a067420882398d6a2d8c64a81311ae904fe0f5801f0b9e02140748473027e08b624183ef204a0e447a183e283470a946d0419f88c22c0a06ec43f01ba23020b8c2e519d904fe27c86870c5604fc311849b124e0d5446e413f8d0e22cc19c835516a219a476f85d302e1021604286c903d6173c0f3813f0c56190430f8657001622cc18b8a99028504fe0f5861f03ee079c44e4085810a04fc36441718552406c613413f8c5607ac2e78641055209d45a881f303ee079c0f2801f082204fc0b885d706662eac024877c82e314a427c84210666067c0248ed71e162a5453d83ef1cea05c435a837d1be638847138a0d10d1067e1998529045a06545e08bc6827f173c32084110a52065427c8b510c560aa413a822901c21ab432b80df116604fc2e983170bae0c6c4c5819f1e162f0468786b51ae9067e0ca8421017e00240be83b08013359c6b78d251aea35c46bc869904ba115c004413f827e024c2178a7b0bb904fe09f843f0bba059e2308602827f105473480dd0171021604286c881930d6409f408583d6173c00f83390cae22ca00fc03b0816132c17f80990192004401d8a9702ce067c27a88650b3a007c12c8dc103a608245b282391bba3dac3a686af03460c2c605818d010a1b4443d81d0810b13d43148085070235da0d1c6290346160200fc4f5003d096617f81d30af615fc2e486d0803f18a417f8203003e335c0d1c37300ad067e0cf803a81930bfc01d819f0816032426541678c8a0d3c0c740c989ea21942ce8772813300ec20584cb05fe00ec20581eb0346004426684f510ca0b0432a85e10132079c130825903de03240b34259803e0ee42c3416796ca01646ee835b1bea39d416882591a0635340b681671e32248a130c2ff081607ac26684f510ca07cc37a801e813300ec20584cb03d6079401d82ff033e019c27a81a3002209840e981f3002623e42be82eb013109860c3801e846f015400941a3807607ac17f819f09ea21943b9419f881613320cbc4f71049059e6fa82131f963cac605416596c635d46df8e271c3203140d141358c361aaa04ccb651a0604b464b405d82a61f6201dc2ff007619142f083d1069e15c4074818f0b8a0fac02e81f70a82067202ec2ff007619141a586a7069e2f2c0c7865503ce17142b883eb06ae198433a80e90bc20d6c1c185270ce21c5c1f7819d0c1601740a182f10a16170c028819f06f623641148099046e236a04cc5e312b9017680d8f43026a409201dc2ff00ba0c3434881971af607ac01d834d0c8e19d41a48e9d01320a5c231409985fe1a446bd86470cea07ac10181d7003a013c439405d807602640cb826306920bfc1478aad0b9e00342228dc1040e2d946bb805d047203146ee80751ed609847888f0702ce0594681901b1a990a3e2e7820884c70bfc17285cf001a248a0cbc03b06d60c34348854502d320fc331404b805a00740eb403b861a0bfc04c804b0076191c2df403b85fe0e0c1478691070e065c4a285cf001a35dc06482ff1c0e0a3c1ad803b05da081c6e0901b1d2235341c58ddc819311141f586031c36115c714403b8caa3774131807516ca07bc6d4803b018a05a40648f5302f604c43168c9680970264265862b061a0bfc29f854b0096191c0f58ba50bd9012e186869105fe251404c804b155a0de42e7800d088a381c712817706e222fc064437185da081c1b4c6c51e8503265b280591c46032432a81ef1bba36a403a8263168e00ec359809d186e386c063cd3307f5012e186869105fe251404c835b070a0cb42e7800d1c0e37d4104820b1c4a388c5b2825d018e19540258177089601646ee8fcb00ea3b72186c09909990c260088e608133192417f80990b4a1a3c317414981fe2b2a05ec0370f5d02660a4830905fe1324320812510b214a41a6863f0d1e02641488d7b15463a1c7c0871709660fac30180c107de1ad46df8b631c32068c7134099824a0bfc264864110b20534294834d0cea18fc74e8905061a0e3414b836906e21bec207848301320fbc35a8dbf16c6376c6048da7140e098405e838e871b0bfc101430d8c8219d40eb801d0016188471b42259be617fc18641498c82189c31f830905be09d47e981f703e604941a682ff0cea1a3c3878e871af63a7434782ff1d0e0e343308d7b099218fc092864106b61f3c1128483013603040a484830a52103c1f786b506191c3e1848fd303ee07cc1a6868f05fe1c3c41887171af51c3e1a680b9017614b426482ff0c8219d4092835b1d3a0c340cd889108190c2617f886d03ce18fc17f8fd303ee0e0c74386031e6e07cc09283090caa13241ad87870bb63b7c6fd80bb03360c366f98ddb0e1e369a0cfcc8b18fe311c186819e9183263c05c455d8aba279a45cc4f3154520be6a98eb1105d227e3b0824e90e31904346865a90331a344cd45c9822a39d401685c88ee71a444cd86f500c50b0631482c08deb0ee454688bf0bc215642cb85c903a639d436845a5927a169436445c993ea2e74438404b80962e122e3ca711b9d)) (q (ReplayFast.packedGroup 6 0x7a44b9829d010627f40868fb30bca2cf4504894d11720eb211cc9d5067e26da117c559043a165c1368087054d08b60f28225143e08b44db8819141e04944ea822f067608de759873f1cbe3c7c501422f845a26dc18186411336197c192422d840e020c2644211821a1f6c3c74083840e283c108894d121206040848f491d1e282439284970de2308c0b1813901063f744fb4225835603a2108c207141e24240c081091e923a3c50487250de21e4c24b84f112122a8c38989d4840f280c10384c513f9081e0308cd512e50796030897283631db439084a883571a1c4cd41a986ee16ca0c5c3cd0c0202e20b8c9771e3a26ea0b2c64d1e4e05920b7c9d7141628844ba890b137204f440441658c66286a0a8c3ed1659050e30c86211dd23b7a07dc625035603ec597413f96be2d8c2698b0a816f02dc1f883ff1649044e0d4806103ad044627982c7054503fe3ea84ab1ddd03ce740817b1a6610e206ec5a11de90326322852e818f2c540d540bd8bea048205bcd7f07f22c8a04dc40107ea2da2042c68d0e1101b600e8bac80b309c4334405198ce2ca40968cd8809b300c56183f3180100f66018ac307ee301a01ccc8f15aa0fcc6464009807a002426686870685002601e80e9001200e432284cd00b211cc027805104060fbc2a08340807300f4004801f032a133423987c509921914074804d097200e403686db045223e43ad82f2809b13e425986828073133434380090f8a189c26486a3003e12e401c804d010a238c04d84350405021645983390486044a01cc4c9001213343e284b9003e065401c806da04a21ca01cc6a30d0e053405f87c50972007c36d822911f203cc4598339044e01b410180dd047e39a42ee81110176021405b803915862d2401f8246807300e40988bd4807300e412381311ac502de59d81311abd021663a8c7f190a000c05e8ad480db08ec1498b7b0222263c2ee405983c2045447c8978807b13342d7801f001213343e2806d0c8213240ca8059007a0e440f08085016e1d8415e8978816f132425a8529099a081c1018657016e120c1f786b51cea3fc205bc8b304921b0a042c6410cea1c14101886d1cea3fd479d40598c821ecc27882ed1f920bcc18f8b511d7e139a01ec059003e065400484cd0f8a01b43208675099214a406486db045200cc47c8d9305e6406c6588de706b202dc13f84890079016600f8009099a1f140368641099201643d98fc916a20bba036c61507d62d4405b835910d90166294801f032a1334320867500121f1426480c90db608a428280330406364c13887990532036c01ec2610d6a059201acd971dea19f2004c1eb003e1334042800901d211cc11681eb099a002474b81f303ee132423980e90c82189c00f86db006a0ccc25783ef0dfa33b44a882df1606189408885d30f7100d626684c91d2e07cc2b581e5007a1eb40a68034807b13e40c54035877612b401988f902e203fa004c1eb006a002426684c90c82120c00f8627007a078419983fb00b21ecc063806d0ec1031e0ca892304160a4c13b813f07621d4c0978b330ae62d6a02cc1950a52096435a83b11c4a383c7f8857301da1d846d3403d832a06c42418143018e032201ac01f001207cc0fb85b9090607ac26686410c4e079c0f28195044a04640f083e9170600f43d98059199a09dc127806d008a045401a8ccd04ee07845c1811909e21ecc24b848307de065427582d106b217540b785a30a8e09ac0a88901052a0cfc4ea41519ade2c845ea8613089201c45c8406d81de03c4496852480b304642788497032a089c36c821109ce3fc42c88049049e08bc2ea8f2d1202151c33385a2807b120c1f785290d6a0f2c5b18d751c1e388470c8ff11be6054402c80c5007a01b422482e51a961abc702807304d108962648195099a189c11283e905c63aea112c195019206c63d98eba81930654241852904c208e2004c4cd00121324320865b0cbe19740f3801f0db6032419984af0362169c73a82250ec20af4178835904221612112c1e704161f742a08b310b6e08f42ee41b18db61334320865b0cba189c2218049022a2a5447c80ed01e232c41ac8ede819307ac266800909921b6c1f4801f032a190432d865f0cba189c0f381e5036214a412c83b11202050c0ce822503de072c2dd801311f210cc215862504a22a8460e85d3019108960f583e9033a06540f284cd099206c429482590c82196c32f81e704161f742a08b31044a16ec2568b58844b0fa40ce8901076214a40ca84c90452038447c843304a62a8460e80c98192203c05f813111fa16f45b24143832a050a0d8c4cd0c8210420a1c529047100260f584cd0c82079c00f81f703e6002408c81e109f20fa419982250b4e39d40a1804911f206c20a1ce75032a095412784410eaa0cc416885d502862e4c2d18ff10d6a06545e389f31c25089600f81f703e6002419981e1023213e4266864103ce110c024811511f203b40d8ca5105e1002626481f303ca13e4004818b8dae08da004c1eb03ee07cc36d83e909f2007c0ca8421099a190431381e703ca0eec2dd803311f2037c3128657008a104445980c90a5203fc17281b10da610ac12780bf1316174c0c58008836314a40ca81b10486262c13086b51be635d41ae822484c314a40ca8d0f106a2404130894b11ee2462130c2c916c5) (ReplayFast.packedGroup 6 0x26644c6860711d6020421088391076193c46487c10f961dfc3a383610676097434084fb0a4226542498e5309ae1dd42278395027a04ec45989670662250c14186c6819f23ac0c2898d09163ca44ca84fb13090206210883910761994344868b133225b404080110ca21f043e487cb0dda1e4c3a388eb030a3adc4bf853706ca13ec0bb825d0896033c36686cb1e821cd43c486bb068e041c27e89851329041e0c2851d1d9e04f40838a9b046a0222040c68913061a2c4b689990cba19944758081131a397421687c907521e4c52787e0810325b44758185107220ec4ca80110ca225fc3e087c90f961bb43b687930e8e0cbc3f08eb706ca0ea4237844b019e140412e84430d9a020439a8aff02bd03de0c2897f0ca20cec3d587c881bf012454940d98c661e7c2cd40c3806200840eb40a1867e0c22021c521159209fc15f40198232045c0278e82800f08946af80d9000e36f42a58192800f001c1128d5f01b215140c94007800e08946af8b3b00323c645c28c75003a04b47a18ce880332aac06c82250032357a01bc4010105001e0218db7000e33a459d812d18ea12dc11e40078142010c6db8be908de08946af80d9155639d47a1901b18ea00a406f8d3102ae03dc5a980370236133429f8dbf000e36ec0618dc3031a0ba43228db50cce24320c6cdd11b09046e7a1802f003a194c43686cf0b5215e447d403781422cec07b846f16a608946af8be91e8600a412380d91b8200dc6dd80c316fa16c450c4037884a00da07bce7518ea2fa480d8d3102ae3d0c06f80431b6e0dbc7408dbf000e36ea061c27308ce37ea050c0431b6e0824101857f00a62cec050806117d208946af80d915560e4463a812d19d2030c6dc8449006e10842128239078900de01b87d10a62064a061c39701ee054412a40a188de2aac1048b3b16a6080c1cb8769095a12dc63a812d19d203dc12a4043846e2fa42138043075211bc116818d014201fc6dd843d07260ecc03084a30052006c415811b021a31d2050cb3b084e030c1128d5f048e37fc050418d96762fa43a5818c845b2cec6d88be9045a109c35e875f0ece1a5c23c822b1b8636b42ea84471b7509562cf83e8848f11342258dc3097636fa112c179044908f60308118831b1adc0c640f781ee3d0a11cc3991b7508966af82251675036606c8082845b1acc0c640d9845a02b406c87651b6d036606c8dbd046f0ff459d422d96a6036659d80d91abe08961f381311cea31d210bc1cd04f50836017902514ce107a0fec1cd158a15640fe42078e4612144f541fd839a335c2e684ca83d33dec38f8ea70e521ef43d1831483cb13e400941b3841a1ec426d41b1889611447244167896e3b1a0a8c4ad078d02fe0a880bf07f20fd459440bf9b161004592407980c201e400f407d8d2219841b5855080f3059c0308125003600a408a80791f4204940b3834d069e01f203cc07900f60d3c17f86e1017e203203ec0b100fe01f46d981b282cf0bfc030801f00fa00a403f8f431dbe177a094c5cf001a325a092c2a913f6018400f4099865a0aa44fd864301320bfc4b88061105a088c3e9834903620e0c3838129024a0f7c0b38c9d0bb2075c76f801d1e85059e17f838314f6064a092c34905fe06c41c187d30e0e04a409280628253026417f832d055227ec3218971105a08843e981670bb2186409482e10ce2214c06887de82cf059c53d87de836304943e98aed069206c40f2806303d2226455381f703de2b1449e41e58fa604940d8832d055227ec321809912e2362464e893c836306c414b809905fe0cb415489fb0c8625c441682210fa62bb400881e51b12184455684690a52137c3ef89ff07be07bc0fe8dc1033a2d947148e1b129e302a0f2c01105fe2bb41a48e2503fa07dc0a982ed03d222620d8c2ff03623d7c0f241e981320bfc19682a913f6190c4b884f3025204420f2c4fb052e026417f832d055227ec3218971105a08843e98349024a0e1c32e81290bb2059c3ef83df00c504a630f861909ca0b8204cc2a913f601841a4812901322a9a094c1290d22197419682a913f6190c576889909c6212a0d8c1ef152d04a61a4832d05fe2bb41c282a913f62ab420d88990251042e13584591eaa199c2f74083921207940418a1d0216054c4fb85e30bce28540e6894c8217020c50e810b13fa0c1c04180111439042e0858a150772297c0418a1d021628541dc8597036e042455b410b810628742b480e90022287c79387bf1cbe042c50781b10cd63b342f484fb132228242868a028363020c2b480e9143a287c0088f270f8206c44fe85e5129a0cec1ba87a10471042e041856901d2287450f80111e4e1efc72f85e5129a18c4085833b0f423aac4db410b810628743358ecd0bd213ec27f89911411020e0f48a0f021627540418225046e287a085c207021613e4551822d16ad042e1038225143e07a4507822d13fa24240c0810b105e282410b88b916ad085e48489fd03d2283c041822d142a275410b89731d6606c43a0421783d2283c484818113fa089450f810b105e2824103822d16ae0bf4619821708bd07a611e81e913a908f6484868d010608b4313823d16ae2e2c05489b7051a25ca11ec22d142a13dc2474207845a2c320f4c207024a26da041c33b010626dc1168a150f422cd2041c22d142a089450f833f13aa)))) (q (q (ReplayFast.packedGroup 6 0x163c60a85d50ff102ce03b807118222fb2052c06110750286030806f003d027655c811a81372174433804310bd017600d879480a31d3c02840579d02399c21e403f94ba270419f89dc800f0cd432f81950cc202a45b98023098a001a011c3a107c9001e0118007066a06541b68b7302ee1c5c73b4023800e008c23e833516e60cc439c803f047e0f242ef80e90b9e15940d281cb078900fe011865f066a065402186610152089c0bc8153126e268c53a8e7b03063d22011c33516e60db40038903032a05dc01f823f048639dc0a98a890046065473b805c807f001c19a836d16e6162430185dd0486065401f854b1ced00fe003833506da2dcc2c486030bba08fc229855900b9001e32f833516e6065419886610152001c3dd819303fa3f8c0218224800f02840818419016600fc003807f066a0db45b980570136027202bc33506620d64617814300ad027619a865f0206030433080a90db618ac1058205059e18942eb824f0d3e027204dc65f066a0db45b98603018214bc33080a90db60cc41ac81950a6206dc11f81cb001623e42a98f1b1cea37ec2b08c3d01760ea4041800d066a0cc432f866101521a6c09185c70136199c0a7824d014a192c49b8109134d02963e087bf0f3615dc46180a513960ef44cf40c1866a0db45b9861900ae030411f800a8207197c19a8b73032a0cc433080a9020614fc20640c184160b6c10240b3814200fc00383350cbe06545b986610152010c07481030c8a197c19a836d032a0cc405980c082073f8c20f81e11879030632f866101521b6c19a8195008601fc1b68b73066218ac0a68121018200740c685610206067415684b705aa05220c6c65f1f8d028601f807f0cbe0cd41b68b73032a0cc430d84970932126c1d280a101660304090c6c1108d030603f8717113d02ce2ea853f0165028630f833506da0654005821b048616ec1dd854b1ce10276081808280af08ec2a7403f800e157c0f58ec8800f001c01f81eb0b9d00fe2ea85cf007b191c0904007800e01fc19a836d16e600f438b824e807b0cd41b68b73185e1b0410081f705d9001e03f83350cbe0db45b981950662198405482271cfe091411f81c1039616ec2c881ff0a9607cc0db85b90182001c50180e906b2361402b82ed0c8e176c73a85e9041a1064050400787de00f402984b707320f1441a8421007e022435e86b90d663c4c0f98007034237545a4809d1bb105de19a8efc814b020c04d869b0b8e05dc22c826b0cce063446280a484ab1914198835506462b3413c867e84970184116405984e6016200cc0ef00320b42123c061130108f61258ed684730044326423786060184004418b8ab2160205bc0b7031502667e1809882a30e6c0a842358ace0f6207dcabd01f508b604089a2800b17dc00242258e6624da10bc559128106b62af81ac841315743f741ed88c2146a0f4c40707ba1c7a08dc109184503fe2e68b770606190431485591f861c745628ee10236155c4fa80ff07321d8a0eec55902dd075e0088650832707340fe827a83130d4c3d040d185220cd41a482ff070a0e0c418869101a2064a04cc099045d05060aa82d51251040e0ca8b730a96040a07dc4f91159010e3448521156603ec181804301f6148479a8141098a317c0c48af10fca158405c88191d2e0f0406a86270c7a2a6433a895f05e627e40f9805481f72c240218f350282317c29086450f86005457884cb0c56125c07286d914ce2e3407d82cd16cd07562708c1e831b146428b83d308b2391a0c4c52109de116c23082f4828314840a040438a42010c0a0c689159a0b44072823c8087191402185630995010e32280430a961f0c58485210d122b340c68c5f09de189c262847315e217ec0a086c10e2e257c0c486250baa127c46781d515a6357452c41d58cb238dc0f982cb049e0ce20e3c4ef119d06362908bca8317363c6c383f3165905c6618816282df335c13d41658842054a0abc49709ce299c5aa8a92827718f4265411b9c96160a083c107067102860b781650f821efc3908e5f02e231bc4e980a11361045e09e81e8820f0d4c5a5409b94a6026c71583f916d9033e2718e5a817b073411740998ab2027c0e381d5056210740194081931a01944c18e5d0f821db40ef8ec480cb01941888081133a019410b4081861e019603286db0179019604c899900ca267433d898d019e265400883bb0102192c4d087c10efe041c0488402820f20f45d58e71080e1204729818b0a1a2692040c065133a15540678995013226644c684930cf6004404040bd80ca26740678995013226644c684930cf6004405e89a10aaa02064b983d70c961f043df87b71d4640f438684fb134a2f2c040896c817b20f4032899d11f202644cc867b019e26542af8aeb03da191c4c68011017a192c4d284c30f7d0266032899d019e265400886510f821f243bf8793131a14c44758cdb1e7a06144b3809912d901961dc8a5f020e2664328898d0f921e4c1dc8065132a23ac0c08cda820f0ee403289950b2e297c47584f90c56041c4c6867b0d223f5c249864d0cc6259c3e083c9027a1dfc68e410792da02044d2867b131a0ee432687bf1cbe1f043bf8065132a14342498c6f03ba1352067c49711d613e4315840306fe32444b384fb019e14847448714819f004433c8998810323ac0bf8645019e) (q (ReplayFast.packedGroup 6 0x2804095861905ee07e47008e3106ba3652095c0ad0c4a17643a486028243027403980771a8e2e1419080270319047e03782230066088427c87210572040425c8097020618ac039807700e2047c6028bc90baa175c20a876506360c8407a8c0d0c4a02e460188b317fe2ef41428c090cce12f42f888a0823f01bc11180330e420ae408081030c56047c28f8a130bae31f208fc06f044600cc1108721010a040c315807700e20c8407a8011023e189417b85d703f2306a08fc0850c9200443228647037a0b6c26688cb010a192403881970c06173c0ea411b813613e439082b9020212e406f811b0e420ae408084f9097201bc0c3809700ea01c4109889917721c8415c812d157d046e037807300ee01d42178d390bbe2e143398d6501ea33c40978b4c8207188c14d82b902021ba4114886e81bf027404d87cb0e8e1c84037821d01be14cc24a837f09f2027410e807700ea06dc15d82b702020a6c6588aaf06760d841af828108760f8444c84b9085e04ac67840df8e42026c04280bb06621efc72f806f01be0d9c0a981b716aa0adc14d8cb1155e051c19d811f098e19bc2f4866b029d037e04280df036e054a06fc721013602ec3bf82b70c1e0484060c07300ee136c45240bb845e06dc15d82b702020a6c07d809981320a1a04dc88900c201cc3768071013620ea054c15301090276042809d03ad028603b807100ea306c2ea8bf8813b218c3e0872b010a1924092884f0a56092a04dcb6b101502160508863010a026c04e80611025027604d880b010a234405082b3013a207c0c2819502120c0c039807117aa349406f8c5c813b026c04288d1098a040c40b409b80c220ec405817f013601cc038810902b61bbc3788e9f0e8a0aec45a82331951026e46885e5103222f2042c8d100ee026c04280610d0e02a404e87ff10061f9c3fd8e550f0a1cc429582550fd5027604d88a9014202a40398071013a217c42d84fd092606047ec409d810a02a4468807300ee01c405d809d111d02ee0398077154a061437586f11d4e1d1466484d881532344262807300ee02a43758ea70e520304468808500c2026c41b852b109a0cc418185f08153018404d807300e202ec05487ff106e2dac44140bb814201cc03887ed10522dac42b40a980e601c40af80610fce02ec3fa4085810a20440508867013622bc039807700e2228404ec4930235021604e809b00e601dc04288a301521bac75386b1111d02a604e80850152028442f807300e2057a042c8d10e3a02a404d80a1010a21744528149066e0cc441b87571099052604d88d1179a0522042c0a9013a02140c985e31125064e050819300e601dc2498071023705fc2b7408591a202840398077023621545e68331010a216c39787830d61046e039807102361e14379815e823701cc03b86b1113503063de888881530274401809b0ffe03043c180a8818301cc03b86b10ff502a6468868d01361ffc313807300ee1cbc0d0833105522e2c5e684f50fe20a1c3fa84a51009027604d80a100e601dc04e87ed10221ffc63287850e8e1cc40d082a9155e0cec759409d8142026c039807700e202744578867030a15bc24988a0813b01840398077013a2a943758ea718ca026c454409d8136028403980771052217463287850de6046a04dc0a90136071c04d88d10142018402187e71052266455281850de61bc43cb874506c20cec04e409b8152235c04d88d10c4e010c34380c1035a271a060c8d10d0e18f4060809b0c4e028410684f11716210c55286ed0f1d083646886870c7a026c050820d10860844422420d91a21a1c31381ad866206b45c540c1813602a446888110fd61a1c1988367018106b662b84df1599030605087ed01522044021880311a21a1c31e82110fe9026e054809b0182204403087e70a561cac021880311a21a1c31e878e818302a446881ad041a030426288b68183018402189990182010c0308109133108360d6807300e20834030804313322aec51f420d815201cc038888b041a1cbc3788b6b038d0836054852b038d06b6054809b11a201cc03a8aa50dd61ca42958313067606b40e3c061108106b655286f30f2e02763d48a9081371344050807301361fb4030809d105102a605080a910c5064e2f18860815302a4039807503262a9437587291a3206b443e85e3109e026445e41ad80e601d40548193154a1bac3948d1906fe213a0c9c19306fe02640d6419381521fac0d0872b0e820cfc75940a991a2189c050807300e2064c3f6885f0d1a13bc5c580a9108620a4295872f0de22dac2628856832723440c9833106fe02640e388770bc622c20c9c8d100e601c40c987eb138e1a3427780a91092209c0bf810902b61bbc3b78fc5098a21120c9c07300ea346439786f111a2064c106883b08e222d2106c8d100e601c440588b516d6131444441ad900a178c3f841a1814201cc03a87eb1a321fb2042c8d10142210c42a885f0a56021441441938d1a22d20afc17f02bd06367018d7106ba37ba0bccd591a6a16546a741778b2a2f3a0b0c07300ea084c69b871705aa1cda0a7c8c50bc622020a4c5e310e9050e0d6809e8243178c43e410380e601c43f1816110350306396852a8177043461a40b3919601c403a80b301762f9c5f585d50b162fc2059c8cb016601c403a8bf90baa075205dc0710b1a) (ReplayFast.packedGroup 6 0x20a000c083000201bc53a402796f60112000c925010e042405280270a62078c04480eb02fe1dac3a188c90c9e3aac6b081b704ba1f043df87c9053e0a840b286ed1d461b7402d813702660104034806b02e6056c0a286e30dce3b9c36a80970e6a000409383cf068e144c81e40eb804e14c40f1807913c61dac0db81dc8113009c29881e3124a021c08480790b82075c76587c10f921bb439085e50b6a1b7408281b703760594044817f13c9022609b813300d6058c0ae808902da1b7c35c40a5899601be03780f702fe2492037c07900c2009c2628119010e03ac037865900e71a3423b406f98ba2dcc77e8ad51df21d9441a402780f201840138a6d13ca265449288a7138a06140398a7515d228f408a81b702a6046c037822703ae1f243e58a4d0f261d1c0418f290a6e3abc1b285070a0611d4052411b839e1bdc0c341159e3a1c9c3e581d680e701844ca89c500f22794492875700e503de03c89e4804f009c4ac807913ca29b4492818501ee29d408a8a770336293431c85351a161e442f2833b0eee29bc2ac8b5106061232013c0f714ea0aa418180270e3622646584027822a29dc539863700f2279453689250552066c013411581ee19940398a7481ef04542b58115010619145d381d70f921e4c03c801113ca29b4492806f030a2d0429a853701ee28a427d846f0cbe1a1474d85d50645045653b8079124a29b40eb87c90f2627940c28d111499043641f83888217024457540eb82120434489408780c22652016c567005a088c07580870295041e1fb808282070fe404140ed87e6020a074c5d504a102a60f586470abe06a2038ce810862157c30a404b82462b7c05440359d2e01840748a41008601c4344813b009603b44be85cb006a091c1eb856b00c2259402188e7029a04f46a240ed9d2e172c520804300e23a5c02585b901d2072451c8a43092618ec2aa856b137e0a743a88ccb0ef5012e1ad8e971482172c0e4804b01da06e44aa40ed80c2100a025c68902763a5c2e5803501d201846d180c300962d0c73c803916ba0fbc77e8131178d026e0e9809a81d70abc19440df862e101206cc1ff0281032627b83a681030184040407580ea0692060c5230aa102ce340846d0cfd02ae6c68b7e8153329c56d84011955029619e8092814302c4296409d86061314004405180a2055405f840107ea164c56d409b836a09ea000c0010d95025e000869c8127000476d40858a46081a03bc7291d4e04f40d9831480eb19641f74015802a0d02039ca7700e606ac537407394ee01c60308995010601c451e83af1002334c0dc829d12b215ac4e240718ad222ac262823680df25642f28a6e8077018401d4027955e087419d836307b5007e27b8549004e11fc31484810f1a0ee411e8bab03fa062c0f9857b009e2af408a80ef01da01bc2ea801f020d01be2ed869505d9009e314855b058a198a000c08500021f040eb400180c2009c000808500de15ac75c82390c6a2282037c0010e56021411c8635106614ac4244027813601840378027104620ec0dc88bc804f01bc01385e5117901be0008721010a15640b781b700c2395c41d402780021c840428e571025000600080a4801f0ee42cb400180021cac295884e8003026c3bf872100e601dc06f8001004e01bc0db82bb056e04043078a67001e179c26d8874801f01cc03b800e80df000405440278002037c042809b00de09ec01385e50bc62052037c3a90e4206dc15b829b00de009c57b8085002215fc03b80710142306c6058e8101d602cc16d857c80df021439082b70c1a1e6c0088576804f20842f388788003037c04282b3013601c403a8001004e0eec1dc860502261a7c0088bf903fe2fca013c09b0e4200040db82bb02021ba415b860f00de13e406f84b914ce126c0e280268003026c27c80df0e4200041dd859718b2024c20c80278efe01cc03b8026812713e439083bb18b21dfc039807717560124533802781821794007c4db1039000604d80df0002105c1da877c800301bc390809b010a040c27c80df0e5614ac3bf879b00e601dc038811b0c1a183c05582230b7600040c380130752004404b800f00060ad42bb8be3178622942ea832109ba2f940858be0801f13e403780ab0446004c2dd807300ee009c2178c4f056a34ba000c06f020602ac11180330b7601cc03b80ef01da3f7406c8f191e16024c7bc80ad000234b46d78a60800303b4077862b001e000403985d50bae03c432380c9073e232c04e81790242047c6ab8cc71aa22c6425e8288813b027403982db05ce34946a0835d1a7904860398cbb160e04bc690411f8b2a2c3c695812f198503660378223006603bc315807300e2284c5e485d50bae2f4c57580f111960b6c1cf8177178902ae306806f023e0484055821301de0364019412180de01cc03b80751a72177c0778672815701bc20a80d9006603bc049832b0156058208fc60d09f201bc08f8121085e0364009412180ee01d46cf82b51901047e038807517be0ad400140d9810a0044037802d034e159c0e1857503b2232c2f480d88237026c037811b046a16ea08dc09b0e42021415c8101030e01bc08184f901be18ac324807300ee12e408d811f085e009c0088a010b9e3552013c06f044600cc2178121044218ac04e808500ee0c6c5c2832101ea22cc01280270022))) (q (q (ReplayFast.packedGroup 6 0x38dc220844308b600f405485d50402227a02ecba700c21b6c02e82ab006501765d380610db6126c097404b970e24ca023c079000a27ba01cc039174e01741da83bb146201640a8812e80732e9c27c80f3146201741dd83b511f2197c02c80830c9212dc0a885cf099a153401c80eb0a7a012c34f82530556011c2eb812300a1012e2e3804b017e004427281b102820144098889905b22e3c59c8b45162e033408e405d80b2197c5d3805d09f2020c3248fef01d605d202ec2ab1462197c03c86490852157c3498ba709f2018407584430db6042a02cc7b5174d015624b800080a700145d3806113923ef4032404582a61f3400289c88077021c4c3809f074a0cc404f821d01c500162f18004806b028c0974005806a00142b4887f0076276201ac035010200140a9851503ad00d601a8005137900d6008800500b21e8419d820f1221009e27c8f3300250016002805903960aac041801103ae1f0404081b70ffa0ebc1d485b502021c8478e8027137e21440f24027810600440eb87c1010200140db87fd075e0ea42da81010f961d1c02c8227055215ac092837f19621e84000833b1cb603844ed8a4706c20d7c1848ed30a22032c4438072800b020c04082b3002201642b4864900f2014c27c803513260cc4154856b06fe08743d08265004e011407b878b16ea0cec047800505021a4c2b080710b9e1afc02586a90429011e01986730b7602d4023403580f2020415980110ad2192401a80a7015e02c46ce805d03223f6c2e78154806b01e401a86490ad2020415980530db6015400e849b025e173c15680590556133403a80010832022c3d38093011217ac5bd81e705a60bda03ac1d70f821c840408e8f1e3a1efc084856d00ea247202ac0810566014c36d80590556075c3e08721006602441dd80a51d1e040402a40a580f200d604081d70f961d1c3e086ed002210844d688f1021205fc10780350b69014e04082b303be02040eb87c10b6a06dc3908e8f084201640528917137e014c06889da814b225c04040938c3219140884089803a106424e861d011e104a02cc07900b10216272800080fb039400040758c6a0ef2039c50f04be024a02cc0610ad2075c3e087210bc6100c0be8ae302120aec029c1d70f961d1c3e086ed0022083c0bf8035806a0d92026c3ab0105010e0bf810902e100e6041819d01d6133201ac35d0e1500c67078e0b09a6350a00ac0830062005403a868d0181005601c84c5002a0dbc01883c100a6020a00ac4c50062005402680430cb200d4030811901062b9c41a404380c2131401880390a72020c0218baf0871010e08c836f0085013601c803101061314026836f00a7173403081190085013601c8031010612fc6cb80748087077c02540399606010c310863d057e00e40188083098a1a344cd8075078213dc2e88126808718f415f868d0062131400a804300c20134181899b0cea0f04036901709ee04ac2a882df1366080a026c031010618f415f8b0300ea00e631e80dd18b63a5c16680a480631314030811900e614ec31e854b1606005432c82bf007200c42b280591d7500e61a786fe806314ec31e8b0300c20054262865901ba00c42e687e5057e020c021880700721fa446c8053003a12840268055035e0352026c79d009a08ac6e98eef063a0452029cf0b009a08ac1188dd30226068a018c63d0a760afc2628015008639a401880431cd200546e5853b0fca13142e683c1078e006c30e40318c7a00c4015802f00420e6c1ce85cd0782041413340358b9611ca00ac015039a1314030801500a6152c2a1868d012e0464021853b00fa2c0c2308083011201cc32c8085090e036c5898035159a0534073821f178e00e40988b5a810b014c262808481130f04042c0c9035d01f623d847280a71a340608015098a020c3468053012e090427b807d078201d203ec0830086247c03a4053802a010c31e84c5018e020c03e80750782014c036873a80fb073400a40598c7a048200ac0850526021400a85391606131427b85450a860164235807d0b9a022203ec63d057e018408c80831d2e0b5402840598cc22f5c02c4015817218f434680b10a4602cc00a88cf0aa201f45b940b98106131402c801b00560f9405c83c3090e01d205cc1fd0191016602c80b8811313141e080750105021631e8089049e05140428b110d42022431e824f028a02144da82be810b010c0424035898a00d44ed4145898a02243468819018205141e084810bf2086455a414581121314041824f00ea14ec2a58061160618f42e981210606005a044c083011214e4581854309ee13d440c83c100ea11cc2d085aa8113022426288190d1a035404183c100ea03061a1847281131a84047808903221a3403986590406079c0d780c10171035629d80d5033e121a09bc043000102a641f80a8826b20fc21b40c7907e031a099c83f026904be41f8a00825b20fc565412b907e0b0a093c83f05f102d641f80b4824720fc63e4121907e2a6208fc83f0be5046e41f8bf6822b20fc2844105907e2b82071c83f01c503c641f80f081ef20fc5c540eb907e1e32052c83f0745028e41f8dd6812f20fc21a4089907e3a2a043c83f0c4901be4c987a1043a062430b8bb480cf0784033402381060fec0e8845d0045007e00f83ee80d72d3c5d8406983d6191c051405b875e) (ReplayFast.packedGroup 6 0x4ec031806900c208b402080c7022e0082016c06900c60184116802d005e008409e8040805f156404f83310176101c253871f1d4e02ca016c045092601a42ac806300c208b4016809f03d202ea016c021008a124c0348061045a010403b8061045a008414e804500c601a415c8101008e00fc0388996804f02d4011c13f020e007e70c8d4509a6385200ec01d0206020c5b0401d80962d92007c0b91919002e1548cb1001e099400e80ef009e002a00ec00f087609940fd800f087608741988b7504ca25bc00e8ebb01ae0c640f78fc8803b003c13282a9196203d40e5800a801f02f4048801d001e0aa4658800b01ea1b9475d400b855232c410e833116ea25bc33981430016033c01a401d855232c410e833116ea25bc077801f009200cc339802d0016191c01d400f855232c43d0821d12de0b5c00780ef017e012409680930285003e1548cb1043a0cc45ba896f00de0074017808f001e025405680c0801f25bc037802f055232c407e801d025e023c3d0813906760cc405e807509f213dc028802709ae1e043c1876f0fae19b401180610072003c762407592de04bc19d81690d2600342e7854d028101be10e833100de00b4299892e80df0aa465888d50f420b5c01d861f0ce602341a9807500de025c04281bf099d0246048806880cf38345b080ed1c2d011e07d804709ea019c10483bf019621bc04c40cb89ea2194021822d0082008402e8053826e014c3ae40c78ab200ec56c822e8183298c48140b5816a387a05fce8d01de235203bc0770e3d02e664780ed15a902de0838ad4802302dc0ef400f8022043c00740b7898a018402940b59c42134c6a440b3807e3954022408b81160212025c1071c45009e025802709fa00e2041c3f5010502a61fe8082814b0f5c041400189ce0002051c4e90001026e2768000812f106c000409389c60002047c1470001022e2788000803f0cc4388401387722a340418abd03a607fc00f8012811319646b74081816e020a03acae5079500160028a8480e700145444071800a108a031c00500c501a600287d880cb001449e405d800a089202cc0050e31014e002818280a3001451d404b800a2952023c00511a501160028a64808700144f84041800a24da01fc00514f900f60028a8e807300145344027800a2a02011c0051491008600289ce802300144d3400f800a24ea003ca45000b2e9c030800503ae1f04390800707722a3400781b703a6009c08082bb00c9003e5d38007001e0012003c0110bce24440108007068900860a981b703ae1f043908109057500467f7808303ae1f04390800700c200440a98311036e0aec08488e0802300145d383b9151a13d443580f30ab2165c0c5809b03fe007c0134005800e01e400280110842075c3e086ed0e420204571802111be04240bf82bb0812058c02086088043001c03c8ae30102075c3e086ed000a010c49840118d92001e008856b000d0046008800783ae1f04390800702a6073403080450bf90046154801106762aba008cba7000e054c0e680111fde13d419881d70f7e397c0e580470cd63b342f484fb043a284459b8217159e2efa003cba700c2020c01081c103961b6c7f7802303fe00e4003865f0a9a00f401f81a5096e014416a8326807f2e9c01084f9007200447f78007007a153432f802301e63a040348439067612dc06c403d974e00840e580610db613e401c8aa9038216ec01e812f01e500f65d38021039a3fbc003854d0a7a1a2432f81cb00c21b6c27c8039155207042dd802303fe07ec04181a50b8e12dc01e805309ca00040978005002201e43fb804b01b2143401f40538d3e03a201ec1ff03e2001400885b10d361fdc025866701b1001e5d3802109f200e455480231fde07ec4598097087e001c2fc8551076e119420c852e807300840e6802303fe2e9c7f780610db6072c0e084f90a9203dc01e825b007100f65d380111fde14ec03c8efd00c21b6c733800503fe020c0db81d70f8e1d643e0872109f21fdc01e85bb11f206bc02580530026055c58d810100020aec286898880a707fc0f88ba703ae1efc00884f900f2001425b842b01b20554272803f05ba130c0004023974e004401081cd1fde13e403c80610c92014c02c8efd01d635dc122802316ca2b1c25b8131025101660298ba7010613e402c80f3033901665d380210396018436d84f9155207042dd812e80a72e9c01081cb039a07cc09980610db619242e780399b3a04ba010cba709f201640eb87c70eb200440418005004200e401ecf33112a2aa417d88ba80732e9c27c80390c92133401e805300ba01c4459823b04921244039843f000e15442328b7a80e710ac2ee40718c92016401085cf007a081202ec64900b200845d385cf099a00e403c827d03da180c1db81af16f61e92025c00500c2012a029c649004201642e78ba7007a01641998649099a008427c8083040a2ecc1458560807b2e9c32484cd09f2008402c808303ce014c01e83330ac205d2029c059096100f601e8ba70072004410588b305b2001c0aa403d974e13e401080f300720164008808300f2001432481f703ea067470d81d1026a3bf448d84b702b204a2010cba700c23674010803d0db623e201ecba70042188c02c84f9007203dc00882290202014a010cba709f236740f5864700ba007401083bb0122)) (q (ReplayFast.packedGroup 5 0x2c01f80490026080c00c83eb00c2001c01b8119007e012c0ef800f003a01b40008f43005e005a009c061000e00dc08c800b007a19d401f804b202e030c02b801183be003a005c227000e01840088007001600fc024801309ee03cc013803700960324210806102323234647805f15aa0074000853b005e1b4c011847f0902325462e8701000611540b587031d76095c6fd402780c200dc08c803f0096016c3f980b88027001c005803f0096004c02d804d1459004e003803f009600dc1e080610232077c646400b800e00dc0094007800e07ac0058ac704de009c1768b1f0075009e00381eb0266009c2af811a804f00f40c74023911a03142198038800f009c00080070ad200f4030867500aa002402c807b003600a4015807f1fda008a013c4c9000e15a4030848309f23e5c0044007800e132400f803d00a22b1477082a90af9001e0308007118e0022003c027007a018433a805500b2002400d80290056029c05780b1112a3fb47ed8035000d0166264806100fa01ec004405580c20284004402780c222ec0044015804e026a002c0150009014e04e800480a303fc002404f90e20012025c99b000901261a18004808f26bc00240459d2e0012021c079067101063438004807f1a34002403d8c82001201dc07906b100d603c8198803301e45d14013806a245a000c06116c200040ed80191d02019c0b3839100260014329857901e100660028061007635cc00081db060200f4262853f003202d4051403d80f200ec0ca8d72800301e4002803b1ae6406c7a180f916f2001432082ad010e00ec6b984c910e214fc2a28001016a3a04033857900d900ee5b081310cee39d46494039800a02042dc8659011222140768d6c806f13140024035800a01e44ed806109921a3440c80351306077c52085e50e7a178c4aa89bf021a288a01ac00509920054523403386060012018cd3302f632340548c92805f152c1824021985a001200fc5cd0009007605b8c8e801b00340184013803a386c01b8e16801b04fc076801e8017172c002c0610009001e052850d0155001603c80050cca0034005805c800b0014006803d03fa001a006c063099a0014265818b00d60ee42cb84f90025001603c800500ca002c030805c800b10a4039802f000a0184003822d0852132c2e7800d09f203cc010803300f201640ca8d8e806701040308052804301e402140058042001c00286f9099a037c08f4005800a01cc0068555008a029431d84cd0d1204dc1aa8fdf159a124c2f484fb0b321de4260402f814a0112016c0550115001e00381370999001e01787250ee200b40038061196608b2017c02d000e) (ReplayFast.packedGroup 3 0x660004022801f0002000c002806100a500160038001000a01ec00d802b00fe029c0588489001205441e3804707ca0052004c0210001001e004800700f600ac03f80b1008e00b41f2800c80130004002804100c2012c00440078002000e00284c88003002c003803f00961b240058007007e012401e806109ee00040b481970086303c30181e707a900060308007006e013c01f804903be0464210801103e607dc64c8c8518da000412f86a50005000656a8031001e007421980008023018400380370232002c01e8675007e012c02480130b5a080c00c80d307d600940084013800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26968 : (runProg 6 (evenMask 217) (s26968,get4 s26968 0) p26968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h68 h76 h78 h79 h84 h91 h100 h107 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26968 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4094 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1014 84),(R (R Z5673 u100 100) u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1837,(R Z6993 u28 28),Z1837,Z1837⟩,⟨Z2869,Z7721,Z2869,Z2869⟩⟩,⟨⟨Z247,Z4551,Z247,Z247⟩,⟨Z1182,Z5852,Z1182,Z1182⟩,⟨Z2071,Z7112,Z2071,Z2071⟩,(R Z3260 u125 125)⟩,⟨⟨Z440,(R Z4990 u78 78),Z440,Z440⟩,⟨(R u91 Z1427 91),(R Z6762 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2405,(R Z7254 u28 28),Z2405,Z2405⟩,Z3491⟩,⟨⟨(R u12 Z771 12),Z5377,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1652,(R Z6867 u68 68),Z1652,Z1652⟩,⟨(R Z2607 u118 118),Z7462,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R Z5707 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z7037,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z7760 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4619 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1245 57),Z6030,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u107 107),Z7143,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3324⟩,⟨⟨Z493,(R (R Z5028 u78 78) u107 107),Z493,Z493⟩,⟨Z1487,(R (R Z6783 u28 28) u68 68),Z1487,Z1487⟩,⟨Z2430,Z7294,Z2430,Z2430⟩,Z3564⟩,⟨⟨(R u1 Z823 1),(R (R Z5409 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z6890,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z7523 u28 28),Z2645,Z2645⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4311,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5776 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z1975 u118 118),Z7055,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7824,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1326,(R Z6720 u68 68),Z1326,Z1326⟩,⟨(R Z2210 u44 44),Z7179,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3378⟩,⟨⟨Z620,Z5198,Z620,Z620⟩,⟨Z1568,(R Z6812 u68 68),Z1568,Z1568⟩,⟨Z2489,(R Z7353 u28 28),Z2489,Z2489⟩,Z3615⟩,⟨⟨(R u84 Z891 84),(R Z5553 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1759 u100 100),Z6911,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2680,(R Z7595 u28 28),Z2680,Z2680⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4447,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5809 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z7074,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R Z6745 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2336,Z7204,Z2336,Z2336⟩,Z3443⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5310 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6843 u28 28) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z7417,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3666⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5624 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1791,Z6950,Z1791,Z1791⟩,⟨(R (R u117 Z2771 117) u125 125),Z7661,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1873,(R Z6998 u28 28),Z1873,Z1873⟩,⟨(R u57 Z2941 57),(R Z7741 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,(R (R Z4579 u56 56) u120 120),Z270,Z270⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5866 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7123,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u12 Z452 12),(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1438 84),(R Z6767 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2411,Z7259,Z2411,Z2411⟩,Z3503⟩,⟨⟨(R u12 Z776 12),(R Z5384 u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1656,(R Z6872 u68 68),Z1656,Z1656⟩,⟨Z2613,Z7468,Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4263,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5729 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u54 Z1940 54),Z7041,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7768 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4639 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6326,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7155,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3333⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5037 u78 78),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1498 u125 125),(R Z6788 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2450 u79 79) u107 107),Z7299,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3589⟩,⟨⟨(R u65 Z843 65),(R Z5509 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6894,Z1712,Z1712⟩,⟨Z2656,(R Z7529 u28 28),Z2656,Z2656⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4387 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,Z5788,Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z7059,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7835,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4698 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1337,(R Z6732 u68 68),Z1337,Z1337⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z7188,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,Z3385⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5244 u56 56) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1580 91),(R (R Z6819 u28 28) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2497 108),(R Z7357 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3620⟩,⟨⟨(R u84 Z901 84),(R (R Z5574 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1764 u100 100),(R Z6922 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u84 Z2696 84),Z7607,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3863⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4478 u100 100) u107 107),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1148 7),(R Z5816 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z7079,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z401 1),(R Z4946 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1386 91),(R Z6749 u68 68),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2345 u125 125),(R Z7217 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3449⟩,⟨⟨(R u7 Z713 7),(R Z5340 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1634,(R Z6849 u68 68),Z1634,Z1634⟩,⟨Z2560,Z7438,Z2560,Z2560⟩,Z3696⟩,⟨⟨(R u84 Z950 84),(R (R Z5635 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6961 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2825,Z7676,Z2825,Z2825⟩,(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4119 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,(R Z5692 u100 100),Z1025,Z1025⟩,⟨(R Z1897 u53 53),Z7016,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7746 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z292,(R Z4598 u107 107),Z292,Z292⟩,⟨(R u84 Z1219 84),(R Z5958 u68 68),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),(R Z7131 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3306 126)⟩,⟨⟨Z476,(R (R (R Z5009 u56 56) u78 78) u120 120),Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6773 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2417,Z7272,Z2417,Z2417⟩,Z3519⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),Z5390,(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R Z6881 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z7474,Z2626,Z2626⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4278 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5746,Z1088,Z1088⟩,⟨Z1961,Z7045,Z1961,Z1961⟩,⟨(R u57 Z3019 57),Z7785,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4651,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z6602,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z7162,Z2171,Z2171⟩,Z3352⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1535 126),(R Z6795 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,(R Z7322 u28 28),Z2454,Z2454⟩,Z3596⟩,⟨⟨(R u65 Z854 65),(R Z5524 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z6899,Z1729,Z1729⟩,⟨Z2662,(R Z7578 u28 28),Z2662,Z2662⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4412 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u118 118),(R Z5796 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),Z7063,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4723 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1370 91),(R Z6736 u68 68),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2295,Z7193,Z2295,Z2295⟩,Z3422⟩,⟨⟨(R Z651 u79 79),(R Z5257 u100 100),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1588,(R Z6827 u68 68),Z1588,Z1588⟩,⟨Z2504,Z7382,Z2504,Z2504⟩,Z3645⟩,⟨⟨(R u84 Z905 84),(R (R Z5585 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1768,Z6926,Z1768,Z1768⟩,⟨(R u117 Z2757 117),Z7637,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4510 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z5827,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2031,Z7090,Z2031,Z2031⟩,Z3243⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1390 91),(R Z6753 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u126 Z2380 126),Z7232,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩,⟨⟨(R u7 Z720 7),(R Z5357 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z6856 u68 68),Z1640,Z1640⟩,⟨(R u54 Z2573 54),(R Z7447 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3713⟩,⟨⟨(R u84 Z998 84),(R (R Z5650 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1821,Z6970,Z1821,Z1821⟩,⟨(R Z2850 u56 56),(R Z7692 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4079 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4218 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1905 117),Z7024,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2955 121),(R Z7751 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1232 u120 120),(R Z6002 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2117 121),(R Z7136 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z5022 u78 78) u107 107),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1476,(R Z6778 u68 68),Z1476,Z1476⟩,⟨Z2425,Z7278,Z2425,Z2425⟩,Z3545⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5400 u56 56) u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1692 65),Z6886,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z7480,Z2634,Z2634⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4301 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1103,Z1103⟩,⟨(R Z1971 u118 118),Z7050,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3030 57),Z7801,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4674,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6715 u68 68),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2187,Z7173,Z2187,Z2187⟩,Z3372⟩,⟨⟨Z599,(R (R (R Z5055 u56 56) u78 78) u120 120),Z599,Z599⟩,⟨(R Z1547 u78 78),(R Z6804 u68 68),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u108 Z2481 108),Z7337,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3611⟩,⟨⟨Z882,(R Z5530 u100 100),Z882,Z882⟩,⟨Z1755,Z6905,Z1755,Z1755⟩,⟨Z2666,(R Z7590 u28 28),Z2666,Z2666⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5802 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z7069,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u71 Z369 71),(R Z4921 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1375 91),(R Z6740 u68 68),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7197,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z663,(R (R Z5289 u56 56) u120 120),Z663,Z663⟩,⟨(R Z1603 u79 79),(R (R Z6839 u28 28) u68 68),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7396,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3656⟩,⟨⟨Z917,(R (R Z5605 u56 56) u120 120),Z917,Z917⟩,⟨Z1779,Z6938,Z1779,Z1779⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7647 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4531,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5840 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),Z7101,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3256⟩,⟨⟨(R u65 Z428 65),(R Z4984 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1421 91),(R Z6757 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u126 Z2391 126),(R Z7249 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3471⟩,⟨⟨Z758,Z5367,Z758,Z758⟩,⟨Z1646,(R Z6861 u68 68),Z1646,Z1646⟩,⟨Z2589,(R Z7452 u28 28),Z2589,Z2589⟩,Z3721⟩,⟨⟨(R u84 Z1005 84),(R Z5661 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1828,Z6980,Z1828,Z1828⟩,⟨(R u117 Z2864 117),Z7707,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4086 u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4095 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R Z1839 u44 44),(R Z6994 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2876 u120 120),(R Z7735 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z267,Z4559,Z267,Z267⟩,⟨Z1196,(R (R Z5854 u56 56) u120 120),Z1196,Z1196⟩,⟨(R (R Z2077 u100 100) u120 120),Z7113,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u12 Z443 12),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6763 u68 68),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2406,(R Z7255 u28 28),Z2406,Z2406⟩,Z3498⟩,⟨⟨Z773,(R (R Z5379 u56 56) u120 120),Z773,Z773⟩,⟨Z1653,(R Z6868 u68 68),Z1653,Z1653⟩,⟨(R Z2608 u118 118),Z7463,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4243 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z5714 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,Z7038,Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z7761 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4623,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6202,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2136,Z7145,Z2136,Z2136⟩,Z3325⟩,⟨⟨(R u12 Z497 12),(R Z5029 u78 78),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1495 u125 125),(R Z6785 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2435,Z7295,Z2435,Z2435⟩,Z3566⟩,⟨⟨(R u1 Z825 1),(R (R Z5415 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R Z6891 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R Z7524 u28 28),Z2647,Z2647⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4371,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R (R Z5780 u56 56) u120 120),Z1110,Z1110⟩,⟨(R Z1976 u118 118),Z7056,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3055 121),Z7825,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4689,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1328,(R (R Z6721 u28 28) u68 68),Z1328,Z1328⟩,⟨(R Z2212 u44 44),Z7181,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3380⟩,⟨⟨Z621,(R (R Z5205 u56 56) u120 120),Z621,Z621⟩,⟨(R Z1574 u27 27),(R Z6813 u68 68),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u108 Z2491 108),(R Z7354 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3616⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1760 u100 100),Z6918,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7596 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4459 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5810 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z7075,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4938 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),(R Z6746 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2339,(R Z7205 u28 28),Z2339,Z2339⟩,Z3445⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5311 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z6845 u28 28) u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7424 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨(R Z943 u27 27),Z5626,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1803,Z6953,Z1803,Z1803⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7667,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4055 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5685 u100 100),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1893,(R Z6999 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R Z7742 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z271,Z4587,Z271,Z271⟩,⟨(R u84 Z1209 84),(R (R Z5867 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7128 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u12 Z453 12),(R (R Z5000 u78 78) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1447,(R (R Z6769 u28 28) u68 68),Z1447,Z1447⟩,⟨Z2412,Z7265,Z2412,Z2412⟩,Z3505⟩,⟨⟨(R u12 Z777 12),(R Z5385 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1657,(R Z6873 u68 68),Z1657,Z1657⟩,⟨Z2619,Z7469,Z2619,Z2619⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4272,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5735 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1951,Z7042,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7777,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4640 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6410 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7156,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1499 u125 125),(R Z6790 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2451 u79 79),Z7300,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3591⟩,⟨⟨(R u65 Z845 65),Z5510,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z6895,Z1723,Z1723⟩,⟨Z2658,Z7533,Z2658,Z2658⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R Z5790 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z7060,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7846,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4699 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1338,(R Z6733 u68 68),Z1338,Z1338⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z7189,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,Z3386⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5249 u100 100) u107 107),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1583,(R Z6822 u68 68),Z1583,Z1583⟩,⟨(R u108 Z2498 108),(R Z7359 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3641⟩,⟨⟨(R u84 Z902 84),Z5576,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z6923,Z1765,Z1765⟩,⟨(R u84 Z2701 84),Z7612,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3864⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4486 u100 100),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1149 7),Z5817,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z7080,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1387 91),(R Z6750 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2346 u125 125),Z7220,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3451⟩,⟨⟨(R u7 Z714 7),Z5341,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1635,(R Z6850 u68 68),Z1635,Z1635⟩,⟨(R u54 Z2561 54),(R Z7444 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3707⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z5637,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6964,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2842,(R Z7689 u28 28),Z2842,Z2842⟩,(R Z4067 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4191,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R Z5693 u100 100),Z1044,Z1044⟩,⟨Z1899,Z7020,Z1899,Z1899⟩,⟨(R u121 Z2949 121),(R Z7747 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4599 u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1220 84),(R Z5962 u68 68),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),(R Z7132 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3315 u120 120)⟩,⟨⟨Z486,(R Z5013 u78 78),Z486,Z486⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6774 u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2418,Z7273,Z2418,Z2418⟩,Z3521⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z5391,(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1666 1),(R Z6883 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z7476,Z2629,Z2629⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4279 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u54 Z1089 54),(R (R Z5750 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1963,Z7046,Z1963,Z1963⟩,⟨(R u57 Z3020 57),Z7789,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4662 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,Z6634,Z1288,Z1288⟩,⟨(R u108 Z2173 108),Z7164,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3353⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5046 u78 78),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1539 126),(R (R Z6796 u28 28) u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7326,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3608⟩,⟨⟨(R u65 Z856 65),(R Z5525 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z6900,Z1734,Z1734⟩,⟨Z2663,Z7582,Z2663,Z2663⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),Z7065,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u71 Z363 71),(R (R Z4724 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1372 91),(R Z6737 u68 68),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2310,Z7194,Z2310,Z2310⟩,Z3424⟩,⟨⟨Z653,(R (R Z5265 u56 56) u120 120),Z653,Z653⟩,⟨(R u91 Z1590 91),(R (R Z6829 u28 28) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2507,Z7383,Z2507,Z2507⟩,Z3647⟩,⟨⟨(R u84 Z906 84),(R Z5590 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1770,Z6931,Z1770,Z1770⟩,⟨(R u117 Z2758 117),(R Z7644 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4518 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5829 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z7096,Z2041,Z2041⟩,Z3246⟩,⟨⟨(R u65 Z422 65),(R (R Z4979 u78 78) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1391 91),(R (R Z6754 u28 28) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2382 126),Z7241,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,(R Z6857 u68 68),Z1641,Z1641⟩,⟨Z2576,(R Z7448 u28 28),Z2576,Z2576⟩,Z3715⟩,⟨⟨(R u84 Z1000 84),(R (R Z5654 u100 100) u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1822,(R Z6972 u28 28),Z1822,Z1822⟩,⟨(R Z2851 u53 53),(R Z7694 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4219 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z5701 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z7025,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),(R Z7752 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1235,(R Z6006 u68 68),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z7138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3320⟩,⟨⟨(R Z490 u76 76),(R (R Z5023 u78 78) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1481,(R Z6779 u68 68),Z1481,Z1481⟩,⟨Z2426,Z7280,Z2426,Z2426⟩,Z3546⟩,⟨⟨Z811,Z5402,Z811,Z811⟩,⟨(R u65 Z1694 65),Z6887,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z7481,Z2635,Z2635⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4303 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R Z5759 u107 107),Z1104,Z1104⟩,⟨Z1972,Z7051,Z1972,Z1972⟩,⟨(R u57 Z3032 57),Z7809,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,Z4676,Z334,Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6716 u68 68),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z7175,Z2204,Z2204⟩,Z3373⟩,⟨⟨Z603,(R Z5056 u78 78),Z603,Z603⟩,⟨Z1553,(R (R Z6808 u28 28) u68 68),Z1553,Z1553⟩,⟨(R u108 Z2485 108),Z7340,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3612⟩,⟨⟨Z884,(R Z5531 u100 100),Z884,Z884⟩,⟨Z1756,Z6906,Z1756,Z1756⟩,⟨Z2668,(R Z7591 u28 28),Z2668,Z2668⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4435 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z7071,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3119⟩,⟨⟨(R u71 Z370 71),(R Z4926 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1376 91),(R Z6741 u68 68),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7199,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R Z673 u30 30),(R (R Z5295 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,(R (R Z6840 u28 28) u68 68),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z7401 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5614 u56 56) u120 120),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1787,Z6939,Z1787,Z1787⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7649 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4541 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),Z5842,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u56 56),Z7102,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3257⟩,⟨⟨(R u65 Z430 65),(R Z4985 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6758 u68 68),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2401,(R Z7250 u28 28),Z2401,Z2401⟩,Z3475⟩,⟨⟨(R u12 Z759 12),(R (R Z5370 u56 56) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1649,(R Z6863 u68 68),Z1649,Z1649⟩,⟨Z2590,Z7455,Z2590,Z2590⟩,Z3722⟩,⟨⟨(R u84 Z1007 84),(R Z5662 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1830,(R Z6982 u28 28),Z1830,Z1830⟩,⟨(R u117 Z2865 117),Z7712,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R Z4087 u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4099 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5679 u100 100) u107 107),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R Z1844 u44 44),(R Z6995 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z2939 57),(R Z7738 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,Z4570,Z268,Z268⟩,⟨(R Z1203 u20 20),(R (R Z5860 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2078 u100 100),(R Z7118 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3263 u125 125)⟩,⟨⟨Z446,(R (R Z4994 u78 78) u100 100),Z446,Z446⟩,⟨Z1433,(R Z6764 u68 68),Z1433,Z1433⟩,⟨Z2407,(R Z7256 u28 28),Z2407,Z2407⟩,Z3500⟩,⟨⟨Z774,(R Z5382 u107 107),Z774,Z774⟩,⟨Z1654,(R Z6869 u68 68),Z1654,Z1654⟩,⟨(R Z2611 u118 118),Z7465,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1070,Z1070⟩,⟨Z1928,Z7039,Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7766 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4627,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z6210,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7152,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1496 u125 125),(R Z6786 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2441,(R Z7297 u28 28),Z2441,Z2441⟩,Z3569⟩,⟨⟨(R u1 Z827 1),(R (R Z5416 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),Z6892,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z7525 u28 28),Z2649,Z2649⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4383,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R (R Z5786 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1977,Z7057,Z1977,Z1977⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7830,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4691,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1331,(R Z6725 u68 68),Z1331,Z1331⟩,⟨(R u108 Z2280 108),Z7182,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3382⟩,⟨⟨Z625,(R Z5223 u100 100),Z625,Z625⟩,⟨(R Z1578 u27 27),(R Z6816 u68 68),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u108 Z2493 108),(R Z7355 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3618⟩,⟨⟨(R u84 Z894 84),(R (R Z5563 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1761 u100 100),Z6919,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2691 u20 20) u56 56),Z7599,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4462,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z7076,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3211⟩,⟨⟨(R u1 Z396 1),(R Z4941 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1384 91),(R Z6747 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2342 u125 125),Z7208,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z707 7),Z5330,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6846 u28 28) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7428,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3689⟩,⟨⟨(R u91 (R u84 Z945 84) 91),(R (R Z5629 u56 56) u120 120),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6958,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7673,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5686 u100 100),Z1023,Z1023⟩,⟨(R Z1894 u53 53),(R Z7000 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2946 57),(R Z7743 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z285,(R Z4590 u107 107),Z285,Z285⟩,⟨Z1210,Z5868,Z1210,Z1210⟩,⟨Z2083,(R Z7129 u28 28),Z2083,Z2083⟩,(R u126 Z3302 126)⟩,⟨⟨(R u12 Z456 12),(R (R Z5001 u78 78) u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1461,(R Z6770 u68 68),Z1461,Z1461⟩,⟨Z2413,Z7267,Z2413,Z2413⟩,Z3506⟩,⟨⟨Z782,(R (R (R Z5387 u56 56) u107 107) u120 120),Z782,Z782⟩,⟨Z1658,(R Z6875 u68 68),Z1658,Z1658⟩,⟨Z2620,Z7471,Z2620,Z2620⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R (R Z5740 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1954,(R Z7043 u28 28),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7780,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4642,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6470,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 Z2164 108),Z7158,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3341⟩,⟨⟨(R u12 Z548 12),(R Z5041 u78 78),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1530 126),(R Z6791 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2452 u79 79) u107 107),Z7301,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,Z3593⟩,⟨⟨(R u65 Z847 65),(R (R Z5518 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z6896,Z1724,Z1724⟩,⟨Z2660,(R Z7568 u28 28),Z2660,Z2660⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4391,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),Z7061,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7848,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4700 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1368 91),(R Z6734 u68 68),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z7191,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,Z3388⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u91 Z1584 91),(R Z6823 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2499 108),(R Z7360 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3642⟩,⟨⟨(R u84 Z903 84),(R (R Z5578 u56 56) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1766,Z6924,Z1766,Z1766⟩,⟨(R u84 Z2707 84),Z7618,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5820 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z7085 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4951 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1388 91),(R Z6751 u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2347 u125 125),Z7221,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3452⟩,⟨⟨(R u7 Z716 7),(R (R Z5349 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z6851 u68 68),Z1637,Z1637⟩,⟨(R u54 Z2567 54),(R Z7445 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3708⟩,⟨⟨(R u91 Z958 91),(R (R Z5640 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1817 u107 107),Z6965,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7690 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4071 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1900 117),Z7021,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2951 121),(R Z7748 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4600 u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1222,(R Z5978 u68 68),Z1222,Z1222⟩,⟨(R u57 Z2097 57),(R Z7134 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3317⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5015 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6776 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,Z7275,Z2423,Z2423⟩,Z3522⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R (R Z5394 u56 56) u120 120),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1672 1),Z6884,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7477,Z2632,Z2632⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4282,Z35,Z35⟩,⟨(R u54 Z1092 54),(R (R Z5751 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1965,Z7047,Z1965,Z1965⟩,⟨(R u57 Z3021 57),Z7798,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4663 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1296,(R Z6713 u68 68),Z1296,Z1296⟩,⟨(R u108 Z2175 108),Z7165,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3357⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R Z5048 u56 56) u78 78) u120 120),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R Z6799 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7329,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3609⟩,⟨⟨Z859,(R Z5526 u100 100),Z859,Z859⟩,⟨Z1743,Z6902,Z1743,Z1743⟩,⟨Z2664,(R Z7588 u28 28),Z2664,Z2664⟩,Z3833⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4427,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1128 u118 118),(R Z5800 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),Z7066,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z364 71),(R (R Z4726 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1373 91),(R (R Z6738 u28 28) u68 68),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7195,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3425⟩,⟨⟨Z654,(R (R Z5274 u56 56) u120 120),Z654,Z654⟩,⟨(R u91 Z1592 91),(R Z6832 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2509 57),Z7386,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z909,(R (R (R Z5595 u56 56) u100 100) u120 120),Z909,Z909⟩,⟨Z1771,(R Z6936 u28 28),Z1771,Z1771⟩,⟨(R u117 Z2761 117),(R Z7645 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4523,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5835 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,(R Z7097 u28 28),Z2048,Z2048⟩,Z3254⟩,⟨⟨(R u65 Z424 65),(R Z4980 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1392 91),(R Z6755 u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2386 126),Z7242,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩,⟨⟨(R u7 Z723 7),(R Z5361 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,(R Z6858 u68 68),Z1643,Z1643⟩,⟨(R u54 Z2579 54),(R Z7450 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3716⟩,⟨⟨(R u84 Z1001 84),(R Z5657 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,Z6975,Z1824,Z1824⟩,⟨(R u117 Z2862 117),(R Z7695 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4083 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4223,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z7026,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),(R Z7753 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4614 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z6010 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z7139,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨(R Z491 u78 78),(R (R (R (R Z5026 u56 56) u78 78) u107 107) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1484,(R Z6780 u68 68),Z1484,Z1484⟩,⟨Z2427,Z7281,Z2427,Z2427⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R (R Z5405 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z6888,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,Z7495,Z2640,Z2640⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4304 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5765 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z1973 u118 118),Z7052,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3045 121),Z7810,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4683 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,(R Z6717 u68 68),Z1322,Z1322⟩,⟨Z2207,Z7176,Z2207,Z2207⟩,Z3375⟩,⟨⟨Z609,(R Z5196 u100 100),Z609,Z609⟩,⟨Z1555,(R Z6810 u68 68),Z1555,Z1555⟩,⟨(R u108 Z2486 108),(R Z7343 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3613⟩,⟨⟨(R Z885 u20 20),(R (R Z5539 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,(R Z6907 u28 28),Z1757,Z1757⟩,⟨Z2669,(R Z7592 u28 28),Z2669,Z2669⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4439,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5806 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z7072 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z386 u68 68),(R Z4927 u78 78),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1377 91),(R Z6742 u68 68),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2321 u61 61),Z7200,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3437⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5300 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1614,(R (R Z6841 u28 28) u68 68),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z7405,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R Z940 u20 20),(R Z5619 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z6940,Z1788,Z1788⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7650 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4543 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5850 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),Z7107,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u65 Z431 65),(R Z4986 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1424 91),(R Z6759 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2402,(R Z7251 u28 28),Z2402,Z2402⟩,Z3488⟩,⟨⟨(R u12 Z769 12),(R Z5373 u107 107),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1650,(R Z6864 u68 68),Z1650,Z1650⟩,⟨Z2596,Z7459,Z2596,Z2596⟩,Z3733⟩,⟨⟨(R u84 Z1009 84),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1831,Z6986,Z1831,Z1831⟩,⟨(R u117 Z2866 117),Z7718,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R Z4088 u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4102 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5680 u100 100),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1871,(R Z6996 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7739 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,(R (R Z4577 u56 56) u120 120),Z269,Z269⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5861 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7121,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u12 Z451 12),(R (R Z4996 u78 78) u100 100),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R u84 Z1435 84),(R Z6766 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2408,Z7258,Z2408,Z2408⟩,Z3501⟩,⟨⟨(R u12 Z775 12),(R Z5383 u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1655,(R Z6871 u68 68),Z1655,Z1655⟩,⟨(R Z2612 u118 118),Z7466,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4259,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5724 u107 107),Z1076,Z1076⟩,⟨Z1937,Z7040,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7767 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4637 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z6322,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7153,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3327⟩,⟨⟨(R Z519 u27 27),(R Z5036 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1497 u125 125),(R Z6787 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2449 u79 79) u107 107),Z7298,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3570⟩,⟨⟨(R u65 Z840 65),Z5417,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z6893,Z1706,Z1706⟩,⟨Z2651,(R Z7528 u28 28),Z2651,Z2651⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4386 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5787 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z7058 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7832,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4692,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1336,(R Z6731 u68 68),Z1336,Z1336⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z7187,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3384⟩,⟨⟨Z644,(R (R Z5232 u56 56) u120 120),Z644,Z644⟩,⟨(R Z1579 u27 27),(R Z6818 u68 68),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2495,(R Z7356 u28 28),Z2495,Z2495⟩,Z3619⟩,⟨⟨Z897,(R (R Z5569 u56 56) u120 120),Z897,Z897⟩,⟨(R Z1762 u100 100),Z6920,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2694,Z7606,Z2694,Z2694⟩,Z3862⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4467,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u7 Z1146 7),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z7077,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231⟩,⟨⟨(R u1 Z398 1),(R Z4942 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1385 91),(R Z6748 u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2344 u125 125),Z7209,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z710 7),(R (R Z5337 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,(R (R Z6847 u28 28) u68 68),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7434 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3691⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z5632,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1814 u100 100),Z6959,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7675,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4114 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1024,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1024,Z1024⟩,⟨(R Z1895 u53 53),Z7003,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2947 57),(R Z7745 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,(R Z4595 u107 107),Z289,Z289⟩,⟨(R u84 Z1213 84),(R (R Z5872 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),(R Z7130 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3303 126)⟩,⟨⟨Z459,(R Z5006 u78 78),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6772 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2415,Z7269,Z2415,Z2415⟩,Z3517⟩,⟨⟨Z804,(R Z5389 u107 107),Z804,Z804⟩,⟨Z1659,(R Z6876 u68 68),Z1659,Z1659⟩,⟨Z2623,Z7472,Z2623,Z2623⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4276,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u54 Z1086 54),(R (R Z5744 u56 56) u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1957,Z7044,Z1957,Z1957⟩,⟨Z3018,Z7782,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),Z4647,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R Z6546 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2166 108),Z7160,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3351⟩,⟨⟨(R u12 Z551 12),(R Z5042 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1533 126),(R Z6794 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2453 u79 79) u107 107),Z7314,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R Z5521 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z6898,Z1726,Z1726⟩,⟨Z2661,Z7572,Z2661,Z2661⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4411 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1125 u118 118),(R Z5795 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),Z7062,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4702,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1369 91),(R Z6735 u68 68),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7192 u28 28),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3390⟩,⟨⟨(R Z650 u78 78),(R Z5256 u100 100),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1586 91),(R Z6826 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2500,Z7380,Z2500,Z2500⟩,Z3644⟩,⟨⟨(R u84 Z904 84),(R (R Z5584 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1767,Z6925,Z1767,Z1767⟩,⟨(R (R Z2713 u100 100) u120 120),Z7620,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨Z194,(R (R (R Z4504 u56 56) u100 100) u120 120),Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R Z5825 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z7088,Z2030,Z2030⟩,Z3242⟩,⟨⟨(R u65 Z418 65),(R Z4968 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1389 91),(R Z6752 u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u126 Z2377 126),Z7227,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3454⟩,⟨⟨(R u7 Z719 7),(R Z5352 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R Z6854 u68 68),Z1638,Z1638⟩,⟨(R u54 Z2572 54),(R Z7446 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3710⟩,⟨⟨(R u84 Z997 84),Z5642,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,Z6969,Z1819,Z1819⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7691 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,(R (R Z4074 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1047 u53 53),(R Z5696 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1903 117),Z7022,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2952 121),(R Z7749 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,(R Z4602 u107 107),Z296,Z296⟩,⟨(R u84 Z1225 84),(R (R Z5990 u28 28) u68 68),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2115 121),(R Z7135 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z5018 u56 56) u78 78) u120 120),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1475,(R Z6777 u68 68),Z1475,Z1475⟩,⟨Z2424,Z7276,Z2424,Z2424⟩,Z3524⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z5396,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z6885,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,Z7478,Z2633,Z2633⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4283,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 Z1095 54),(R Z5756 u107 107),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1968,Z7048,Z1968,Z1968⟩,⟨(R u57 Z3029 57),Z7800,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4671,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6714 u68 68),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),Z7170,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3359⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R Z5054 u56 56) u78 78) u120 120),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u126 Z1544 126),(R Z6800 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7333 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3610⟩,⟨⟨Z864,(R (R (R Z5529 u56 56) u100 100) u120 120),Z864,Z864⟩,⟨Z1746,Z6903,Z1746,Z1746⟩,⟨Z2665,(R Z7589 u28 28),Z2665,Z2665⟩,Z3835⟩⟩,⟨⟨⟨Z88,Z4431,Z88,Z88⟩,⟨Z1129,(R Z5801 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z7068,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u71 Z368 71),(R (R Z4727 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1374 91),(R Z6739 u68 68),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7196,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3427⟩,⟨⟨Z657,(R (R (R Z5282 u56 56) u107 107) u120 120),Z657,Z657⟩,⟨(R u91 Z1597 91),(R Z6833 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2535 121),Z7391,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨Z915,(R Z5596 u100 100),Z915,Z915⟩,⟨Z1773,Z6937,Z1773,Z1773⟩,⟨(R u117 Z2764 117),(R Z7646 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4527,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5836 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z7100,Z2052,Z2052⟩,Z3255⟩,⟨⟨(R u65 Z427 65),(R (R Z4982 u78 78) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1393 91),(R Z6756 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2388 126),(R Z7248 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3470⟩,⟨⟨(R u7 Z725 7),(R Z5362 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,(R Z6860 u68 68),Z1644,Z1644⟩,⟨(R Z2584 u58 58),(R Z7451 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3719⟩,⟨⟨(R u84 Z1003 84),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1825,Z6976,Z1825,Z1825⟩,⟨(R u117 Z2863 117),Z7699,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,Z7036,Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R Z7754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4618 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1244 57),(R Z6018 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z7142,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z5027 u78 78) u107 107),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1485,(R Z6782 u68 68),Z1485,Z1485⟩,⟨Z2429,Z7282,Z2429,Z2429⟩,Z3563⟩,⟨⟨(R u1 Z817 1),Z5407,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z6889,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z7506,Z2642,Z2642⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4306,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R (R Z5771 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z1974 u118 118),Z7054,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3046 121),Z7815,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4684 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1325,(R Z6719 u68 68),Z1325,Z1325⟩,⟨Z2209,(R Z7178 u28 28),Z2209,Z2209⟩,Z3376⟩,⟨⟨Z615,Z5197,Z615,Z615⟩,⟨Z1557,(R Z6811 u68 68),Z1557,Z1557⟩,⟨(R u108 Z2487 108),Z7347,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3614⟩,⟨⟨(R Z887 u20 20),(R (R Z5548 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,Z6910,Z1758,Z1758⟩,⟨Z2674,(R Z7594 u28 28),Z2674,Z2674⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z7073,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z387,(R Z4931 u78 78),Z387,Z387⟩,⟨(R u91 Z1378 91),(R Z6743 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,Z7203,Z2325,Z2325⟩,Z3441⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5304 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6842 u28 28) u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7413 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3665⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1790,Z6947,Z1790,Z1790⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7654,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R (R Z3963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4544 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5851 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z7108 u28 28),Z2058,Z2058⟩,(R Z3259 u125 125)⟩,⟨⟨Z436,(R (R (R Z4988 u56 56) u78 78) u120 120),Z436,Z436⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z6761 u68 68),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2404,(R Z7252 u28 28),Z2404,Z2404⟩,Z3489⟩,⟨⟨(R u12 Z770 12),Z5376,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1651,(R Z6866 u68 68),Z1651,Z1651⟩,⟨Z2602,Z7461,Z2602,Z2602⟩,Z3735⟩,⟨⟨(R u84 Z1011 84),(R (R Z5672 u100 100) u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1834,(R Z6992 u28 28),Z1834,Z1834⟩,⟨Z2868,Z7720,Z2868,Z2868⟩,(R Z4091 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26968 ok26968)
