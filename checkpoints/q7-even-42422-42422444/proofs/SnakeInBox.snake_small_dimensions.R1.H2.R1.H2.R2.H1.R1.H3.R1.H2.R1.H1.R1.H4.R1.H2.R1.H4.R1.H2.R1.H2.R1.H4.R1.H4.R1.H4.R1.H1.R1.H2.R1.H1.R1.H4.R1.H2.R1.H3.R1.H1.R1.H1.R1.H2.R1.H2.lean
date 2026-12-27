import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742494416699399) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 8634058105779951190060) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 127557845450760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 127557845942340) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139271) (lf 112158239719435) (lf 139271) (lf 139271)) (node (lf 90068884532267569981440010) (lf 102261024423994) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 7305631310497920057364) (lf 13893198023) (lf 13893198023)) (lf 3211529)) (node (node (lf 117108525670547) (lf 810733702887145500) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 116556286394452) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 7674593216869081333786) (lf 135804250415255) (lf 135804250415255)) (lf 3522875)) (node (node (lf 88521223397525) (lf 963862685005971496) (lf 88521223397525) (lf 88521223397525)) (node (lf 11658617006051033448476) (lf 7453160220494521352200) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15369789603) (lf 7674728331454972461094) (lf 15369789603) (lf 15369789603)) (lf 3375473))) (node (node (node (lf 1335443) (lf 94567060668460) (lf 1335443) (lf 1335443)) (node (lf 1026919682362613922) (lf 837768494790950964) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 129206509478091) (lf 972858892767887372) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 8781587038866296668234) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695903) (lf 128651921014880) (lf 1695903) (lf 1695903)) (node (lf 33538393350187) (lf 1035930176930496570) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912791199888) (lf 972862191973908502) (lf 114912791199888) (lf 114912791199888)) (lf 3227925)) (node (node (lf 14563860629) (lf 8043699236229295472668) (lf 14563860629) (lf 14563860629)) (node (lf 12550824083) (lf 1035945570093285462) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1044939577892519968) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 4228112407) (lf 963862687287787560) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 972865489569316872) (lf 4765294659) (lf 4765294659)) (node (lf 127558718603428) (lf 1044957170481479718) (lf 127558718603428) (lf 127558718603428)) (lf 3506553))) (node (node (node (lf 1122439) (lf 1026919677798285323) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 8633995059783214399540) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 7231862344203410636812) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 11879456909) (lf 6346436651858344083484) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 117655797940296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 1044926383081701398) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 32437539397651) (lf 1026906483659112476) (lf 32437539397651) (lf 32437539397651)) (node (lf 516119) (lf 1053967665184194660) (lf 516119) (lf 516119)) (node (lf 53332690034775) (lf 1044926384021225508) (lf 53332690034775) (lf 53332690034775)) (lf 3424599)) (node (node (lf 53328528793629) (lf 8043591158634331406380) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530236715075) (lf 972868788104249352) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805324288199) (lf 7305793455477668479024) (lf 135805324288199) (lf 135805324288199)) (lf 3539327))) (node (node (node (lf 1155085) (lf 102263642062906) (lf 1155085) (lf 1155085)) (node (lf 128104447402121) (lf 8634058110177997701172) (lf 128104447402121) (lf 128104447402121)) (node (lf 114362968211596) (lf 1044943974596919308) (lf 114362968211596) (lf 114362968211596)) (lf 25502318652)) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 963882476886474828) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 1044943975268007958) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 981871590655615122) (lf 7822230227550390878248) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584825526706189451290) (lf 7305541231908302716936) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332689952801) (lf 127557845680164) (lf 53332689952801) (lf 53332689952801)) (lf 3375461)) (node (node (lf 11476967587) (lf 94564443029548) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7453367386077380771848) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 7674737351848366751806) (lf 128108608659625) (lf 128108608659625)) (lf 1053928081825431559)))) (node (node (node (node (lf 548869) (lf 918828887084204043) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 1026915281094344748) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535120437257) (lf 5534689831825006821388) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857655943338) (lf 8191264204709729747014) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385055) (lf 116557293224020) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 7896125300132025040954) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 1044931880505704468) (lf 16040714439) (lf 16040714439)) (lf 3326217)) (node (node (lf 14295670933) (lf 8043618171436002656284) (lf 14295670933) (lf 14295670933)) (node (lf 97318390276241) (lf 1035944470581657684) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804653068487) (lf 1044931880908357658) (lf 135804653068487) (lf 135804653068487)) (lf 3162439)) (node (node (lf 87971467575444) (lf 1035920280117641256) (lf 87971467575444) (lf 87971467575444)) (node (lf 4228341791) (lf 5903651732698609958920) (lf 4228341791) (lf 4228341791)) (node (lf 15772442819) (lf 8191246172719034187814) (lf 15772442819) (lf 15772442819)) (lf 3482023))) (node (node (node (lf 872488965) (lf 98965106786356) (lf 872488965) (lf 872488965)) (node (lf 6912548903) (lf 981883680853655604) (lf 6912548903) (lf 6912548903)) (node (lf 120410416439491) (lf 6051207673089068548108) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 999917878491463760) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 8053850123) (lf 1140957193) (lf 1140957193)) (node (lf 33538124898317) (lf 112156629106760) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839167571) (lf 972865490508840982) (lf 5839167571) (lf 5839167571)) (lf 3162395)) (node (node (lf 10805747849) (lf 918820093944234012) (lf 10805747849) (lf 10805747849)) (node (lf 4094074917) (lf 1053962166686449754) (lf 4094074917) (lf 4094074917)) (node (lf 1558297154224275482) (lf 7674755349754201849888) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440973)) (node (node (lf 10805829787) (lf 1026913080728879144) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 7305649318299359805448) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7674728333653995716650) (lf 1892455) (lf 1892455)) (lf 3391869))) (node (node (node (lf 1122313) (lf 1053941277911760948) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 954862083492184116) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104460) (lf 1044926382410612748) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023603)) (node (node (lf 14026940553) (lf 7527028272577902870556) (lf 14026940553) (lf 14026940553)) (node (lf 96768634421388) (lf 119854821228616) (lf 96768634421388) (lf 96768634421388)) (node (lf 46734814781461) (lf 7674701301061115166742) (lf 46734814781461) (lf 46734814781461)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 8634103132980131954716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 991285) (lf 936839989810561062) (lf 991285) (lf 991285)) (node (lf 6510338127) (lf 972874287541518372) (lf 6510338127) (lf 6510338127)) (lf 3440987)) (node (node (lf 10805829789) (lf 8633886968994110799916) (lf 10805829789) (lf 10805829789)) (node (lf 55531042054213) (lf 1044928581165465608) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 7674737344151785357360) (lf 131407143526567) (lf 131407143526567)) (lf 774704900767711243))) (node (node (node (lf 81000833945388945089052676) (lf 117656804573256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289417) (lf 1053941275965521972) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376005711) (lf 1044949472155140108) (lf 6376005711) (lf 6376005711)) (lf 25636356158)) (node (node (lf 12013756563) (lf 8633850931400998748188) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 981896877006602316) (lf 11745452199) (lf 11745452199)) (node (lf 1540282755446358086) (lf 972891878788300822) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3391797)) (node (node (lf 1286173) (lf 8412526037910170271784) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 5682263782215928414216) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556703776) (lf 972870989140803622) (lf 193520556703776) (lf 193520556703776)) (lf 3506533)) (node (node (lf 12013854883) (lf 8633995055385167888428) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1044942874816839688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542568) (lf 972891881472655422) (lf 128108541542568) (lf 128108541542568)) (lf 810740295393411079)))) (node (node (node (node (lf 548875) (lf 981879282806915083) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 7527109350565335220276) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 6124985642184786214924) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 1044949476047454278) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187975) (lf 117656804851798) (lf 1187975) (lf 1187975)) (node (lf 129205167022243) (lf 8043744288718243676218) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465225) (lf 7674728321559367811092) (lf 5436465225) (lf 5436465225)) (lf 3260685)) (node (node (lf 5838725143) (lf 8633913981795782049820) (lf 5838725143) (lf 5838725143)) (node (lf 1466419) (lf 8486484176279750525014) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1071984264998666266) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293511)) (node (node (lf 1302559) (lf 918826689403387944) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 7674539163777948139528) (lf 12819325087) (lf 12819325087)) (node (lf 1603345245797105732) (lf 1044946175365038118) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 954862086109429812) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774371) (lf 1053941275965325364) (lf 127004935774371) (lf 127004935774371)) (node (lf 981897982156300482) (lf 7231817308207136849932) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449747505) (lf 8781650092559614853200) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214731785) (lf 125352379449355) (lf 2214731785) (lf 2214731785)) (node (lf 33538124849165) (lf 981901273039798344) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586579) (lf 7010501420816051503126) (lf 6107586579) (lf 6107586579)) (lf 3326235)) (node (node (lf 87970997764232) (lf 8634031075386093895708) (lf 87970997764232) (lf 87970997764232)) (node (lf 93091568025196665124454420) (lf 1035947769116541018) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245066907) (lf 8781587015776552484896) (lf 122610245066907) (lf 122610245066907)) (lf 3375445)) (node (node (lf 10671579287) (lf 8634103139577201721384) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1044925282630533128) (lf 13624729795) (lf 13624729795)) (node (lf 1612349146651181094) (lf 1044949474168406058) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 98964099989515) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 8043744285419708792884) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 972874285930905612) (lf 114912724082829) (lf 114912724082829)) (lf 135255098540210)) (node (node (lf 7674638256168252833928) (lf 8412471988117571960860) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 1053967664244621384) (lf 4228259887) (lf 4228259887)) (node (lf 1531287650685190164) (lf 8781505945485701529622) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3309863)) (node (node (lf 120407194837147) (lf 6641602578033813061672) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 127557308424272) (lf 1531963) (lf 1531963)) (node (lf 122610245099727) (lf 7674737337554715590692) (lf 122610245099727) (lf 122610245099727)) (lf 3318163)) (node (node (lf 1319069) (lf 837764095133827116) (lf 1319069) (lf 1319069)) (node (lf 117111747289283) (lf 972874285662470152) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 127557845778480) (lf 131407143297191) (lf 131407143297191)) (lf 837755296490422283))) (node (node (node (lf 112711552868493) (lf 126450682888203) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915957384) (lf 1026919679140855860) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449731147) (lf 1071984264059142156) (lf 7449731147) (lf 7449731147)) (lf 3227907)) (node (node (lf 46732801122323) (lf 7527082315773431414812) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 1035940072535146572) (lf 16040452263) (lf 16040452263)) (node (lf 122610110882003) (lf 999917874599149590) (lf 122610110882003) (lf 122610110882003)) (lf 3178809)) (node (node (lf 33537051025429) (lf 837761894499958824) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466155389082) (lf 7674512142180183867400) (lf 104466155389082) (lf 104466155389082)) (node (lf 6778806339) (lf 972874287675736102) (lf 6778806339) (lf 6778806339)) (lf 3424615)) (node (node (lf 8338730055520019054755) (lf 8412670155297269645356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 1044943974328483848) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076801099) (lf 1071984267414585406) (lf 61030076801099) (lf 61030076801099)) (lf 92368037019688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 837768493180338228) (lf 125906229469349) (lf 125906229469349)) (node (lf 99740291233317385855918090) (lf 7231790286609372577804) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 909415) (lf 1044957172628963398) (lf 909415) (lf 909415))) (node (node (lf 1302663) (lf 125353386082400) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 981886981401952314) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510223433) (lf 127557845549076) (lf 6510223433) (lf 6510223433)) (lf 3260687)) (node (node (lf 14429708439) (lf 85768350007324) (lf 14429708439) (lf 14429708439)) (node (lf 12550840499) (lf 1035945568885276758) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 1044926383752790048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457353)) (node (node (lf 6375612447) (lf 8412670153098246389800) (lf 6375612447) (lf 6375612447)) (node (lf 1564833) (lf 7010483398720960593928) (lf 1564833) (lf 1564833)) (node (lf 128108474425541) (lf 8781587019075087368230) (lf 128108474425541) (lf 128108474425541)) (lf 3408249))) (node (node (node (lf 73735) (lf 981883683873701940) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 8043699249423435006004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 7231844329804901122060) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 24696717360) (lf 130857454731374) (lf 24696717360) (lf 24696717360))) (node (node (lf 5436088337) (lf 126451891093515) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 116556286296136) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7010510428015306260502) (lf 14295916691) (lf 14295916691)) (lf 3522847)) (node (node (lf 118757994430600) (lf 8634040082585348653084) (lf 118757994430600) (lf 118757994430600)) (node (lf 99517749035156) (lf 1053968763756265568) (lf 99517749035156) (lf 99517749035156)) (node (lf 122060489179290) (lf 7010510435711887654948) (lf 122060489179290) (lf 122060489179290)) (lf 3490133)) (node (node (lf 14966579351) (lf 6862999537914772619308) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 7231871349203642138632) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1044957170749915178) (lf 128108608643239) (lf 128108608643239)) (lf 3408255))) (node (node (node (lf 106507) (lf 1026922978682372154) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 963869284357554228) (lf 92919941079177) (lf 92919941079177)) (node (lf 936861435992506508) (lf 1044939576550342668) (lf 936861435992506508) (lf 936861435992506508)) (lf 958517)) (node (node (lf 1812127763) (lf 6862963500321660567580) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 128650914381896) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708356) (lf 1044942875756363798) (lf 118761551708356) (lf 118761551708356)) (lf 3244331)) (node (node (lf 102815008776339) (lf 774711502937882664) (lf 102815008776339) (lf 102815008776339)) (node (lf 32439015923739) (lf 5682227753418909384712) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177982622) (lf 972891879727824932) (lf 122610177982622) (lf 122610177982622)) (lf 3440993)) (node (node (lf 2617548835) (lf 837764096744439852) (lf 2617548835) (lf 2617548835)) (node (lf 116561924366530) (lf 7674701293364533772296) (lf 116561924366530) (lf 116561924366530)) (node (lf 8781695141208057757862) (lf 7305793463174249873470) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 954848891969896476))) (node (node (node (lf 112161729937549) (lf 8053653515) (lf 112161729937549) (lf 112161729937549)) (node (lf 58827831877675) (lf 918836583665827898) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 7231817312605183361044) (lf 14027448523) (lf 14027448523)) (lf 3350935)) (node (node (lf 10537312403) (lf 810733701276532764) (lf 10537312403) (lf 10537312403)) (node (lf 3288719401) (lf 8634058127770183745620) (lf 3288719401) (lf 3288719401)) (node (lf 135804653084887) (lf 6125039693076896153626) (lf 135804653084887) (lf 135804653084887)) (lf 3309881)) (node (node (lf 10478020867438799962132) (lf 8633913988392851816488) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094124061) (lf 6493929528659879837704) (lf 4094124061) (lf 4094124061)) (node (lf 7181459491) (lf 8191210143922015158310) (lf 7181459491) (lf 7181459491)) (lf 3441003)) (node (node (lf 29140078370853) (lf 8043744281021662281772) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583311200390) (lf 8191291192222633558024) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098538) (lf 972891881875308612) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026913080728420359))))) (node (node (node (node (node (lf 90117) (lf 810742494416699403) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 981879284820557868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 1071975467697684488) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 1071975471724216388) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 116557293027412) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 1026922976333332538) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1044925283435839508) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 117110136283283) (lf 837755297430192156) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 8634103163766457532500) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 972868789312208922) (lf 122609976631495) (lf 122609976631495)) (lf 3309885)) (node (node (lf 88521223397517) (lf 981877083783888936) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 7674521149379438624776) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 972885282792177702) (lf 15772475619) (lf 15772475619)) (lf 3408241))) (node (node (node (lf 1597587) (lf 94566053412875) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049378) (lf 918833285130944564) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 120410282221763) (lf 8191020978444014092300) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994799) (lf 999917878088810570) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695919) (lf 128649974775819) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 1053944575440011322) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027440272) (lf 6125039690877872898070) (lf 14027440272) (lf 14027440272)) (lf 3162391)) (node (node (lf 10805764233) (lf 918820092333621276) (lf 10805764233) (lf 10805764233)) (node (lf 837768498751226002) (lf 1053959968602800214) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909840411) (lf 7674728328156437577760) (lf 52232909840411) (lf 52232909840411)) (lf 3342667)) (node (node (lf 6375596055) (lf 8412697174696010661928) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1044923083607244808) (lf 5033730115) (lf 5033730115)) (node (lf 1044961022799544484) (lf 1071984265803972646) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3187075))) (node (node (node (lf 1237127) (lf 1035926879402246196) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 918833288083767348) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 972867688861040652) (lf 44535388872717) (lf 44535388872717)) (lf 1666395640378834994)) (node (node (lf 14026940557) (lf 6641584557038233780252) (lf 14026940557) (lf 14026940557)) (node (lf 96768634470564) (lf 119853210615880) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569875) (lf 972874286601994262) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 50031738724379) (lf 1035913683048071196) (lf 50031738724379) (lf 50031738724379)) (node (lf 319511) (lf 1053968764695822438) (lf 319511) (lf 319511)) (node (lf 6510338139) (lf 8781397866791225835556) (lf 6510338139) (lf 6510338139)) (lf 3490135)) (node (node (lf 53328528777233) (lf 810742497369554988) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 1044926382142177288) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288167) (lf 7674728336952530599984) (lf 135805324288167) (lf 135805324288167)) (lf 9060286475))) (node (node (node (lf 42334217707533) (lf 102262634921995) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121808009) (lf 981883682867068980) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 972888579582279692) (lf 1695823) (lf 1695823)) (lf 7449862207)) (node (node (lf 10403111059) (lf 774704904257503260) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 963882478497087564) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 8781541974282720559126) (lf 52232641470535) (lf 52232641470535)) (lf 3211569)) (node (node (lf 981886983952629915) (lf 7896017203845363302440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11584834533905444192282) (lf 7453115184498247565320) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556818512) (lf 1071975469576732708) (lf 193520556818512) (lf 193520556818512)) (lf 3391845)) (node (node (lf 12013838499) (lf 1026915279751938092) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 7674728314962298044424) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638249700) (lf 972886383914434622) (lf 15638249700) (lf 15638249700)) (lf 1053928081825431563)))) (node (node (node (node (lf 548871) (lf 954857688062918700) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 1035922480349102124) (lf 99517145063587) (lf 99517145063587)) (node (lf 1477224663142154308) (lf 5682263784414951669772) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 129207784521898) (lf 1044946177512521798) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647199) (lf 116556286296075) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 8412634134196832010298) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 972881983049285652) (lf 16040845519) (lf 16040845519)) (lf 3178765)) (node (node (lf 117110136348821) (lf 837755299040804892) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686289) (lf 1053958869091172436) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 972881983451938842) (lf 122609976533143) (lf 122609976533143)) (lf 3211591)) (node (node (lf 87971467575436) (lf 1053934678895558696) (lf 87971467575436) (lf 87971467575436)) (node (lf 516143) (lf 6125012661583527231496) (lf 516143) (lf 516143)) (node (lf 15772442787) (lf 1044943976341749798) (lf 15772442787) (lf 15772442787)) (lf 3506545))) (node (node (node (lf 1409359877) (lf 98960878764043) (lf 1409359877) (lf 1409359877)) (node (lf 6912598055) (lf 98962489540660) (lf 6912598055) (lf 6912598055)) (node (lf 129206509461699) (lf 7305586270103599759372) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407344681134) (lf 127557846040656) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 2214731789) (lf 1035953265466703883) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350181) (lf 1035940071326974024) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107603027) (lf 1044923084546768918) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 14563942549) (lf 954848889352650780) (lf 14563942549) (lf 14563942549)) (node (lf 4094074901) (lf 119854821277786) (lf 4094074901) (lf 4094074901)) (node (lf 1558297154224209946) (lf 1044946174962384928) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457357)) (node (node (lf 10805829783) (lf 1035920280117837864) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 7453223270889304653832) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 7674737340853250474026) (lf 56631493189671) (lf 56631493189671)) (lf 3416479))) (node (node (node (lf 40134925950981) (lf 1053941275965161483) (lf 40134925950981) (lf 40134925950981)) (node (lf 26940786663433) (lf 8412670159695316156468) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 972870987395973132) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859795)) (node (node (lf 11879587985) (lf 7822176177757792567324) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 125351037239368) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304900) (lf 972881983183503382) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 1026906485001322524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991273) (lf 936845487368699952) (lf 991273) (lf 991273)) (node (lf 6510338079) (lf 1044931881579446308) (lf 6510338079) (lf 6510338079)) (lf 3473755)) (node (node (lf 10805829789) (lf 810742498980167724) (lf 10805829789) (lf 10805829789)) (node (lf 55530236715013) (lf 7231916385199915925512) (lf 55530236715013) (lf 55530236715013)) (node (lf 127008828350631) (lf 1044943977012838448) (lf 127008828350631) (lf 127008828350631)) (lf 810733703893778460))) (node (node (node (lf 81000834017446539126980612) (lf 119855827861576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 98964100350004) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449747535) (lf 8781587004781436207116) (lf 7449747535) (lf 7449747535)) (lf 210014103650366)) (node (node (lf 14161240211) (lf 774704905868115996) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 112158239883340) (lf 12819226795) (lf 12819226795)) (node (lf 1540282755446358038) (lf 8191291199919214952470) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3424565)) (node (node (lf 18143888236565) (lf 8486313014205142695976) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 5903624711100845686792) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 1044928583178731558) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 15235080355) (lf 918828890037256236) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 7674737322161552801800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638249640) (lf 1044949475510583358) (lf 15638249640) (lf 15638249640)) (lf 810740300963545128)))) (node (node (node (node (lf 286739) (lf 94567060471852) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 7822257255745224917044) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 6272559594774731063308) (lf 58829979623499) (lf 58829979623499)) (node (lf 909419) (lf 999917877820375110) (lf 909419) (lf 909419))) (node (node (lf 1302673) (lf 1035947767908483083) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 8634040099078023069754) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750395977) (lf 7674737328758622568468) (lf 53331750395977) (lf 53331750395977)) (lf 3162383)) (node (node (lf 10256777031044682629126) (lf 837755300651417628) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 434227) (lf 8634058128869695373398) (lf 434227) (lf 434227)) (node (lf 8191327264458147414166) (lf 1044925284241145888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342663)) (node (node (lf 2214846491) (lf 8412634124301227360296) (lf 2214846491) (lf 2214846491)) (node (lf 105015844126878) (lf 1044919785072312328) (lf 105015844126878) (lf 105015844126878)) (node (lf 1603345245797105700) (lf 972891879862042662) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3473779))) (node (node (node (lf 2483134469) (lf 954862082686615563) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 98964100153396) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576194228418) (lf 7305604284502109274124) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 24696963152) (lf 1071984268622544976) (lf 24696963152) (lf 24696963152))) (node (node (lf 3288473609) (lf 1053968763756265483) (lf 3288473609) (lf 3288473609)) (node (lf 11068316686594672508964) (lf 116554675683400) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14430150867) (lf 7305649325995941199894) (lf 14430150867) (lf 14430150867)) (lf 3391773)) (node (node (lf 118757994446996) (lf 954848890963263516) (lf 118757994446996) (lf 118757994446996)) (node (lf 99517816152213) (lf 1053962167626055770) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 127557845647392) (lf 122610245001371) (lf 122610245001371)) (lf 3391829)) (node (node (lf 12819095707) (lf 1026913082071089192) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 8781388844198808289288) (lf 14161600707) (lf 14161600707)) (node (lf 1612349146650951718) (lf 999917875941326890) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3539325))) (node (node (node (lf 9740205152083120300038) (lf 102263641669690) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2751766537) (lf 963869282746941492) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 1044931879968833548) (lf 112713566560397) (lf 112713566560397)) (lf 991349)) (node (node (lf 1204243) (lf 8633832917002489233436) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 125352379449416) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 7305793441184017317910) (lf 119311307530437) (lf 119311307530437)) (lf 3326247)) (node (node (lf 102814874558611) (lf 6862963506918730334248) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638710399003) (lf 1071971068376105040) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245099679) (lf 972886382169604132) (lf 122610245099679) (lf 122610245099679)) (lf 3342687)) (node (node (lf 10805813393) (lf 8412553061706957799468) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 1044931879700398088) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1071975470382039088) (lf 135805189808295) (lf 135805189808295)) (lf 85770967253020))) (node (node (node (lf 112711552966797) (lf 128651921014856) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044931881915941000) (lf 8634112153373526245428) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6375989319) (lf 7305586274501646270484) (lf 6375989319) (lf 6375989319)) (lf 3260675)) (node (node (lf 46732801187861) (lf 7822230220953321111580) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 1053954471044661324) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748167) (lf 127557845565462) (lf 119311441748167) (lf 119311441748167)) (lf 3211577)) (node (node (lf 33537051025421) (lf 7527109343968265453608) (lf 33537051025421) (lf 33537051025421)) (node (lf 102816283967642) (lf 1044916486537379848) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778806307) (lf 1044931881713664038) (lf 6778806307) (lf 6778806307)) (lf 3457383)) (node (node (lf 1351717) (lf 8486457131592242069548) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 7674755336560062316552) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076604459) (lf 972886384317087812) (lf 61030076604459) (lf 61030076604459)) (lf 954855489039663144)))) (node (node (node (node (lf 1204359) (lf 1035922479140667403) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 8412553066105004310580) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 7305577262904345001996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909391) (lf 1071984267951456326) (lf 909391) (lf 909391))) (node (node (lf 1433735) (lf 126450683084807) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 1026922976333529146) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510223377) (lf 1071984264596013076) (lf 6510223377) (lf 6510223377)) (lf 3293455)) (node (node (lf 963857191810515078) (lf 1026906483658915868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170915) (lf 1053959967663194198) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1044931881311010848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490121)) (node (node (lf 2080595991) (lf 8634031081983163662376) (lf 2080595991) (lf 2080595991)) (node (lf 1450145) (lf 7231844327605877866504) (lf 1450145) (lf 1450145)) (node (lf 128108474425509) (lf 999917875672891430) (lf 128108474425509) (lf 128108474425509)) (lf 3424633))) (node (node (node (lf 188423) (lf 981883680853491723) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 918833286473154612) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 7305631306099873546252) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 1071984269562069086) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 128650914381831) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 981902372551442504) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 7674593214670058078230) (lf 14698602707) (lf 14698602707)) (lf 3178785)) (node (node (lf 1269787) (lf 963856090218020892) (lf 1269787) (lf 1269787)) (node (lf 12148048020) (lf 126451891093600) (lf 12148048020) (lf 12148048020)) (node (lf 120410617757850) (lf 7305658340891777351716) (lf 120410617757850) (lf 120410617757850)) (lf 3539285)) (node (node (lf 14966841503) (lf 810742495758942252) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 7305658325498614562824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 8781650071668893925418) (lf 135805726957799) (lf 135805726957799)) (lf 3441023))) (node (node (node (lf 221195) (lf 1035930175722176523) (lf 221195) (lf 221195)) (node (lf 128104447402149) (lf 981883681256456244) (lf 128104447402149) (lf 128104447402149)) (node (lf 936861435992506508) (lf 972885281047347212) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577781975)) (node (node (lf 10134659219) (lf 774704902646890524) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 954875277631717452) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708308) (lf 7674737329858134196246) (lf 118761551708308) (lf 118761551708308)) (lf 3391789)) (node (node (lf 120409073901723) (lf 6862999535715749363752) (lf 120409073901723) (lf 120409073901723)) (node (lf 11584834534455804051498) (lf 5903588682303826657288) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610177917086) (lf 8191291207615796346916) (lf 122610177917086) (lf 122610177917086)) (lf 3473761)) (node (node (lf 2885984291) (lf 918828887084433452) (lf 2885984291) (lf 2885984291)) (node (lf 125358017388738) (lf 972881982243979272) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076843046387410583718) (lf 7674728344649111994430) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 963856091224653852))) (node (node (node (lf 918828892453732493) (lf 1035940071326973963) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90067113590792198824411146) (lf 954865381221662778) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 7305604288900155785236) (lf 14027448519) (lf 14027448519)) (lf 3482023)) (node (node (lf 12147925139) (lf 8412526031313100505116) (lf 12147925139) (lf 12147925139)) (node (lf 3288703017) (lf 981901275053113428) (lf 3288703017) (lf 3288703017)) (node (lf 122610110881943) (lf 7231844337501482516506) (lf 122610110881943) (lf 122610110881943)) (lf 3359035)) (node (node (lf 10478020867438799962124) (lf 837761897721184296) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074925) (lf 7010438362724686807048) (lf 4094074925) (lf 4094074925)) (node (lf 15504023779) (lf 1044939578295173158) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 55528357437477) (lf 8412679162496524402732) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177349128326) (lf 1044949471886704648) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545428901930) (lf 8191291225207982391364) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1026913080728420363))))) (node (node (node (node (node (lf 155653) (lf 837764092583575563) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 94566053838892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1044957168468213768) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139978) (lf 1071984267817238596) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 385035) (lf 1035944469373550603) (lf 385035) (lf 385035)) (node (lf 129204361732267) (lf 1053944574500208698) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 7674593213570546450452) (lf 16040714443) (lf 16040714443)) (lf 3260681)) (node (node (lf 12147990677) (lf 7527109337371195686940) (lf 12147990677) (lf 12147990677)) (node (lf 11879702697) (lf 1026937271326900308) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631447) (lf 1044926383350136858) (lf 122609976631447) (lf 122609976631447)) (lf 3350935)) (node (node (lf 86322065875085) (lf 92365419773992) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 1044917586049024008) (lf 4228341791) (lf 4228341791)) (node (lf 15504007363) (lf 7674737338654227218470) (lf 15504007363) (lf 15504007363)) (lf 3441009))) (node (node (node (lf 1597603) (lf 837768490630152203) (lf 1597603) (lf 1597603)) (node (lf 1026919682631073957) (lf 954862082686779444) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 129206375243971) (lf 1044916486805815308) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407344877774) (lf 127557845991498) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 927837191354318982) (lf 8053850119) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 33538124898341) (lf 963882476215304264) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027423888) (lf 7305631311597431685142) (lf 14027423888) (lf 14027423888)) (lf 3227927)) (node (node (lf 14563942551) (lf 8412634117704157593628) (lf 14563942551) (lf 14563942551)) (node (lf 1482805) (lf 1026940568519573594) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 972886381901168672) (lf 50033349713947) (lf 50033349713947)) (lf 3375437)) (node (node (lf 6375858207) (lf 8634058103580927934504) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 6272631650169745866760) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 972874287944171562) (lf 125909249589412) (lf 125909249589412)) (lf 3219847))) (node (node (node (lf 1368199) (lf 1035926877187244043) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 7896161325630509187124) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104516) (lf 1044925282898968588) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023651)) (node (node (lf 10805715081) (lf 6862945485923151052828) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470540) (lf 1026940568519524424) (lf 96768634470540) (lf 96768634470540)) (node (lf 8043744303020015894674) (lf 1044931880639922198) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260709)) (node (node (lf 50031738740763) (lf 1053928081825988636) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228177943) (lf 666609718516678668) (lf 4228177943) (lf 4228177943)) (node (lf 6510338135) (lf 972870989006585892) (lf 6510338135) (lf 6510338135)) (lf 3359067)) (node (node (lf 1297054836638056464) (lf 8412526040109193527340) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55530505183301) (lf 8781397851398063046664) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 972885283463266352) (lf 128108608413863) (lf 128108608413863)) (lf 756690508365234204))) (node (node (node (lf 42334217805837) (lf 112159246352456) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289445) (lf 1026919677798645812) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465227) (lf 972891878117212172) (lf 5436465227) (lf 5436465227)) (lf 25636487262)) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 981896875395989580) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 7674755344256643710998) (lf 47834326425623) (lf 47834326425623)) (lf 3244337)) (node (node (lf 981886983818403986) (lf 8043591156435308150824) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276715) (lf 7674476113383164837896) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818464) (lf 1044957170347261988) (lf 193520556818464) (lf 193520556818464)) (lf 3424613)) (node (node (lf 15235063971) (lf 1053936877918814252) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 972885280778911752) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541542568) (lf 1044943977952362558) (lf 128108541542568) (lf 128108541542568)) (lf 85770967646236)))) (node (node (node (node (lf 155659) (lf 954857684640038923) (lf 155659) (lf 155659)) (node (lf 125905424130211) (lf 1053936878858616876) (lf 125905424130211) (lf 125905424130211)) (node (lf 12101424440460528091144) (lf 5903624713299868942348) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1071985919098699946) (lf 972891882009526342) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647215) (lf 117656804655190) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 918836586618650682) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 1044939577087213588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3195149)) (node (node (lf 954862087519248530) (lf 8412553052910864777244) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879653521) (lf 981902372954128470) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068439) (lf 8781587012478017601562) (lf 135804653068439) (lf 135804653068439)) (lf 3227975)) (node (node (lf 86321998758028) (lf 92367030386728) (lf 86321998758028) (lf 86321998758028)) (node (lf 516127) (lf 7010456377123196321800) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 7674755353052736733222) (lf 1876069) (lf 1876069)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 918833285130780679) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 1026919677798449204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 1044917586317459468) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407076245678) (lf 1071975472529522768) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 125352379449351) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 1053954470104891464) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 8781370837496880168982) (lf 5704933395) (lf 5704933395)) (lf 3244315)) (node (node (lf 14563844233) (lf 8412670146501176623132) (lf 14563844233) (lf 14563844233)) (node (lf 3557072917) (lf 8634103167064992415834) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 972891879459389472) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490125)) (node (node (lf 12819112095) (lf 1053934678895755304) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 7674584199774221926408) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1044943976610185258) (lf 61029808136231) (lf 61029808136231)) (lf 3441021))) (node (node (node (lf 9740061023700435124228) (lf 98964099989511) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 8634031088580233429044) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 1044928581433901068) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1859763)) (node (node (lf 14027071633) (lf 7895963154052764991516) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 128649974775880) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650685304852) (lf 8191210135125922136086) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3227943)) (node (node (lf 87421711769747) (lf 1035913684256079900) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120606761) (lf 1071953476190060592) (lf 8120606761) (lf 8120606761)) (node (lf 6376087639) (lf 7674701308757696561188) (lf 6376087639) (lf 6376087639)) (lf 3490139)) (node (node (lf 1319071) (lf 837764093523214380) (lf 1319071) (lf 1319071)) (node (lf 55531042086981) (lf 7305703361494888349704) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1044949474571059248) (lf 135805726941383) (lf 135805726941383)) (lf 810733698323546123))) (node (node (node (lf 95118293082253) (lf 9060483144) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881915957412) (lf 8486529193584326639668) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302214727) (lf 999917873928060940) (lf 5302214727) (lf 5302214727)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 6862999529118679597084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 1026932873280389196) (lf 16040452267) (lf 16040452267)) (node (lf 1540278906820018198) (lf 1044949472826228758) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3473717)) (node (node (lf 18143888236557) (lf 8633886966795087544360) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 7231790284410349322248) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913040483) (lf 7010555472807673069606) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 12013887651) (lf 8043735273822407524396) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 972886380290555912) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638233256) (lf 8781587032269226901566) (lf 15638233256) (lf 15638233256)) (lf 810740295393411083)))) (node (node (node (node (lf 548883) (lf 94564442800139) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 7896044232040197341236) (lf 99517413531813) (lf 99517413531813)) (node (lf 99739700883462732043010058) (lf 6493920523659648335884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 127557845958726) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 119855828107354) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 963872582892437562) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436448841) (lf 7674755343157132083220) (lf 5436448841) (lf 5436448841)) (lf 3211535)) (node (node (lf 10671546515) (lf 954848888547246108) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 981902374564741206) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 7305658338692754096160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408201)) (node (node (lf 2214846487) (lf 8633995053186144632872) (lf 2214846487) (lf 2214846487)) (node (lf 12819243169) (lf 8781343808202534502408) (lf 12819243169) (lf 12819243169)) (node (lf 13134604253569890156580) (lf 8191291208715307974694) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 963869285364187188) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427555) (lf 7822338320538517733428) (lf 127005338427555) (lf 127005338427555)) (node (lf 1053962173398221003) (lf 8781343810401557757964) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 24696963120) (lf 127558248759390) (lf 24696963120) (lf 24696963120))) (node (node (lf 5435957257) (lf 126451891093511) (lf 5435957257) (lf 5435957257)) (node (lf 11068316684945203691532) (lf 1026937269984591944) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14698586323) (lf 1044925283570057238) (lf 14698586323) (lf 14698586323)) (lf 3490077)) (node (node (lf 118757323341960) (lf 963856088607408156) (lf 118757323341960) (lf 118757323341960)) (node (lf 12148162724) (lf 1053967664244621408) (lf 12148162724) (lf 12148162724)) (node (lf 122060489244874) (lf 1071984265401319456) (lf 122060489244874) (lf 122060489244874)) (lf 3424597)) (node (node (lf 14966579355) (lf 1035920281325846568) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 6272640657369000624136) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 127557845729322) (lf 131407277777123) (lf 131407277777123)) (lf 3359103))) (node (node (node (lf 11342585993) (lf 918836583665713163) (lf 11342585993) (lf 11342585993)) (node (lf 3288670217) (lf 8412679166894570913844) (lf 3288670217) (lf 3288670217)) (node (lf 114912724033677) (lf 8781442889593360089100) (lf 114912724033677) (lf 114912724033677)) (lf 958565)) (node (node (lf 1543675923) (lf 756690507358601244) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1053968763756265544) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 7674728322658879438870) (lf 117112149942421) (lf 117112149942421)) (lf 3162411)) (node (node (lf 120407060603027) (lf 774711499716657192) (lf 120407060603027) (lf 120407060603027)) (node (lf 33539064422427) (lf 5460866824533992112136) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610177982670) (lf 1044943976207532068) (lf 122610177982670) (lf 122610177982670)) (lf 3375457)) (node (node (lf 1319057) (lf 8486340038001930223660) (lf 1319057) (lf 1319057)) (node (lf 125908377182403) (lf 7231979435594699227144) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 1044957171152568368) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 918820090991050759))) (node (node (node (lf 94568470151309) (lf 8053653511) (lf 94568470151309) (lf 94568470151309)) (node (lf 1400875) (lf 1035926878395613236) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1044917586854330388) (lf 7449731143) (lf 7449731143)) (lf 3318163)) (node (node (lf 10182836931262867980292) (lf 7896017197248293535772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8781505959783715651750) (lf 8634040113371674230868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 1071975468637208598) (lf 119311441748119) (lf 119311441748119)) (lf 3227961)) (node (node (lf 18143888187405) (lf 7822257249148155150376) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124085) (lf 5903633718300100444168) (lf 4094124085) (lf 4094124085)) (node (lf 7181492323) (lf 7674701309857208188966) (lf 7181492323) (lf 7181492323)) (lf 3359083)) (node (node (lf 29140078338083) (lf 8634031084182186917932) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023044291) (lf 1044946173351772168) (lf 127008023044291) (lf 127008023044291)) (node (lf 58830516477995) (lf 1044943978355015748) (lf 58830516477995) (lf 58830516477995)) (lf 963862688294420520)))) (node (node (node (node (lf 1335431) (lf 1053936879865249836) (lf 1335431) (lf 1335431)) (node (lf 810742502202319010) (lf 8486340042399976734772) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 113813212455107) (lf 7453151215494289850380) (lf 113813212455107) (lf 113813212455107)) (node (lf 909359) (lf 8191291228506517274698) (lf 909359) (lf 909359))) (node (node (lf 1695879) (lf 126452897726560) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 102262635233338) (lf 1417261) (lf 1417261)) (node (lf 14027440332) (lf 6125012669280108625942) (lf 14027440332) (lf 14027440332)) (lf 3326223)) (node (node (lf 10805764245) (lf 1053928081825792028) (lf 10805764245) (lf 10805764245)) (node (lf 12148170899) (lf 117655798022230) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 7305766425083811184672) (lf 14564384981) (lf 14564384981)) (lf 3162443)) (node (node (lf 4228112411) (lf 954855488033030184) (lf 4228112411) (lf 4228112411)) (node (lf 12752126112) (lf 7305631303900850290696) (lf 12752126112) (lf 12752126112)) (node (lf 128108474179749) (lf 127557845696550) (lf 128108474179749) (lf 128108474179749)) (lf 3449251))) (node (node (node (lf 319495) (lf 98965106982964) (lf 319495) (lf 319495)) (node (lf 1035923583082487942) (lf 8412634130898297126964) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388921925) (lf 7674566187574735667212) (lf 44535388921925) (lf 44535388921925)) (lf 811091)) (node (node (lf 9731940489) (lf 128651921129578) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 117654187327560) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 972868789043773462) (lf 14430134467) (lf 14430134467)) (lf 3211553)) (node (node (lf 32437673631771) (lf 981870487116922908) (lf 32437673631771) (lf 32437673631771)) (node (lf 417815) (lf 128650914381920) (lf 417815) (lf 417815)) (node (lf 999919527894007962) (lf 7453232293481722200100) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359063)) (node (node (lf 8191210140627843104918) (lf 7527082324569524437036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 7453232278088559411208) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1071984266072408106) (lf 131407277777095) (lf 131407277777095)) (lf 3473791))) (node (node (node (lf 352267) (lf 1053944574500093963) (lf 352267) (lf 352267)) (node (lf 97318121824393) (lf 8412697181293080428596) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968260748) (lf 1044942875085275148) (lf 114362968260748) (lf 114362968260748)) (lf 16577773782)) (node (node (lf 10403094675) (lf 7527046286976412385308) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 8634031101774372962380) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 972886381230080022) (lf 972894631594852500) (lf 972894631594852500)) (lf 3457325)) (node (node (lf 120409073868947) (lf 810740296735686696) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834534455804051482) (lf 6124949611188743929864) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122609909481630) (lf 1044949473765752868) (lf 122609909481630) (lf 122609909481630)) (lf 3490145)) (node (node (lf 2886000675) (lf 954857684640268332) (lf 2886000675) (lf 2886000675)) (node (lf 125358554259650) (lf 1044939576281907208) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870068535266164902) (lf 972885284402790462) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85770967449628))) (node (node (node (lf 112161730035853) (lf 1053954470104891403) (lf 112161730035853) (lf 112161730035853)) (node (lf 90068884478223274941366282) (lf 963872580610621498) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 6125039689778361270292) (lf 14966989007) (lf 14966989007)) (lf 3514795)) (node (node (lf 14295408787) (lf 8486313007608072929308) (lf 14295408787) (lf 14295408787)) (node (lf 3288702993) (lf 1035944469373648980) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415303) (lf 7305631313796454940698) (lf 135804250415303) (lf 135804250415303)) (lf 3391803)) (node (node (lf 10478020865789331144716) (lf 918826688061177896) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 7231799291609604079624) (lf 4094074909) (lf 4094074909)) (node (lf 15772459235) (lf 8781505954281794551846) (lf 15772459235) (lf 15772459235)) (lf 3506539)) (node (node (lf 55528894308389) (lf 8634040091381441675308) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 8781587002582412951560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630361895557480490) (lf 1044949475913236548) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1053934678895296523))))) (node (node (node (node (node (lf 286725) (lf 94567060275244) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 8634103141776224976940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 1071984263790706696) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 7674755370644922777670) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385031) (lf 1053958870097805396) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 102262635036730) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 1044926382947483668) (lf 14966972615) (lf 14966972615)) (lf 3293449)) (node (node (lf 14295474325) (lf 7822257242551085383708) (lf 14295474325) (lf 14295474325)) (node (lf 11879686313) (lf 8634112170965712289876) (lf 11879686313) (lf 11879686313)) (node (lf 118211661586583) (lf 972874286870429722) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 88521223348365) (lf 1026913080728682536) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 8781325793804024987656) (lf 516155) (lf 516155)) (node (lf 15504007331) (lf 972886382303821862) (lf 15504007331) (lf 15504007331)) (lf 3457393))) (node (node (node (lf 106663500726406) (lf 98960878764039) (lf 106663500726406) (lf 106663500726406)) (node (lf 3154452519) (lf 963869282075738164) (lf 3154452519) (lf 3154452519)) (node (lf 129207314784459) (lf 8781316788803793485836) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344877742) (lf 1044957172897398858) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187857) (lf 9060679776) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 981896874993221704) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 7674566193072293806102) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 14563860617) (lf 8633995046589074866204) (lf 14563860617) (lf 14563860617)) (node (lf 3557187605) (lf 1035947767908532314) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 1044943975939096608) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391821)) (node (node (lf 86441664369572614550798358) (lf 981877085797302312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5570617411) (lf 7231862342004387381256) (lf 5570617411) (lf 5570617411)) (node (lf 127558718357668) (lf 1044931881982099498) (lf 127558718357668) (lf 127558718357668)) (lf 3375485))) (node (node (node (lf 1630343) (lf 1053941275965161479) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 8043735278220454035508) (lf 22542605918217) (lf 22542605918217)) (node (lf 12248998395249496195084) (lf 7674593209172499939340) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2023635)) (node (node (lf 11879456905) (lf 756690504137375772) (lf 11879456905) (lf 11879456905)) (node (lf 95119165653132) (lf 1053962166686400584) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 7305766419586253045782) (lf 1744981) (lf 1744981)) (lf 3309861)) (node (node (lf 85231410240267290920763402) (lf 85769960816668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434217) (lf 936825696159399948) (lf 434217) (lf 434217)) (node (lf 53332690001951) (lf 1044928583044513828) (lf 53332690001951) (lf 53332690001951)) (lf 3391835)) (node (node (lf 1297089471455674384) (lf 8486313016404165951532) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 42336097181701) (lf 7674611221371986198536) (lf 42336097181701) (lf 42336097181701)) (node (lf 131407143526599) (lf 1044942877501194288) (lf 131407143526599) (lf 131407143526599)) (lf 774704900767711239))) (node (node (node (lf 80999653353768227677749252) (lf 116557292929096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 1035926877187604532) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465223) (lf 8191291194421656813580) (lf 5436465223) (lf 5436465223)) (lf 25636487230)) (node (node (lf 14161207443) (lf 8486276978811053899804) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 8486484170782192386124) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1044946174291296278) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 981886983952621714) (lf 810740298346299432) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911276699) (lf 1044912088490803208) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457250336) (lf 1071984265669754916) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457381)) (node (node (lf 11476983971) (lf 94566053642284) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8191237149027105013768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542568) (lf 8781541996272953114686) (lf 128108541542568) (lf 128108541542568)) (lf 85769960259595)))) (node (node (node (node (lf 286731) (lf 963864887317676076) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 837768491569725492) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477224663142137864) (lf 6051198665889813790732) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1957999) (lf 8191291226307494019142) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1035945568885194763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 954865383637680186) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 7305793440084505690132) (lf 1712209) (lf 1712209)) (lf 3244301)) (node (node (lf 47830836371475) (lf 8486340029205837201436) (lf 47830836371475) (lf 47830836371475)) (node (lf 797232803100295312) (lf 8412697199984778100822) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804116066455) (lf 127557845598234) (lf 135804116066455) (lf 135804116066455)) (lf 3260743)) (node (node (lf 87971467526284) (lf 7822338313941447966760) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819325103) (lf 7305604282303086018568) (lf 12819325103) (lf 12819325103)) (node (lf 55531981545509) (lf 972888581327110182) (lf 55531981545509) (lf 55531981545509)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 918833285130780683) (lf 4630585349) (lf 4630585349)) (node (lf 96218610196643) (lf 1035926877187407924) (lf 96218610196643) (lf 96218610196643)) (node (lf 129207314768067) (lf 6125012663782550487052) (lf 129207314768067) (lf 129207314768067)) (node (lf 1076488969238724782) (lf 1044957173300052048) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957261) (lf 125353386246244) (lf 5435957261) (lf 5435957261)) (node (lf 33538393350157) (lf 112158239719496) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 6125057705276382412822) (lf 6107619411) (lf 6107619411)) (lf 3277083)) (node (node (lf 14563942537) (lf 8486457122796149047324) (lf 14563942537) (lf 14563942537)) (node (lf 33538661720085) (lf 1026940569861783642) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765570287405265141786) (lf 1044949473497317408) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3539277)) (node (node (lf 14966595743) (lf 92367030583336) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 972867688592605192) (lf 15235326147) (lf 15235326147)) (node (lf 1612349146651181126) (lf 8191291210914331230250) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3473789))) (node (node (node (lf 9740205138888510980100) (lf 98965107179572) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288670245) (lf 954862085102796852) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 7674638245168773726220) (lf 114912724082885) (lf 114912724082885)) (lf 1728691)) (node (node (lf 14027202705) (lf 756690505747988508) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 8053850184) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 1044939577221431318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260711)) (node (node (lf 102815008792731) (lf 1053928082765594652) (lf 102815008792731) (lf 102815008792731)) (node (lf 171531867422760) (lf 936853183950094398) (lf 171531867422760) (lf 171531867422760)) (node (lf 105784551419033653416149022) (lf 1044939578160955428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539291)) (node (node (lf 10805813393) (lf 7822257251347178405932) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021381) (lf 7674638242969750470664) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 999917876343980080) (lf 135805726941351) (lf 135805726941351)) (lf 837755296490422279))) (node (node (node (lf 112710479126669) (lf 125353386082376) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044928033423917192) (lf 8634103146174271488052) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989323) (lf 127557845483532) (lf 6375989323) (lf 6375989323)) (lf 3195139)) (node (node (lf 1220629) (lf 810733699665920028) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 8634112166567665778764) (lf 12819226791) (lf 12819226791)) (node (lf 1540282755446259734) (lf 8781587010278994346006) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 3522869)) (node (node (lf 15944730714125) (lf 810740299956912168) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 7305577260705321746440) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181475939) (lf 7674638259462424887334) (lf 7181475939) (lf 7181475939)) (lf 3408231)) (node (node (lf 15235113123) (lf 954857685445673004) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 8191246156226359771144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 127557845893182) (lf 1925227) (lf 1925227)) (lf 837761898727817256)))) (node (node (node (node (lf 548899) (lf 1026915282100977708) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 8043618184630142189620) (lf 125905692598437) (lf 125905692598437)) (node (lf 99740291179273090748661770) (lf 7010429357724455305228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960495) (lf 1071975471858434118) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695889) (lf 119854821228555) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 8634058113476532584506) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6510223437) (lf 1044949472692011028) (lf 6510223437) (lf 6510223437)) (lf 3244303)) (node (node (lf 14429642899) (lf 981870486714122268) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 1026938369496318038) (lf 483379) (lf 483379)) (node (lf 9076770979996205891734) (lf 972868789714862112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424585)) (node (node (lf 4228128799) (lf 918826691014000680) (lf 4228128799) (lf 4228128799)) (node (lf 1564849) (lf 6125039683181291503624) (lf 1564849) (lf 1564849)) (node (lf 1603345245796859940) (lf 1044949473899970598) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 981883680853491719) (lf 4630683653) (lf 4630683653)) (node (lf 783718705347707014) (lf 7896125296833490157620) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1053962173263995074) (lf 6125039685380314759180) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 202317522141232) (lf 1071978771601277022) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 3288604689) (lf 126452897874022) (lf 3288604689) (lf 3288604689)) (node (lf 11068316686594672459788) (lf 1053958868151468104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14295916739) (lf 6494001593950499291158) (lf 14295916739) (lf 14295916739)) (lf 3522845)) (node (node (lf 118757994446984) (lf 8412679153700431380508) (lf 118757994446984) (lf 118757994446984)) (node (lf 12148162708) (lf 125352379449440) (lf 12148162708) (lf 12148162708)) (node (lf 122060489244826) (lf 6272640672762163413028) (lf 122060489244826) (lf 122060489244826)) (lf 3473749)) (node (node (lf 12819095703) (lf 1053934679835361320) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 7010510420318724866056) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 1071975469979385898) (lf 128108608643271) (lf 128108608643271)) (lf 3383707))) (node (node (node (lf 92368641532038) (lf 954865384644313146) (lf 92368641532038) (lf 92368641532038)) (node (lf 97318121824421) (lf 8634040095779488186420) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260804) (lf 972881982512414732) (lf 114362968260804) (lf 114362968260804)) (lf 958549)) (node (node (lf 1812111379) (lf 6641602571436743295004) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 126451891093576) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 972885281718435862) (lf 119311307415701) (lf 119311307415701)) (lf 3195179)) (node (node (lf 120409073885339) (lf 8633850937998068514856) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 5534653800828964536328) (lf 34638576050203) (lf 34638576050203)) (node (lf 1004422578034032798) (lf 7674755351953225105444) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408225)) (node (node (lf 1335331) (lf 8633913990591875072044) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 7305766411889671651336) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 1071984266475061296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 918820090991050763))) (node (node (node (lf 112160656195725) (lf 9060679752) (lf 112160656195725) (lf 112160656195725)) (node (lf 32438613270563) (lf 1053941276905127988) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449862223) (lf 6125012668180596998164) (lf 7449862223) (lf 7449862223)) (lf 3326211)) (node (node (lf 10182981046450943836164) (lf 8043591149838238384156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450033) (lf 963886876543598676) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 1071984264730230806) (lf 122610110881991) (lf 122610110881991)) (lf 3277113)) (node (node (lf 33537319477269) (lf 8412553059507934543912) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124077) (lf 6124994647185017716744) (lf 4094124077) (lf 4094124077)) (node (lf 7181459523) (lf 972881984257245222) (lf 7181459523) (lf 7181459523)) (lf 3391851)) (node (node (lf 55528894275619) (lf 954857687056285740) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 972891877848776712) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098570) (lf 7674755369545411149892) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 92368037216296)))) (node (node (node (node (lf 1597575) (lf 94566053412871) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102818) (lf 8633913994989921583156) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 120410416455883) (lf 7674512144379207122956) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960551) (lf 1044949476315889738) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 126450683084811) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 1026922977675739194) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199888) (lf 7305604289999667413014) (lf 114912791199888) (lf 114912791199888)) (lf 3195157)) (node (node (lf 10134659209) (lf 85769960620060) (lf 10134659209) (lf 10134659209)) (node (lf 12550824099) (lf 1026938370838528086) (lf 12550824099) (lf 12550824099)) (node (lf 14564376788) (lf 7674701306558673305632) (lf 14564376788) (lf 14564376788)) (lf 3195211)) (node (node (lf 6375596059) (lf 8412679160297501147176) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 7674566185375712411656) (lf 1597507) (lf 1597507)) (node (lf 127558718603460) (lf 1071975469710950438) (lf 127558718603460) (lf 127558718603460)) (lf 3473785))) (node (node (node (lf 581639) (lf 1026919677798285319) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 8486421107193269551156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 6125057699778824273932) (lf 44535388921869) (lf 44535388921869)) (lf 811059)) (node (node (lf 10805715085) (lf 128650914381835) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 1053959967663112264) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 8191102048734865047574) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 50029859676187) (lf 981870488727535644) (lf 50029859676187) (lf 50029859676187)) (node (lf 516135) (lf 1035953266674679908) (lf 516135) (lf 516135)) (node (lf 1826911) (lf 7674593222366639472676) (lf 1826911) (lf 1826911)) (lf 3408215)) (node (node (lf 1318945) (lf 7822230229749414133804) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 7674593206973476683784) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777063) (lf 1044939578966261808) (lf 131407277777063) (lf 131407277777063)) (lf 3506559))) (node (node (node (lf 614411) (lf 102262634921991) (lf 614411) (lf 614411)) (node (lf 128104984289447) (lf 8486484157588052852788) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713499443340) (lf 972886380558991372) (lf 112713499443340) (lf 112713499443340)) (lf 25233924212)) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 954875279242330188) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 8191246163922941165590) (lf 117112082825364) (lf 117112082825364)) (lf 3522861)) (node (node (lf 837756402579759250) (lf 7527082322370501181480) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834534455803985946) (lf 7231754255613330292744) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1004422578034032798) (lf 8781587017975575740452) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3514795)) (node (node (lf 11208532131) (lf 981879282807144492) (lf 11208532131) (lf 11208532131)) (node (lf 125358554316997) (lf 8781505937789120135176) (lf 125358554316997) (lf 125358554316997)) (node (lf 9076870067985174806694) (lf 1044942878440718398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035913683047514123))) (node (node (node (lf 139275) (lf 112159246712908) (lf 139275) (lf 139275)) (node (lf 90068884532267570048622602) (lf 981886979388538938) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 7231844334202947633172) (lf 16040730831) (lf 16040730831)) (lf 3178761)) (node (node (lf 99516339626131) (lf 8633886960198017777692) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288670225) (lf 1053958868151566420) (lf 3288670225) (lf 3288670225)) (node (lf 119311441649815) (lf 972867689800564762) (lf 119311441649815) (lf 119311441649815)) (lf 3473723)) (node (node (lf 10478020867438799912972) (lf 954855485617012776) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094009373) (lf 7305586267904576503816) (lf 4094009373) (lf 4094009373)) (node (lf 15369789635) (lf 7305793449980110340134) (lf 15369789635) (lf 15369789635)) (lf 3285391)) (node (node (lf 29140078338053) (lf 963864886311043116) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035945575865442438) (lf 999917873659625480) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962027) (lf 999917877686157380) (lf 131407411962027) (lf 131407411962027)) (lf 92368037412904))))))
set_option maxRecDepth 524288 in
private def p38100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc37b46c18efe1b02337c7a50cdd1b0e3d286c28cc31ecc33047a78f6219823c9c7a90cc11e363d386608e071ebc33046b98f5a1982321c7930c8519de3c6864287031c0c1c041a78d72069a00cc677003119ce33980188ce319c400c466f8cde006279bc0b100723cda7d2c1931f493d360228f4c9ccb011c7324fad819239b211bc045046d08fe022823e8477011411d4239808a08e211ec04504790fee02383fa8237010c08d43fd808e0ff21ffc04707fd0fe602383f89d0b0ec47424fab819239da720c0451c813ea61798f3e9f4f15fc1dd4f379e6e01327d2c05b01ae05ac0a34fa38b12009a36ec7890db93e862be860a9e470b4405b83008dab1b5413e46d79e461b5a200c04708013e7e2ad855d13f312ec29d47238a8a27e2354c7050e451a2e34587a30d513e760da8f8e9f37008c1ee40578082015a7ccc1ab01493e5e0ef821e8a4b149472c4f95890e177a34cc2ad015a1b82047c699011d3e4e0678f9188f602927c7c0cf1f1b11f40524f8b84d2015a349c039011e00e434987a30cfe013412082369f131c2433f4f878072017c33a8f789ee70e947b94b13965215145894f85819e3c7a7c1c70b0e3f1e9438f4f1f85c20292386c08f1e3e044a34bc08f0d261a5c3d187950cfe1c34027800907cd3e0602282e301493dfe2f88e589eef3ddc21c4f7d805201aa7bcc46500720e947bc4f7b80723de620383e89eef007c052469d8d3a023a7bac03902253dce2f9841a9ee30a7c1804f6f8d26023a77dcefb04591e3e3d5878f0c853db60f082c89ed700e4123802d00993da634186e49e0f023c78381c69ecf1a943564f0f8032023c787866e9ecb08847b1c1e105891c4e38287129ec30af47afc1e104391a5634a808e9e230d5c0478f11028d3cde79b81c49ebb1a0c347427b86ae09ea7adc4af0a8214a2777c0451ddd3d6602e827a9eaf1ee437ec7ab0df93d5602080c700ad3d4e2a18ede9ea3030415f80749e9f07440c44f4d85c608da7a5c6610f321eac3d44f498a360494288467d8cfa1ce2777c2e31ddd3d1e3dc87478f561d1a3cdc79d0f351a6e34d808e9d371d0c3af87be8e671eac39946d58daa3a6c1804f458a8a19a27a1c1b307253d0618b838706b93c6e05f8f1a8f6b1edc3da86689e7f11fc0524f3d8916156a79dc0bd00e93ce63d186d48d9b1e543664f378d7e1a0e3ca86828df71edc37d4f3581420e4a346c7a50d19396632186611cb21e32799c6691e63198472c87b49e5f39243b04f298b263c163218f050ec13c7602e803d03ba3ca413e86cb0da31e9436b46c9807a3ca233cc3c51d1919d6389808f0cf21a72336c6c90da219b433a867f0e223c72796c697011d3c7678e80509e571e543864f2983ba08b2793c3a509ce0fba792c06706021a34791c7a50dc53c8623c80a48d4b1e543524f1f8d4a1e5434b46e78cea1b9a78ec00907d13c6e0c380748d471e8c3514f19807600b40588ef7809a023c77b867e8d5f1dfc3574f178e121aea78ac7a30d911aae3d286aa8e131e8c3844f13811e3c463558f0f8f4a1a52786c0b71e170714784c08f1e0f3bdc35d469f838a03d435e87a50d3d3c163db878c9e0702dc3704f018cea1b4277fc7b90eef1eac3bb4efd8172071277dc6d1011e19d434d4ef981c6059a370c301011e1b8477bc7a30d253bd60498ef3812a0e4a778c04505de3bbe0ef82369ddb1ef43c3c6350cf719ec3c34eeb8cce3ba6725865e9dcf009410e4ee5818e0c3a771c48f08ad3b8610c83349dbf12642524edd83d207ac328467d8cfa1e8276dc055026d3b6603784609daf073c0c746e98f561ba2766c0a30ab9159e33085671d9a1ea276ace87004d3b4e0828ed186320cda767c5630e663b363d587569d97073c764c10703113b1e259851d1d13041c26d46eb8cc23a243754ec586323b0e08483369c2f0f9470b47918f22190a39ac79d0e693b0639887458f6e1d1275fc7310e7b1edc39e4ebd86de0dc418f82949d771e743754eb983a601bc0c54eb785d60a4a75ac2e905293ace1eb84569d63109c22b4eaf8cca18cc756c7b50f6e1e02252c65f0ac61e6c3ce8758893b127404b84a49d57195c25484ca9d53008c1ec4ea783c607841b94ea586de0dcc751c1e11d430bac14a4e9f8a16140c0764e9d89020ec421c4e9b8f461b8274cc093012e156a74bc04707f6196c1fc46a78efe1a9a74ac5b70b821942749c31906693a460d7855a9d1f02740134e8d8caa165c745c6610eca3a263ce87ac9d0f078c0f286508a27196c289804709020fea742c04709020fe2741c48b01493a0607084c49cff191432585149cfb06bc2ab4e7b88fa128a73cc041018e098c02b4e778082099c02b4e7581f6083c0134e7385ce18b228cc5190c8e144a738c47d0946024c2ad4e678756399a737c47b0ab3011c1d483fa8aab156405085549cdb11ec2514e6b8082032402b4e69835e11f42ad4e67889e11e42184e6588f60fe2731c4bd097e193c19a8e618426009a72fc4131cbb149c72dc6610e8a39663db87a69caf079c1494e55882617ea729c7990ec71eac3b14e518cc21b743c487ae9c9f104c2964e4d81c203ac0c44e4b8f2e39263db87b49c8f03ac0b04e458c96191c2ed85d505e208da721c4b70972009a720c1e705d208fa71fc541095e149a32fc6530cbd38f624a849915d5) (ReplayFast.packedGroup 6 0x7cc19a48ab88a2127244fc7030cf618e2449c453111f0eac1ec4447888e22e2442c64d0b4921ee39c87a690e312d426d4447888e1f7e3cc865e888f111c45587770fbe406c459481b9c9240923efc44711561d1c39387632076017c02c889f0fbe221482284df077a1dec2c8865f10f615ac3cf867b10e2178c24c86330c1e1814229844f18d11f7e22388ab0e8e1c9c81d865300b6017c808875f203a197c449907f10f61e84213881b0eba216c1de8eb12062123c3ef85630ad214fc0bb888f0a69216e39987630b2218f4265452f8a9a14ba422c4b509bd111e44f865f0f321d1c393903b20ee2214223884510f60f0c4384845888e0ef432f903b0f421d7483e907f103640c43ef837d06f2211442d821b21030c6419c503180e640c283fc37b06ee2114768885aa0fb197c83dc79920f3194c3af444780be197c3cc874700b640ec3939077110a404444987971c921ddc399805d0996129c31e844710f641b42fe88b2a0db15f4213853520da1812812c60f0cc9111e32f87990e4e017c02c9025088d41de02f8059208a137c1de83d710e221ec2498446a0eb12d4839c3d709bd41c639387568bf71e343a985faa0df086419d506d8c1e41ae29f8664a0d31c0c3b985fca0cf12cc26d506582ae418e213853aa0c314fc334505f87ae169282ec28b06e5416e30985faa07740ec44f50598afa181281dd03b209b1d64821c79b0cbd40ee077903b209a221444790431126017c02c805d0ac614fc32f87990e4e1ccc3bb84cd0c7a11242fe887b1166415e2138534a0ab1d4c392488fa086224c25384bb099a223c829c7330a8a413a828c543209f1d5c2b1504d82120d24422504b82ae14da824c581004d411e2a1852aa08b016c02f84a7096a14b4449504380b6017c820d011095640fe3a4903d8e6a133281dc49910e140e62c0857f004d40de3a9878ca06b123c2b15033899a132c07783bd2063063c23081bf091e15a2817c4b50a6940b6079817ca0570a2c30350298afa16821b0c78d062a1bec1b04f4b9e96197a813c28b06d940962498870a0470c641b65021862a0d8280fc1e10529407602f8059202d406e02f805d202940663cd8778a02f125c22450158ade17f2809c317070e0d8a808c4ab0a593d0e17583691e851c4601e87111e563c04796800f0459403e02f84710e39403605f80a4a0173ae40524c4f816a02a40598c4ea0130fa47c4cf8900a13e360d780cd1f19401e2c18604a00b3e24027500385ce11fc31450018aa23ffe25d85349ffb06c4071815e9ff703a418c815e9fcb031c7f24ff98b3a0f6a7fbc11b09f604e27fac225043e0c6c19b406b815e00d4221806a9f47057c0b180eb0a6938262c58fa29c0f382423484731c0d382670e84671c11171e2e385cd0ca13fce1da83b30ca13c4602e82d71e213fc622b80789fdf3c941ec4fed88f60fea7f5c47f0c593fa625984d89fcf1dd43a485269fcb09a402b4fc983263f227f1c48907f51bae37583309fc309941874fdf808606dc0524fdd8f1e1ee43344fdb8afa167a362c6f70d893f66173830e9f33010c7cc4fd7853a0c3a3d8c3250f613f561c880a49fa7182c32681e50afa0cdc11046918d22019a741c1bb1d053f46316862b0b06182a7e7c0db02353ea60db80431f513f362d483fa9f973c941ee4fc9805205b479b4fc79f720d6a7e2c48b1f613f0e1d483f89d070bcc741468f80ce03d4350868e9f83160c2ed4fbf88fa15727dec31506b501a622180689f7711ec24f4fb98df61e327dbc3a909ee0fe27dac3a907b13ece01283da9f630bcc3164faf9d4e08727c9c4e10aad3e2e305857d0b16088a7c3c35107253df674382229ef712242ac46d580ba1b527bac59d07b93dce05e80568d231a4436081c49edf0ea41ee4f2780ba0a7c0ed86d49e4b0ebc1d686509e3b1e9c78cc75d0ac53bee0568033055a1eba3dbc4450f671cb43d347b1853a0872349c0450d251b5616686d48f5f0164792469980b21a623d6c03d1df51eae2368f868cdb00fc33647a9832a3c62289c5130a2909ee02e827a8f4b017c7b947a388de3c9a3cec0471f151e560238f928f2706547ba479188ce3dea3c4c0591ef91dfe16a8f1c80a300e4028404d80720132027c039009d014e01c80528b2b19542ca414780b6051a035c05900d509f602e827c8293016c0a4414b80b6052a1f5c03f07d50fa601f83e880cf0164033441780be105a1f3c03f07cd0fbe01f83ee87db00fc1f6422d807a08b2089c03b0225105602f84148833017c20c406980b201a23bdc49708890cc632c833089a3195c26844cf8cae133a266c65709990a0602e82808837017c20d44cb8cae132a13fc05d04fd165e32a85968b2319542c845938caa164a3bac79d0f211dc63ce87708e831e743a047178f3a1c5a3b2c79d0ec91d7e3d587928e4f1eac39346db8f561b6a359c7ab0d6519c63ca86708deb1e5437a46a18f2a1a8238ec7a31edd1c1e3d1871c834f1c1c0d347018e0e1c02377c7070ddd1b7e38386de8d6f1c1c35b475d8ebe1d723a6c75f0e991d0e3af87428e731d7c39c472d8ebe1cb238dc75f0e351ad63af86b48ee71e243bd476d8f121dca395c7890e551c663c487188ecf1e243b346778f6e19da3a9c7b70ee91d463db876c8e0b1c143a943818ea20e0237cc7510df11b1e3a886c68def)) (q (ReplayFast.packedGroup 6 0xdfc4e54c5798ae342a350c4070d412b5630c861315a9486e1b982b91d49471e60091c71c2948661e683c912f9485e58483cd15e148562cb9213a28218d2298c0eb0a61484605e8076a41f078410f520d896a14da905c1b5210d48263288f25240f161c01352059dd21992901c3a91cc948061b98392a3ff16f47f14eb583ce3ad28fec0b1009947ee24185330ab547e62c484250c0947de01580b30099189e0ef823e8c4b18940518626a3eb0a2c16150978ada426c30c9096a3e71914325825f1dba0b8c11c4f679ece052a8f8c6c30d9547be02d80d903363c3a8f6d1c3060146362d6918ca3a7010c8e98405080e33528f5c40317f147a60c18076a3cf12ac26551e5894e146a8e0c1d92381431e8638568a3c714cc0b051e1832a02dc38651df82ea1a460558690a3bb131432851db8086011c28c809d013221c42ad51d9834637d627381128d4337d42048e1081ef00c40b780f680d31a843564037806e01a28ebc59f173f192c26f4b9d8966137a5cdcb9b173e100c5ce51d5808e011432d85daa3a7010c0208b7d23a3100c5c150d3a1a618ca8e7c6190b5d473602380430c96191428d51b7a36e102a8e5c64f0c92146a8e4c4051c01471e2038e2aa38b07743d646c985aa1b228e1c6c30dc547061219190a37f2fcc2208b64a37b1e6439984d08e1f1c3c79586a71e5a003408951bb8af616828dcc64b0c8a145a8dbc71b0f4146d62f685eb0af616928d9c56d0b21177632d91a88bb3177432285d8a363065467c50f180523bda7bac01f1ee933f629a8160986730cc67e816f187530ce0ba816b18652e26213860496d701cc23046758cea0fba5b4c3a508292d6e0cd90f096b32d645b58b5502da2da25accb5916b605bc5c44b5982ea05ac5ac51af8402165a8d6c017000e4022647c047235a101c2048c8ea35b011c0208b6d96de100c5b651ab880e30128d4c047008612cc28b4d89808e01140218cdf068636228d3c157031146962098448910b221419a51a3808e01148d0c57b0bb5467e1e48d7ea33b4574827519b8e7a1d52675cd95068633aa8ccc09d0122128a8cbc6850e1e101c1f391958012013a8c9c6010c0617528c8c2cf0f591a2e336822c815f03a406f818880d302bc0cf816f0a4601a43459180a31f07648c6c2dd0459462e74783faa313171487a518785de0e4a8c2c45323070eac2184f0b832e3c2a8c0c0d702de0522298c53102cd45fe76e8236a2fb148c0a5517b817e060c03a5179897a45de1dc8650a2eb02448b9c3ab004d45c620f9000a2df09d4208860ca2db1c0c3b985f68e971dcc3a5516b808a02928b4c3c922cf15bc2c85165878a16428b1c1ad2189457e2a1915f0c7a45862fb8eff0cc9457e2a190af229945761e4885a899318f42648594a2a70dfc8a9515b80f2062a8acc42708bd455e3968768a2ab223c2cf515380ca4546381872b0899453e210845ca08b184c2b790450bed45362a18526a2971ecc3bd51498c2215d42fb514780e60b128a2c2f70c6933de67b83431b45450e31a909b22831d943c24d39868234e26bec3431af944fe2ba8e58a27b195c8974d79892a18ca666cccd068635e289dc4971e3944e629f8538a26f431c2b251358c12182c2c1862ca267392433351318e72132a897c31719170e1c645512d821241ba895c37720f944a63268334a24f1334892c73922471e8432f512181de063288fc6610d6e05f288ec56f0b25446e2098526a23312ac2664ebf9d7e133239dc6ef0e75445e014804c8b6b16d432851158e06444e33d8632a2231dcc37f47878f0e1c0a887c7030ece1642886c7730bf13f1e81b85f899170ddc7e34c57991605bc62b46f98df21a1a885c1431f720d72884c5430a513d76014804f1eba1e22883c2f70c6d441633d8702a07b40f435c510390f6132a880c2e903ce08e24ccc2e303be095c11c498f9332263c1e2897ea1ff18f427450fd8c3e43ee3af87b90ccd3f1e13c8fc6a1f307b40f78650a1ef19440f78372a1eb077c12d82389f0711b41d283ef1f06106a879c5ad07d943c606c870ca1df017c237871ca1db030415d8078a1d706cc1b4815ea1d3032c0d680a4a1cf032c872c1af0149438e24483fea1c30b8415c90df83c20a4a86ed0dd17a609346b950dd849209545e150db897a14241da8650a19f010c86750d98976412a86bc56f0b29435631a90d38cf61e7a802d00507cd43467a3852880331aa400c50cf808e1462866c0cd017e307a7c4c467080e3e241f650cb880e0fb2864c5d1047d431e3ae87a6a18b0bac05240d581aa0364605470d80761c32861c19b028e3d9c08950c1812e02543154f59861601c416246d7859a0c0436b8f58a17f0b340ed829f04f942f604b8056a17706c4071811aa17313dc24383fea0ef120483b50b786d23ada85ac5f921670e0c858c27506d942be3a687bf215b184c33250ab818201e2725ce4b0cd142a6039818ea14f0b941c950a5891639ca851ce490cc9428624c8eaea13f125c757509d868232f284dc56d0b25426625484cca12f16c43a88760a11f12a48474f298ada3ca284ac5451e8a424e2b290918eba1efa847cf45099a423639a87baa117041419b5089897614da843c0dd02bd42163098666a10712d426c507f8ad6181283bc3b107f541162c8903b8eca1de2818c073059122e643d84d09167) (q (ReplayFast.packedGroup 6 0x4e969708e9d0822129c323864b0c9e12dc2d28439014612149488e4303be3a9c1b685df02760e0c296874d0f7e49f45a153a386f63d2a9c7c3d709be4b84326858107723a8421c80dd014211e49c781608a5f04ec29753a186fa4e7e1bd88e8a6c30f149b0537d86f608049be52fb8a864bea9cec057026d4e6e75d93998c7e0cc29cbc37b11d54d9e9b38b30a72b030403a53938a9a150c58e53919cb645329c7c027075611840c284de9d430dcc750836ea71b0df41bd88e4a717124c2b153898c8245329c3c593270b394c32f53838c824dea9c0c38306e14dfe326836ca6fb1ae49bdcebb0eca0cc49b68594a6f30ef426f536f86fe4dba9bbc581041a168286bc3bd21ad4dd632d8650a6e708c42c381f0a6e30eac1ed536f80ca112c0be936d877a03bc26f536b8a3a2c7a9b4d14916754afe95f8668a6cf187c9419148a5234a4414a535ba2923bfc9ad5131879245a48988768867b0cf4275530da61a197a9b2c37b0f4d4d8e0e8818e955b0f341e48aaca6c3124c6fd52918b024a429afca0114c22ccc1bd907ca6bb03bc198535b8c3e19929acc4ab22054d5e1e6885a92d30d2c4b453558cae4a949628e5a864f1ae43b2832726a7132472c535186f64ce29a7c31106e54d361b38650a6534ca43b442b1879a1de43be87650e5a4874158844aa6971514332534986922832824d0490b414a8e3ae87430e724a8a9a3c5451e654a8e25485452545458e20f8157249614dc325864f1d4a0dbc2d282eb08a60a540c58eb9003a458a9a2c6571e95440e32b9102a68701840bf5341a166199a99fc38306d94cf630f8a74a677112c8ab8594a6730f3432b87a70d7241a4396876508960a9c90e5177876e45da99bc7030ee6452299ac13b0a6d4b369668330a66701942255331a48a055c0e8818aa65f0c4c375532d9ca20ad2995c21705854ca639c84d0a64f216c3ef532584e64844164532382764222990c4c302ba14da98fc06105914c762a29136a6370ec42408432a633193c1b7531786da06cc0b053158ade4c4e7458592a2db15bc8b65311889e11e426c84b7096a10e2987c11d0a314c363cc87471c7d4c2e23c84a2a613025c21c53078cb6177a982ca7725a229ca93ad27522914c0e2a68526a60342442b152ffa516298297ec43908f21182826d04d0ac94bee2a28b0ea5f30aec1ce52f78ef21d948b352f58ca6195453852f38ca6196442752d5813e028496a52f18e8e413a977c02102cd4b8600f92e0a5db0c1c16452eb897a009a961d2c314d54ba62cf85a5042e17aa973c7530f014b960e480a4a5c7053c0c552e1813a10e2819c7990f421ccc3ae9032a4ef0de447b5259a4ee496296fc65b0a214b7639c8768a5b7396c80852d987720eac2cf52d783de07842d052d58536009421c52ad948e4ab452652c589564a949628748a5a70ef42cf52d18c323baa967c1b101c60582945c54325154b3632084cca59707cc1de85a4a593033425152c7890a18aa962c7350656133295cd2b916654b0e8af8a62a58345e421c52bf870604ec1b752bd8ada443a95dc499218d4ae672d92a4a56f1ddc95ac7830c654ace24c8632a5630c1c10b82c8a55f186433252ada2be2922918c56f24614aae84d8635048616c2954c49914614a9e3a3914ca54b12ac8a652a3899613a42018562a543009c190929f897e1942760d14d1d82132a70bcab91612385c57b4b198a9a2c6294ecb3d0a862cca94dc94b0696234294cc7450ea9488e9118136a52f0d2c4ad502186ea408294ac30b05914a4e3099204a52307842d2528f87923aaa946c7311c9249f2945cedf14614a263098eeaa50f15bc3c75285a0b6184c941c77325031ef4333527f8ca6195c527527d8c32199a93dc37506fa242a93cc349167949de1ba837d122149d680c865ea4e740ec2c9527181e6253a937c1bf073949b632a9068a4d7126431c526980ae04c2933c1e705d20a6a932c0dd0219498e07992618692222270bc61f1c2d497e1a48b0aa4bb3d5c333436186ea0d82834c56f20d1447e32b837d01e6447a92dc2ed0c5525b653b834b12d9496650f837911fd40de81b905a9fef06e47fb4f11833a3c423d7c0ad0f5d465e05a91969f1302d47c447ab816a1eaa350c48f0d41495e015804c81ef035c07b51c9a39238528afc61322bd45f60cf917ca1e711d48795255819e3eea874c2e521d1491e0d7855ca18703648614fe1819e3f82297c4af0a5d09ee16b827a8f4b11b43d247a3807e1e8a8fdc1b523f5478e0da91e2a30f06dc8c350c985e243223cec0c70f391e260548788a3e70dd49234531836a14c272bc5b923e536ae1748e569b5336ac6d48405178d49169228078a4a710d421984b50756137a928c3db09b1493e2d6868aa49b055c29c524b82ae492629b864f06e5491e02d805d2041491604a8097052a009421952438916490617680a49f6f121c7db523f892e158a91ec6610d6e05ea91dc65906ea1c0a91cc201056948de0ab920ca46b0a0c05252338e061cac224523183fa164a917ce490e4948b60fd909aa4570b8c11e46978d2e000c0089004a453077c11d52278c9a176a912c31906dd3bbe12b8eeea4473f3c09c5221818601ea791c29f1e45487e24282ed0c0218a2345d1ad0d153afe24581bb0ab513b62548ebf09d948761e690d689db12a42764d0b86fa) (ReplayFast.packedGroup 6 0x3abaa02cedf14ed4fde9fb8a6aa8070c64a00c10b066d4ffe20993a0a7fb15142a18a50a7bf4f7c9fb92ff27f7184c32f92050f3e150c33d8a3927f3125c31953f7947629a4515861321a7197c24a90d2a7eb150c9f9c61321414fc61c1839ca7df107425153eda5124c12765cec71d9547362ad91cc9d97041c76553eb88264b129f4c09b05294f9e0c4818d03a601e29f2c2f707394f760d681889d974f749e98ecaa7c70b849f0c0c1061d4f7e53b8a631486104c96153d383a2063c03c90bb27a54f7608381d109be063c0c4864b00de417c2cf8e77217604c29edd3d106dd4f669e8802702a63a829ebc0970aad4f565018f5b13fd4f4e05e8130a7a30c7c19080269d97041c0c68ecb00f14bf697e845ea79f117c9e6c0c309454f2e13a837093db27b425a93c382ae14ec91b848313de3b1c2ae53c1a7824f2c9e153c18cb24f029e5c613213d4f2621180270136197c75e879707061ed29e3c3d7278b0eac21953c38cb227ac557837b1c7a3c729e0caf3141a125c1bd8f1ca77f0c7c2c0865096734abc59c53bd8a824bc471f53bb8a8a42b29d7c54327013c663d385451e314eb63098499271142d6209915e9e2315d430f90b50ccd395622290710ac527b61a48f1113da0dec50149ed9e220d2472a89ed1666184c32c8ae90e06444e24b911293db27b4759848f1666184c75785451d8e2c52788c3491caa27b42a193af06f63c449d6915f082627aa9d6ceb3275a123c9dcc75b0cf64ede3098632a75f150c32c878d0f4e39243ae93ad215a19643d3875d0a8648fc57953ada06a3aca980c545260219929d0c4931c394e4630c8eaea71f041c9b153818f1a39248564e559caa4e029c4c6332087410c3c2538186922caa72ad279069227b49c093890cb21c0c3c687731c921d1457586130826395484285f704ea0e0c31e83710276393a9c0c65927024e261bd8a04a7033acc24793698c2644529afc47f09454d561908650a693186431953458bb6175c57cc48907f127b64f6848323f6156c4f7c09f03763af24f6c32515f112c6258841115f24dbc9a289ed22be27ba9a2c4b115f244841bd865908224b14998c34915f544861a48b0095f32be4890923709624cc41a48a02a66310448af4af98962448491b837b0cb2104438186610ee619ec37792c50c2640dc57c85f7086e18fc1db83ab09be03bc981c331053e18d2962c78d0e8a1c0c3b98543208e453409d863d0bfa3ccc938c27527012be630983d715f216940f99271173a03bc189834906622b249c486eca4e3184c1a48b150a8a3abc24c8ac8a243448492fc3491409448691b84b106f619643818773224210dc1db83ab2467041c26f512188220f5c57c83490b3e4da42f08dfa9e973a1c10e4dfb868e26ba57cc64b271d207609d852c8d3312bc98144b1a69212c434c881d24be4e8432c8af904021ae439a8ebb274237ec07992cc9bf741f44a74af98cb23d2c5a04a018cb21ae43818ebb0dba0cc415a8061224122ee0778887837e062240ec699096249e4443881d11760edc1d5904b086a2be423c837b140e27a45008497079a150c6fd481d896249e4938837b103a48cc20892c4a4e349c40ab924b083e14dc327836f1d420bac00e8eb91fa949c6258869924f2221c57cc4110cb21e343a292a526bd221e32c89f516060dec1008af92496221c9984af988222be435c878d0a861d943a285270c7a164a443c8872467055c925841f0a6e193c1b78eb90722431234cd3550d3212c491993a1275a196435c8735077a49c42685233a74219647a58b0a917710dc998924a8d334d549d084b10cb210449a2869911764eb49d0865908221e9c3969233124e4ee41e1891ca46728345798add892e019422448bb93ea2b74498849700ca48ca34cc4b126aa4e8495c9345275a2c2c32c86b90f4e1cd435a894f141a03cc84c8b23211204ec88f817900c20704230848f0d3215ec2d281f3265d1a6645d86590ebe1e0c3c68e4916861864957927d265e18dc2a4838b03f21a629a2d355274212c457f934516794ae69aa84b124f24e8432c8411275a4ae45855355a6aa4dbe925916326614d56258936f24f21044585935516654dbe258927908224eac962c37b13ea4b145005209804e0c7c90444b1896248dc9d793b727224dba9dcd14b124d4e461de93a1141a4e445a053b7a75e12c491b93a10cb2104459e936f077a0f5c8a58af2a6df12c491b84b50a6e4ebc9d0813b0cb210449db87a70d6a1cb44a78af326de28329dbc4b1096a48dc29b93af096a137c07793a1027619643d386b5129e05f40308461141a123c25a84df01de196435c8ebb113e0ab49dac31306614ece9c2909aa7631e7c32f53af896248dc9d6d3a1275719647a553898932444a258d389077a0d242588a0d16824e961bd939184023a329c4c349096249e49c884df166603bc2088659141a2d041bd82010d721e3475d874527120cc29c8c4111666129c32c8f11272112c625883d7075610da258c411167a4e9421a84370146118c23c802509622cca9d4c78d0c32151485144b1852a19642588f1186f62832258c7a70e5a1e343a28a0d11762bcc24b8543229a411c2248daf0962018c0328f111e654e9659e8b33274a137c0778a0d06f619643c687450d723aec208914d0c820cc40f9938f20bd4e9e27487410e91)))) (q (q (ReplayFast.packedGroup 6 0x15e42bb803101e2051e0a386af0ce53ebe89093311f5e0dec1a489f69f5f19641a48b0b27d62b7a740c4132549393e4f68a35148e293420992ac9c2f12ac294496d95d6458c5958e4f167922f601283d88f6b12ac884467d8b0208342d244b18cfa12c475c87b512da436425d91710aa614fc29d841108464c2470b838f0bc2029474088b726b622f2740c01b003a4f224b6c67d096227b470b85e112da3a041de83d326120e0c1cc818901de3b2c9b38a75251a1342765d1bd0cbd3a0670b8eb9273a16949708ea504ca193c9e88e8103a20e72740c38f0722029420e93ec92db17844b693de9c2f4e742cf85a107a63a9498493d1072e3b2a4b6c349286119f6258939d0f6a27b433e84bb0a76108c7d793090b4a0e64449818a8cfb12c475c939d0f6a27b47d785a50b420ef41e985eb2612196c1c1838f07220e640c4818b01de25b4253864f06e63a8475a801d284a504c1fb8e810c1e19f470b84cf0e6e19ec95c8a33256629aa70bd419149d19f6258939d1f5e16941e985a10bd61ed432d896d094e4c241cc818901de0ef470b865f0cfa133a70bc4b1273a3ebc2d283d326120e0c4f68349258525b69aa942289631ed40ab8153239a12c42d0859f07a625b41068e8f27b210e402180910946385c22e496d82ae12c43da91cd0b3e0f4c96b83bd0b4227b49828ef107060e3c1cb93e90c4a43f44b693ef12de272c99e82fb1bad4fbea1a92c2a1fb1ed40ab91cd0962167c1e992d70b424c14778838f27d20e0c1de813b13da0d249ef942921f94fa632d85db0bae3a741fb8fd08963055c09d87b513da473425893ef077a50b42f09433286250d45198a6b14c64fa453b54358cbe1e643cf87330cf6479c52d8a2914be12649a4543386924f7ca199435285312aca1454358cb22ccc5648a030c2612641bd9114a86719645028b3b22c62cf4189837b227d4f7e5848b0115f62c2c55c861f27bd50b625887b5239a4fbc1e983bd02a6055c4f685eb0cb6508c253942d2862132c39b87390cf61e8432f8a3314d629dc30992b2a863291c5268a4f149250be3098543240950b63da8157239a0f4c32d81532846129c1de813b13da0d24a0c94298996440c398837b0e8a28148848a02a83319644ce8b01157227dc24c941786f60bec44f54138cb6156c281848b0bbd4fbe0ab85a5260a099410692e1073a4f640c1941727dd4c167af9291843a410618f836c8963055c4f6838309620ef482085e125224c149448a3314d6298c9f4d33d27bf12642a18eaea5230e0c0ab929106924d9e87e84ab257143f632c8b3314062cc41bd90fca52319641a489f706f64a42820c4b107a60ef41c187b5239a054c4f685eb0cb6508c25390412586132c39887391c921e8432f908514ed4b0e5269289149d410625883d30f6a17ac32d91cd02a6508c25383bd070641041a492b98996440c398837b1c924214506504193da0d241a3899c89630e3c1c187b5239a053c0ab85a527be178410692e127b212f49f48e7127da104422892c30732063c07784110706055c09d92b909620d248209366a7db4fa422f83bb00de3e429f4ced908ae107405251cd82a6053c0ab85810afe3a3c8e693d8a7bf0e3c0a781570f6a169410e8ef1003a009497e806f014a4f7c2f583f7260d4b0e982928925854f7e9af92c708ad4e7632685811d414c261b78371063e4fa2948cb0b21fa2c228b1cb2b09562c02726c4cf1601385e0c28183026201047b9820d27b11ed6726815713da458c4f7853f0aba028c20f848709164c2475e853b077a0e0c25386470c96193c1b98eb50bbe4a4407787b506924fb23dace17099e1ed43984e178a3e385c585530988fa107c22b5163a2c64932948c9ed1c9a055c0c4818d2522224c29d864f07320dba725ce4b0cbd4a467268157031a01bc0c4839927be0dc42119290a017120c2ae4e8180de224c22a848d014939364f68e4d0a3e3a04a1481d1201601040218136a01707441e992d727a24f641b980212176412409b820d28324c2402b4e8193da393428f83d328523a040e883d3273a402c75093d92176504a805c3211d1e402c1ce8fe5026e010c85d93daa0170e3c1c883671f9e402ca09c041026d4e762ce859900420c7c9df865d0b8617840f8939d073a504c7f28136a73b0e441b48fcf1d724e7296bd2d727d150ae7158d330ac238d2a14c9ed0a3e5082a13d3d106d9509600e81f1051a0292a11d3bf24123a3c0228047013618ac2ef542183a2062485d8132a7d34fa49ec541f8ee6416aa0ec3f90bb1506e0218041026950661e98ea5030a4f6422e820d1cd5505e0668ed8a82b0d0c67852e181224b829f7d3df27de1182a09d0bb0236027c75e53df88be115c0c184a301463af2970c09d25c2128c22b5291a522026c14693d89c9b27b428f81d11c9a00942bf859f0b4a08741328267073a04e409b83911f9d39360e889ed0a3e4bf40378e4d27be115c251809d014602849ec93d1252200842c083730236167c2d281851f5604d29efd2fd25c210e49ec93d1014602840108581277e4a4408d859f0cba0dcc2f081851ee604d2726ce4d09893b2e020804504e127b6a018ecb13da12d491b81570a76120c9e349ed93da3b2c1eb93dea823125c24c8a22a81f150c530540d9eb61504978540b8aea18442fc540994c2150452b54078c26) (q (ReplayFast.packedGroup 6 0x1ae496294330be250ea19cc54316824b5c398911901de0ce48348ea485530a840788b37160a195c504815726aa0dbc1b98ea51d4229c41c18eb514020dec9a38b1e85430a8476982a9167a2814535844b06f60c442b78655110e458c72c48878c9e229c0ab853b08224d449f78aea88970aa45028ed314d60dec59e856f0caa112c8b1944888972814100865502ae3bfc1b742a99da60a8432a82a9139628342b788870c9e112c50184ab28764ce2225ca0d0ade055ca02904b0a7614fc4f78551082239344108383071e19a405287b91d72074c39389eb03160f34030844a910f221c50184ab0a86425409d94470f6942561b7838306263f72443c15706de0dcc7528ea107063ad44438a0182ae0dcc0f7802506de0e4486c84bb0aa214eca128eb90865221e9a789ff01de221c84a42a985423b4c50083110c9e1954154837b040219843c686ef0e8a0cc407793cb28522ccc3da942d83a2435aa14c2010caa0dec38187670cc21bbc19884c90ade39629e5c20106f619540ab942904ea3bfc1b842a98caa29dc2b782a914c612ac3ba93398f7650b2154ca770ade055ca02904b0a7614fc4f7855108224d4c52183cd05524ce29a9c84f1d7202941c78e4da7960a92500c2a11da619545008e4d14ee2ccc1bd85430ebe1e343dc8745257e1ed2726c56f0caa39341bd82010cc21c0c377876706264d4c198544f8ade4b2e30985f89c9b298c2a18e4d20d304ec85787b49c9b150c1b783830cd21ee439993ed1465280632a815706de0e0c7268a7704022802726c15706e609d41b783830caa15bc965837b0ebe41a43dc84111c9a19a2965c15706e63ad41b783831d423a9496593e701de0744847818b14b249144fc52cb82ae0dcc0f7827506de0e4475c9425083e4b2c92652d78a8639243a292d6a89b12f42c29374a663184c1584f478a861ed47a3866885432c044fb82a1149e0dec585933128622bea998c2010ade19540ab8eff06de0dc4327827520964b2e29f82a49dff0e0c500c15706260dec5008f3304ea14fc92442a196024d5457d8543161615bc4fb92cb05420e0c811845984ea0a9630990ad1dfe17e2150c13b0a860c6432a86691e661ee43a3904708262b7c3099437054a0a849988458a8970d2452a5315a6ae1e62158c65524e61d7c3c693150f061d4c31a829f28250aa615885fd054a0aa2939d2730f061d8c3bb911d054a504a97bd2f72825396e32a944b0ade2834599837b1cb5512ea24837b288e4f52a24d43b0d71511ea1d87489d0304ec7404e538cbe394c88e533b895e150424b8413114944ce899878085530aa499d5445895e15348688668a8871d1c2945441896a5012a1fc765213550f6253937aa8770c4c3ba50d782760622849ca551eb604ec0c480ef020e4264525504fa12619a2335cf2f223911662a1915f0c261044335904f0c6e1ee4247876321ae1162391c72306f64ff2a1cca57149a22ee84a88bb211d50dea098eff0cd550d624b90c6a867150c32b8faea86319549d7542d8a8642b2939c56f0c6a0a8415592732825396e72d8f5aa853080450047238a861c8aa11c4af0ee94a0e9419412a833024c05084a30872115aa09c56f0bf143de87b8ea0a80b055c825853b13de402a9fdce8b22cd4fde1bd8201235e0ad436f876aa7df108c9e853ed8792479a9f5d1410c71467624c919ca7d308a46cb53dfa2ba4ad2886c7030ade44329ecc5750c224f2611485b0a783120c2ab474ba0221d2c2fb5071a0e211129d5c41308894e7607784d0a7133c941ed536f8caa4c5296ed2dd0b2d4d9e28a8517090e156a9adc49508894d66178917e8963025c2ae40f1896203c49aac15725954d3e84789fea663061419b5309a39a158a771c4111dc5168e10c85a2a60b0bec31a52f18c264e22078ced301e14a6609d856325321ed2970c4990ac54ae62a184ab06324ae43a487bb25af1ed4334813b0706489295cc73525721332965c3191d4a3a4a961c7450a51414e8298eaaa57303bc19b52ad8786124c767cecf23cd4a363a4873523cd497e2a292aea39b1d743c55125877a479a87ec7510f0142ce0ef85daa09f428c3c04e4fa1664212258d0fd01e212c48278e4f0a7e442485687bf0eba50442b15109a80a28c287ec4b127ee413e25880f11c9e14fc1a493c10cb2281459e837b27013ebe3af87b90cc93b0624184329d0303bc0c44e5f87863aaa727c15726de14e2726c53f249927b6821934892db1e7c3b685b08ce7123c29f85628af315ec2d1452584ea4d3a078c4b101e227b43398525148628cc5278a630af229da292c0f1096227b4339896d0a4a4fec53045259c9a149485a8a308a4b12ac1e184930a4a479c2098733281e413a726cf53144525b607884b11c9d2296978914c8ce728ec5158a6b1492296c1e1912523cd03c625880f08a4b0f0c24984cb088a1cac39b40f193da3ebc078852506f60d245018a0d13d6279c2bcc4ab08260f0c76045258cb24eac3d387390a4a2b2457483c309261344863915101de06fc030818e8a4b19643c68e490f4e1d343da85250af20f0c9ac45799d022b62292c65915e64b142a183130a4a17c433245778ad64b2a078c9ed1f5e05a4078837b24bd03c632c83510f4e1cb439c874d06922bac56788a9114a458c5958b3d12da0c4c1e18e5f1cb2104c2258e4d033e) (ReplayFast.packedGroup 6 0x492429f9204a5870a2c2be860b0c0e12149398431003e3f541b8814f014a0c0c162818307393f561c78fd4a57f053c1b852b99ce63ec41ce527986e60db40a78157071e029400f8431072e451a939c06d06160b12929c4ab110d335632d85d699a7407c8114b7d99aa2df42038cd2a48b0d1c4d352378ade4592903d0bb0311458e0ab853aa273282c1008a74a1a308040fe8958a1270ea41fe50698ade17da7d2c41315c53bfe2258334965b184c525d0d50cbd0cf61e6833c94031d8c95a4887a5861e323a4c54d095e434433243cf9e6249f219ec3c9155d0ac61e683c9154d0aa625584af15ed051e30882b081e303d40788147166e0aa418c82a0855303d40a380f1166e422c150c34914c9051e07880f5028e2d04150940301e203d40a38b4116060aa407880f5028e2d049aa82a085532cb495c82a1869229ba0a3c0f105420c640a380f5110e051c15082a921b214fc32f864f02ae14ec3cb87a11c921d743348565070606fc1b88ebd0316026c1e742a981ea03c4150864f280a051c18c833c85430a847638a0101e20a847d2814701ea0aa4a2585410e912806a0082a09177151494942a1854228040a380f501e2422c443c2a90a861d261a48edf14590a8607a80f10542051c845833da5f60aa41a481d1215a1ee4399874721250aa61a48a5c854303c407a814702ae0dbc1c193550692292c45d8a54828f03c407a8a09028e29c41bd8659067a193c15493c305410cf607a80f11412051c538837b0cb20a847d282a9a75e2cba0a3c319067903d607a8319028e0aa493c8a6885530aa41a4814701ea0c64535864f0e92281418891388e930a841a482a9828e03d418c8efe828f458c1a49163028e1d2407a83110c9e1954506837b05522ccc2a18f3320d21ae41a0863d0e8213ac44342a98e9228341bd8201028e03d4327865502ae5014825853b0aa20aa4077932ea2c71d2407a831914ee458c18c92fea2c703d40a3864f2785051e1508349028d0f3e9f79244828f03d4150874906320c4432a816906a2212c4238a4d22c62984a0784ab0cbe1e643cb87330e8e1e3c42d8e49099a1ed42b88573079e19a406b819d028d458e07a83190e92293415088490c9e055c29d93ef1482395698a865e8e93458c72a874901ea0c64998942f138139560ab80f50c9e14ec2088e5521b214fc2b7861322c1395672a916386921d2272ac0f50632193ca0293fd25261d2672a8749054203d4188864f2272280c2a193f313cd44e62b790698caa4df272ac0f506321d2453189cb2862184c93947498e920a8407a831906420c7c188864f246e055c29d853f0aa6154415480ef20d2104429f91391042009c21189e71caa27aa89cc20106f60cc489c86eca0d310442b79353148628cc72ac3c5092639523a4c2a10ade03d4188864f0caa501483489ff140612bc3ba87491e9e4f52834c65501ea0c4418c856f0542193ca02937d14b2298c25787750e923d6c7a7c13b020e3d3a154c4df031a114c92940f5855203d493c906906920aa2834d0691d8e0aa407a8a05040241a47d28b2b163a12bc2b786550626190c89cc767223943de32d8651212b1614903506985520d241504fa594025102154c0f50552422c53442a9855203d477fd3311385396e0ab836e85530aa472d4e9b87a2137a72dc0f5067a29aa4f7c025043d190674d84ea867b500415042a58c8214a207ac0f5067a0a944f785431cb63e947638eff13e9396e2a18fa513fa12bc72d865e9f4b19549d140f5867a0a9484589ef01ea150c7638a4d1dff197c75ac4ab1cb71e643cb87471c9b392495f852881eb14840b4835114ae50240e8865f01ea1e645268747020e435c7ad40f5895e197c3cc87a10e661d1c42d875d099a3d6c1e7856501ae03d40348fa493df0cf4a1782a4867b0cf476382a521160cf41a489ee94a30b4405d86e093df28045238a0114c2197c3cc876322d228a219ec2a521160cf4a20834927fa4a4c530433d854a422c4f7834927fa29842b78a4714a212a432a90ad0f721eec3c78741067927be152908b02ae0dbc1b9834902ae09d41c194390cbe1e643cb87771c924054334841122710a9684582a113de396c25986550a863ad477f813b054a08041bd86b90f4e1d347268528854b150c506856f054a09d41b683830cd21ee43de87470cf6411c2f992b313cd0a962a182a49dff19541b7837321ee0e0c13a865b0cd23ccc3dc837b0eee2834505861f28253ad6259854314ee3bfc09d8eb504ea0db41c186690f721ef43a3867b208e17cc9598a329d6b150c75a4eff94ee0dbc1b990f7070609d432d933d286d396e4f782a12116195477f813b20d2396c59189ff0ade0c4c100837b0d7250f472c50698a862964a22838306da09d475a4eff8a8619541b78373070609d433487b90f761d7c75a837b141a27fc2b784af28753ad653b856f0549396e29084af1cb5393631e938293df0a8476389ee9403055c7528ea106e63ad450049ef8542422ca208a0316662c54531820106f615142b78313215a19543dc87bb287a1e3a443cec71645112e1058026855322cc72942a181e20a8459b8a09160a2d0432b82a90c9e0c4418c8a7106f61d7c3dc844b165e12ac9628f7f2865112e5a0904b067314fc85642a981e20a8458286571682282459b82a9165e12ac19c8a7106f6))) (q (ReplayFast.packedGroup 6 0xd0c32048a7880a37f2450c047008a010c6688cb90b5a331a44cc5dd113122762a288909133027404c855d09da02440228043112221dc2a284a3093233aa446c6fd06b5220e022804310270d0419f8cbe8bbb027402280430082196c2ee8813109e0d1c3ff851d026e433c7489083073609c4135859d0bc5204e2ee84ed0086010428e90cf0a7e04dc0df904c8bbb1774a0d80430082006c08681d1026d177632d84ed013a026c048804509f2177445b8877102618b4251861909323662409c84f1112026c04c80470086006c1a1833f1026337c66385430726225486c87e5021a03cc63948139112213c18992f3013602640218041003616ac2d686670f721efc399878f0eba12ac44a8813026203bc08684d121b210141c98b7a902706fc0e885690fca100c3fbc0f309a1177632d83490bb91f762a18eb48bbb13b40218041003620a432f87a10eba17740868131037e12642b445dd89da210c32f87971c92027404d80910086074431684a30c324b449578341195913b6453949d0bba2274276888d008e010c40987dd0c9e146c29f8c2b0f2e392495747dd914e526c3fb85dd113a194c3ee4813914e526c3fb85dd113a194c32487dd9dc2520c19a908b1132204c0f987dd21360dfc745486d8a7e392a2eec4ed111a21b428e85dc90db526c3fb88a110da178444c84ed111a229c023804511060f2445993070ad64e142c848b380820274048949b0fee228425185e1003e0f74023886d0086226444183c916fa0d04a5048a1914e13b4446865b29361fdc022804123aa468c1378583113207cc72988a0907b19ec8a244eda9361fdc022804109da0d0441e827105ee327c44e80470bb2183c52588a6907b521441e8c9f113a526c3fb85e11132229c32f87990ec622cc2768047008a52842ef86491c960d0c2738ec3233d22ce2b5864d1166164aa50c8a7293f183c77554858692229a64fcc9f114e526c3fb8045008209ac1a4883d25f60c1c3ee881323a70dfc83e4c9f83e6229ca4d87f7069220f410c93b3113113b6453949d09da527c453949b0fee02740488c9f025641bc19d889903e621b4251865f23a61e641de9484993f527c2708043008204c4084851e9857197c45344eda93e229c0218041069220f4615813101de13b2615d49b0fee026404880470086006c09581d118e63b4419d87dd02be085464f807502de30aa276c10909da220aa4fc8a70086010409a80ef293e5264441549f8086010409a88a7021252761a4883ca33f220c4368047008a007c44c83dd233d526e1a588a6a93312a4893549789ce4012a4ad41303e609d416154938e663aaa955c56d0f721eec3de87630ee219ec9555491973e1692a47d02b05164dfa703c53f1c0d5236039845ea5eb196497a4fd385723f4a387c03b0e1d465e204802f009d1b3e3678685009a001c1165005a32e101c3538793002a00148024b5b80b62d6aa45c563212219a2a44c6550ebd521e1858303014952163b18596a907085419a548182360c7419b547f819a3cfaa3ec2151d2551ee16482c706060a6aa3cc5430cd14a560369294a8ef027c050862aa8eb51241875473a3923002a38c51728621452a37c6470c9203b2a36c3d70b3d515e9e8802701f2054c25f9456a8d702f403c54698afe0f542cf54678b9e1942a32c4ab099d518e29a853b200206d40525461896a12e40b3545f8b0208442d0545d81c206329a3d393268e2caaa00d401004d516e013815327b5516625e83baa8af045c07652ef9492479c52d529f89263c62946d28d25493b5e13c82b286bf09d409d835e9bff0f5425b84de9bbb196c94f47b789261eda6d2cdff1bb9352697782929a8b059c0c54c51820a3b5a625c1bb06dd310e6218da518a20a9c6a44c4398860a7c1568c4a9887310c1518d44a8ab14fc84454538afe0f4c2cf4dff9bfe198c70154518bb23354742524982aa4922a0eccd52839512617082e70c0d511e8aa9058a88b0b84149544183c20a62a1ec1b302cd0876010821c9f4b2c547d28b2293a30dec1ba89d0995b33bc2b08cac9c0f11bc7034fbd86ea3ef2a1cc2eb05354ebe9d789caa86f17cc13e5433808606dc07392eb0235042e08584df0c9e0cda9ebc09327ad49fe32c927ea017402c29d5431890e0feaa14c4e716b550960b38188a81f0ddc7a054098846115a6e4c42f20b1370e5e78dc3080a3722a02c4bf01d9500626181552802500e760853aa80314d429b843302aa3a3a9f7c0a527ab154c0a88536a74739849aa93a2a7972a742a28a94a7870ea49aa53af944209e453b53a381fe0cda8d5ce19235638ba9c1c4f109f23a1a894d1290b414df607f8026a6ab0c6c18e8026a6a74d4c098811902cd140628084f50ca14d4e08b8130a6a336d46f783571a1d4d3e2498568a68f151458a533d8aaa15740a881c903114ce672180270202136a98ac11903794bfe039845ca5f7041419d43618cb20d8234bc03f0d2d4b9606f80e10ca1073e0e792e4a5af195c78e48a58a862292962c495113d2d2e5a5889ea58701b40c55279892a1122924c4c30a6d427e1248d9a954f126424b8aa690ff15f414586070c1e49cc93c92c302ae49241b8853f1d064b1443f909f114d4b0e9619279851615f43058607090a49cc93c864900e6451c21282c727a239cc8d1859d09461182962c60f02ae) (q (ReplayFast.packedGroup 6 0x85497d4b9f87ae2e7c82f552d80461304a95c53b295a14d29c2d38522cd4116230845d077a1044822552383a2041c8544f6d80e605540a880272a463db48a35529aa4e0a1ca135527804e05749ed552587a2108c22f55238606521c20f85351f1e1172a90c57d00460a2c190902b1f420dcc242815d0861547e14591f52a3b0b1ca8dc0c100ed54662c0821120bd545e10a82c2aa2b53bc749551386fe1d7aa88cf730261543e2b08199038d54361798606aa1712147d855098c2653caa81d503149d541e29f9056aa0b177c2f15503879a290a4b0c34b12c154060fe88d4a2af11348ab85969e0b3c142c854ff81e6290a8cbc0b5232d53f61e293faa9f7251c0798b00a9f3008411f54f783a204e2a7ac3f70a3153ce1c3837921f519ae3359084a9e3160c30354ef85160a4410f430986120b22a76c2f7233d53aea7385dea9d313dc74254e785de45faa72d2e5004d538e29d920b0a693b5e1bb8ed6a9c317bc20984371bed537e1438372a9bb0f5c26c53eb84a609549f58596a49b109c92654db8916120c8034c4b836a312a8e1c039007600fc5bf420381660b340ed802d053e094418091c3040552dea5a8251296d53662a18664a9af150425254d5a70a45a2a69c387062e0d6a88dc4af2235478e145837106da193407491e30c15534624594ca985f05d40b58c2ea49f11d49275281a5021dcc2fb90850c763cc2851c27502760d5c1b88a8e9f8311ec1ff4d739f8209141278d729f83352c1248d4099f7150c8514c398cae1d7a618cc3102de05ac61c4c31986205d467d4c7b98f6306a63bcc77182131f63158fc10c5931ee640816d18f531de63b816d18f9533e4d9896f04022562a66c1f903f629c2a5ac02d2969013e016804ea9970bcc31554c984961b3aa63c0d90225531687c8292a98706cc1b48fa2a98316fc11c54bf8a420582a5ec6e7060152ee15182cd060152e687c8eb6a96f3da418054b584a20132a59c029009d52c6073811aa78b11e49e254af862e0d72a56c1b502bd1b5e0ed829f0dad52ae60a8c0f1e4e304aa54c02307b5529e012802306463c92657c33f195d246648c8543122d529623c845ea947079c1748236a94312041d88400a93b1c441f4949b8022005c3d6548588ee11ac2b153df8af64f7aa3fc3070585433e30d85490cc94036178823c9dd314dc29d848307563f549ed4a5182120cea4a2d355004e03ec19b49438b0a0fd42ed492b8c9614dc29d83b91d81242e32786490a29238e3098a01223920f624a83c50b3318cc8a085908353166452888f9119e07cc10c8941128e06a49d989428353233c10c894103e6403441e8215041624644a384ed242a24ac72181a90c26433c4a241a9928e3ba433286670a7e0e0c1ce865f1ca61e644a287630dfa1ddc2c186070b2606a431f88e3121548561e49143a70a165a806c83d043225040f984ed05ee099412b8dcb128617648068613128a160c80386070762438422580fb1da140366d186350f02392419f86669b9718648a14923a12e0cfc92d483d8c1e08644a0821503e624646e58943128e3ba43338383201a20f404980a1094601d449182f72825248e4919214a82707341ce500d8c46394c4a2483d928e183c806865f073a20f43cf500d89da51fc32f8e530f3225143b186210b2e4034491c3bd078a11844914dcba1361d9c3cf865f128d36b66f28dcb18c23adc1518dac94a30d244a345998b3225044a3834911f20cec48c810912560f24993493588d206945284599919e251c2cc85a10c9a52122d9c76d0f79166646789470bc2250c2d9857d0b32251449a927593da24f67719274926b246449e89468b67233c2f08943282616942d98934927b248c24a89ec926b4b4432f879f0eda0cfc2d845b3877a233c2f08943123215d44a2865f0f321e7c3cb87330cf63924a4a876d124616cc49e8934a92b12549a4493da0be24ac8f3893d097641b22d9c8cf0bc2250ca4a85b2a36f46dc32f5495919e17844a1833f25a15216770834911f124d61f28934a827184c30c8945128615f49efc5e10b4106a627690231da23a4c9128275041603740d49413004e05844a284c1267b10bc29a48e384ea238c98cc377070e0d6a95bc2eb0725496e93e8f2f213547561bc875e92db15d43098b2d0cbe09244b6496b869225aa8d1c0bb08d21b828cfc56f0ece1dcca4a8592a21b4adc2fb50cf9d860424326831b063a137c8b986049d6b041c763933c9d2319548864e8b931218444c54d8980864f6c071802699e30a3c14180f0819b06a40668f2099d706a40af4cdf9dba08ea668c1df046d32fe23683a507cd07be14b829303de181265cc60124b531ce2be8606913b085c2d2488389324f7a41ac043008231ca272c83509ca027404c855d09da151444185451c9522662c1902a89cb2244272809d01321574276889d113203bc0208d891972222426b88771106522c203840317cd32e6441908e913b027404c855d09da010c0208131037e22742b287551c92220c7a2464182ae4c62272c09d013215740238045008632e441a8e131b3633c42728640997313b42a28835906a0d244484cad8822181264fc60f240931ce0e88107026130ae0a18f5a91670c541ba835c9133151427645dd8bba0d2444c45dd89da177441a8545013a02642ae88991106392a320c8830cd2) (ReplayFast.packedGroup 6 0x304c1668f709e471ea45ad86a304f64f5c6fa8c1705a20c0433782f704f6303c139829f0682304c6048e41037216fcade8c229beb06440db81b30376302406a8df518452d6e33f86e716aa1ea6add827a8dcf09ec612825f04b6305460780b3296919be12d8c2485af097c612427b84f6554c5aa427b8cde0b5c0d58c0d016206c460581b7182e4f5c049809f009a19fc3438f390dce08dca5181d703be304c6078f2304f63f5c60a466f813e00b46688c0e85af024c02b866f05ae3022337c1cd18190b5e5aa93d7016219bc6138b5b03be079c6078c13005a013433f86870d461b9c16b8c171e461ea216bc19103660b5c06a81128cdf19bc9ebc2410126015c9eb55538126015aa87c475184d50a660481b70372565a9ebcb55013e08dc0ef950e96b7027cad282388f533094adb8c14835f11d423b84711836308ca748c1c835b09040d781ad0f5230320d7cc1716b630340d7955296b706fc612825f07391ea60d98c0b00b656ec5aa95cf16b61ea49eb4b5b8376308c23b81b31816016c0c880a1013e2d5405895cf28522d6c60d55cf85a65712337c093013e08dca51823d03be304c607805d05b257343d4866f16a957361a08c16ab6f024c2df8fd922020b1aacbd553182d552e15c830ea7af077c6075247837e3bbc1ce4b5b80b62d6c34984e1005e3f0c60c47a9835a06ec606954b184519be1188056821f079c609805d03be303c1188c092b9e0bbc2738c23037613840eb85a900920b5c61384750cde491c60e810f183e43340678c0d182a09443d4524783ce07a417781bb27ae14cc900466f981e30242738c2303ae0074052847d0906307c60e95b7021f0e9401f802d1ef21eac385810f0cdd0b5ead281e71826077c60784e1004a0074ae68c1b09ce308c2458e8303760b5c923959701a1573e0f38c1303be303c2708025003a0b6461395cb1d06308c2738c1b0ba257362448400ab970b6461382cd182a569416b55c9836e046aae1c9992a1f094c6074f9981963e6285fc0b52a1d02ee120848f04c2097c12d85bf16aa30546278c0f005a42fc60d84072af61a1436095c30176122c606950f1845570e178862ca17f00b42df848f09121564ae18c190bde1024abd867f1e721c1c85f8c13243e307422084650746105aae3c6312b8b309412f8c14ab870bc42448628a17b098485e55c184ba5582ab8c0c72ae156fe1a08c08ab7b198c613462f8b5218baaddc2611849464602e81dd232256e6120824b2b6f015c5aa55b5982256ce1a28c16ab6339ec61155af85820a7c1288954ab5b128c60f559383b60b54123822c8a07033c60f846508ce11a42358c1d1836308c61383b10a162be216bc0cf183e02541a18c1105ae140c11f42d78686304404a82d7183656b411f42d7819630340638b55032a017401c80cf183e029c203900509ce013c611867f0d061c7416b82d92b26305aad6c025012e0fea281c46508ce11a460e8c1b1846140ca5055ab859a0a7ca5b558189c2139cac055a9834606646048c0d024602ec5aa55a79c8256962df8c24ab4706ec30095a18a76157aacfc343182156762f7829a8027004c11650bd8b8a42f41fd559b8082031c05242d780ba0b5c7964f85859e0b5460a8f85182556662d4862cab2f11fc2ae55959e4a009aac5c03f08ca017c05c958b18423f9460a94c12b2a1c7435d8499038d56560ca81271811562e05c81bf074a00fc232805f00823f9460a94c12b161c847968197033206540c98c171846302460584650c62309c74190c10bde106c290818f259d5646245862aab173cacac8958b1845564e7e28c26ab23119417b83a51e560fa42d481bf0c62309c7e2839cab1f017c6128fe5182a5304abb8c0d0172119c01f81990e3a563aa60c2cb059a0b3c1698c131822309c0f382612981563eabb8c0d0ac2066405c958d8d76071aac5ccbf09ce5626aae8c08817755dc60a80bb04a200b4028867f0e125584613848b090a308c60e8cbf09ce561e6049585824a3082ac1c29f1825560608d8c08aaff18c4613557d8c62307aabdc0b500a155e61ca8c16aaef101cabacb552ae704bc610557184ba015a8e2c05d23891b3e36786c1068607146048169067e305cab8805d00b6304c60580e321d555c638e87ad0cfe001c8fe556f9f563092121c243049630946078b550c623eac60f556d81760b74125956b880e493a9e2c44f278955a61a18c08aacf16f46125565982e0e64606556384a2303aab0c6311829556eaad955f96aa55760938c20aab706dc2038c21183e13ec7df55598cc6305aaabc4ff1841555628595538cc6308a2dac5bb0b695546036818e992b041c8434be5992a2f942038df8992b100c2028bf68a1313f427986508a07140c2848edc8c4f08f431382728883554464a8441183d5546221843d1839553e0c3810c9ebb02a47ae554d849a014aaa5c4770f5133366a082531785204e4098cccaa930dcc0d9836caa8f07cc8fa503f895640fc2935545870e522aaa1c0e902bd550632c9152aa7f42348f3553d880e100c5f4553b87ba0eac22e5539a2aa0f7aa9bc4b326e954d610c93dea44f125c2b4516d81761b5a787c65522d931ee324864d0ba905062578528827b04f40a08f0e986f05bc61b4c33986631ea5e2c649244d2ed65da85f3178954ce26b83dcaa6300940118322aa5f))))) (q (q (q (ReplayFast.packedGroup 6 0x306c29e8e9f0726308c1a8819f1e2645f229ec3e9184e11c4208801b03560d5405280a70e0a305c2a78c1101c6302c073808701a614f4ad08c228d5b0fa4613854f182216b41ac801b03560d5405280a70e0a305c2a78c1101c6302c04380d308da14f461185ab03263034ab990cd2aee1a2c5aa45abaab6527229ec03d00b6067c04786af07260d448be435983560d542a78c1107d2309c1218c152b360d621f4c0e501ce0d5461285b50c590d561aa82410a9e304404b805706b309345aa43558a9e304435683e91826118c01e80e31816016c073808706aa306c24384810912308c29e8c1d184e067c29185f30d3a3cfc35489a51e1241bc530834916650d563ce8c1f0a9e304435683e918260774231803d01c6302c02d808701a62d147b88c27091612146118c1d033e157c0478f2d0f5a1abc79585ab22fa32fc1aa835909c639627b8c1dd08c6038c6058087231a16b436991c50e26067c7b88c23074a120c60e479d8d5a0fa46098463012e1c1460b854f1822038c605808708f63ea423e8c1b184e308c2d6819f23891ab63828c170a9e1e745aa80b3016230541ca8c0c87d3118c2a78c1101c6302c04383e9033e064c6118c0d0916121c23e9573184e306c60f8b550b5a55dc8ff43e988c61c1460b854f182200f40718c0b00b6021c047869b1e5a1a743578f011e561aa43568c2707d2120423c8c1b183e16b47b88017231a090c1cb8c149ee31e44aaf43e981c6302c02d808708c6153c608803d011e1abc34e86a90d5a309c7968f2b0e0a305c0698021183a3cfc14d835122fa308c2438c1b0b5a0e94aad83e89e7f3074613846300b6021c01e869d0d523cb479585ef20b23c242918c23090e11f460d8c1f0b5a0e941f48495082d3c262318023083610641d1843b07b63062356c46301a60084244848b090a306c6118c1d0a4645f41d286ac9caf006c0d580a7016a029423f8c1e9beb06ac2ae47058a9e1ac619f8c108bff0394071802308ee11ac23a8c23183e306c74f8e648a9f039c0728021047e153c60d85c98b96174c328454f81ce0394010823f0112309c11b80e31816021c2a795bb16aa1ac42ff819f184611f460f85c92ac11ac605995c48d5b106c1a8959c8bff0224add8b55184e11d401f824100b617fa2a7c0e701ca008411f8089184e08dc00d81ab014a153c5aa95c10192307a2a7c01b0356029405380e701ca008411f8089184e11d401f82370482038c605805b010e153c2ffcef7005a309412d8c0e8a9f006c0d580a5033e064c6118c0d219a439cab04087810e0b2c010854f184e0b4c60a85c985ae08da2a7c087059600842a7823e8abf101cac78b548a9f569404340898b92519a043c2cb18220b7461380870c56304416a8c1305b6305c35683690046006c9e8808705ba309c01081ab0bfe0224611854f097e4a8428680ec8a9f568c261855e8113304416a8c1305ba309c3008c1d0bde0b6c60b86ad06d2302c1a882cf182a021c00d90e9181a37d460f808d0112034c01185610a4645f435886a90e0a106c2a783a509c22be460d46ad98220b3c60a81ab0596021c16d8c170036029416a8c1300420c2c75b408798220b6c60b82cb03560e4c16e8c27090a30742448c1b074a122c611801b05aa304c1678c1505b6305c0468087010a034c011835127a20da4605852322fa1ab435886a9083617bc90d8c0f03b219c40168b551fca30926fac2dd184e06ac23f8f8483d737d40f481eb0a1230826fac02507f91eae1708df48f3b304461081272ad10e261738f3e85b311d401f82d900ba0e240d286d984fe305a1c4c407016a11d401f82d900ba1c7433f86d9071216b46088999181e00b4ae180508713017416c8475007e02d434e87130e3a19fc20383888db300fc05a869d0e261c7433f84070b520e268ca879084ff02d41ca8c0d03323c2485f404f85c6097c187829d0c1e395c1f0848304fa30747bc870b0da21c7c36c85c3009e304c16c85f30f4a1eac13f83510712051460b8c0b0a6253aa027c483183a3de43898689080e02d415c804f181d1b66880823903af304c0eb82d9286d09f605a81ab0b521e745aa84071ee23044171825f133244048b58239061e303c609848b0906075c14e802d184e307416c85f304fa1b64341825300a13dc60d585ad184e122c17380a5008655a23cec1ab2ae63034ac58c1d09063e04acd8c1105ce16b461346e78f3a305460f8c21217216f4abf41c7982206b62e28c2483572d6c60f81ab08ca30742348c231fae306ca748c20835706ac60b81b71ee230220d5cb5b183e02d437381ab181a06b4608803d03220b6c04786c11fc230240dc8c230ac2071a7f0c1ad068a3042373c1ad1822016c60581b1036656cc60441ab835a30440d59568816b02d405c86e69faf06b46088f71181206dc60b82db16b6307c0d58c0d01723f5c5aa840708ce47fc2d68fe1184d47fe126868a9fc3028404f95989faf56247b8c1ad2b3d3c8e2398c1b08ee11bc6138c1d076247fa6fac2b91fc109ee87c829a835b09ec0d695c496b7028404984a2835b06b43d4c0b701661b9eaba8c0c835b2d6c35187a90dca1a0c3738b551bea06b460d4df5aae60bdc6fa839c835b09ec79185d1184e06b4a144f238142027c11f802507f51ea617b827b27ae1ea47918c1b0cde303c13985c51c82) (ReplayFast.packedGroup 6 0x309c2328c0f057239cc31284851f41119612381d9005a55ec10286c70d0d09fe2d4855f182216ac60f81ab20ee17fc243827f0912309a13fcc23183a119402f854f16aa00e416e827f2ab117fe02380a48b5706ac0a58c270b5a1e5460d455f8b52309412f82e313324404163830e8aaf0b4c796454f984a5574604854f0aae307c05a9573181a5574604819500763d5460a94c10abe309c2d58c1b0b7a41dc3738c1d184643bc2b0958c8b5755746049573181a155c60f85ab09ce308c270855f184e562c60e84851be916aeab98c0d2aba30242ab8c1f016a3d5460a94c108ce065438785ab23c200541f780570b52025411e959e8b573d5460a94c12aba30242ab8c1f08ce55cc6068195016a1c3c2af8c272b163074242805d0022304c1f782ed0c0218ba2afcf55182a55f42abd55d181239ac2a7c2612b3d14f6aab8c1a893f3d0c1ce43e798363044167803f016a118c00481ab0c62309c242848b183a308c02f83a50abe0f9c0cc81a32b0e303223bc7130d12014a200c19918190fa617b8c27090a30742458c230abe0e9402f803f016a118c00481ab03be079c6078c13059a56a41f3cf2d1e5656041f3408d811a30921c4d0b918410b5e16b922a86b33fdc6114357ab56304a1aac57d0b49052e0768c2508fe123c9af90cd0192052c0f5cc21182a30345aa8c1106863024167825500721ea400481ab1fee046c61184e109fe3c8c0cc8c1b0d9e1a5c2d484050bd6178c60c819f8b3a09aa0a5c0950b7e18b2076c47f01d7033c25140e798320356227849e811b097c0f582388117059c6054087819e0e22041c0870356020c1738f8e810f0114acf4083981a30541a18c11010e2d54041808d248e309460785bf296e3904ac14087981a2d541a18c1108c6021c8fd8c1d08da306c2e88fb0810f06ac04380d518163e1c04584630aba3afc27085211ece1e4a043c2f105e656d2004c19f183603b4605800908e611b461191fb183900260738c092b3e052c611800905d2304c1788c2700ba021c1718c150f52039c604803b05de305c0d0869d0d5203ac05180d303563e4c38640eb81da302c0cf8c1b0a4214cc3d28c1c801303b460580eb01d200841f4800906ae052c6118355033e306c010835916aa101c20085a907da1c4c3448237033e306c20384158482014a200c0212b8e08e2004c35701da302c07580e9004200245aa835907d3309c044823e86b30084ae082368013067c60d80e7181213841ab814b18460d54043802106b200240ca81a12ac90d660a58c2301da302c0d5805f183a120c2998556801300ec34e86930e26002411f85a90f210d5e0a58c2306aa03b4605819f1836039c604803b010e008c00d80210356307c7c6847d181a02940ca80c916aa0d5c27085570a4214cc60e805f074a1a54349871f005e00b420a8c19181e10ec7fc8c2486af052c61180ed1816067c60d80e71812021c069870d0d2e017c2028c1d183214cc7334355803606ac05380b5014a11f460f414b80420d54608814b05de08dc1ab87a92b890d5e0768c0b02963d0c609805d01ce30240d1819f1836139c04380d30e19090eabc8c0c838f16b4121871129360fba076c0e71812567c0738c0901da0bbcae640eda9f200840a582ef046e0d5c60a813b02960bbc0e380e71812066c02d819f183600ec04395a5184e03b4add847504b62d5438e8c0f0cfe52d21abc02105ae3d320e3c19f01ce00843d48e57182a03b412f8f4c8297052c60b40eda8de31ec2ea864b01d9067e0cf81c706ab039cab4419f80460fec0738c090042028c11f959e833b308c27b8c20829756fc073c35501ce309c1788c1105e60d62073c35501ce30541718c1105ca0d62073c0e701ca00840cf8c110296306c0ce85c9047506760a58c1b033e30441aa80a3004608cc1fd414b81a6038c6058355033e30441778c1705d2304c1ab819d0f52016c04383e916aa00e423a808f0d5e052c29082f70c62198c60f839d1cd2308a1f4c355033e3044177957327c9067e1aa80952b721ea40ce83550146038c605805b010e008c0cf8c2308ee0fa45aa840118363f343d491c518260bac1ac44018f5216b48e08c0f0c6255bc60f43e9833a00f40718c0b00b6021c34d8f0107d2306c8c68007800e3bda1f4c3550146008c08b83f8833f008c0cf846b08ea307c29e8c1a833f00f43d4819d06aa038c605805b01ce039404380230d363c040cf8359867e305a0cfc0a305d6304c0ee918d06b2306a0cec355014602540718c0b01ce0394011801b033e064c0ce8c23181a305c741957321d20bbc6138b55182a30441ac8c1b2ada56b21acc50b184a3a542004355803606ac1aa80a506b2303486683e9184e3e64ab0435987d2309c2ff83588a7b142c732435981c6302c0c983550b56306c0118fcd0a9e304401e80e31816016c043801b03560d5405280a7011e1abc2d58c1b0a7a30741ac8705182e039c07280d300464714609839306a2052c29084390c0619442878c250b8210022d5c3e9184e0d6400d81ab06aa02940538705182e153c608803d01c6302c02d808701a616b423a86ad181a064c04785ab0e221eb43578c23002e0fbc2a68f8702951ab60539573219a55dc9278b548a7b0fa46138471003606ac1aa80a5014e1c1460b854f182200f40718c0b00b6039404380d30d5a)) (q (ReplayFast.packedGroup 6 0x1c84341804c800f023460d847b011616a41fd839f035e307461381ab008e001c0d090c5182617cc06a841708763eea05ac1951819022e0d78c1d184e023460d847b0356011c00381a1218a304c2f980511822077406a804f059e153c5aa824b00121b2436586d10e3e0a041a884a10876106429081450115001e0d78c1d00be001c027805118220b3c3d481af183a017c2a78b550072035434e86a9184e023460d847b0b520fec1cf80b4800f0354027805118220b3c2a78b5504961ea401c80070f59068660b847b035606840d28c091846142c2ae41af984e06bc60b808d18363a140288c11068a555460441af811a306c1d8847b01aa011c027805118221ea40d590c51826399483b85a92322308427f94e91812068c61140d59842118c06a8c2308d256b206ac1af184e023460d84f72ace438a046c0090356308404680d51812046c27d81250802308a06ac0512b3d02ee23c80d4811b00240d580bb011a138408d40e78b5a075a046c08d08da11cc60e80e7184502360468c1f009e014460882cf0f52071c0eb40e7811a307c23e854f16aa090c20280e68487023460f804f00a23044167854f16aa092c3d4924f03af052c61340bb80a255a4608408d87c2013c0288c11059e153c5aa824b0f5206acab683e7080e119c613868b0b52023460982ed014a010c60481d70f8602ea0ebc1a10486305a046c0511822153c5aa804f04960b3c23387a9080e1a2c2d4956d184e0f841f3808d182e0bcc0eb82431fbe3022121c1a31f8a308a0ebc05118220174233854f16aa101c02782cf04961ea405dc0390e3a19fc029408d8d62014604682f1184e013cabe8c25011a0ba460982f1184e013c0288c1b0b8a41dc60e85f30176096c91440bb98261ea42a78b55181e09447934051811a0ba41788051017630749e283ab089e31cc1ed40bb811a0ba460982f1184e013c3d482f70be602ec120825b295502ee04682e918260bc461385f303ae013c3d482f7017648a4a554051811a0ba460982cb009e153c5aa8c19005e101412187a90a9e2d54120825b00a2303c343829f2979090e2a78b55183210140eb808d05d2304c02782f7245256bc60741d7811a0bc4613847505d20bbc60b82cb0146011402787a90a9e2d542d485c30b7208cc11a81d7183a035460c802f0742101405d900883af309c23a8c1300ba0bdc2a78b55082217cc30680bb1316101460c81d7181e0b0414f895683af1ea42a78b55007200242ce95950442087c18c829d12f20e1437040bb8a9e09545aa408d808a06ac0468c1f1e4230740eb80bb1835075e0468c1f008a06ac7c840bb811a307cad8808d183e013c0a58c21184e02ec0cc81a3181a049460440bb85a60e94236805f0f52153c5aa8039001206ac7968f2b017656041f740bb85a61ea402f854f16aa00e434e86a9016b184424e843b082d0236612804f011a16fcabf408d811a306c02782f70356558405a823907d245aa05ac04f05ee558405d8c26811b013cabf81ab091217fa027cc15184a013c05a8c1105c6171404640b58a9e2d5412680b5181e090c6098c1503ae09f402741d785aa01740eb8c1f182a013c2a78b550072118c243833f0db2308a121c2d904fe305205ac1d7183e305402780470486153c5aa81ab01690b660eb8c1f182a013c0238243184a153c5aa81ab0482099412f8c0f182202d605a867f1e2a564c8c78c13184e122478f40b58a9e2d5405a8f6a83af3054736804f809e128c0278c1b048606ac60f81d7183a3e04608854f16aa3de43898689080e02d4aa641d7983e013c0d58f811822306c12181d7184e0b6465c8c1285b3119c2a78b55080e02d416a91fe84ff0b84aa541d78a9e2d5416e824d0a9e2d5405a956a809f013c2a78b5504a609346078eef1821013e1218c1b0a9e2d540eb8c1f016a101c0278485183a11dc7bc404f9836153c5aa824303ae307c13f8c27009e30742418c2305b2304c23282b9181e00b4220839b0d0a303436090be88cb028c187404f88c6306c121854f16aa075c60f8407016a46b43368c27231a30446128411009e12320ebc24304fe118c051809d184a153c5aa81ab02963e3c23c8c27061e308c60e81d7005e00b460c8c0f0b3a17b20ebc29d03ae30442328c0f0f56304c2f9877e83af157c33f8f3903ad11968c791f108c9157e1d2855f07de1c2c36881d79e9a528c0eb455f8a9e2d542738c092b0a47f46064465853a0764102858d0bd909fe051809d184a153c5aa81ab0482099412f8c0f182200b413f8c27231e1b4c78a87130cfe47f46068441183e3e3c23c8c23183a1e8cac34441880e55ea13fc54f16aa00b400481ab0296122c60f8c232b023e22121c27f0486306a13fc5a904fe307c92a8e6f20ee117a13fc54f16aa309413f8265181e00b4120855f182216a423284630902122460e8c27088230641d483fd184213fcab44441891e102422083a32af6184433f8707082d11962af8c1104fb06ac19f8c1705ca17fa121c55f182209fc18285ab183e153c5aa8c2504ca303c0168241080e09f4abd8c230d0a1b0419f90bf048509fe2af8c110b52309413f8fd9061e309c05182e10b5a306c2ac8c190bce41dc7d08465183e117c92a44658a9e2d542048ad484ff157c60883030b56307c14e85a9184a153c5aa85e70b1a09fc60d85ad080e) (q (ReplayFast.packedGroup 6 0x28b451183cd144914be4c7852b0786261a295d219131d142e07092ea8a0b075476d435b8bf244441ad4503a072086c2d2416181ba058227ac0bf00ed11f67f983fc88ef130c2608e6088eb327c2ef446f8c160b1c242918488d7124c838934e88cb33341268245176111060ab90ed03151066012829305320bb48fc44178b16039a20ac021043d100630c921324590fb614582c687d7368c6b38247180d0fa65d1856118090f9e25e83f50a2d0e862c283f50ba90e26502849713d50a7e24190e4809f013c6298c45053e31321accb110a8a2c9a1abc1b527810ba61698efa85c32ffc601866317b50b665f2840917d90b5e2c1857d0bc50b2e20990af0a550a062b6859884fb033c73d424b89be0ef49c2424389665372116c51d20cd07ae1bf806526590776308863283af07cc9ae41af877a1044a4641a584f20c5c98c41a181f242a207ac65b0c8e418c82b81510341022e1a4834b034a259c0e8865b0c8e022c53281af0cbe1e7c38c94210a3e137c07a83d7147506be2f0865b14a603bc0838a49095206ba0e3c377143106be322865f0f321ccc96984ce81170d240e88a530c8a1924323865f0f321e7c37e87330e8e1c6404580ef020e5264524408b94a6022c51d80f5149206b625483cd099503d626f818914560ef485d849502620124207408b94a613b48548189138604ec85d940f026628640ab80f502a6147c52d80b50522022a0d5d20702610696324908a8343536c2ae419d837615720a5c28b0c1505168ac83d1021f009c2c5829101cf109c30540d580ea02540618eb1052902d60138e431d35023622b845f018601d2045c60b06e6104429740838cae494a029c21727bd014605b8556809f013c6d382a71a95013e15682a31a8d005e312862d090a182a009c0b1292d004621090068013114c03c4007811630440088c090012001c0098eef181e572c609830d2945004e2a780130012001c60a80d105a6075a009c009000e032c60a82cd18260b4c61382cf2b4e3042004c0111812001c00480170026020c8664017811a30542a78b550496005c60840138012153c046800701a2014460e8c0d00a6306c0088c0916aa02d4608804f0cfe1a8c78a8e8520ee13842d480130f2501460088c090a9e11c42378050809f303405a8c11002230242a78b55011a001c0688c150012014c60d80a7009a013c0028c191cde480c2d484e129921a9c3c940b58012014c60d8007012a02d46079189184902d62a78b55011a305400380a706ae00240298c1b035a390200bc08d182a00242a78b55002e558a046c0090022302400380cf183e020eacf8053183611a42358c23184e17441c4405380223024003854f08ce11d42398c1f219a014661380831845005e0ef8007012a090411c8c25231216fca878c1a8013005c0458c11001209040088c09000e029c04a854f16aa08dc11e8ef1181e094460a8c25019e032c2e28c1f181a306c0879004801300446048051016a001c02880111812066c6058017011630440468053182a029c2a78b550012035460995ab181e19bc77840d583a643aa028c017011630440468007014e153c5aa803900a23bda046c0070012017402d8c131816079c87590b707325542045c0112ad1014e0088c09000e032c6068195019e307c05380970a9e2d5401c871d1dee19fc002802f00a61c3460c840709c23f0c60d4051805a303c0ef8007012a022a027c54f16aa00bc00380a70a9e01345aa4017982e56fc008c011009e005c60882d70cb6023200bc0070022032c027854f00a2005c38480070022032c60680cf183e013c27080a70a9e2d54004840708ce43cc65f83ed184e30742d4921f18260b5434b819906b1023600b8709000e00440678c1f009e138404a854f16aa0b5c77785a9181e00b4046917f0a0e306c28190ca811b001c2a78b5500220b5c2d480cf183e032c02784e104823e24028c13909fe306a00bc0070022033c60f804f014e153c5aa867f002e304416b865b184213fc27a8c1b1dba101c20a8f4c802f19fc2a78b55049a001c00880cf183e013c053854f16aa308427f8c1b080e014a008c04f0a7a30540288c11059e153c5aa824b009e1384046867f0e123c5400880d501ce08b400b83ea81ab153c00381d501a10046046867f182a014460882cf009e13842a78b55080e307c61080e709f60044611408d8a9e2d5460a80511822092c00380a700a6101c86681eb184901460278007012a014460d85070a1e3b740d6823e80a3305400380a7012a153c5aa80510cfe52d460781df011719bc11b40518e12013c60a84e100a2308c04582d3059a309cad38c128117153c5aa8c15000e029c04a80110b52189c87a8e4106ae303a008c4730e12001c053854f16aa00e41f683ef080e004486684010e39014602784e1000e02542a780090a0a14347fb8edd219a55dc11f84670b520fb2003c051182255a4003804f801206ac08d4007811a306caab808d1836001c60481a30339001e0458c13000e307c0468c1b008e013c0d580d5014a0bb4abf40d5809e023460d8007183e1224abf408b800e307c06a808d1836013c0288c11059e153c5aa824b0f5200e402e91c51e5a16a4341808b18320ea47f1957e811700bc204957a800f052c0468c1b0a9e2d5402780511822092c3d4808b0b5239bc60c802f000e) (ReplayFast.packedGroup 6 0xfe404b848704960c6c0f6831f0c9a19240f49345205e078c306864307c2091c570864f08762b0c26f83bd0932102c38a87190ec61d6c2b185410d622c8a570d2f50c9a18348178a9916662b245978a6306ea12645708b0f1c3a38c42f98dae95c353f45744247a05e3acc2f08057048e2b1e9228a62848f091c56c8ac126762aba123c24715c6290c54684990cb20dd431742478926091c2a08fa5158e2682123c49327fe356c5fc8d95048e26da321c51d16562cf458e8acf14d612bc32c8643166e3acc2f08aeb135e015c2098e3d158f36346ab824717e5190e56783110c9e15bc32187670b2245941de8aeb1586137a125c51d1d0a2be4326860504950a6e1a48a5284972b1c28e8047164a0a6c5948b1b1cca3a1432783e1285e2af41258b171d662b8424a8bb096372ca458d8f53157d2ca61f084af0a9a2ca25f0c4af0a822ca6274874322450a6e26383e105361a1c56c8b3d095e150427487410eb24b8214dce8507f2121c8178e6506220f840238be1095e0a6c9a38b2909d22bac39f8eb3166e1954943429b808e3a1473283f9090e2f8425780a315f20f842a08b2909d21d043ac829b1d664b84557429b808e0a6c9aa92f485370c441f080470be24f4414d4be1a05e2c745f093471d662c7c9e893550caa2a5452c8b1186ea2c422f8c4af0a8213a439f87470f1e38fc2f885f51b752f867d28ac115c64d1c9d04b29895e4e9c88d4ac797c214741fc8e85090e40bc57c8b29159240bc5b49293158d2ca65f0851d07f23a14243902f07fa2be45f18b2b200e40bc9498b2897c714740238b2517c23a141fc8487205e2be47328b6917c62ccc24c86131c612f8e32783e109be0ef424c91b697c3011c28e83f9164a3a14243902f07fa2be473283e1161e4d1c4cc864f15ca2ec69bc91b696d319343024ae5893212545724b2581fa009a587d02f0a3a193c75990071586137c1de8b13164a151458a9385161d2c965929347270a2ca2561c4d708ad2aee211952c94ef02b4a5d4a7386f648e2236c46d16d10aee15d93e28743196c1d04a6f857a483a534c0a92965250e32d894289eb121465c4187830e13d2530c1b11df1295e0208ed48f6f195c3db4a418976518a518c03b23dd287e32c943a94030df481649c987520ecc26f49999576151456148ff9d0a480c22e48b98c0a182c244924081ef194c32c8a6280d3460403480f6909712cc7638cfc8a6702fc8f443578a660d5a424c19b298d211e15f93e08f870eac22983da8e230da40498095287a352406e95508d370bb4300901e85b32f9416c8df288fb1914326847c8d2b0bbc11e44a5821208b224dc5631dc6149a235c2f7091e18e21c0c5452915019e5188a7714d2019c52b85451dbd0d761de915280cf29dc4cc865f0f321bf41c08a1f08d6298425d85370276019ca0789c880cf29dc4cc835d11fe019c2358a6109763ffc211853710923db2235d28b14d10e0653b8a690cbe1e5c72490cf0f421d744cc835d11fe211c425835101e2436414e8a610a8653642b185650c3a126c373907d07021a6a1e3c38725a1019e5208a7714d2125c1ae88471096194c32f87990f3e1e843cd87270cf61d742b185690a7e066438885430a920a7453093f90c723ffc30e80b7082228c434a877b202e1a341e3806686bb05a44248bb10c3229cc32d846b1482129453084bb133222e4844853514ee198c09d84230ca6197c3cc879b0ec61c844e4835d24b2056c50081f30f8629bc2c9856b27a219423e1c57b269a54a21aec6fd10921f0c2bd865106224f441ae8a1e894b29a42a188b888d72ec430c8a7314d22f844cc846b14c2150c2528a7697c341f453b4bb194ee197c3cf867b14d24aa43194b558a7e41325a2c54516230e1c7994ab58a86522a526c6190d8d11ae32d84bb156a14442d48521146211ac1e18a4c88d728c4534849709c22c447c1877b08d61ca40bb873509a2293628e8a4c962328c48db8a76956b10ec25d931b0a6928068b8948705920b0c0389234933314fc45c498f827614ea252ca69092e129245cd10914d11f0ea448a6e8f5b186495592ae8f53195c81e47a58ad616423d1c143110d14a625591191d0214a23cec57b20bd1e461de939c8ee3199c75686368e430dfc35c4713862e442a388c7110d710b6616c8e0c8e2327241bb837f143e03c447f470f860e4caa386c69d1c820db2385c6130c322d0a383c42307a6117a115c059007202a48784015815200a4026867f0d461c2402c8039034611cc8ec84e71dee005411583ee8e0b196c28b46e78332065c72546d9a8c610b49f746d386fe019472882b688030bec20046d18caa195c55a45b38ada4abc2d991ce8d9f184c50091668d97182c30282ed0c591b1e89986328503186414046b1877a2b8c1eb9167163d1abe2f685eb0d5b15ec9ba46a9852207c2353c31506ea0cc234ec2ef047d1a5e1c389d88d2712ec82b468b8f0a1dc49e4468984021d8c37493990b251a1e591851d161519be1e485988cdb119c802462f8a823c722ffc4b5084e538c26f40d58afa039c1aa915903c20af406a45e78b7e4032152c7b90dfa1d1c152835c8bab0dfc1bc89d88b57011c9e145998cae22e22afc15f02ca06d429a452f97c610fc5f0452b8a5614bc4c94035805200cc01a8ba68aaf3fcc1fc454f8042009482483dc8a7b)))) (q (q (ReplayFast.packedGroup 6 0x39fc084833b0436327c2f688cd1d0648a418e8e0b004e3a6c28e87ef03e63b1446781bf03a2031486e8df3077a45cc302952b093a15543b4870b1079233e0848c9f1cfe1474761831d0c9a382c762839d09d237cc09891731ee6181427782c4919b042419d8c9f1d86192410d85ed1d0648a474a88cd012e31f2466ce9502120cec64f8ec31cfe086c2f6831d1c16009c28e8ec500ae26ac2748131039a0e4a3b4c7691352261c4c989a3133e124ca6b47698b2e3a34609876906f246ac3ae88cf122e150446649ab8c1e3a0c914864f1d3607cc3248c7d0c4a122c2428fd3205e43741ce81bf135620f64da89b3131a265c2b6883c9357197c3d0875d154e26a49d989aa954f41342b48543154d3a56761864f02120c7470580271d36025418182f305da0e7416281d100ed3a0e32686490c9e176c9ac8c7a9d0317b42ed4e7f82123b0c32784da9ccb096ca824c9786ee0de446d4c238c0a182c17694c498273a341bc834b118d13be17584ee8fdf3b0c32781090fde137a54dc4111c7d21861e291428d431a84a9e8bf090b3126424b8a788fdf2a6c76281091d860cec0f9831d0c9e382c19283bd10b20a7410d8c9f0fde3a6c4308a9f12f62a1c546849322ae165c3b18783093a17b49f58c970c722fec1248d8d1846304c6824a8b869625c2430cec502120cec42c8c9f04360ef40f9834b228625da3f7c0270fde218242cc10915363b14761831d1c163994545802710b2218483787ef86961fba545c109077a3b0c3278ec51d360f545458e6b13a62a0c54f8493121a194c8a94e6582120cec1de8a9b1d8a3b0c0f9831d0c9e382c73289d910c2009c5438e9b1cd62a344898e6d892601948ab4e658212399419d4e6b82123b1c734d3d327cd39961de81f322852a6e76281091d860cec0f9831d1c1613b454e8e65077a009c1ea91431535399627681091be5382e18d8ec28c2b0f5c8eb44918c2a12443194c4d989a18ca695d3bf2541339e2c081df0b41004e7038bf51c3e382c695801319cd395e81d906894a74ff45298a5a964f2cbc2a18b3684730ea411c8259008255c45938e41212650c41fd90770146028411f802103d2153c4259201045a3946094839c964f0ea411c825900822c9c728809700ae08c472185c91c862c9412384da9ca30ea459385d307f212cc28e8e5101fa3b740134e51a0ce2c9e8dd83dc95fb2c9c8f38afc84b3077c12c8c229c47380470a84031c55383630992809beb195432b8b049be7390c26f4dbb966e2d048af8b2e9b5f0bc411b44dd964a13726cac4c30982009a6c6c0ad02df00c40b747b182d6035c05580310d3e1ec43484d6984a647f26adc57d1a972c4c3654d47829612148154d3985ee551a67ec3c526b5333e10b93df0afa4ba2651c37906ea240264ece4104d52f4e5e9863117f5066e64e81930336328a64ed1b1193932fe2c582890c0d32e614582c4993f085419d423984c242f42e2802500ae025411c4c6d83660d9caa14a538a9a294a628c5890b162c92626c43d0bed19ce758867320ad309e32f9019281530961a18d38962f2c5c73f41a38332068c6554c2380ae025411b4c218686333a60fc04129c9307667683431b2d23661ba88d89837282492d8a0a98331624217860c82e305c461c49cf86fe273a60bcdb118d20a8c6e64c15885a14e429d8e830c961832347c09f01260c3a0b7c0d702de1a3a0b2d54302ca026455d935498270cec19b82151ee6015c0498c511ff53046328833701c25652607c05d059a3cb2606c28b18e514c6298920b09b5302e324864d0bad302603a845c97f301cc97e4bed8ada45925f2c427200d2f8ea6e864b20bd2f862f59028976319549fd4b29893228ca490c4970c7103160628056922f245c9a78920963709d4a784b17a86246e2589c623200d2c3e104802695f3076c0ec8d6895c33aa408640a98152445a561c73322312a5e61c87570cae0f0c24985990ad205d48a845138976144c29a4a938cd23d0429f9322952304ec7a04a89827614fc7a08f570cd129f62ee91a88a2712ec8448ffd0a2523d6720823f05e231ca45dc6490a2d1cee39d83308e7b13ec7fe90888c87146428a83b109023a5a277c6490c9e09ea274c0e52b91092e93d824b11f10a6e7118e2918da2ffc21f8f5c849749ec1bc8a1882cb03a40b242478a3a3a141fc8487205e092c18d831f0c9a2be40f6860d03d2091c277829b07c2197c3cb873d09d20d2452d44e9895e153427444ef9d0a0fe4243902f1cca0f843218eb309de197c3cb8e49205e22ec1c38a91152629f42a193ff151122ee33494790cce184c58944ef97c2197c55387971c921cf42a28f4509de0d146ca46439d0a0fe4243902f07c2190c5f0865f0f2e392445d88f4942b0e1c7a248f596262a5c358c3870cd1190e32185f08d0f0dd43af46438c9e512c32f87990ca64e141de9233069228548ea88f48be30d2403342478a3a3a141fc8487205e193457c824b03da183418f864907fa07a49a281e30636025c732831107c2190c12392f515c21a1c56c85f115811a1e28e8e851cca2be41fe83f9012e121c125831b03da0c7c326864903d24d1481781e30c1a190c1f0824715c24bd418884c70d620f6c3438ac30be22b8a561c49327fe53842a083c5163d1a1e3438af3168215049b046b18a3a3a147328af907fa) (q (ReplayFast.packedGroup 6 0x1f4c1328e9323aa214a04ec4ed01221264022801d0cbe1e843ae87990e66026402180410ad2158c0df853f02622a9c0778335099a099425386ae8123268c04c80430082006c048810d01370e6c0984091808a010c02081d1026203bc2ee404581320bdc45387ff060e208402292f3109e0dec43b84ed0932227a022c099114e1ffc183801d04ca0bdc4c9833b066a294474987e501de193444485d51872195c3c1903d0c6a12a445b8890803f12a43d4401d803e026445387ff060e2084022804104de007410c884f06f64bcc0f986b91d76024407793b48123007c45387ff008a0104137801d04324bcc021813103a2024443b401d803e026445387ff060e0114020826f003a22bc11188770132229c3ff83071042264c3f2837f0caa010c0208091026203bc084866f1111024604c88a70ffe0c1c41087e506fe06fc95d84ec803f007c04c804100860e6c09b4047843644a200fc7cb13260264453809d008e010400f88290a3a13b404d809101de1fac83783dd01d61a8204dc099114e1fc43e9830723a6201a048c82909da14743e58099114e027400f809106761fac10c83dd01d622b2048c8290f961cbc048833510da2a9a048c0990f9620d404d80911086086c1874843813a02440238041003e54cc25186a0906b027402380450082007c13780eb043254cc35048298f96229c28f810900d11f2e41a851f10621f2c2eec3490bba13b460988288f97177404c809d0136011c0228043008203bc098839503a231f42ec87cb24c6210c39788a0906b268c2724099a33202623f7c21b05911f161c9839c813302644d1886710ca02644538069906a13943f780690f8a21a61bc907c80d30cec10c806890cf219404c88a7008a01043ff826b134601a410c84e490cb02644d18099107304242724099914e011c0228041112a20e407780990a3e219416c91c7077a3dd41358ecb0fe52196433949910d1026644a883901de229c0228041122e02643f8886704e209ac10c81f31eea21bc32f8e551ca61e6443288730e663ac488c886a8133225441c8917008e010c020809905b2471c7ba83351177193c45d4099912a20e448b89930ca6229c04c87f30fb2267c32f880b2a261e6204cc8951072245c04d809902560e741c98e9309da03bc02380410cbe304c3cc865b0e6613441de86a10bd608642f14c13808e010c76f91270a7e479248bc0ef003604342ee81d1073a0e0c32f87990f2e1ccc7248917106349844184917808e010c26684a720c2146a3f5c041008604c40df8349122e1faa41cc041008604c40df81350a3e13b444a8839122f0cdc5aa8aa6907313b444a85dd16aa20e23e5c3490f9520e644a80470086146c25d83491072150c8264895808e010443b8045114e1ffc13582711eea0b64276851f122e1f940e8839d07061264609948b0a7e150c86c88949827026c04c8392922f2224023804110ee011445387ff04d609c47ba82d90136026400d816918260434095839d122e0e4a609c1f3114e1ffc45680f3109e267c76882190baa22bc1e48e8c915b011c0208c8f192632442028b70914f13b41a58877013a02442518499114e0e5c609824d067e22b2609c045008632ec1a08d74914f229c02280411ade303e1268bce96df17ac2cf49a38a3a268c8ed4aa7808e010c8e545298a8614a245bc047008a183c30c9307116d229e022804104aa229a4c9c043008207444c94a7d84f24bda4cfc04500820c1c4cf4a57895244c24e4c2551add26ae290843093530ef484149a3821229f24cfc21504d5264e0828130922f3a4c7688ec503e608640778889115e0f2496e84d0919f1d9c2cb47f58fea42643f948a1808a18646be88a0915b01140218041176e0d0c5bd48a784922efa40bd4ef20451cbe02280430cf30d0419f8cc08a8f30846bd43e39712192c82b438583a64b0a166c64f1b2a09de1488372848f195495e41a7869223ba09ed38d138a0dfc47d41118ca20daca6240698056506c28e84e48057131c761833b0fde39fc64f864f0c920c740f9851d0056112c52b82470086024404c883509da04c403a8ffb037e044443b88cd115e224432a90c7226e3a3420184090a8e15045c78b6f00d22d82088c65f02221e643b193790b2d044689588168057327c19d8ec30c9e3a6c735807d073e39fc28e81f30fde090445388cd0cf222b44588b3715da2c7c5048ad312960194003937900ca124c22687290e5e1c5c36f840f08160adc15a802b23ee0f8c16680b304ee1a0c607813d0a8e0e140e08111034d19e6761864f1d360cec64f8e6b1cfe14740f98679127627fc5608ae3122e2c7233cc6550fde327c19d8ec30c9e3a6c73588cd03e6233c33c8b4515d5245e1e28e6c919f1fbc5a28ace919b0ddc1bc88ea914f0cec64f8ec30c9e3a6c73587ef03e641f4453837706f2325c46e83c511c9229e83e837706f2450c47247698ed23b0c18e8e0b02120cec0138dff1fe91a863508bfb114e38423b4cec3063a382c084802713921da23d8ce79072a04c23b4c76907361ec241ecd6b049a2f223d8c10906761da415f883d04363b0c3268e7f193e17b4466831d1c163b1487086071cf23a0c28e87ef03e604c408d8ffd032237cc1de88cf0e16326c6388d110f6234d2467c6530cbe1e643b1859723aa4a6a41ec10926c51da6761864f0c9a) (ReplayFast.packedGroup 6 0x150c0a182a4923b0dfca44490386ee52223ffc9990a86153455e433d80e6062a158c2b1067a2b4c54386550ffe247c1bc86d1159220e6403878c8fff0ac419e8a870ffe0e1c0838ec703a22b040c48acf1e8a04ec3dc86fd1e81201e1c38e490df619a429f8807295d20a62a18f32900f04ec90647ff86ea00ac51946d182862782276c279289d0cf683e82b1067a13b41ba8387062e0f1c7758e4b2512197c517860f0a7e019c3cc879729e21bf4724827506c628ac09d9479241a28a2276c4ed067b00ac158c2b1067a2a1c5198375070e1b443ff8ac90cc21c047a094d3027609d4368875f1e661ee429f8667210a14dc3078ad90c96181a3ffc37513bd0cf683e82b1067a0dd45128a2d070e39541e38eeb25121ffc5118a2f0c1e019c5f28a288fff392c2a18a2a867b13b4158c6d105620cf43ff8ad3150e2ae43308701070e3d04a69813b04ea3ccc3c687a70a7e392439c90890a6e4214560864b15b206b40738aae8fff41f419ec33d0ffe2a1c1bc891e8fff0cf415887ff06f2245448d83870cbe0f1c72a92891dd6392c3cc8797123a183c29f86fd1c9229fa3ffca8314f6240c72a837f0cbe29e44e687990f3e1e8442d875d077a2a0424d8a850ce7184c403433d8ce62a1c1bb89e715a62ae40e881052a5e0cec0c790a90bda263415f882907be0cf46e3825517d119ce15887ff0ce520a6082952f2aa2015a3ffc377107220a44ee838725123bac72587ff156d20a61c38e4b0a7e3bac307865f0f32216c72a87971c921bf41bb83c7251229fc55689e510522b3253fc3e3070e0c5c5558aa929e2285413a8aa526460d8a41cc9e3070e4a247758e4b15a21ffe307853f197e1c4e92487ca8ce72a0c53d865f1caa1e643d08a790ec6216c3ae83bd1502126c54293310ffe273224dceb10ce620e4325847f17110ac6158849b150e247c1c383790e25126e24d907c93c31e3437d8f4089370ac424d838706f22464725449b8562197c3cc87330f361b4453d890314fe1c8488c89cd01de327c54542b18da20ac424d8a871592277e1c38f330a862b3a24dd07d05630ac45438ac9070e0ddc4f38ab113c21ee2158c34b0cbe1e643cb87a11c921d74562849b06ee2b2c4ef82b0959725544bf935703a20414854897c956351e456749e1957212ac56987330e8e216c88c83bd15961f4a4efc38709371d1c53d8a7f10b64d5c25583bd14f22a042a1849a85630ddc4f08ab113be216c183821520620ac24f0c9e128f22aca4f0c733223203bc64f947913c12b2e077881c958b2a0c562838728f22b2a389c6d1150e2b24389891e941f188431180a4853343e414c480f9b02203c5074e438caa443a705c349145d38261a489ba9be70e746cac30d060a0292015c10900561da25b1c14f1345011602291bf087a110c5b14d8186ea0dec4e6446b88d62daa6bec411200d072609c81350392046a69ac1b327b90b361be837f1375006e00d82cc9a57006c6f94d118036490a658c01b1b29137600d84dc98a3006c6284caf803634aa3b4c01b0ed1325e00d8ed49823006c6084b0f80362c3a592c01b1649305600d8c149173006c45c46d980361b6223bc01b08ed140e00d8502853f006c14f454f8036153a285c01b0a15324e00d90949923006c87b4c8f80363c82612c01b2b29021e00d8086816b006c05a4c218036549a609c01b20712a9e00d92a09483006ca1349a38036521a4cfc01b1dd1251600d89449327006ca0049178036516a45bc01b28ad073e00d81ce915f006c52048ad803645ca453c01b2745228600d8fd4912b006c99c489180364d52225c01b0895222600d93d090ef006c9ed487380364822437c01b209121b600d90c490d7006c7ce4867803639d2432c01b1cc1215e00d8e62814b006c05240278036009a429c01b1c85213e00d8e448fff459c88e83bd03e61ffa421c6af2055208655787d310422b3a41cc427279e3ac241acfa30a71033600d807321522daca4680cd031920c62b58b88905301cc3cc90330ec6216c253863d077a14d42c98b6b083e07cc07582c89043125c6fc481d80e652340c684111039203e1bb83751375202e03982c6900f19eca7686348fff2daca469031019e4c2a3fac60f20fd043e1e8810e8fe70a2c9bf814a8fe3006ca94414580360512320c64122c51fae32791628fb71f6c1b490628fcb122c7cf47db884e039c30485831f891f6682b924d0c96109c07394c30a711f4e55c833d15a51f2e00d8d95267a009a087c01b07b6418c0ae810e8e5f1944357c01b1c1119be28e88708bbb10443bd452f80363bfa276c349141d13968e693f882c70a1c0398163075a0edc22f41638036516c013836928b9027600d924b20960a1c6ca409987a21362048c36902c501a600d937c808b14bc5af4043943e1eea020c4051b0100766128caf1961006e0228091114e006c32f87990e66007407788390fe900760228091114e010c02080690a3e04d200dc091008a007404c8265013a1394276865f0f32194c41c801b0fb2043474991d510ad139604884e4813b026400e8265060e0244022809d09cb264c272409d8cbe1e64399879b013a03bc276c33b09c902763299099101e1c843ed40919346011404c88a701221fcc183880b1062268c4c991d30fb10246022801d114e02444c9865f0f32194c04c809d0fe2))) (q (ReplayFast.packedGroup 6 0x42b449a8632927312640ee47698af62ab2344c37b0d1119b6058866c83670ddc4d2402b8ed200aa048c1b3012124de0168d68925b194c6fa44ef86ca13ba488c4b71d35229e14e8dac88df11bc30347b78a4253823c8c38321451b661e187b68b7312ec36c45a3816652da2b8c8a71df50f062f08ebe87430f042b8859084c709cc2dc826a839314bc2c281c90cb60aac1fa82631d5a041497d81d107420994732839d05e634d41c943a183a24bec155852f12860e841198eef28ee1f12131c1c9055641f44e78e5111d2241c488953511c907262978023139e168c845810525f6074428f81c90266098c274839c8b4741f42978585139e24b472888e9120e197c488879911ca1ccc2f085a30f2241ba496c31928fa3a4c7688ee103e603bc32f87990e6624b4729893112720dfc4f2492d925a24dc84c837f13f524e6399893112720dfc8ae89f4939f44b401549118b1a53541584907920e0de44e74907920e0ddc46f48e991d20dfc1bb891091d3275c1bc88e89273281c1bf89488af317842bc49319262426449c4e51a906327ca3e8215060e0b0c93384ef1ca209aa184c0710611380e1dd86470bb527c632d864d13e222426e2cdf91b8a18c47014e758c9a192432783bb258e177a67cccf3068237ba26ac47f09410f663288f2509aa0f624f8c3f50bbd274e25d8c9092a7184c941452f912214ba462ce75118a0dfc4a948ed846223b240ec3bd10392396472890d06fe274a472c37706f22392496c9f106fe24b20d5c1d1035531de31b8c4b87064f92297c945004214ba61bc2bf215526e691181b7026d23b614381f091af26e446b837711d91fc6230845700e2107c45087f0985f03bc42248fd91fa0dfc4e346d186f21b4249bc92d213224da58cc13901b604da034c20f00d12b2e9129023029e33c4052499582b6255c29c864f1895255e0ad853a82b3008c520887705060564052449b8632126c76846278c4e09c2469c8d312ae01944ca49d598ee30bc61b8cf8921f192c5658c1286b30d642a18b1891cf243c473837913a9243e1bf8377121d3c8679088c186fa0dec4604f2191860dfc4a84f1f98da06cc789d087066d3c2677d820b00d13c060dd851a9dff222472d4efb91220cd277cc1bb036e1462735ce6b14360ddc4e24069912201a419b4ee986323ba47494ef7879a454a774d01f06d93b8e04f82951db5213e859884e9dbb073409b4edb8722408a2cac63d0b2926e61bf837913713b5632785349d97008c4a24d8182a6245c1cc81889a7334e46c04ec5814608da05fc0bf05893b0e09d817c9d7f15eca364ead84324bea081c3d50636040a734cec7020e39a274fc51d0966026474acb25045939fe25985350a76278c2a995428ed308643b4488d911a1ee2669d4770725236e16688db06f623ba294c37d0a5126b604f839119a526961bf837b11d925e64d6897911a6050c4d24e7586f20ddc4604e6d86fe4c72735c37506f6274a731cc930bad39861ea88949c8b073c0c74e0b8af646841d49344897312e45684e099e624d2a6e5c073256136064e3837706fe287407888fc9a730dec1ba837d13aa03c44734b1786fe1662568c20d004d2b36860935e9597040426f4ac580ee0b12437c5a707a621ba55ec135018a04ca30ad46907ae18542cf858116492ac628e8242955b15fc58b4aa99fda116a552c413266d2a2e1be80f30f512a161bf8178950712c46044a818706418253fc4bb27a907be0f7860894f329e41bd837512a529e64ad837712a112c604984b093c712d432849dda9261ee248dc85309b613641e88b24922b15740da853a90b73f2c22b4843896a3df2081c103004d1cee186839c8a7b04046954529895203cc39d84cc8937219c19a42ab9da20c6419a82a58416069e28580fb192102d648a82a51c12246c05a93310be102d648a82a505620aac0d381d1020e3b1c8d3818f031242ec3ff8153026251ac05a8e4b063e0a4499f42ab922a0a9415581a7834e0b3483e42ab922a0a94704891b0ca6074432f87990f3e1ccc3a3867b0ebe126c1bd884305562894515863910b614a424783bd1d6228a224dc6530f321e843b187330e8e1d7c3ae859706f60ef429e8a251456126c48ec5291451245615882a51236278c32f8ed101de3a4c0f987990ec6164c31e802b13ba2474893891493bb449c4ee49e39da60ac24c3c4bd1921210e421837b14463954512484393ba39544ed42a592360ac44f1891b0562261c1588a790bde210c32987030cf60d245118a2b092e4fe49a4860f054929e67698a7e9087246c158884313c7278c2f88a2d8ce64ec24f1d47d1d2607cc729834b1315210e48d82b11086261e32f898714fe278c5168e0a930f0a2c4c38ed3228e202c70582f703e6372a421ca7914fe069c1be8a230696257418391f5197228ac0f9820900c201dc24b8e5522ae075451283bd073a34ac1c180fd10861b1a53fc28b06323a4c768905d2a92219c0b0858914f710bc0a54a79930e3b4c70589e30cbd28b61458f59113218843118fd11142109452049e38f3e19ec3cc87630c32426c69c863493c3184c9fc49df877a273624b915293332284520498785162264939899892370ac41a4834b145a261c18c94832116278c8e9891a9333188431188a1257e0292421c60f10850a96517889900cd050e1bc838728f2) (q (ReplayFast.packedGroup 6 0x84c10c802f008e13a40df839b0dea1bcc86e46f5933a23544c68959135e195c1bf92ba8de7147c318c23705e208dc05192c91f1113a66698219008e2d5a14ac325052a09041a786f70d0a1bd43728215005e147c27481d500ea1bcc0948e791da2510431846f38a3e090405446c381da471a274c51f064a0a54120834f0dea1b9410a802f09d23cec73c839d1d4618c22ecc3df07560ea422e8acd0bb118c66378db514ee3742274c51f19a6147c192829504820d3c37b8685005e3d44054cc01015231ba14ac02f052a07340ea80c50a3e30042748dd104aa26744d0898d14ae26ca274c39504fe408c6f78db51e26343c9a88791150e2a5452b8a9e852b00bc14a80571cf2025c064839d2996147c7c44295805e0a541ce851f09d230046e880ef04aa26744c682999eea26ca14ac02f125a3bbc28f8c011b3a2d5c4dc824d0572408c7c242078a3e38046378c01232e29a471591c9036311ec075402f853200bc19a831b06760c940d8858d0bc2081c28f8295025209ac11f8e4105e21c2c6e98d631b6e080c60142958a3e0cd43278e93073a3c7c7b885370e1618949a38e36840f090419a831b060a09a412f8307052a0c941a786f30d86147c38586251ac6300c57c802d040d06c614c802f067603bc74982b10362147c2c2812904d6499c72887a91e36310a2c2c33b01de0cd41ce89b909de545c79d8c430f5106c60178e930562178c14c852f067603bc19a8305061a097c18381b1039a02941f98e75077a30fc5828907176106c612f8269060a0904192834f0dee1a1419a864d0c92193c2f1851f244626e409b80a116b606c40dc862b0a6e177c7b7934705c236948cb8e28805f0a6410c85e30b520854496826704ca0904192834f0a3e1bc437b87090d0a161466981bf039a075403a8d37005e3dbc1ee83ab00460eb408d8135066616d431880a918c631947bc8c5e805f00bc2de82d89a6f2b0448f89e71cda2b3a669c139026e0e740db8fce8b0b0a6428f8267042a08642f181f3091e2d6c56692232592028c23d84790a5e161473286470c920eec19b83bd01de0e6477482b1187e238c5824c3f9eea23942cc47a993ee3dd4504429985321ea45aece93067604a43e2c057018f025404980c70f891ea62f682991ee6031402b8e791f56167410d839d012a024c1c1846107263b440778b5d187e2b0448f87a9157130fe71e8f8e96bb0e247c742998bda2d7419a831b0c92193c749851f187e46d46278299128a0f4c03e8c4313ce23ac4fb8a0513d627641bc8a96989f3a4c79887ef058601dc04a827a987f2d7428f85ed18530e6c5dac33506363a4c9118b5701263cc403b947a97670cd418d849d1753169c1e9894496bb17b42ce85eb0a3e2d74109821b0b3a2ea419b8139026a0c745d5c1cd02352ea6077833301f62e9416c8ac1123e2ae44f387a989520dfc3d44ba58b82155e7f98e8f0aad2d7628f821b093a2d6c91181d5259201d4a524b578d1e488a0ecc1d9179120f645683ab04260f72362c24d1b16101c6cb41d9849a20f46d185f31b2100d61268da280672d7401a83ab176a1b140ec8245069e1bcc361820700662d5a362cbab176617cc5d2403596be2ee401a8ba703b2091410386c5069d2e9e5d48bad08062e9a5aecb5d0756313c61d8029005a30a41a18c3e96bb2d8461d8029005a2d725dccbb9177d31761798cd298b734ec2038d3e989f094c1268d431a6e17cc69e4bbb9cae44725dccbb908062eea274c33709d204c237cc34f0df2389a5b0c24d0083010420484071afd01060208d8496bf2d7c5b2840316c12ef65e5840317992ed65da8bbc98832efc19f8bd8987b10242028cda98770d3c37b868523fa02a461d404d815231a42048c5c805f18c462780a9009a00bc62d4b5d805e31025abcb5706862d725fbcda91b8629dc5b24bc997ea2f242f98c068c632fdc5e88631180530ee61e8407187538ee24c8b069c4f313c0549257000d213e3258647109d36e671d8db90be6389a7cece1b1f27101c7194f91963e15345974f8f8c261b1a7c6c3d709393e2671c8dd10c6238aa7c3c64d07753e1646a950912f53dd61e4932922d13cd60518f349ee306ec0ce80a307252c1e984863896075344a754aff85ce18a257acaff15ea266c5838b030a8a1eb2528c4a914a13db601587a9161529461bc87a8805700ac5284d6987924b74947468b8cae1c0c3b383c90b2218f488146758d164fe2271c3d7121d10e61eb8dff25fa34aca8c8075012e030c21c8eb2888712d46b483ab0a750e9e01f83a709c619d221ec43d0886318a5cfd45f04220a1c2e181f093fb2e7c82f80fd182527d62bd89e98bc2167a4f2c9e913ea27f472f89e49ed70e1c93e4f678cc21c04a07492b82ae24aa786c49727f2489c91f8639290a0b4c0cc8f0c9eaf0f5ca8c8d2a903b44648f380ef1039140e07780fb0a061342789cffb1e253cc610d8f309e7f14747f44f39812601da798c3350c9a0c7418d85a51e5b0f4c0134f279ee63f941644f23aa32214ca6e4503877a140a75fc31f050e0dccaa481609d5b0f149c24e9ba8a621944374df5870e4a226d6c891066d35a625a940324192ab61e99408940f09d4a6949fb8af654da2d3d1b50b4d01a60348efa93af2e7c82f89cf8202304a4d2cb6b115a4bfa235c46b206124d63098b2d2512) (ReplayFast.packedGroup 6 0x239c73980170b123a3a3c4c8e706661e2431085c70946471c1584907a2aa3e82473c6af0c0d1ea635082b08def11dc28f85ed0b3a086c109802f0bd60e6c0e689450c6203bc19986810b6a36ac20c8187093a1bda2dacfa118e60edc2da44778a3e11dc2f647898b06219c1db860a8def0b6434246f1975e35642038d528cdb1a8c1268d971b16368468c8cc109ce19b2351cbc306862e121a7c6c518760d3c00280290de21a8c8d58c2d23b23182315c62b17811bce7438651192e15fc10f4685930225fca4c898c8c57360c2048d928bb3167438445d381563c1a2abc2291555061e0c38249049a2f420c3cbc104aa35c2054c0a906860cfc66540a9a13a35da035cbc11b0e101c6c9404da1c60eea017c1871d2600bc026806b0a3e02a472885d8830f01ac026818681531bcc5ae404d805e01ac054826704d20cd4749833b0c9e192402680ef189e155a054c06b16ba01ac2f68f730a3e00bc73c80c500ae3eac10d859d012a025c06385d308c218ac76880ef1b8a02a4329865f0f321e6c39989e50e4224c2054cb0b07862bca035c78900d600bc05483351d260cec139826f063603bc182823f0392253c5918b0b14a22a8a054c02f0a3e01ac3c48219042a1ea410a820b04820c9418c89ad1d4a3b449118fcf22f633cc05486850dee0d3c0e483430e1a36723d4c92d11d20ac483e87a716462c2c9518b3c808301045dc478980d61e2419d80ef1d2600bc02687a90aaf23a42ab47a9866a19243278307189d01360268b410562253c5918b0b15460f24254837922051e260358219009a07cc0178b4116462c2c6b48ad88d1b266c8ae89b085eb01d41ce406b80d60bd40178e930bb323a419d80ef0aaf41f45918b0b09523db217ac06b0a3e00bc2ec8295039a18c419980fb0d1a084c17a85d3238e155c23ec47d2126167a2e9c98b0b9b0d2c56c45578af6471c2ab85d30b9a167c1d48e8f28391a3628f806b052a02cc2ecc51f00d60a540e685d90c63520409a45d98a3e01ac2f685eb052a1674109802f01de1a0434682d9157e2adca4c8ad880d7147c192806b066a0cec18d85d90bda080a2ecc3350c92193c6148c4e80d701ac28f802f043617b4059813901de18942f68e390e16197c3cc873315aa18c41de84d115e901ae28f821b0bda02cc09c829d05323d4477788670bb201aa384c9ef07b91b0e4a78b0b162e2832340c33301f62e92318ce01180251cc2048fc11c5518462f98e3882bf241c35c40759e6a2d6c77984a2805f00bc03a815f030e0cd4749833b063604a40638057039218441ce869d04d918460c3858586763a4c09480c700ae04b408f86c2830f096428f8d9d0de614bc01181871b3a57241a18cf282bf01d4017804d02be3a4c19d80ef0252031c02b852f0b8201dc958858482bf00bc03a8e7904ce03141ce8383251101d60178075066a0c6c0af8611039209cc1378305047d080e10187088c230c9403a833b066a0c6c0af87a9040704ac08e8cf3180235843088dd104060d0c6da94a31b3918461ca8f4d1bde0d146ce4299873a081e28f89b8830f0cfc6f7415f80ea0cec0778e93005e194c026820705320724297865f0f321e7c399867b0b8218440c387ef110a0ef40af907c8c230bdc183875f11ce184431a45c187a6221214cc02f040e013403a833b01de3a4c13d818705321fbc2c2c885077a13a683e865f237a241a14cc39b040d09ee19a831b1751081e017804d00ea0cec07783350c92193c74986530a3e488c4dc809f073a09ec4428bb50cbe0ef4a3f87990ebe1ccc0afc4d1120d01d610382190436084c28f815f0532075403a85851bde0e6c31884e88b0b31bc1ca8ea31de237446da90dd14ee3da4054447784360a5217ace9b0939057e28f82070426086c10c802f0b3a166c2f58585039a0754340868d0732197c3cc815f0b7a17042e282f506323fcc4a242f5a8820bd44a283f30149057e3bb821305b24a4c29f87ff128a11dc01183bb0a6e10447fd815f2162416a346c1d500ea1274a5292c88d030e6c2c2c51f040e0a6610d8219052b26e45ab839c840f00bc0268207039a147c05981c9041614bc011811b19e60d0c1a08d9d0d3a37ba059c51f180207341cd80b3082a046c6798f97053102ce6e880b304aa0a7410786311b3a0b3c18086e50d06495c64c8343023a33ca103c02f009a081c0e4820b0a3e04dc2c28c01052a34ca2c2c2710d3a0e7214ac2411ea231bc7e490bb1a1d081e28f8b19026e00bc02682071f2e367419f95c91bdd081e58c8cd3053a00bc0268c011ea20ae46378db500d60f741ef883d075210ec7128f5d040e17cc8e390031c71081e1ee8eef0bb101ae6378c01040e3804340868d00d61e24715843b093901362f181c90bd900be14a802f22520a5419d804d1d2604a40638057025a047c158802f0b0a1b0e12e82e199e60a661a18d9c809b0a5474982b1067603bc19a831b005e01340e681d502560a64139826f060a3e044a2823f07e61b0c63d42999ac2300412982991339013614a8e9305620cd401783250f520904139834f060a0c3418386f700ea1a1428f9223026e26e40508b5b037218ac8e385ab009a0b823d4c33506361c2628f92231372027c6f7823709d30cfc6ce4295852a0864017851f09d21bce06280571cf2025c064839d29963e22274c51f052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95a5b2c1bb11c92d5e1fa8e8296332c5c19b864f0c923d2258bc11d02561462586c65b1926177a16ac0410686095a115cdb903460b54115834318590b5616e82d51b792c0e22a8b5b1a89184671286111b69155e171917e83f704cc05a8ad3123e2abc4f3865503f501165e180450aad2be60518097061d2bd606b869e957f0dfc03282b6956f0ea474b4aab9a5e101c69344a1a38e3ed437b44059556128420284091bc12aae6ed8bd5080e376253bc98d118a41f2534c58314a1295e109857b14a11dc624e87709303263446a800798662d642028c31000e26040b68c788ee30f7c3b84a519bba261c01349e5a0ee3f8c82c49dba3061b2a151cbcf16ca0a8c5e3446988e611a45f549b98812101c6e0499196da2dc24c0cc7f080a320240bd02b102e351c7d845e98bd2127435080b502661bc49f48ad692ff160ca9b48e98cb62c0c28d48218bd616823c4c499092a26423b8c6f70ee104ce05a898c805f00bc41081050f1200bc19d83371cf20c740e8839d2b9204ca472ce9307251e263c488218056147a3ffc06f09451e26017877f820a53da3b8c0b5093a208237bce011c56102460046f1955e125c567468591d2394c472463186323a84771816083f707ec36944e7931a2b644f38aaf123e0bec032861318a912865eb840317b1100605a898d13ce2b4c2008ad6805f00ac017443da1be182a157d4a30bce31ca14ac429014906765a0894f15460674599425796fa30f48e88b7e836f01041248b61179a370c2018bca833b195436840b38166092460740b3990a311c6b78d8d1a0100be0178257036e0cd4749833b0c9e1924326831b0252307c063812d055e02cc6118e8507561094215835509420ac42f18e228167095c1578f3b016606dc19d83350c9a00bc324812d1d2604a4063831b183e09042f785a909ce3a141d58425085610bc1aa84a1056218c41ce83831d6e06743038e231886183c1308295087a1dfc6d9463184d209745e244e7855e06dc19a864d005e1924749864f18450abe05981b70676095c19a864d005e19240968e930252031c18d8c1f023e0c7432783072a2e4bb41ce90eb24220e0c83182e107e647e47b884570c1e0ea4157843d1c690abe130829b055e505421eceeb268d0abe68b8cbd1b0e363c6cd8d030ac2139c2918b0c85370a6c6c941b784ae02cc10a8f3b0432099c73c802f0a3e06dc31883df055e14bc21787ff0aaa38d2157c49d1ba231bc7158e01087a276c55782af20f918c602a82e10c1b11741f9c4250a5d06de73c851f04ce08640db83f3093a0f7c7158e01080638548718f8887e7099c10c851f00aa0b84a9d8e2b1c02116c2018e851c290b86251847f23f214ba0dbce790a3e099c02a82150416086412c85830a5e18341ef83f328a2283ca0981b705c10fce2c18e0307e616d4a0988b88b6b22842da460d8b0610948fc8b130c16283c149839128250a66569891f1572279c77b8aae84af02cc12b833511220c6c017860d04e609ac14c81d5039a18c447a85e28c1b02cc12b833511220c6c18e864d1d2600bc1838305288a1a0423b868504de08fc158851f0b7e0b6474285d10c191a1601780b304ae0cd4326831d06363a4c18394450d0211dc44882b10bc6147c2df82d91d0a16f4306468186aa22b47d04477915a182a12bc0b3005e11dc12b8271053207540e6852f004618c43138e4105e2239a318ca0f0466401c21580a484af02cc12b851f0d0207341ca8631023a02a2340c51f01660c1423b8215043200bc09b8b19072e488c85d86af16b6489415890df238e3a1430545bf893a03b48fc4477816608541058219005e099449685e30a3e11dc14c81bf03aa073431886810a5e283c8fc83df05b202d469b45b59d6e182a23bc0b30a3e08642f1802f093a2d6c91181d50a5e283c8fc40b3816611dc5ae8f73018a39e412c8057019212c428f82cf9c6a50ac6378dd11c563674699819908d20164167803d0ba511de05985ed0bd62d7401785b50166031473c825900ae3eac109859d128a024c258851f0046046c09987cb01de11dc34287ff213e373a23bc295053611dc201834319b911de1a18cd685370d0c67442959b0e360c2018d92840f239c90786af1d36511a101cc05049a3682059c0b3064a0cd419d831b040602cc19a831b063a00bc2f685eb06aa22b482c8b130c42081c0ea81cd0149081e01780b3066a192432785ed0c9a3a4c18d833b063a0d544568c23053a17ac82c86210b7e183c2da827b17660a6417b951b1346147c09b81b929c6081c3ff829a840f01ac3788245067e260424a87708167081c23b86f7063200bc0ea81cd1da203ec09586af0166084c7ed8c11107a1e2482c828f014a188432e40b388ee02cc103c295040d2556463897f12aa25f432b86d2840f1bdc0179515040e408a4d8c0170c0d16d674285bd20b111de2f585ed0b36084c37b8319005e25142da828f08ee07540e680a50c4226b62158604852b086c28f829493370d2c55749819dd6265a483cbe723d62fba3c4cfdb0afa3e846398e852a721214213844f1cfa471c3ff8e348197032ca3a46f78dee1e2428f802f039a18c407d8907008e084c7ed883d1f424164498c2ed0525241e3c486f701651e2614c851f16321bdc01790e10f1215f474d89068f1304e458c829521c2083c181830b0f12) (ReplayFast.packedGroup 6 0xaac158865b06760cd4327864d063a0c6c5be852f054a2aec7388037060a0c1c9ca9445002a011c63d84772b21005612f82d508ee005201bc26b073a08cc01b42d5860a097cac88b0c853339ec038845e84a73a1c6128651192e0ee422b404788b61a8421284230c620ac201bc1bb072500ce24d8253049a34fa003c49d005e00dc0038305061a011c019802b05320864105826505aa1dc41dac509076a251216ac02f06320ccc44882b107e2128405284ff039a04c214cc33503f616ac44285e28067011c01b8007060e0c1424e802b006607ec10c892d07be1a8405a86f1053100ce0158047006e001c183830d00f60c1417b802f04ca178c12f8e9306760cd42c6885701de192418e831b298a1a04152853f110a0ef401984e90de22c1c5674033805e0cd4324833b054a5644749831b128a2df40778241093a0c9401985170232239424e84e90e1638f46208c3b005231aa019c0ef024213a401986c2854b2dc428d42a397860cfc5ee41fb866a09bc18d823e808f001c017804707ea14ba023c007005e0aac01b849d0056011ca9a81b787be1ea2023c02f0556127413285e104be0cec1ef82b1002b0b6409082d4800f00dc01580070bd6005419d8ed1066e193418e81b70b56167c76883370b560cec2f5849d005e011c15886f7112213fc1f88131039a268a0dbd0e11ea207cc91585eb05ee07ec10d8af916de20f47d08aff036e25540ec85cc836f17ac24e80450d8a07645fd8bf517e22d9c6038bc3087e16b457740458bd612743c48c691b62387c1518e32802b00dc003922b0bd600ac17b849d005e06dc0f983331ea2005483b80fb054a2be40238c1310ca142473983a9094241644aa804515aa00d2152c02f041e462c7f983f1134613f42878edc802b3d4419981f3245617ac17b80fb03f6086c57c8c1310ae19447398475107a416400a82a512a900562f5849d238e04ac28084f90cda17ac24e8789002911d60fd85eb093a3f6c35085db054b2b5401a8c0683f70f7c2f441b78bd60cd40db864d0b4214aa003c02b006e00bc32d81fb06760cdc777864d000e175c74182e70912026c09a8f990271026e01784ff0135001e19d8337005e0c7418d8f511dde07cc2d482f7093a138419285ed0b3a086c4f889450c1e16f47ec839f0126029c0ea8ffb02623fdc003895501ae0d2c48f40d796b209344ea4007800e0a945b08b9b1322241c5af8199038a11a401886bf0d3e3cac06b83ef171d0a96003898121a623220fdc02f03f615ec152833304262942152c02f066a0a94204c3f511210a9601b802f0056196c0fd83350c9e155ca8d831b1d2615ec97282f7093a177c3078885115a0a94185947b141e046428d853f0aa6102423a899b0c6a1e0c3c587330eba140c91f8ab288eb25c446389850286260a204c5df0c1e102423a84e71c7a126a273c253049a316a24dcbad048a2efa204d2051c7626ba152c2e715f251147e842a38be6234a0fdc02f0cb600ac01b82f70bda14ac0db8eef0666250c07d82a3054a0ac424d81fa854b00bc24e84a119261422151c5ed109e325a0dbc33508ca0c6c7a6404795f227bc1fd4037893a0c9401580370482011c0db833b1da20cdc8378c9f03e6082c158864d07be178c03e86a104e241dc864860504b61be43858c0684b71a1483e41b7893a02cc199821904160f7c2f1862704e20bbc386839d056204ac37b40b3805e0cd4139826b0c9e192418d85e30d3a0e74297888507522df2023c03700561274017865b0556011c19d833720de327c32683df056201f444883f528b21a8416c825b1cca1214279812505a9011e24e802f008e0ccc1524047805e0aac32d833504e609ac32785e1046617141ef82b116fa0b641ce812116ca146a01bc02b008e0cec76880370bd648a486e852b043601f44628a770bd61274192878917f641f437c4037808e0cdc18d831d0c9a19243278ed1067600ac24e802f006e086c03e889107ea2d5c2ec94590166539c11b85e7055e0e740518435037e06dc151834b09cd0a8e16c84050e7a2db20dbc8c520fa1bd2059c02f008e0cdc326833b00563b4418e831b0c9200dc10d889107ea2d5c2ec945900fa16a424e89f10d36121420481b709e633ac58c853f016611d437840b3864a02cc151824d139113ce1ce80d102620bcc7ef4409893a2314204907d131910263c480411b521b243668f150dca19fc7138bf6806f193424e85ed07be0ac42958b571d061bdc86e83f709fe13dca5182370ba204c404a860719d601dc21984f3006e102412a8dc6806f2fa45b98b9317ea2d9c01b8c0489e7373412a8bfa808f00ac27987ef066603ec2f5922921ba14ac609802f10ae011c03e849d12fa128428488e892fb26344c4897d130a125c4f648e98ca217ac86e849d005e12843c4850109f200566cb8bfb18d233b470880151c5d176e2f5852b093a1a847ed8e8b131a262c3128da3067e4a22295c49d07be14ac2ed81328fdf17ac74983350c9e192466f90dd225212741ef82b10a56176e3c48dfc89e700ac24e802f01f61fbc199865b19263244528885703be17b486e85db026613cc25047ef866a0c6c4a28335063619343278e9301f600bc32d83f516ae17b45be839d29d623a417987ef1e720e4a5bec12b023a145a474c65b29721a04a6888e916e304842884b6d8682)) (q (ReplayFast.packedGroup 6 0xbd4082818f1a6a06241c9943d012a2ab403c4165800e01d42b8802302ca3a6c08292fb186e063a0b2c00700ea00bc0b2833b066e41bc77785eb13e20b9c423818e82cb041400340d78b56169203ac007211601d4003802f06320744082877f02620e740c7811909f606241c9889126a602547ff842300f101d600380752115026e7bd91c680eb01d4199809b1fe9032e1bb8f6681370ccc18c831d000e00bc182830d03a204c408c818f014a30dc8b8942480eb4bec00340478c264bda00ac8cd0baa244a009c94b165e1b4454f4007802600ac0038015008e41dc23d8e6f279d011e023907708ae0ea47b783fb0436025c6044047a0ee00bc19a831b0b5625141f893cf08ad0056009802f07ea36b4017801307ea0fdc00a802b008e01d41998a571ede026c5ad84a3259202541ce839310ce02ce32d821f082a3a1c75389d31c8d026e19980470bda026c107850b076a172437b81870265026e2f68f97043e43740f281330a121bda03ac02f07ea3bea023c0370666082c52885b70b9609c201bc2730b8a09aa00ac013000e06c400a833b1da20cdc7a8831d0b56116c1d8844b10ca17b4158809b0ded0056003802b002606c400a9077006e011c7a8845b07523dbc1fd821b15f1011e83b802f066a0c6c2d5894507e203ac22b4037a0ee0c141839395006e08647b7845b16b61e5201bd077066a00dc2d58aa8802b004c0158007005e196c1fb83f501d6011c77d8f510666005410d8fcb08c100561998f5107ee03ac32d8015082a1c246498c9108b6142425d85071d3a032c09b4047802600bc32d802b2a6a0aac1588047066a3f2c1058265076a1bda023c02f0812004a00ac33310ae03ec3794013839200ac00a80b30bd6001c0098ed1066e0c740b288911d362aec02380d7005e01d47388b190739035e0158015016617ac0e492290026001c768833702ca0c7474d88911576011c86e82b10c9a1a8441e82b1157607cc0d1860b0d9629bc8a740479da20ac419b831b043e00bc32788910c9a48a40f985eb1ea20c0c18582b9008e2d6c13e80ed0b7e323c58c83bb077a068c0ec80d704064a748a18948834708ac4bc8e5320fa23441bc8976808f3b44158802f066e193c324831d06361934350883d08ee471c00b81a7008e1c2c28d81310cbe14fc0df8797209a39243098b388027005405985eb000e004c07d8e9a802707240158015016648a42f5800701f607ec00983dd10ce100435094730256058486e839d011a0e0ca8582070456197c3cc87970d1a3924842416195f203aa009c02f0c8a48a40f985eb13de0a740b090dd0266004c0d188170456197c3cc879f0f2e1d8c346867b1c9244743fc87fb126908ae4ce89af13661c2c44141a3957601d47388b170739004e2f5922902c2437409989ef053a009401786450c8e03ec35091c7107a048409584f923860e748d580131c0e068c22e853500be01c453784770c4a069c24688a117a625e455585f30c2e3c0c6d3416193de00bc32283330bd648a47a8830306160ae44d8801704662d6c075827d191e118c8b88b1702c2486c115820303b20d2c94e422b92f22f243088121045631246828fc91a3108ce4f782b906160c0c7a8864501f608cc41e845c846700bca2c86a1281210747bb8edb056107ee01581c90666005405985eb01f648a4003802f1f9607ec0138c9710ce12ec11990dd026651cc350812b16b60e747238ea700e908ce7a88af901d6116c9608e73040d07ee7e584bd22f227bc152829904a5072600a80b30bd6001c0178e9306760cd43278649063a337c5be8e9b054a224455d81c9073a06ec79a855a83932aec15885eb08ca09f485291f9034e184c4bc41a79c363e4c60340b380560054003802f01660cd4770820b0bc614bc0d381c904e2189c386869d01462aec13d41c9805e02cc19a83371dc214bc105850b29060c141868f51039207ec2df860c83f73ba43189171114107267a88eef061a0c1401786450bc6082c0f980ef048243840e48b5b01d609f407682e1191e118c58b83bb077a07ec274870b1c7107ee077812104b61c2c3618da30456301a0e4d0e105623d44777864501f6178c0f983250d42471c23b8121025613e412d834f0d45069e003802b002a02cc770852f005e520c7e59179011902ce0178319063614bc55d80370432178c05982710c4e1a7404f80a3046502ce18c831d0a5e00dc10a84190432178c19981f306361934182830d1dde02cc5ad80ed05c20e4c12d870b1b460cfc6f840b3861a0c1410c82b10bc6085401786a1107a11dc2f182b1238e3bbc0f98625008e1ec4151825b0e163e72023c11909f612340524037867602cc2e083050bc607ea00ac02f0cb6001c00a8047034e0cdc01b821303ca077c74041a7800e0054023802f0c9e193418e83191d0617b42ce886528b22aec212841d039203ac0d341c9805e196c0e494eb04f7504c119c39d0ab62c620e4c02f18ba51dc1ce8f3d1631069e74185ed0b3a3d442304047866a3a0c13d85ec802b00bc01580072a6a0aac1588015042a082c01b83370c9a0c744488419008e2f1463d8233034e2b341f9843c834f1a8441e8477034d011e01782ab042a10640f995350cb6399430780470c162b340d3d0c11811011e1558abb2a6a104421281c91b762eec0ce40378666069a00ad535005e) (q (ReplayFast.packedGroup 6 0x16fc1a589508b7f0114003834b23a6230a2dec495282228aa022c04525da1c3c02985b7860e081a2dac3831f7916c650883c7147d16ae1f188f88a5f14bc1be837b11bd14be4df837f11e514260af88f087c70dfc284434f80ce0df42974045808a001c1f1865f069e1e640af907887c70904003865f0f3e19ec1f181a920fa2784297d39f00cd0f8e3cc90790f2e39243cf867b06fe0df4401880107c514261be89c287c724d4033434f869223c20afc37f06fa26f2022c34f205217840af804506aa3aa445e857d2052178402a88ad0d9501161aa83bd000e197c3cc879f0e4e1ccc33d907d008a48141f182cd12310116307861920b22bf4022841123ce1dec57343e38c66434c57284990b550d3e81485e107c6134c1aa83d50cbe1e5c724857d000e41f41a788890d52009c6108a812641134e2be8e4111ea08bc4d843e382be0d541ea857d205217844ed80a31362001c83e834f05223a521a7c34911ad057e2be835520521784003865d069e0f8c45e8ae11d52147c32f87990f361ccc0af852f04d23fbc658868106ca0daca09807482bf3aa445e83bd0ca60c8c32884a70996057a1f1c57d07aa12d44f1850907c6027ca6289b087c7550c03a434fa052178432e857d06aa276c05180a11362390426988bd1d520d3c28f83e302360d9405445aba3ce2b6a269c5e10cba15f41ea84d30a13222428444d393b6028c4d88e410142197479a94c509a652c40544585884e2e240a586cb0916028441a446f851611ba2b8c65b154d0abe18f82ae8a5f04e45d581348a57109c5c486cb041e11fc60445098ca2278c42989db0522028c4d845078ef64fe4281c41109fb183c82c428d851a2662157d029055e1aa227bcadf00ca27da279c93b02862a52274c28908dd139e46a899700ca2562236caed165e104c5a043a58842029200cc3a5003211b2272c73f21fd12864ba89771caa25ca24dc8d1119639544644489a94653c223bc27508223e8223ac6530f0d116e3258604887341d421c444b93fe0194571443f84760abc673443d89ca489a20ccb01079a2baa204c4990c5d10066e189b917790d3e1a785a487ef50fc35c43f385ee4c7a0e4c1c90fa50f8e06280a313b50ed614481d886b3183c31a434f9e4a4772199c3831dd50c761698f0286370bcc175860685eb24f40ee42e18ada16c216ac48b0d950b3e211808c855714fc81742a38976541a14cd171084e1b2a14ad16d0c690a4e29f860f07c509ee4a98ad884b7160c589843c84b33efc5414253a616117a119c1b90a6d08ae0ab84c1085e14ea10fcde71bda101c5ef421ba4fa0d6210cc64f1f0d06766f2819d1bd50856381859922061d9c26442138b121064059420f812a025c316420b97ba37ac2038de483b3547416141c9839207645824207a42232720fdc60b126218120ecc3c307922bb20e4c3c507922b7a0dbce3d0de1069e2b6810483472cec2a28b20833b100c6ef41659bd22f6c2038de28207193c08184d8820b195498940fb967a151459140d7941a0dfc4a740c79576009a062c293136102ce212860a80eb402c29b4055885a4002022c92f06fe27ca017ca7f052a22ba00ac39b0315004e1c89224800f001c00980151ee60744082818e802b001c0178f09004a008c0e88ed300aa041497d952f1cee39e412c839d031e250c1c18eb728d6062479a943d1f6230642118fff0a7e005471c8e4b0e1500560938e4b0e1633da009c007005e004c00a8f73005601d473c8259018a015c10d8213073a025404b80c7128a0c6476880230afe261c09685eb1f623a6c8aa9059203e17ac02280b312f901162f58045016736741248dd080eb2d740034015800e00bc770821920de215c324864d025a047c06b85168027001c0178013002a3dcc2f6807503e639e412c820f018a015c162839d0192031c7a18383128a0c64768811f0046261c09681b703b2008c04b80930bda14647cf91751c4501d67b98f5505910056003802f042a520c183947d193e1924326831b0252307c1ce816504da4c94a8b8f350d3a0c2443683f500e9004e003802f0346004c10f89ef00ae17b40628ff5005604b418d8093012e03240638709016610041fd8e228027001c0d182591cf207cc0178267041603ec76883370c9e1924326831d1122250c0158055034e31b40e483f120ee16d483b892d2a56096c00a819d26de004a0e4c1c9024604bc28b41c99d6e0e0c1588f3b05ea3cd47d886070392146c0dd8f9f0756096c60d870b114e305c2018e048393046409385110ab6388c55d83de834f0e74a098123025e145c9b390772a5503ee01780070346099c10582591cf207cc79d812906660e741c181a70cb606dc0158055025a03ec4a2811f03923eb40ecd0db059d072601785191cf6388c1ef883d181106de05a8ad724b62b4a0d8ccd9080633820d3c007034600bc105850b066604b44a2811f1fe6145a0d1c0071d260cec09487c5066a001c19d88910636192432781291d2600bc0b281a304da0e7434e82ef230e0e4c1fa8f00834705942c2800682cb0cd4003833b112204a4749802f04c209a42f189f1073a0fd4179839300eb04b477c4007800e01d40b2821b25f505960038ed300ea001c01781d1005604143bf952f026242a42f684ff093a06da03ac0071da6001c0e8800700ea15c40118165073a) (ReplayFast.packedGroup 6 0x2c38f87af0836405a125c7a10eba1e7c33d87990e4e4074786401b82ae006c825417ba91219b42e089031caa284a0b8c709122d057e0df806102f505161c1925a8103001c04080c5869205c40334081800e05140af858d01020d2483e82930b5611cc2a18edf016902060a28349069602040af858d20fa092c06280b51dbe150c52989650a3a06ce79f90671d3e314410484e882e337d436b40818102001c32f87990e8e1ccc0a285d50b7e0d2c1a488c312ca44640b887b4810306cc003834900ce37d404041b3828a06cc0af80070482197c3cc87970e8e3924149907d08e61a3429784ab0d0219343ee4293851602cc7ac8999148210841c1949f0c1106ce00386550b1a197c3cc834907e6457415841458526001c2c6815f0366043c1a4806706a21b5a087c4b520ae418c087815d1cf6030c0a2429383660d4414980070be21b5e32f879f0cf61e643bb8e530c262cb4a278633049e45b22eac34912c1020600380670482197c72987990f3e1e5c3bb867b1c92406c9988b2d289e24d404086d68527057c0d980070c5a197c83e85d50f3106ce0038349069606cc94b8869118506ce00381b306920a4c51680668527057c0d98307084e001c149907d0706092c1ce9413037e2d5441a41b3800e06ca149ceeb0526392a386ca5b27da2922384c2911481043e25a810f1d611bc665f8e9e8dcf0de440346a98c1e2262342ca2922ba291a340d4d90b624532316c42702961fcc325869e88e711cc1be847306f6238230bc28b204e351c7ac88a082bf16340af45f38a8a48fa0afc007069204cc0f9862d0be6185c1d188f10266160c51d81f3144641f490a8edf2286057c1bc8a350a8a150c1de8209142228dc51c8a7b093d18b672980668c2f28fc2b6813303e64e1a306cfb3044517ce09981f310c202d22e6c72d0f0617322f7c411229917a618f86a889430f34267413d80ca29ca099c13d008a04cc00386f289374b9c4f04133a0fa04f4022813307463a4c1a5802b093504ce00381328937126c1bc84a082670d2c09e907d008a0d24461837906fe256c4a8951f00ce3ab409943a386921bc20d4c201020904f60d48007008a41f409e8a3d06fa249209ec1a9000e011483e813d060e0a74120865f0f3e1e5c33d8e490746210447d883f126a0de42f98066874718b41be951f0c1906a683e82410cbe1e7c3cb867b1c920e8c1ba837d06f606a42f485ef0fae1f5448289352a3e249a2f7c37d06f617a41ba82410c2e197c3d0875d0f2e39243cf867b0f321c9c4f0901d219e489c49093f90fc217ba30bc3070cbe1e843ae87971c921e7c33d87990e4e09048fa901d219e489c49093f90f9e17be373831c8bd3197c3d0875d0f3e19ec3e387c91e1a23721d1c65f0f2e39243cf867b0f3241f400382410ca60e8c284882d105e1a0414e89352a3e019a1d1c65f0f421d743cb8e490f3e19ec3cc872720fa001c12086530bd20a7418386170bde47d4976824b0d0a0184913923f1242125c867861d202e113405b854306020e8c20d871f0dc517a632f87a10eba1e7c38c87990e4e1d8c00382410d1a17a446d46f98ad6173237aca0f0c0d1bce1a489688de30d2c4af41c793a2071a354c58b0d511a8e2c386a2816716240594099896e0262372c6551e091b3632b8ef68d93001c7be46c586f21e8a361c43b0f6d1a8e18f88ec8d3f1f6c3ec469d8146356a34dc0971829024638880908d1b0f8c0d446858f321e7c889868191e24754508467f84ea29ca336c9bd1caa26fa318d1f5252a189c4508d470c9a1abc0a9905c8c5f052c6a384308c5b0df41ba890c8c4f0a2c3f98371291e12145b146178ec6019c8b3856f0eee184c62646118822405a306c94113c225222f9d1f5143517a65f6938b09260f1491b85430a8a11147c1840a8bb7006c03a45d785f624822eac52f22ba236a2e8d53122ed17366bc935b0b63183c65644dd964a211224fc4b30a3a1372157d2e5021906ce83e80c591ae06cc1be88d8808b001c1a482af008a03141a581690cbe1e7c3d0867b0eba127c18381d1073a0e0c9448066893f259c4af87e90fda3c32157c34906960314022800706aa0ef4157865f0baa0d36387830703a2127c76442af800e0d541de8045018a21fc1a4834b0cbe0d342ea805300aa22f4754865d064632c439740c5818a001c02280f1069241f432f879f0cf6175a062c045018a001c157834906aa0d2c1de865f0baa4f7c2d885070b7a27b453340c58b9a001c1a4834b06aa0ef432f80c50ba91736003804506920d541de865f0f2e0d3472485cc855f0d541ea887f11120abc2e845d9912a009c26b8d808baf019c0e389e10b810d363cc873325de141c1a645d592be141c4b345d187aa225401384d70b97054c9f340c5a7be15f41aa8ea9117a031405185ca8b9b055c1158eff00360e0c830904a89a70ef42bc42af8afa0abc35493df09a5172e4568d5a8b9316944e794908b8b32c44cf405594fe4a5402a85b913460a1416145c1937a0ddc50845a7949228ec51583c325dd071e0e389c28a0f1e7c33d87990e4e141a239c9c106fe23da1f9c8f323aa284a1d3c473074d0d3651a91e714710116022834d0b4e0ef400383490696197c4ae895f0f121e643cf87270cf611341f986388b7f0d2c1a48966869b01142df834d118241f22dfc045000e)))) (q (q (ReplayFast.packedGroup 6 0x18b42374267804e514c1e982670b4922364468666915f2b5c5908b091cbe2bc2453c61f1f5d138e271946c912b15f456b86191f5e1e8c2a181b705322b22448d3a9158122162be89b09107187c0334869884e54aa433c5751f8d0b3e25a83d70cfa48cc16784dc90cb0b7c807404d8afa01342f0946c809b2ac40264861a04a416242dc9fd0089215e17d85431c75213e2a19390908f417c022483d98e6019a026c57d07ae19f44298d2b009a2c9241acb51222912e604c8be309725372416c57d1711205e8829304900f1514400c56321224aba240c48111711fd620887f4880310041278255174d1ffe1248dd48ff72b6476b8a868ff3253c0798b0a8fdf2c24079894c8fdb03cc00f47e99a164e5a3f2c0f313391f864fb80f311d51f7e57c855c8fbb06fc9a147db96d64bfc1de8411251906be36781af22191f6616f8f0a8faf466c27547158792457424c871527d6103a129c25309391f560a986ae85b7426c30c925b212e1d843b182db1c921e0c95786330c6a152c8d147d383060b123e7c41122191f1e24c8f1c8f8b1094a4647c38ce62b623dbcca314420df448947b18f62272c1bb8a208f630dec1ba89d8835315b40d447af89320e023bfc49d07be147c3bf47a993ba4d2a193c655064d1e9624c87a283df45640f787ff1d6116ce2a285b28f47186488a445f9d0a23fc22f47959e5e46ca3c3c49320a51dfe0e481b71bf11dc624c88e28e7f178c717473d896e013238fd0f903b11c3682b8b8901ce418c25881b51a211b5e1de86550dae4af45054709896a01d2371c49927211b5e32a93a5257a29d2342c6551e5116ae2d5907c8cdb08040cec6550339186e3b1868926da46ba2edc30101e1169e309806688c33dcc02b80c908c100be2dc802f132503fe07f89a489d33dbc22b404d87a247e4212804c899302cc1e88425057a117a0aac15501f24f9a1fcc14f141d0e9611181e11f150d660a9837285ab0b543024333884a009a18dc15311cd0c06832864b07e50bce109852e8537001c00041b1a91a109403440878996134419784c88003021c04081d10002041c7638ec92aa242ec098865f00ae1e641838763073a3d0c16181f3041234ac0a6c3bd0b2d00060d880870102074414e814d060e0e741c18349029a090404081690cbe3bac3cc879f0f42186c393867b0eba0a6c72a800114910a6e32f87990b1a28d48ae80b48363021c04081d10b1a548c0bd85d505360f2405a417b80e6062c183866d0dad021e04080871cd205ea0cec6b9273604120bdc19d0102021c0a681d1036205ec1ce82f7060a0c342dc865f0f321e7c39983490cf618e4a0885a682f7021c0bd819d010207441c1838f07220bcc11581570426009c444829124010bce043865f0f321e5c72483490e66169ca3c86848363021c0bd819d010205340e8865f03620e7417b830d04261abc03c81710316053c86a8d950c1e26b20d8c08702f606740408383072206c40ab85da8363197c3cb8e490cd20d24529419d8102021c078817b8fbe0d240bd414d8baa39541d140c5a17649a2043c0870102041c0e8938f1222062403780c5029a084c0b8814f0d5e14bc1b4838f074a005a0a6c0c5010e0204763810703a2062485d865f0f3e19ec3cc8763271e04c47b9858d016a244417980a11a6a05345ad83f9073a1abc17b826904ba06743e183590c09067660e819d068206c2179c06f031216343719461077a1f0c3d286051846283c32e40c5810e020408381d1122203c406283bd0dc62114a0c42eb8b060e92043c08103a2021a0f7c0a3084203d40f740eda28a0e72043c081010e084c076429ba64e1752109c15301f20622076c08704260e741c180ed0d5e527c29742138102021c07682f7042606240a986af0a5e183c5254213810e03b404080f90d5e14bc30782f71495021e07680870b1a084c1ee40ed810e0ef4062d3850be1021e04080c5010e03b40c7818900de054c0a786af074a14bc07a92b881db021c04080c501f21abc297860f066605c41ce842501da115a07ac42108fe115a043c081018a163407a818905360e7417581550d5e021a175c58d0102031407a818905360e7417b8a610e1204c432f8e7904d209743cc879f016a1ccc33d82eb05e606d45ad8c1d0a8e18d424c86630e1a0cb46b242f3860a36546a4842108ae11fc30442eb990e31d41a28c8c853734d47a190a707260bbc17988e70c0e008411184e90e1103d604080c50b1a03e4357829b073a0bdc38f808781ea021a14dc081018a03e435783011e6a3bd418d943d0316020407c86af1e6a3bd4180831b0e120e0c2c6865f1dd61e6430787330692239c3028dab05d6437c4558fdf0e7a09ac09680b505361264386473d85ee1c7e2c680b50cbe1e643cf8733069219ec935870c8e2329fc8b88d948e1341f41a58a788dc70624a3084de8c4f189c65c46d7860e0e72336cf43228d17060648ed88a5f47e43038291004d0e9650783a489d30b5c136441b884222821d2c6070c0a33c41d243f3884e2e249268157132a1f9218dc42717120c6c50786ca81eb109c5c480e703f6122c85281ed01ea03ac42d4087884e2e2482b831b0c8e193c043885a8637109c0a88538860306ec18d839285270094110400ba4e62282000d23f244e248480e89e127f2150c2a580b705a60c0437086e30002) (q (ReplayFast.packedGroup 6 0x533486889ca84b726cca668a08818b1fa46858900816b2d5c528402f859a0d2405a8007059a23a401780c504b6279c029870f25620c1c10b8e41073a09ac0e8921084b7031405a8aaf059a19641bd8acf04b60e7413dc1bf2869096e166837b0cb202d40db82f7113d031601780b5155e0b3400388e90cb20e0c56780c5027a279c734837b123e1e9c032872d202e10444148f3305562b2209ec0530e1e4ac41838217069a081a062c0b5036e0e0c0178007059a23a406289e700a6293456b40c5816a0e0c01782cd000e23a432c837b0ebe1ee487d90850c1e23c456c90590af6018e2f09154805f02d455782cd0626001c474865905622b4c01780c513ce018c1c18acf0402196424b88290d723ccc5648ebb0a7e151419888eb01de19bc86c8ab90d9a247a031cad3059a196400388e9016a0ac401780c513ce08045578313093a2b3c0db870329121ae41fb87670f723aec56b833101de04f40318ad90b2e4eec1de81c9173a23aa09ecd4d10523d143068ac911d6376c32d88430391018e100833f212e2b5c1c5831310f221d432c84970e06522435c86dd0cf61ee475d90cf066203bc09e827504b60bdc3698637056e198c0318f0b0acd096e2c1839d2826075437a413d827a29cc48f806126c50316183870329121dcc3dc80c507060e740e880bf04ea0a2c17040c5a4fa43ec8428ad70c1e226456c402f955e21e443a800711d209041be837b0652247c4f381d1060e2b3c1ce821305b60e0c1c7839115ae0314161927304122c3c4508c931a8e2b6485a8ac90982055c0178074818b09d4145827a816b001c16688e9018a02d412d837d06f6247c4f3817b83a205ea12dc2cd018a02d41898ad30562001c474865904b62ae456787030d721e9c3af87731d761d343dc82f5066203bc11688eb27764d2c56c860f021e2b244788a9b200d0bd60f9820113ce0c1c16191f504ea0b86a278ad8859f09d4a27425b8cb2001c47487030ece1e3412d82e101de0cb40798327223a2b5c48f856b15b207440c7818905e601bc1fc425b8cb219b4381819d13ce07cc18391f50f8503161668349000e0b344748659018a07446e589e706f61c0c3af86dd0f720bd41ce82cf07062b5c84293df04b62b6217acacf1b96279c0e882f705ea2b5c9ef825b03e603c43fd42f5a55e22442a1871115910b3e0e8839d07060f3a062c2cd123e0df416780c513ce0b3400388e9159e1c3c13a805315ae1964381877328160fca062c2cf018a2ae448f82cd01e60df4189800711d2196456787211d760cc40f993df15ae0bd41f9c89515b10bd6189837d01e619643908ebb06621c0c3b9913f2816452425384ab054e1044564898f223d0b3e47580c5157212a448f82cd01e60c4c00388e90a5213340f9873127be392456b925f159d031600382cd11d219644fe8ab111d603141e0804d042e0b3c46d907d13ce2b64564891f15ae0c4c39085752845031655889fd07ae0744083938f1a560624037820d01890b360038a33069602d44ae83f3145e0b3447781d111861dac4078903009a0f5c17a8066901f001c5128a33145641f432f880f0f3203c43998747060224723b5c0071466209c5118a2b0496197a166c00714660fcc517834b12ba02d432981690ed604cc10b89bb059a1d7c38187830e56288c51585bd15ba4fe40ee84110c1e241682c80668ed7001c51983f3145e0d2c4ae80b50ed601341eb927500cd1dae0038a33016a0d2c4ae83f3145e194c512865f0f321e6c39987770e4226ec38782752816019c3b58ccf224a28a21f9c0071456001c519834b12ba0fcc05a425b8bc23f6c029945315a203e4109818f08a6096a1f9c00700a626ec2bd8653104e197c3cc87330e8e544c47781d1120a289483e880f049603c451183f31239241602985e10af651b47344903a08628ca3a8c4eb06823d12170c6191c921d4493e833f05c123fe0dd886c91eb12bc2a68fe691e715f443f828b06aa11bc073951e91e3186456b435b870e0d6a461c307042e230a476c1a5070e4972475c007144e0d2456044dd885e1372474c34911cb26341a38a3291c70d1c52148e18422009a46fc1cd26290a5e078829691bb0f4491948d98dee3fb4a3948d783c2001c11148d3873205c23cac8a106dd16163ca92ae8a5716142954617851615f430b48d1a0ba19340a546178166222430b44c9842213245928f56919f195c79948cd878a35e48a0859691973e8434e90de919319641be870291730dfc40b486989660f5465745cd8ebe17343d3476b80a615f40738b89084e16141428feb25fd1bb62a18f1c8367125c78c40998966090c83384d9166e03bc1de800714d606cc4a3837d013207cc9da88cf0dd906ce2598e888133026446580271192001c535906701de090c59b816906fa06cc3b0876b0df61bbc4348a05060e0b0c13a828729a62a72434c201276906ce259800714d613641de8243166e06cc8d78a04836712cc46488cb09b20ef41218b370366459c59e41b38966136435781b3117221a2465c0fd20cd23264d784a5068e29aa340c7990f2e1d1c724868083df109c06a8301291a07ba1b3c367064523162458f9488db11b46dd41a1a8a60684462478787861e1a463c8bd0b012316a2f80268b03160410885a4817f02fc562471f9d0e1c7a461d0310089230613a940a9173) (ReplayFast.packedGroup 6 0x26c42b5864d06e61f540038a75129a0df408240b180aa0e0c0038a7516861c2c84287b90ec648c484287bd0cf64a0c33582951f1d015608980b100aa25341bc8387030643ec330860f0e02281c63940b18cb202c202ac0b106ea19641c3805516122cec56b8499156a20e4598405586ea19640c1811300a20524598838706ea196446790fb0a7e068c307924900aa3724470414986ea19640a44113800e29d41ba8b3f02262cc432a814981aa2cea089cb3f02262c2432a800714ea0dd441c41138162052459f83750caa19843808113032b3d04077942c82270dd459f8317022601420a4cb3f06ea131c32a831700a21fbc33081138dde1c04198811329a503561c3882880a3052459d805101aa2bc424b800714ea1964505894d15e201941bf9151077a2b5c94f8f3f164103560288149129a2cec06a8b3f000e29d418991390caa282c1bf86d70d723aec19880ef1e7e21145908b3108122b5a06ac05107ae282c0a4894d16760dfc0ca80d51662150c0038a7515ae19643e34195941601440a4894d06fe2d0c3858195000e12e453a86591f5e14740d1419580a20f5c5058149129a0dfc4da82fb0c6a205c3c1863b0eee17dc208808c80a302c458481490fde014459090990e6a195c0a4894d0e42282a028c1490fde0c4c5848657129a2cec505837f116a111c0ca8b432a261ae43c18ebb066207d40ff8ad70b322a2c1df84ad0ce2126495d84910c7244540e08050832b06d459f81490fde2c244a68b3b14160dfc0ca8af1152e2b5a0cac57d0cae05244a68a0b06fe1ae40ca8299166106d60a487ef06260c945848657129a282c1bf91390dd5065625583131d761cd450f83310aee51920c8c3471369060e1c3870b21f505265058183161205245a180f1227a2a820a4c1831612282c0038a7506f619640a48af11676064459f857d0f4e1ce43a6819516622b5c45786d90976104415541958a864a942d88fae8323060c5848a0b000e29d41bd8659029244e490b8214830705247344165aa7e51e20a4c0071416052453a837b0cb22cec0b2878d154239241808b3128f2150c1c18faf0c1e47e40b84165968a0e1c4148f3316420a8c598414994162d0c0788aa101621964897411384ea03e60f981fd05860c1c4da40d986fa1d7a05cc1bf0cb204ec0308183129a0df491e40b1800e29d204dc6590d0d01ae04d86f68083265c52181f913d500c6014803116e500e61a3834b14b100364d0834912c5001601c826904be00140e8802f04fa00341cb804100d613ec15880b11a3a34541a28ca48163101c65383411a3d01ae0d581070a3d01066928ba1080e34b201cc1d1005e09f4002800d15562e8c699825d024e34641a18caa801b003412b4005800a09a401c825d1b3a0cfc13483971bdd00e6002826904ba049c1cb801d8cf2151a006ce7904d20c14186827d00820c1c14b4005872e00bc13e81690482007423184870916003401c80b1000a065c0e28f370d76000c016871d05be01ac1a082f519dd00160068039003a122c24380a103a200bc13e804102d2087c0b281bb0262041c28f84e1000a06546648407198d003600e848b090e118c05081d1005e09f4020800d017206ec0b240b9803a121c0e88041005e09f4231848b001a01ae24380a1005e09f40a484fb238e097c19f806a801b05a40988137020e147c2708327238602e406c81951dfa1afc35d86a50226003438e80f90682087a07cc2dd05be2edc12f820a81b32e045c38b7b00be1f6200ec1d1060a0c34017827d008205a475a80a5032206d40dc8257026e470c28f84e1003a03e4002832701723bf435d80d9170221945bd40d981b20d045c6432797b20d045c1400584823cdc0588005005a071435f86bb0d4a1e4c17a8cc910ca339217ac4071966099467040f9843e03e405881c505ea101c1a08ce285eb33bc06c8d0c81f32ff45c382f5172900760e88305061a02940dc81371d6a147c27884f909c209f40208307036a005403c8457031203e412b819102d2090485294771fa216a46498c2321f20d4448b839f07a61b2400e825f069a0c9c1e78b8321862e421e7cf37005a35721a6c34d1e6e0f3c0168d50879f3bf435f8683126e35521a6cb8f21862dfa00ec01d079e0c9c1f98b7e864f119c77e8f1707dd007679b802d00390ac65cc834116e90a5e24381d1014a3ad40da8015031201e407c886f09d1095e02081d1060e0c342438d95036a06e409b80151f6e3fc20ddc4fb02933f3c0d5404183a20c1c18684831b2a06ec0da81b9002a00244558149009204dc14b825f005e0124a74804104ae0d14202429783a2120c6ca81b90292012409b81b5031203e400a88ab060e0c3400480791d6a0c141a68327052e0ac4a7486a0852f36ac14b86030c020bca158c4831b2a06d40dd8371060e074418680150012062407c834d05610c9e0248007064e09ba0a4c1d1090636540da81bb031206e40a483f7025a02a21fbc16903a2120c6ca8191037606d40dc8015115605241e783f316f60cfc5bb43f387e62e341a28b8a87e7036477e8b99068a2e5a1e7cbbf17b20d145c1434d9826167a193c2232706147a0a4c25d04be052217ac0d91df905265ee83411709036635e86ab0d7e1a9406c884902921384170c5210aa90b369578af0856f1f844e542ab85aa14d212dd4cf04b6))) (q (ReplayFast.packedGroup 6 0x17c02c805d14e622c499983d711010fce1998456876b23841da802687530ea41ed43ef8a322adc28a427984f20e721f5c39705850f8e7b182c887c32cdc59780d5153d0f3e013888929bd0e4e0c48d3502a60e4a110c37b0351077e0ef822083830fac91581c08437086ca5443c7841e13521dfc2fb157d0d9e396877a863b324c4624309861209241268b7886132ddc12a8cb6854332ec2d68cda852b00847654273870e0e04133c499005d099624c8f18816315f43038885041e02c2131c1570529086e010891b1f3508161c3866683eb12644034181832e06020d0c5e7034106d60748366830b0c7c0c241af84121a8a008c6210021066e02c85d2830b161c5cf40b58af6517c05a85708307001c474895c81bf2f741268d7a80eb037c1cf807514ce0f1c53540df94d60a6c53280df00ce01fc145870f0b7d04d60da818280eb29ac14d8a6500ea01fa096c67b0e561d9c8b283c50df1037e03f80df14ca29ac096896700a61c3c533813384ea309a096c34b14d5037e14d8a6a811742bc88d40858e661d1c0fa407f94d616ac0458a670c32074406f85ab03a20a6c532807f0b7e022c533808506aa3f6c968826527e1037e32990fb189611d2045c0df011601fc7ed85e10b7d037e14d8a6480ff01fc045d07d010b0f8c0e380f111f101fe2d583bd00fe28ec1eb865f20fa1e640e387330bb64bba03fc43b010a01fc6394085810a01142ce83bd147628ac2de89ed236e299c1f0808b2325021651d857d0c0a01fe30790d3145501d602985be807712d442291590bfe061483140378cb24d92011c31901be1934324864f021a21a428e84d8801f06fc542400382660c1c8fa82c3050e008c27781af072200dc720826d026a09ac18488a108c60a6c120829d0bc6099c1cc8297025a01d4001803b007a32f2001c0030c4a003c6b88d9f1a2e066c18e400f8c4a0d0c10d400380b60214001800f00fe341c67f91ed0409086e650805b198633d46548ca105a6064c7814075870650cc08b80750cbe1e5c724821b0cd104b628f812d024e501209ac9fd0bc500de14d800704820a74029865f0f3e1e5c33d8e490692019c420883f1269008e09992ed060e0b0c143829b23ea001c1ce9413077e014c1e7827304d600dc13185c30046246c429812b0ca224444444023837e197c3cb87a11c921d741f78023024a147c2b884bd0a3614fc2b290ad1669008e0df81351b12008c08d84bd0a2214fc2b282a087df4b94aa743cf825e048c054826119f10efe183839d05863904135812f024602a2133c0230afe099a108c21111e50e7e0038a1906922a721c7c44b12750e36309930086d3184c53e435ba1fa4f621a6c9b7068e019a1a2c4f700ca53fa193c00700cd0bd61a38a6285bf238c4cb42198b3a086447042dd8afe1692158c65915490aae02889a107ca2632151c34711a90a66450836c852f0b0c1438026852b1fac1b941678c26059a13ecf1100a109ee37d819084f33d0c162425f941e226212ec1f309a5095e05580ad1a3508462be814b04225484217802684470a0c1c78370843f02e42ed421589561a02105d4d7261a123c2088eb283ff24ec1f2891e83eb12ac40e41d3804a088a0e2c007224229220e1c279062e0d6a0e0cdd7180e09446b341bb9bf629aa0d7c3692871068e48a8554830302dc0e240dd83020374439920a8343339c6d741918caa1e320b3c56f00e6411424781ae829307cc81441138976325a000c0010de503ae990857d01ce0a443e5403fa8a62b444374019807e017c00c40b98172044c2ce948d16d611e49648073022642a419e80dd11c21c1c05c859d291a0cf45b5847901d6451c25180910739044e05c81131b9601cc405903113ae0e6c854833d01ba304c2d283d31e4e009c14381ed0bd605240b38b0325aa11720a4c15113a6147c91141138172044c854833d01ba0524405835505123cb20a4c59d0f8a2382089c39b03a6072c81891470b3a0a14a468c8f16d502e60e881a0816351245624055850e0a44078405180a202c40898055091e001c53a894d06fa19641a389b5060e0e7459d81bf218d015602a8aa100a202e414181910162044c0a481b5129a001c53a865916760df43c68e49073a504c0ea80a50e1619940d1854322e22cc205cc191000e29d402880b100aa2a841b882c501720e720c8c051000e29d41838190836b409c14580b3111105260a4811315e2001c53a8659129a0df43c68e490e0619ec59d849700a2015455080b103062d0c14e88b5088e1c2c3129085219e18dc698838b071a070c1a386e083070a2ca4787f3090a083c7398ac48293044c0038a75129a0df4578865904f62cea089c0b100aa2a84028811305060c0c1b887d30162014408983030739044e05880551542014456b81130142053c1b88b3b16b60a2c24c862900a2015455080b1029e0dc41458e4116760dbc327870b1b3237b41a28cef0372412c71885431661044e0588055154201440898b43204e0a2c32689b08227044c05880551542014459d915f1662396c0ab864f070a01d482585510149044e05880551542014420887f30c822d0c598841315e24bfc2478b3b01f3150ca0340b180aa2a840288383071e02c459f80f916861c2c84287bd0cf62cec9598ad681f30a2c44240b180aa2a841c7800714ea0144058828b01f2) (q (ReplayFast.packedGroup 6 0xc2c01a80df068e0e1c0148a20806b001c7af40238192012486e8ccd048209fc01a829d057e008c62440358192012486e8241199a09fc187834b0192012486e824108c20b9c01a816d199a00a43478d6b003a0d1c14a864528924ebc385833719aa3f3a14ac2950c1231cc3039177082a192c64b4295a75e1c2c14a8e6282db0b9c3268c0b28921c2a014d0232521008e06480290092118406f8197003a333412091df0d22321c0b4816d1a0a42ec7fe902306da2904011829288cf184c7764461819201241cb90dc8193001c0178347178611840648d97093201d2230c24100ae2f0a1dfc17512010bfe120800d06960d1c03a8545149e12a417f43a192962cdc0a18a9e85eb2b8c56f908f15d5093e507825f256e53c2086c1f9077d017e17a8241068e0e8402f800d095e01d42a0849905fd017e1a383a106960bd4120810d12023b1c5278075049e118416f83c30926017c39b87190cf6103c12a892088c302e442b89ca849f01d4527816507410436127834b068e0bd4120816908ce0434121906712363cfc1de807508c2050c01c446194e23afc062825b1d1904361a3834b149e0e8403a810d02cb1c54538410d849e0d1c03a846702d20bd4120816508c20d1c03a834b149e150c0a18a21021a0e0ca3c8f47209e1ee40b58ac288c34b3c9328abc821b05a41d0824106e20dbca51864d064216942cf810d08c23d840c38c570f560cfc3154165868e0d2c52782f5077a0f4c02f87310e8a050c0b287b514420e0c09d887688cf09041a582df068e0e8403a82f502d2050c5108467139601fc03e80c500ea124c24e82fb168e4b12233c49306960d1c23387bd0cf603e4a4a8d7900ce1aa402844678a860d2c12094790cca0e0c307948f01f20d32127c347049d0be61bd86591e324e94a44810508061392127c24f04820be42f642ff80ea522c2b183410fad0be612082f5049e0e8403a82f9001a147c10584af08ce27f42cd82fe88cf090417a84af05be124c98088a50c1e1044209890484170004a6b820b08e90e86120834b11c90be61a582f886b74bc403342f9849e01d428e82f905ea090452784ab0bd615ec17fc4990a8603e4452856300ce10443aa881b0c090be612085ec849f0d6c17a802f048200041a38a710376126438a8a4f0a3a29642578541281a4ef42b18e3b21421d5c3ac824f05f20bfc23887630e820e842c9859709d615cc1e58a3086b70d1c233851d069609044728241037612441de8fdb0b3e0d342bd805106b624e2248c49905ea017c399905088eb124c1d1446788ea0bd4120800d095e0d1c1a58a330a3e06ec30a82df092615542339301114a528c3078413107911d6120800d0a9a0bd2233cda1048a119c6b242f58696001c17a44678406368473c87fe88631744218444ba62210ca1dcc3b10772177a223c7e512dd00e6510834712f5003601c800c8813184c4a743f98cb24cba180c0e914d10bb624b8355077a452c13dc5032229087e0398cb9072e189a07ac28b0b06097c1b092be81d7160c07340b18cae1982042c0850fb61d5c81a407f9486240403289ca80bf293c8f38a6280bb085c479405b884203d430240038006197c13d400384f60a6c001827b000e0d24420400380fe1e6407587971c921c9c00380030c1e016c0338205104a185c41783f91055016e1a4827a80b30a2c30b80b08007000c03f879901d61bf402c805a800709ec03f80070f3203ac3cf876d0dfa15ac2be857b0896111c30c93c90ffa230c10b800280b7001c02d805d00ce3034809882480b31e6439386fd0f3609ec329805f00b247cc10f901706020bb41be86b8860302e4204902b10f90bb63f18c0d0fa1087e4518c0d073d03ae3bb805f00ba416a03fc7990eee017c02e905b04f601fc00385f080ff016c13d829b0f321d1c37e86b300be016403f88190afa03ac0038045108e200c40691f31402404440287c9043e2042075c7990e8e016c02f80eb1022411c40a40eb8f2e39243cc872701d6202480e881481d715f441680e70c1e0bb486f906b01d501fe180800700fd0c061bd907b04f501fe13d829b0f321d1c39386db00b6017c02c805d1082119c0f982b506fe0ddc3e6882500fe405c4178301208e20ea233c57d0f3e19ec3cc874704f6016c02f8045108e20cc4159011107620b43078633093201fa225c06723e62172204c0b910aa40741cf44058caa19821fcc05f00b249e21fbc6af02950d866a3800b8516002a13dc40500be016c13d88a9112e411c2a1874f0e9a1c043df91f310c642bc45f94790cca0e0c307948f006e208a13dc05f00ba001c428827b117e0d8443191f3283e1bfa1b0c27b117e0fdc3f388a901e2055c02d805f00b201743098409250a22041c180730c820dc427a8c3484f7001c42883f70fce22a413d822b02ae0c04440901d0e5a00dc411888920b909ee1b088b1000e214443191f306ea09ea1b0c00710a20fdc3f3805b00ba0d8443f83f886c30fdc3f3800710a21964454805f00b2208c1bd836110c6176c44087b3202d0d8602d805d06c1102602f805900ba405c82a905a87ef0fdc202c00710a10fde02d80590cb20df420288230cc21e9c88f86b70dbe1cb4445817d07ee30ba202c37d0cb21ecc32c88a900be016402e90171102101481b88be880b016c02e862d07f30d8443143f7877a) (ReplayFast.packedGroup 6 0x77c2f080511656001c07b80810f49080e0ef8133140624fc00380f701022cac24b870322a619ec1de802f292a27d40284133840604cc02982170e1e16dc958413383be04ca101c1df000e03dc040820316661e343a9812b158d080e00381df0c2e2a6410182750e1e2b1a101c38714c63ef43808ac70f82014c7b5805083bf020483e41b9879a1654250419b952e00ba099c015134d020600384730372066c0ef837d14c6020452e820f00ce080c52f896d12ca04cc387420380a6080a107cc0d0c2e183c51c90d3005d080e00a896483bf24fc1a488f683730dd493b419b92120df450b40e78b160084148831f024e039c98b419782ce03c20c9c583002247e430394a32839063e1bd800712dd061e203802e83070f2401741818c262a8a0bac00104b505be1429449058905b618c902306e60e0c09d8f46810b150c042416b81de03320b2c49d0cb205845a9405990fe01620b0d41100e904be309812e8273041c722413189c6417c1eb85eb041a14f4568412f8ef21eec9a0944e8257014c38788c100a1002e00585831a8d049e18f8276824b1504041801f024705ac89b411b8f12060a08bc2a119dd045654f82011441044e106822f04d50396134839c80db024c4d1806d07c61c4a071c22912dd037e55687f08193032403a89c7002a25ac83e88fd06ee074450e80df14be150c76f802e81bf176c115821315a20112064cd3920f902ee26f8dff0bb100f60cb82d103021b0401e40af87aa0b72054c4b71f4d000e00182da814f000c49a408f80063c32024c003074d00f6001808e806b000c3704033841e18947f5847f0176352a014c157070a02e443f892b0e1e085c14385c50b49008e11f8e4103d2480200ac007002a0d2c1a38241004601d4019922b1e9a00a42c381e9007254dc139800c806709040118015006607440838ec7271e00d41ce83931a6a046ca88403386960d1c1208023002a528c4808033007a025401a80a700920b0c56281df1e4613240958438814f184c30c806700bf53c40284049868e0d2c4e582fb002a24040198b4d117100f61a3834b002a2404019807500460904a51823d19a208dc16180210b0e07a44e580c511ce54dc17d8067001a184c2a28b4d1f5d00ce12094a30c1e0bc40d08cd125ea0b0c0194029802a09047a681e90b0e0d1c03a802329460db4a9b8383005100d617782e3073900ce45c89ca8047090400a802f004648ac34a823d047648a41ce80950146009496483fb00ae10042f5854e804700bc1a3807500660d2c1a38022806700bc1a380750932017c120801529460bfc32d84bb29ce155c8bf839d05e206fc63985692772019a011c165149d00561a38007002a0e0c0118241006601d4017805f0bd617b424c857b1f1e522c033853f0d8e183c3038f43211100ce1a3800700ea001c00a8383048200a601787af0019005612080230bd600f432d802903a20d1c011800700ea0e74120802f0bda017c24c857b097629fc00a8f550ca254c40578c97006603240b04029807a00a41208023006a029c024865b000e17b42bd8f55026e04c428e82ae814f0e6c01ac029073a00d409780a8806b00a41848343068200d201ec00704820d2c0148347001a01d42a288130aaa029c0e8839d05ee00f41818015007228543de867b12420b7c19e807306ae21ac22e401582ae0dc415d8014814f0d2c1a38241001a01d42a282731442029ca098fbf0aba120c06f89cb018a096417d8b4b092e0b7a06fc34b068e09cc510854523c6019c5949406814f0bdc01e91e300ce119c856403d80621f7a014c007005100d65db82551ad900a601a86490c8e00a401182410bda17ac02f86ad217608cc08d4035804609042f5803504820d1c02f8029007a046406480230bda01d401784990976029c35640c9893a45c44d192c90739029e08c80290046029c27f8127024a00cc1ce88e1043210a44d140a79bd20cfc6c9403d868e017c0178075048242ec08d81b916b64834006851f09321514714403580be00d425d802f068e0324120834b007a272c17b807502c2126431c80a70f0635d45a483872a2628840ab8900819300d406484fb2112017a064c347048200d401e802f00be12ec03a81610932364c053c241048a0cfc7a58d4c809309042f5403d873a048c0928186806b00a4120811b00631a3ca09402981b6038c0728337022a045c1a3802f00be01d4384849905fd008e0118249048a0cfc01480350062037c73c8dbe806300c401190dd04920d0c66281271ba100c60118245067e00a401a8343045209341a5824105ca1a3c57c8395061e566c05380c1019e2e145b3803101b63f3c028865b1286001c089805e8063008c1268ba3068e2dcc0188175007a2e4c0c98af4807b008c1268bfb17460d0c5c28227007a42ec0718ff70272080c1f484ff033211a40cd4035848235cc2328d4f05ca3b92014c023068609141a58347048200d46b98465196a048c08f833b00523dcc16340299906344c15d8029188900d614e802306860cfc1248347006a0ae415e90dd1b7e33146298123023e095c644816f1e86342201ac007048200d486e8f73058900d61cb834700460cfc124834b003a037c6df8123023e0afc6908c8d18b200a60c783be8047032402490dd00460e6c68c4023800e09041a580c90092333486e84610046))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c28340018692001c017800100360a6c32f879f0cf620fc12087971c920a740538067060e1e843ae87990e4e01d424c8edf0ad214fc2a28543037e295401f84bb2112415c29a8279147a1044066401b8536001c017865f0f421d743cf867b0f32194c03a849925e227b4319806714da183c00d8f53007d006e4e2951311f62f9451e923f0a7e1d7c00d8e6a8003001c000410b8c5a084207fc30f073903de0d08488819f062c1af82c4819b018422440559e8a42340d6404b841a214c6ff90730b962b4201fc04b00aa001c14d803f02d20d2441b8a5d1186270483e8377142e03c42be8075005e3b7c24c865f0e4627b41258a5f14724f7c32d85e128a608345534055802a0d240038964809700fc02a804b165e195400380cd158e0c1c0e8839d0706033c79990fb268e183c30c861300a22ccc32d800b200e3cd421840cf800e2b1c066803f03a20c1c1ce8b2b14c6012c597837506522a64491805100162ccc3b8802e819b001c531804b165e280c1bd805515d2195435c8765005e0f148d740b1878a00ba034c1ad211a2852025c00700d20154574803f016221fc5998b2b092e012c029812b00a21ddc3c181dc809701a401f80b110fe2ccc309805515d22cac24b829d134e4edc3c187850f021e2c39387330e2e39243ae93bb162a3b1c57d802f078610f491f840f089a13442a5804b23bd02c65638a6315320dd407b806900aa2ba40588b330afa333c01783bd0b9902c60348a6315320dd407b878d0ea604aa034ca0301622a640668b33019e001c03440cf819a2ccc3098a0301622a641bb863b0385033650180b115320ddc02a8ae91656125c066870305da1cac33d88cb08221dec1de8fdb0f46175c02885e1134d033600380f6816300fc0788a0300aa2ba40178495000e03dc531837b01621e8c02840b19406001c53180f700aa2ba401784950162505c4d340b1819a0e0c501800714c60dec01f93df0bc207cc7ed817107aa4b6457d869d1f42416405882750c421b7c15981cf27c90336501800714c60dec07b805515d22b1c2f08fdb077a2cac8a5850321f502465fc85d907b901a653183151915015602a8b2f00d200fc05c80f100d22ccc309803f00aa2cbc05c8a0311da2a62034c03f00aa2cbc034857d0172280c0038b2b01ee298c1bd808113d24912040c02f0f4a0142034c055165e00fc05c8a03005e0ef41eb806915320ddc57d8657165612643d387a52576440c88a889f1e3a1c6c0cc861d05fa01242054069807e015459783d302e20e0c017806900a2293424c8b2a80d300fc02a8b2f07a605c41c1802f002222841cc8eb91656024424c805f0d8d015602a876300d22a6406680cf077a16442cb856b03e602042378a02819f03340348a99007e03fc501807316d632e4067825281ff00bc06680691532015436d8763007e020484d859700a20f240088afb0216298c344861b01de12cc0d5938f0b82018401f88a102e22b2c059867f14c503360348a99007e065c599406980aa1ddc01f8069166613b40b38a0280d3015437e86e90ec600fc017806914060ddc0408597077a0f2457d810b14c6065434440818402080a034c069040607cc0fe8081134d01a601f807300d2164c2cb8a630ad60ef4353816f02d5020601f807325d901a62cb83bd036101563c1803f00aa2a64034808102ce11ac5b58b3303e6123c319805f050a033407781b114c60dd40ce408180aa2a643dc86551406001c531831501fe322c04040ff9532280c1bb865504ea3ee4a69406980aa2a641de814904ea01a4501820306ee46bc3b086fb29a501a60a482750f06077c02a8a99007e059c97f8b33084a0a2407f903100d20c1c56340ff807e01cc1de81f30b2e1d8437d8317070e3ef41b18a63027603fc0c64149877a1e0c01f8149140601cc0b382c516660bdc02f86348293015454c87b906d20206599805f040901563c1803f0102052402a806100e6114c50180f1044e02cc305888906b21aba113c3bd04ea4fdc101c00714c501560a481df007e411422e8b3300aa453c101828f041e0292101c03f0292077c8228b33229e117402a83ed1406163402f863505ee083c14c804f014a19342f186230c0d01561f68a03007e025410180550b160c7c02f89b126e64c144d342039d72054c8ba41df877a123c73393b70c660a04599860f200e01420a4c03f08d603c40a48055051e077c307861923f201440089007040611441078c8f1d72054c013420f83964b8a101c03f1db2228448b41df807e18cc2478ed908ae109421088a102e1052601f80b300be18cc2478ed908ae10844cc405f8c1e186402f4081807e1ee43c1858d010203c446b80b302e222241c1837302a6239c3078666810300fc039816716660a2c65c80b305ee222431a905d0c1e0c6a01fc02f03be00fc597800701ee02041018149166619cc38141498406077c01f8b2f0292001c07b8081165612643818f19222a04b458a860f0de22ba2101c1df007e2cbc0a4800714c602045018201274a06741de80ef173a2c54595934705f105260ef803f165e2bec04081338d1600ba01fc00703be2b1c0ef820315d204cc501800714c624fc07b8081005e083ca298615007e2bec079822715320c4c35c8c8b1d762ccc0a48330844f2bec4448b2b09324b5c9a387a5097e1ab4028420f805e) (ReplayFast.packedGroup 6 0x35c32c822b84ca00ba114c4bb044e4cd47a0422786ea0c9a10ac0010c262832108c6590d721cd475d859904ba4b32105c001001e060c2cc419f833e09c2101c3f1083a51620efc3d305b9071e924803e836712d401f41b1a94608ec34a9040807b02dc01e41ad9ee639e47b240958b06025404f828f0de9068646c802e833719742e841958d2600fa0b7c845007d05061448416821f14d401f40cfa41a00fa053d0d9007d018ea80890080970f0c017400f966e012c58f800f04e62a7a025c00f00960e8401f84bb00c6003c54f8387032a0dd40538535151214ea031c04b001e0e8401f8063160a252c54f802f166e06541ba8a9715d9029e208800f153e0e1c0ca8375084e38345a04063801e2a7c0ca83750cb220e2025c00f153e06541ba8659019e0f82007c1950282282403180cf1296012c25d8325033645c401b83470d6a26cc0878b0501e6003c21390630d3e255c09d8d9524de2a12007c063019e252c0878b0501e60504504832503360d1c4d981ad2a261ee401b86b5009645c45a080a7215a421429f838321120e7409d800e821f018c067894b064a066c4648773028206b450495130f72012c25d8e9f021e008418f8b41192209f20a0c063019e252c02584bb000e4bd4538819b03420df45a087030ebe1dcc3dc86130cca421429f83830a6a1044211905b111242c2031c00714e206c44a5837d007e05045a0804b06264bd40b78b27160a12ac03141b18282012c01f8ec703a22c1425580f1164e2d0401f846d215a0cf43dc813b2885050601f804b02823b1c58284ab03a22cdc593821303620a2c02f866507ee1ee420892a683632c9c53892f5036628220a0c04b007e252c0b78b0509562c145458a708097012c58f8141095212bc582803f021e00ac0cd41418362071c0d68a0912960dfc0258b1f028200fc59b85450d723ebc307800714e2066c4188a1e8283071c4a58b1f0a9a06c4504837f00961e3472e8faf1e661d14208860f0706050409d8b6906dd071e02581b114122c7c067803f1f2212bc76992f514e206ce189837b007e39747d787f51cb1018e72e8f7f1f5d012e0d88a09000e29c41bd81ad00c606b458f8b370a8a06c450480cf12960dfc02541b183622d0458f8b370293052401741b1800e29c497a8b1f0626068401f828b166e06c43078609082240ac2b588f4836312bc9a587490f7204ec3a385ef11a10686316819b819e252c538837d15da2cdc0d0819b16090686067894b14e20df497a8aed166e06840d9936a8343033c4a58a7106fa4bd45768871210603bc07e81ab0cc21adc1be8015034226ca0d5c4b50a76110c09388ac834304ec0be817900c201940df8a09060e09e20aac0950519033e00380cf02aa176c54f92f5166e06ac5044155819e2cdc0d88a9f02ae03c4115812702aa009a067c1a1000e033a0d0c01502f626ca067cb3714e24bd457681c7019e068454f40cf83a22cdc1ba923b0f1a1cac37d801513660c1c1ce83831166033c09d80610c2214ea0e3cb3715da125c25d8b1f038e2a7c1ba8f18838f068459b41b1941206ac0d6c92d00564bd20d5c38706ee0d4406583e1168a3ccc09d9455163d06865768497033a2d041c68b1f21b214fca03419d82ae0a2c1b892730d3622820cac00714e10636039803f041e055c1118385067a02941cc841f0c8105be0178ec702de1474763894b09662c9c504837f031a3cfc74f84a504360c7c97a8c9100a2229c0738b40831b2c9c0ce80510cb611b4763894b0a3a12cc59b818d0b0625fc18f83191d3e4bd45768493032a0fd41f392df02323a642ad825f085628241ae9458831b2c9c028818d063e3a7c0cecb3715da124c9c841959d3e2bb4763894b0c5e127c1ae8a08831b1474259865118a2136a0b7cb27007e05bc3dc83a10cd219941c1860f291e42b45a0416f9d8e252c00392f501b229c20b5c15708820dc20a4c499071902ee42980ba82630e1c55140cd85b200ba064c075120228846158a58814f0c346ca83051142056c75e4063a68e012e9c08b40808b0f0c9ad403b88be11ec9e6401b87ae243c02d8131084a1b2a000c03b0002006c003802f20fa011414e80530e1e197c13a879f0f2e19ec72485f1002a309c97880a70932226a022c015009603c4022404b869e4eb43464045838e12641a4835a8077000400d8007005e0d2403a865f0f321e5c3998e490076013476f85430a8a00fc0f7906d077a129c25d84cb148900ee003802f069201d432f879f0cf61264000857d0036011410b86330c1e416401d80630c32032201dc001000e00bc1a480750cbe1e7c33d84990036011410b86330c1e4164639820d0afa27b406485e11fb651a4a2883bd164a36ac283804b0a1241f200dc3490002001c01d80670036005401785bf1dbe150c2a2853f007e003408590d91e4241f201dc007005e00ec978401b800e00bc00d865f0f3e19ec2f893b7007712642df401b800e0004017865f0f321e7c3a3867b00361754066800d02920f5c01d803f041616fa0a4c007001a001c1d1800110b615f400a802f21a65254307896b18e6416407b81e1082251442ce84dd0d3200fa066c0070036175432f87a10eba000401785bf0a3a2ac41d1938b0a86141c4d4803e8037001c32f87a10f2e3924000857d005e16fc10a92a3007e003425d906d0746)) (q (ReplayFast.packedGroup 6 0xb8e0a587f30b060e0c93e8050859f02442a181350d8a00a406cc0d90479050e09a8029028621fc05c823d04a60e1c24b8ab4828b398426c4143812205140a1823c82e74674017414581b200a409ad3f5005d03662a1828b0006017c33287b90f7a522433d800f0c2e4fe4129400385fa0a2c001805f01b200fc07a8583029610440b987b90cca150c03a40f5860e47d40f9828b0e1e003c02881450269000e06c803f05160a74134887f001e49cc318807501ea07cc2a180510f5a000a0b9c74701b200fc34c825902e63b1c11d92a500e905ce3a3872701b200fc145809100ea411c09d817320ba0dc411190170c9a0e441298d471eb2029206cc62d01b1029e9a5866504b214fc2a180a6821712546bc87811c920f143678029119a07cc21d810b040a08f2085c28b0c62076203fc65900fe2d1a06cc0d907da0674a8d91f481b3067416781f30216003c06c902b0c1e233401742cf83e6042c007864d0b06409c0a280508357393c96540d981b2001c129417d89764dd206cc245064a19641be82d10626036412b80f30d723aec3c683310ea607cc0be8255060e47d4014812b001e0b3ca3f417d84ae03cc189837d0cb21ae475d83310402003c0f9875f0f720b8c25d817d00520d541de859882fb00dc35a837d0cb2184c856853f0a6e14d409d841114020a9c2fd40d986260df432c870301b219ec3dc831904aa0df432c86610dde1e9c35a824b0e0619ec0be822b049905f61be866f1e7e03bc07e8331035604ec0be82ad036e18e218cc24b027a0c3c1268f3f26e206dc1ed83af276e052c014430f8a8a4d2c9dd82af0c1e2264014430b802a0922184d169005d0c16803805080e3108ca9283d1205e01c473d940885ff0e1c0bc406b80d600ba17ec01501090be6129820104a90bd6259851d25bd0bc60a68b4501f50b9e1a3823285cb005403942e386fa09343f6825680c7009474f40018002018a16fc00129f5003e000800e81930004064418f8002063a02fc00100bd0606000818085bb000427940e38002038a08ac001022904ae000812a80ff000403f4039800200e216dc00127950b6600082f485a3000416f42a380020a8a166c00108110afe0008446857700041c742b980020d120ddc00103750ade00082b68557000415541ff800207fa159c0010d2d01460008050855f0004166404180020102154c00109cd02660008098854300043d8429b80021dfa14cc0010fc1031600080c4852b00043db428f8002540a146c001083106de00081b6839300040e4427f80021c2a13ec001071109e6000879084ef0004154426b80024e4a134c0011099098e000881e84bf000457b425d80022a5212dc001163909660008a5884af000456f4255800227aa129c001148509360008ae284970004575424980022352122c0011251090e0008946847b0004510423b8002293a119c001135d08a600089f6844f0004502420780022a320d7c00113b105e60008a8e82d7000442f41638002244a0a6c00112f504c60008996824700044ff40fb8002268206bc001139502760008958812300044804085800225ba040c001127501ce000899c80cf000449940298002001c033865900e62a8c113802f00522cf494e87c680e70004014803f01022cf494e807315e600bc24992ad16163b1c5918f4f281901ce0008007069a000406b808100e602e4014803f167a0c1c8a383e3010a058c04888dd161502060008b3d0002001c033894f0cb20df40148081007e150c41483830246000400380670cb2253c1be80d70cc21bbc35b831306620d340f98307073a1f7497640818002001c033894f06fa00a406b8659007e020459e88290cc20e0c1a686b7060e49bc0bc40818002001c03387f9129e0df432c80290f1a1d14077803f167a3d6c1168b2280571d147264029800202040158b0b129e00a4007800700ce0df4099402b800202044a78029001e195407d80d70056019c1be809d15e62cf4017801504ca1e944db8b2300a206bc74f409d800202044a7802b00ce0df4014800f0caa101435c88c90dde1d94395867b167a0c4c04e8001092e00a400786550d721c5c29080d7053a00bc13283c50f4a33f431c8d791f060b4c2d1840c813b0cc4077814d1089020607d80d70102098c8b182871961020606b80fb02ae088c04e838509060a7c450833d02d60e72014c001010203ec06b8015136e0c1c01492b1042e1c3c02982068103000406b8b3d0172001c4a780670cb20df41a68053010103ee000813104662a8c4a783791616195c3c68e490df61ac429f822901f508ce00081311616195c551823b000e035c039806706ea1e3437d81d1046508ee0008131167a2c2c32b8aa315e6125c0e8800700ce0dd43c686fb04660184025915084670dd4548818a826300045518131000e3b1c59e806701f619641ba823322762bca119d52301ad04c60008aa3129e0de400386e700ce19643c640d78002001c0338659141a035c5518377046603ec0988f328467000406b8131000e019c32c8a0d15460ddc79980cb0a7e4c8c94e40d780022cf41938001046603c406b87f900020c4c32c8a0d0d720d1c75d89b7066207cc100800f27be0202119c0010626196411980f101ae253c50684b30a3a1984377822d01de0cc4100800f04862bcc4ef84d884670c9c0008b2301e2) (q (ReplayFast.packedGroup 6 0x2d605a83f5043100960128101067202ec24180eb82ba03dc07583ce817704041118385014a1e54450820f0c9e1934190831f06e20af40ae88ad0b4900b609681350149009601280b910fe00a43098336804b21fc01480b9005a3b1c05d814500a612740db826b0332104c70e817702e606140518025046e0ee20ccc1b7068106162428176828b00b443f862504fe014405c834d042e0c1c19d40bb805a3b1c32e8647030a051405d84d7246500b605c887f005a19143248029036e06642c0889d0b3e17ac528834b0682012c1a44199836e127401483bd1d5222f41a5865b04fe18944568e2108260d02016c0b9118e02e40db849d069e0144029887f005205a40e88213068a0ef44568353252a015c1a08413067e355c70e8d2917e6066401682511e6d0d160db849d00a600a41a083490826012c6fb83451d8a05da1a9cfef1f6a1674741434f817221fc2d4827f0c4a0d3c1a6c49d036e0d321a7c87f0b5209fc014857501721c3c958827500c206dc2fc877d06821cb48d2434d8b5217ac719434b8696092c1c6824c869709dc20993ab0e4a1d141358526869303e40e2434588261b0c6fb8177090a0ee21a0c0f904950cfe9d5872d0f1618e219dc2c3050e172405785d8867304040b381c7007e0edc1e743378a7e06dc75741678202059a194c4a9099d0c9e00a82a885af028404b848084230b5c303420b8422082a0d2c123034a097218dc41108910c6614280d6857f0afc12442dd81d2043a0fcc23b045207e403940c981920c4c33b84af05ba096a180c13b02b90bbe8a9822685c704c404e80852a8209220fdc15b03f60574087802129590ae60589152850b169c17142738366043a134c60f0b4e1864028815b200d09960ad816683eb091c028402f881600ba0f7c403005d072e1e5802e83870f94017419d8a4213120bec5210ab505de290843482e7148421b403f8a6e00fa0b3c539007d057629d803e82b7109c01f4157885a00fa0a8c15b007d0526217803e828710a401f4141884600fa09ac551007d04b62a9803e8217057401f410182ae00fa07bc4c1007d03ae261803e81d312ec01f402385de008a05ac0530169037e2c4873c81b311e422540c781ee10fa054c65b07cd022e1ea80a880db12dc46e4069853a0ae202cc3770385011603485a700b2011400780291e1e10442b792f50e061dcc3af87b900da42b4102853f047a3b540d5406980b2011497a870300da003c0458091005e04b412980690c5a53cc11e408b80da067411e804525ea01643c686fb0116281c02f408b80da067411e8059008a4bd43af87b9040901b603a803f00b2011497a81350a8600a43af87b9255e0144036860f1f5d01b602292f51132035411e4059808a003c02c803f00da094c03a81350a86125c014802f025a1d6c2b1406d80b200fc022800f00ea04d42a180290006022a02cc045001e0164129806d00ea000c06c808b82e608ea036c05904a60114007802900da059c14a406d80520164129807500da031c12c84bb0a6a14fc04540c7829201d2045d3f3005d01b603a8069008a003c20890690ee61ef49a5825900da0ce4844406d883e108c208800f02b605744d18bbb03e60a5a034c60f0c32169c5f2805080b30114007843b018e016411e829500ea022c30785a729e232fc1429007085e10b403685b9014a09640e581510312009c0808069047501b6216838523f601b2045c0450116003a063c253008a003c0288619011501661298045001e0164045c10b005d016630788990b4d011602c804480e31534045405980a60bf2022c04500e2094c02c8029018e021403a80510aea186433a40c78052094c03a849b025501160388253047a031c06f829506f201140288075092e03a407588010a7e3ffc9248015010a4ac4088c89318262272075c075100e0962074cec704b207d4017404580ea08f402280eb047501162bd825300ea125c0888727028229fc0be802f07860114226841100c240044fc89a301d20f8c191414180ea09643c3802e82231e0c3ab807504d2023a06fc0df018e01c4129927f0f1a1bec3af87b900ea08f424b8f1904b20e1c54940df847a01d406f80eb9d8e09cc12c40df80ea01c41298497018e08f4048827304b200bc24e86e7070e1e043c69495169e01441cb8f351dea3cfc28e865b158a23fca538512818f00fc0a1807480e301d40a1803f018e54647ab80711649031e06385a7005201d406f823b04ce02e404892b5028600fc25d873318724edc3c5875d0ad2158c0bb853f099a14d431e87ce81bf08ec03a8143007e096413993010f5208f424783bd01bd031e2be80b90c2e08f403a814304e600fc12c8427028214ac063830113f1000e03a800301b314fc2a18545007e1a4c12c4003805e01d400183d703de00fc0a180d70dc6014471d83c105f60212001c075005e126400792f5272201440758111007e036412c84af04ca1ebca06800306a608f206cc0751d8e024436880d88223160c21384b50c5a1c34763865b1cfd03ae03a802f09324e440288583063200fc21380eb096a2c4c831870d0cb6044218cc02f09324bd478e802f09324e44028858305423abc307805f23f2401c1488411277a15c412c42e3805223b411e4191a7be0142001c28b0006017ca4481910f721d1417184110a5a04ec1b883830ccd) (ReplayFast.packedGroup 6 0x8445079449033e2f82061cf3f09ae040c08c8c950c9212cc9e3815d02fa12cc1eb81b71d8e0ef41528559002a4f7c171402180420c7c75381e12a9252fa02cc02901ae08f4441805881070a8401280c480df028c8bf831c80db1e741e0821c809f0144027802880b7534c102827500bd008e38182ed0e5607cc56e847703d5006e177824a8013058c0798178800b006c004805b004600c40038005010a01d417d854304ce2c1a002c03106f60024002801b00b601bc011806d004a020c13382e68167195c37640838276195c0414009836e00940378023003601b432b8031000a002409d837b010709ec96d406f801603c2027c27f10cd006e012800b000a03c40a780c301c6006a012c0b3004600c4027837b004a09ac002813b010601b4005832501e203ac0e9938f074a05c4037841a81d702cc0118031009e0dec012826b001e001409d808300da053c170800b040203c46b285e301c70bac008809500de04e2059c00b004a39a414d404f809e02cc061c00b1cd102ce0278025001e001c12c828f0476094c75587330eae17cc03a404f801603c4001805b000e0bf2001c00700050096763800b01e202cc018800f0caa013c2c4806d000a002409d837b25b61044305836b289a0092027c04f1d8e016c00580f1016622dc010858b018502ce0808071024e22da027c00b01c603b4075800b294603c42c18ed3044a074401882f3002202cc2f3817113320e5c037804e81db002c07880e31da608942f480eb000a22dc534836b016503ae0db80a681c7002c0d880511da605d4112800f006217946a0822101c503862599250819b186402840c3804e0a44473860b090a26aa060c61f10ce49c487d40bd9dce077a018c031001602ee13382268063002c11380230a8600c411492990009012e2a1804b1d9d029e00385ed093a05d41128d5c8063002c734800b01e2089c011800504ce150c0a9884f00623aba03cc015013901b60368051001603c42c18079000e08ea03cc023038a150c00580f1045219641bd878d1c9201e420890250c0901e60058229004600dc3a681c5208e04ec002406d838a008c2a1800b04521864003800924fe0dec7d7405b800a04ec004800724fe002c078802300b6089c0e2803706f60c4c255874d0d721c0c3ba852d0cf615ac20881d10c0a182c3078291216e03b202dc0230a86002c078813b0012001c93f805b045200dc1bd874d1f5e411c307861908220c1202dc0230a86002c078814f02761ed43a687bf255e01447a381d105d60e0c39d4009800e002c0788023047601d40048543000a04ec0a987b50e9a1efc95780a70063014430785830a5d008e08080ba8013001c11d84ab00ea150c1298497001603c4400923f114a01443aa84110b063924302860f014d001600580f101d6049c05d8005012e00240e8818922b60044028823f00460dbc1b983970062084c45b86af04060f4c2f183bd001e235c1368d73048e063c04e4031801603c4008865d04261abc013872f075a016a011c01100a2193c18886490c9a222416b805b05aa0ef41e983d1001e15b415282770dc9002604b800b01e2108421588d322b5001600580f101d6049c05d8169039e062c0c480ef000a10444558009012601bc05e89ab0b120ec41d580cd00620dbc1b98601004609ac81f8e691da649fc13b822904760dec72e402386a21384534850100a2008c0db811721860d0c6804031801603c407581cf031600144558009017601bc4d583b1076e024c0be80c1082206240778649073a0a941c1826b207e39a416c81c504be125c1c04009824e002403c879506420fca002c00b01e203ac0e780bb00da05f41c88031000a0e72036c00b01e203ac0e781890316049c05d806d00de030c06080bd01ee0484429850b01c206741d683b30a3e0332090c00b01e203ac89a83650706062c03081270176084c013872f0d5e1b2c302865b0b8e16ec2e7826b0776437413883bd046604c43348497245e113207bc00b01e203ac0e7818b031201b4060839c80db002c07880eb039e02ec05280790f2a228444481bd00da128c08f845711be04841e98f6f04d6384c714818717fd02ee00580f101d602ec0ab816702ba122c22d40eb99e20dcc1b8864d2a1902ee00580f100e2049c0e78213004d01c607b814902b9011e13e9114804b003c0d480508017002c0c6800b020203ac023800b0202088c1c28145004a228424180cf0535011e005810106de193c0bb400b801602ec0058025001e011c0148613030a092c209807120d23c3c12d87791d8e1d9439a828d038a4874a3281f301de0cbc8408044830b00a4012800f0ade19542a190b5030a09347638257095611642a1837106e60e0c1888fdc830b42d4257830f0f721ddc3c785252595011e005828b20ba0dc4326836080170094007813b001600541198307008e092c0c280290faa32e41b08533073906162b782cb0c26104c135874b0309011e005801504660c1c012800f043e548c8a38029038a09d40c1804680170094007813b001600a40cb80290a8642d430990ad0e921ee412687471d8e385c12b400b8a8604ec00587f3291e104430790470e9a1efc332400b870600940078631001607cc92d8050830b3b1c0e2417784460e140ae803f053e120c0c588a125f20dc20a2c0e9005a00fa05dc1d10679)))) (q (q (ReplayFast.packedGroup 6 0x1c6145836d06420dc43f98093297e0524444406b8f061e043bb8e490355018e03383cd048900ce002803280af00a43d386b500a2013c06082a71d8501060ad84568067018c0198325018a196400b806b006e1e3435c87391c923aec020805700524ed419281f30402003c1aa83bd28ca07e49ef8051255e150c0e2405780c6015c035404180d600540318033008200a402bc61300ad010619280c50cb21e3472483f903e60804007835501460ef41248233139a01c402040a38cb207cc100800f00e24f7c0db80978f460142035c01500c600cc19280c5002e08a404e806b0c32082c028406b844e0c94062806a80e306540ad853f10c1018e0198325018a005c14c80710052018c1a382be80c7005c16f8659012e018a04cc25701e6091204bc0370e9a005c307861900a2025c0078201274a04140e4863d200e10448a6815a812f160c82c85e125b24ddc2b840718066005c16f8325018a184c035c65900c5015e0198659064a03143af87b90f1a1d4c01a805700d6014201ac63f006901ae0198659064a031435c8ebb002a0cc40f98201001e00cc19280c50cb24f7c119806384ce445202bc0330cb20c9406286b91d761e343a9875f0f721e0c43393030aea00d618881aa8067001c01980170122031406b927f0f4e1d7403a8035008e158a01ad27f0e0619ec3c68e49037e15842a1805704d200d48a9825280af31dc3334035a4fe169c134828f04a6008c0074033818a01d400b927f0f4e1d741338568802f3cfc01a80630066082411680fd115a0ef4003851d1d8e07cc00b800f1236165c3b187831d1a011414a837d07ee091412182cd27f100ce28e84b309b600d400b80070526018c2f6851d1d8e003c59281e503c60784a9b807103420ef402b80290c0e00cc0354071800e06b2031c007002e00d40f9800f0966020c7be865b034e014202bcbb122ce0a543b28889025d00d601a81b70a3a099c04c404784ce01d201ac00700ae3b1c01a8f3f08aa113c79f83bd045a005c0078e9f008e0b1c038828700520a545d840479d3e147404c8f3f077a08b400b800f0966020c5d8802918a2182c148804680af127401ac017006a001c28e8f3f04360ef47638063045a003c02b8e9f00e200a45d8829511120a1c1b68397052d01c61448c51058e114c3054057806a005c0038f3f077a003c0418bb100523a7c2598655048e014432d911521f2017a023c00f01062ec4014865503f61d7c74687b928f20acc1c38114806b3cfc00383bd1d8e00d400b800f01060a54a8f86cf005100d61de8057002e00d405180a905e900d676383bd002e003c5d8802929523ecc28e8655096614fc0238e8d1c86091c31e8051110e196c4bf80a90a2e0c8c08c951f0bda05f417c8241113e44542319151015a0ab417482d304c604fc01a4047802e3ecc28e8ec7025a04d4116804700e2025c7fe850d023a547c9c480a7036a37ca054c0170751028e0fa800e812f005c28e80470152178a02bc51d1c55011e07080178a3a419c00b80fd1e7e0f5447080171e7e16747638ab101fa0f54568807d0a3a0c9c637401793fa3cfc1ea80fd0a3a001c76380170966015c3249471012e484401381ed058e4f7c0234097802e147402b890b1176121c2598f3f07aa1924a38876901fa04dc0e681d501ba0f540528f9f004e08d476081ed01c5015e00b851d036e127479f83d50ed203f476384b300ae04dc0e681d50d5a025c05180a5004e05542988f9f1d822f84a2481128147122c241905904fe38b204bcf3f07aa03f428e84b3261e190c7bd89e5021e212c13f8e211a1a148c7184057802e14743b481b7093a3cfc1ea83bd01fa001c76381292422028c04b8e8f00ae04f4062807f01861464a7a823913ca07c413a804e818712cc29f848b026a121c241870520b21e9c3af80290e5a1ee49d582ae8147484428e81b71e7e0f541de800709660fbc013801501463d5416482e2814714743b4850527be50c42d080e504c23be443681f0802f005c002801701b612cc79f83d50146009c44485e905221ab4063822f1109028e06d8c13002e3cfc1ea81190a3a028c06d84b30186222465786ad0a1a212c21980d9090a09fc0db8e2c818700a400b8f3f07aa042428e80a301b612cc061831f277e0f3c356850d018a01f402880cf02e6034407680eb05620242076c2530cb20302075c41300ca318a068c0d705620952061cf3f07aa3a52051c0db1826417a023c3bd1f1a06dc03f801505a206ec04e89cd0491005e06d84b31e7e0f5c1ea8027002e3b1c08f8047014601f43568be10bd609fc3128c7103820aa2051d45f13f617aa023c0171e7e0f5c19a8ec7052a036c1ea804703b201141da805304ea19640274047823a011c77a873a808f3cfc1eb8017066a3b1c03e8295023e011c0cf82f71f1a06dc03f889e808f0f5c7638ffd0232036c60983d5004e079c118822f110a029431283d90a1a143c06781731f1a123200bc4b31e7e0f5c06d83d5004e1924763871f1e7e0f5c0db8f8d09ae040c1ea80db18263b1c14a811f004e07a40f6811d00fa01fc06180a3012e3cd407f826f0bc2221413f8017009e011c63582a71abd030e79f83d71f1a135c08181191d8e01f40db811f077a047406180d11b2a005417140c39e7e0f5406d8c130232047c01381e903da029406180e3a052) (q (ReplayFast.packedGroup 6 0x94009800b0cb21984377875f0f720c4c19881f300020fb4038838328f1004e01b86590cc21bbc35b87030ee61d7c3dc8039004a00a401a802d000207cc19880f3002a004c0398275210a0c1c1c18279058a057c1ce40398cb21e34014861319f500de01b80290cb2198437787030ee61d7c3dc8025005a00d49dd861304be3ebc0798543066207cc0004037801619643af87b9004a0a2c02f934b1f5e097c040854301e600040f983f8804b007c0058659064a0314019887b0049007e00f82e5003e00c41928039053a00dc00f83250066003201bc4a9003e002c54582a2803f007c100800f03e6012c14e803306f6002c32c80370ebe1ce43dc806900de00a403b80572776090a02bc077053a012c019801f03e6080400780370e720dec32c806900de03cc03583bd0af2015a03bc29d009600cc00f81f30402003c00580370e720dec32c806900de020407993df00ad01be0058355077a1fdc755808080d319640e2825f2752064200fc04b053a00cc1bd800b0cb201bc0e2806704be00dc390875f0e9a3aec3dc93a927764d2c02880290c1e160c1898331003e401c2088e3f02b5007e00588c90e561b741bd832500d2007c80b916f056901be005829d009600cc03780810952090c1bd8659006e1d7c3a187b90a8a1d42037c37b0cb203cc01b87210e723aec966404b86f6012c02ac031001600241fc404b80620e7c32c837b064a04540f9826727be025a01fc325007100f600582de80630dd432c838700ed0096005832504520adc84c8122801700940058031007a0e7c0bc803f0172014c95882070106014430c930104ba012c40080e90a7e043c0e38110807f0094005803d02f20e7c0188307001e00fc103808303a20e741c1805504ba522c29f806f0a86104416e406f879a19643bd914b0e521d9439a8086807f00940bd8030807b00c4012817b0cb20094005803106ea48ec3b9803d001e1e3437d830704820a7403781c907be06dc24e889f03a207dc5d88d23016e1b542da839c807b02e410b812b00520d5401d888f09f900c6012800b0cb20c9400a8233029a0dd404d8b450f1a1ee400686fb01aa00fa012c005004a196419280310052005401c831319160272018c03101de009432c8325002a00e404e81d121ae032a018c02500621964192803d002a00e40dd80a5013900f601280310cb20c941fc81bb05a207cc176817480630c94150837b0061009632c803d011e00a40498025225e08a2049c08f005200f418a8659191602ea012c03d011e00a432c8025225e089a012c0250cb2001419282a1011e025c2f0857b00521e3437d87a70eba1ce42b1853f27be08342cf83bd23ce3aac0e381a515a20c8ca26408f807a196419280050542016e3c686fb0ebe1ee402d403d8cb20c9400282a10ebe1e0c3d3875d02d205e41cf816b04ce431c2b180b30a7e152416d80e9021e104401e802902b6023c103403d8cb21d7c3c186131c1a00f431b408390b20e7a012c32501060094055806f801e069c02886590e061d9c88e85930b2e00a431f8183039205e417f806f012502ae007820104520c940418132814f0014062403f81d200fa052c317070e035406580930276028201fcf41007e1ac2051c133001d02860ad826502ba192c16a407780ee033487d40778f1a43ec37d860f0c2601dca69409382b6160c803860b0c1e09d44464077963600a201fc13b0a7e00fa037c0d5038901ae079832880c714fc2a18194803f095c04c801e8093157c0ae4043849606dc15c403b836e4452017ce8508ae00ec24e402d80160b34054800b04860b34014801700ce00bc13a804301d200b433286670a7e0e0c1b88a4102a2043c0a18141134602fc1ce402d8f7a19ec016404384ea195c005915f0a8612ac0b685f5215a010c167402f80261ddc3c1802d84ce18ca009d44f20b6502c965800f082201442b5865b04ce03e400080e9014e32bc19080b4800300040a8809301421e54327839106e20a2c01482750026011418f864d02b2002c0ae803f082214fc45685a5001e4054936877306fa1ef4166866480030004181828305850006035888900d6193401689a31a8e0002016c06b0c9e3a4c00591f5005a00bc052807702860124160402d83be00b2017d1f500520114017800f0586193c005827506d6057401f8411096249b480a801706fa1df4121824500c60d9a000ce9300d6011401783210c92193c00583071346050c0078659021e14fcac8806f04fe17947d78d6706fa0002016c06b064219243278e93111205040ae810f06d656441618f59060e268c016806f090e014413f85e51c36070c006404986d60572017c02f03be2222017c64d0b4a00a418f83210c9e00bc410870f06d622b40ae402f8c9a06dc2d283bd008a196400585a901464da49db837d0f061e143c0878b0486091403387270e661c5c724875d215a3e3c22684cb244e152c1c580ab009200ba051c0af111101ae7498045014600a4005861300d602b400780c10152002c00b8067025e1d9418440c18ade19641be88c90ebe1dcc3dc81aa815b19649ef80a701520df488a8267037502a6121808104ce4c02053c0e90d5901ae014800b00a215d403580510052184c32c81dd0c6a0bdc1618275009e0df4133824281470a2c1f5902680e30a2c1b6831f06421fcc038833300ed) (ReplayFast.packedGroup 6 0x1140028009002e003400088990c1e002c1be80a880170004001800d0b06052c44c860f000e011432c8009002e3ebc87d826b0706052444490268003001c001804500520004003800300320112000c6590f1a1d4c3af87b90cc21bbc00480170c2600d47d7853f04d609cc067810b000210440f990690662003c0778dff11c1000e017801f000a000c00380c500561e9c39680290012005c009861301523ebc29f826b001609cc032831a805f000c0db402b800606dc00f8003000e0014062800d0056004c01c85e11fb60ef400dc01b0012005c78c82bb22a100ae0018005004d006e00d8242803f000c0028007006d000e0038009003e1964001802e803f00340038009003e01d401582e70782003a00fc007000a03141158005000e031433086ef003e003c004801704b2048c1008e8d00820ef4077803e803f002400f86450c8e001c00280c5001a1e74a36806d20e607cc2dd80ef0a5e4ed4017c5a7008e00ca00fc007003e003c97a803d0056002400280c5002e00ec077804104ce00ba01dc007001a007c00792f5007a00ac0048005018a244401f83bd176200a42c180e70075010600392f50012003c13391150cda000c2d3403f8012005c0b7826b04ce3c72015c009000a031400b8075044e08049d2866d020a1e341de80ef0c7a137c0b7864f04d600aa01ec01f000a06dc013c00725ea031401e8027002500f600392f5001e089c0218242804f001c97a80c50012005c01e80271e32020201ec009002e00be78c8122804f001c97a800f0162273200fc00d003e001c00280c50012005c2bd83c10bc2009c106807d0b3e51a424e81b7077a382c03f802f002500ee42988890ca100be0028009002e1d7c3d391510f721cb415d8445082200bc014905910a62224044402f8012005c30993bb003602a2013c01f27be003200fc007000a03140068009002e00e400f800f02ea17b49b780291d1a0254073819300220ef411b802f18f9007e0048039000e0014006879d00da02f400f80268073001c0028023006f19640b0807d093a01fa011c2d1006e031403c8009002e00e412c80750122382401185a680731d7c3dc86610dbe002400b82e70546043401180fb277600a201bc0c5001e52243c182d100f208940ba8037010a175c03a403785ce175c24b82a90bda31149108d5c8067002400b8259260201d2018c015005b002400b82f1046500960048017049a092c5a282068043002400b825900ea2d1411e40138012005c1268f1904950036009862504fe0094006802080330df4016400d8026009400c827f0c4a0024002800d000e059409e80c50075009600c801304fe002400b8051000a00a42ba800d004a0f5c4fe84390cfa085c07e8027011a0504208826b22c1009600c801304fe0014014800d00a2001c00792f5004a0114183919f119200b2012c0c5028e02ec88a4019801a014400980290aea001c00480170c4a09fc012843b0062003c97a85e30cba00640bd810700b2326c189832d0d0a359c25386c8803309fc004801700a200a42ba8295009e1e9c3af878d048e3c3c9b7874d0ede072c20881db019216bc00c81b301a60122018c009002e0f5c4fe867d042e34ac0838b2503360232012c009002609fc312800d000e00940b2813d054200ea012c01304fe1894010c49d036e178c719401d802e06cc0ad81a30061004e0068009004a013400b802107fa178c00780510012005c019801304d60b8470c81ef0b09004e0048017036602840ad80312176068c16a80130916162c304823f1e860072019c00f00a2002400b803309620b8473d8041077a0a02019c0510012005c018826b272100c60ad8272804b06dc24e8009001a01440038025060e0c34734807b006500960048017036e1274006802107fa0144003802503a200c42f1813d00fa00ce062807f0f4500c60db849d00a2002400b8e11038607fc12c837d0c3220d2012c1b700a20e741c18a4c8043002400b85890042037c012808b0c0a1b2c004801708fe122c0db85e304e609ac71740258012005c16b83fe8043002400683ab0042005c212814905c209ac0128ccf036e1cfa012c3ab001212dc9198021002e10940a482e104d65284028807d036e383c0128c668043109424e400d801a002400b85eb08fa0082012c1c305750086010801500a217ac00480170c320aac08d8e1b078e3842010c615001100360038051001e002400b8015001a06ec15585b2803f00840d98e868017002c1134013813e3b32005c54502450026003800b0026029c0098007003e002412c823b24fe01d4002875f0a8a3c6404887b90cca05840928268803f002c01980138016001c1508009047a035c142927f00b5002e004800700890026012801f0062004c0d7830702f2002c0b18009064a0a5432c80550ebe19840f987b90d6e4bb4030817f037e0e741c1927d00a2014c0514025806200fc009c01306560094005837d006e0c1c1854037804a00b4005828b00be019c16291f500e207cc1c183910cce1ee43b18733068e092402e80f5001e093c0dc8f590489004e0128659064a1c0c33086b90ee61bbc39a8013007a071418981bb06620c1c0f9800123ea12aca328029143e04ac2c7800e8027002c32c875f0f06009401b8013051600e402f8faf21f6018c1c1809900e2125c8838cb88073))) (q (ReplayFast.packedGroup 3 0x1bbc01080230626006c1de816f004e075c2bc400b801206cc91983bd0002001c00182a1001a002c1eb800f17620014014400b801239a4001c009036600040068007002e0114001829506ea48cc005839f04ba216410382db077a4c042b181810eae004439385dc802306cc00b827329b6068a005d5230011000e0008007008a19640068003001e014c0184003800e011432c8001000600940db80b122a23a3400a806103e64bb40164003801a0024001800580220072001c007008a1964000878d0ea6198438086b9062600240d980290ade4dec0f981fd005a0c1c16182751d2217f40c0841106024082000c0070006) (q (ReplayFast.packedGroup 2 0x5c0018001001a0e7c12e826726024ef43078d7d0301000e000800d000e002400182a100160044002802906320c4c00983bd07ae2ec400740138012001432c86610dde00a40d9816f01de0cc407e81f300921e74208800f1e1e080410a401180160004003800305420024006849d036e01f403f8661004a) (ReplayFast.packedGroup 0 0x8009002e000c1358007000a1964588400580ea011caa240018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38100 : (runProg 6 (evenMask 217) (s38100,get4 s38100 0) p38100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h69 h76 h91 h94 h96 h100 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4189,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z882,Z5288,Z882,Z882⟩,⟨Z1817,(R (R Z6879 u44 44) u52 52),Z1817,Z1817⟩,⟨Z2761,(R (R Z7813 u44 44) u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z303 7),(R Z4547 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1049,(R (R Z5525 u100 100) u112 112),Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z7075,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352⟩,⟨⟨Z473,(R Z4950 u124 124),Z473,Z473⟩,⟨(R Z1203 u32 32),(R (R Z5772 u112 112) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2225,Z7327,Z2225,Z2225⟩,Z3596⟩,⟨⟨Z679,(R Z5129 u100 100),Z679,Z679⟩,⟨(R Z1521 u32 32),Z6758,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u121 Z2542 121),Z7607,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4246 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z914 u66 66),(R Z5338 u124 124),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1900,(R Z6897 u44 44),Z1900,Z1900⟩,⟨Z2863,Z7836,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z331 71),(R Z4658 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1078,(R Z5579 u124 124),Z1078,Z1078⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7184 u44 44),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3415⟩,⟨⟨(R u76 Z576 76),Z5004,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1280 121),(R Z5809 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z7459 u52 52),Z2295,Z2295⟩,Z3665⟩,⟨⟨(R u7 Z722 7),(R Z5163 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z6789 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7630 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4291,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z970,Z5369,Z970,Z970⟩,⟨Z1931,Z6951,Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z363 71),Z4904,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),(R (R Z5678 u100 100) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7225 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨Z605,(R Z5036 u112 112),Z605,Z605⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5858 u124 124),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2402,(R Z7499 u52 52),Z2402,Z2402⟩,Z3719⟩,⟨⟨Z762,Z5200,Z762,Z762⟩,⟨Z1715,(R Z6814 u44 44),Z1715,Z1715⟩,⟨Z2647,Z7705,Z2647,Z2647⟩,Z3886⟩⟩,⟨⟨⟨Z247,(R Z4414 u124 124),Z247,Z247⟩,⟨Z1006,Z5393,Z1006,Z1006⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7020 u52 52),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R Z5718 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z7276 u52 52),Z2189,Z2189⟩,Z3545⟩,⟨⟨(R Z647 u69 69),Z5078,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1472 u61 61),Z6724,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2463,(R (R Z7562 u44 44) u52 52),Z2463,Z2463⟩,Z3775⟩,⟨⟨(R u65 Z843 65),(R (R Z5251 u100 100) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6857,Z1765,Z1765⟩,⟨Z2696,Z7777,Z2696,Z2696⟩,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z891,(R Z5301 u124 124),Z891,Z891⟩,⟨Z1831,Z6884,Z1831,Z1831⟩,⟨(R (R Z2769 u118 118) u125 125),Z7820,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4582 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,Z5533,Z1056,Z1056⟩,⟨(R u71 Z2022 71),(R Z7126 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3359⟩,⟨⟨(R u76 Z482 76),Z4971,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1220,(R Z5781 u124 124),Z1220,Z1220⟩,⟨Z2232,(R Z7351 u52 52),Z2232,Z2232⟩,Z3642⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5133 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u63 Z1569 63),Z6764,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2550 121),Z7615,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4266 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z926 27),(R Z5355 u100 100),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1908,Z6903,Z1908,Z1908⟩,⟨(R Z2874 u120 120),(R Z7843 u44 44),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4667 u112 112) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1084,(R (R Z5656 u100 100) u112 112),Z1084,Z1084⟩,⟨(R u57 Z2086 57),(R Z7198 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441⟩,⟨⟨(R u76 Z583 76),(R Z5010 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1299 28),(R Z5819 u112 112),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7474,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3674⟩,⟨⟨(R u71 Z733 71),(R Z5172 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z6799,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z7662,Z2613,Z2613⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4298,Z141,Z141⟩,⟨(R u28 Z975 28),(R Z5375 u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6969 u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z367 71),Z4910,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5685 u100 100) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2145,Z7260,Z2145,Z2145⟩,Z3498⟩,⟨⟨Z621,Z5043,Z621,Z621⟩,⟨(R u28 (R u27 Z1398 27) 28),Z6429,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u63 Z2409 63),(R Z7518 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3737⟩,⟨⟨(R u76 Z785 76),Z5204,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1726,(R Z6827 u52 52),Z1726,Z1726⟩,⟨Z2652,Z7713,Z2652,Z2652⟩,Z4055⟩⟩,⟨⟨⟨Z269,(R Z4478 u100 100),Z269,Z269⟩,⟨Z1015,(R Z5399 u112 112),Z1015,Z1015⟩,⟨(R u7 Z1986 7),(R Z7029 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4933,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5730 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z7283 u44 44),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3564⟩,⟨⟨Z652,Z5082,Z652,Z652⟩,⟨Z1487,Z6732,Z1487,Z1487⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7574 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u65 Z851 65),Z5264,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z6861 u52 52),Z1788,Z1788⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7787 u44 44),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4223,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5329,Z897,Z897⟩,⟨Z1871,Z6888,Z1871,Z1871⟩,⟨(R u56 Z2826 56),(R Z7825 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4614 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1067,Z5551,Z1067,Z1067⟩,⟨(R u56 Z2036 56),Z7147,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3376⟩,⟨⟨(R u27 Z512 27),Z4975,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1235,Z5791,Z1235,Z1235⟩,⟨Z2236,(R Z7397 u52 52),Z2236,Z2236⟩,Z3649⟩,⟨⟨Z705,(R Z5141 u112 112),Z705,Z705⟩,⟨(R u96 Z1582 96),Z6774,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7621 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4274,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z947,(R Z5359 u100 100),Z947,Z947⟩,⟨(R Z1919 u69 69),Z6924,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u56 Z2888 56),Z7847,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4687 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1093,(R Z5664 u100 100),Z1093,Z1093⟩,⟨(R u57 Z2102 57),Z7206,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3449⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5017,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1313,(R Z5830 u124 124),Z1313,Z1313⟩,⟨Z2334,Z7482,Z2334,Z2334⟩,Z3707⟩,⟨⟨(R u71 Z742 71),Z5179,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z6804 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z7680 u52 52),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3878⟩⟩,⟨⟨⟨Z164,(R Z4307 u124 124),Z164,Z164⟩,⟨Z982,Z5382,Z982,Z982⟩,⟨Z1954,(R Z6988 u44 44),Z1954,Z1954⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z386,Z4915,Z386,Z386⟩,⟨(R u7 Z1137 7),(R Z5694 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7264,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3505⟩,⟨⟨Z629,Z5057,Z629,Z629⟩,⟨Z1447,(R Z6681 u52 52),Z1447,Z1447⟩,⟨Z2438,Z7547,Z2438,Z2438⟩,Z3756⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z5228 u112 112),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1743,(R Z6835 u44 44),Z1743,Z1743⟩,⟨Z2658,(R (R Z7728 u44 44) u52 52),Z2658,Z2658⟩,Z4067⟩⟩,⟨⟨⟨Z289,(R Z4495 u100 100),Z289,Z289⟩,⟨(R Z1021 u92 92),(R Z5406 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1993 7),(R Z7036 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321⟩,⟨⟨Z450,Z4941,Z450,Z450⟩,⟨(R u71 Z1174 71),(R Z5745 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2216,(R Z7287 u44 44),Z2216,Z2216⟩,Z3581⟩,⟨⟨Z658,(R Z5103 u100 100),Z658,Z658⟩,⟨(R (R Z1497 u94 94) u125 125),Z6743,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2515 57),(R Z7584 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3787⟩,⟨⟨Z859,Z5271,Z859,Z859⟩,⟨Z1802,(R Z6867 u52 52),Z1802,Z1802⟩,⟨Z2731,(R Z7796 u52 52),Z2731,Z2731⟩,(R Z4142 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4231,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z905,(R Z5333 u112 112),Z905,Z905⟩,⟨Z1895,Z6893,Z1895,Z1895⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7830 u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4650 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1074 u69 69),(R Z5564 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u56 Z2047 56),(R (R Z7168 u44 44) u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3386⟩,⟨⟨(R u76 Z526 76),(R (R Z4995 u100 100) u112 112),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1268 121),(R Z5797 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,(R Z7421 u52 52),Z2240,Z2240⟩,Z3656⟩,⟨⟨(R u7 Z714 7),Z5151,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6784,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2589,Z7626,Z2589,Z2589⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4282,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z966,Z5365,Z966,Z966⟩,⟨(R Z1923 u69 69),Z6938,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z7851 u44 44) u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4703 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,(R (R Z5670 u100 100) u124 124),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z7218,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3467⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5025,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5843 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7492,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3713⟩,⟨⟨(R u71 Z749 71),Z5194,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z6810,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R Z7685 u52 52),Z2643,Z2643⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4398,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z999,(R Z5388 u124 124),Z999,Z999⟩,⟨(R Z1972 u110 110),(R Z7007 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u1 Z398 1),Z4923,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R (R Z5703 u100 100) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7270 u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z637,(R Z5071 u124 124),Z637,Z637⟩,⟨Z1464,Z6715,Z1464,Z1464⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7557 u44 44),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3760⟩,⟨⟨(R u1 Z814 1),(R Z5233 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6851,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2662,Z7769,Z2662,Z2662⟩,Z4082⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4507 u100 100) u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1032,(R Z5521 u100 100),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z7060,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3328⟩,⟨⟨(R u76 Z467 76),(R Z4945 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u56 Z1189 56),Z5764,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2221,Z7294,Z2221,Z2221⟩,Z3586⟩,⟨⟨(R Z675 u46 46),Z5111,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1510 62),Z6753,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2525 57),Z7602,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3805⟩,⟨⟨Z875,Z5277,Z875,Z875⟩,⟨(R Z1813 u100 100),Z6875,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7808 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4191,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z885,(R Z5290 u124 124),Z885,Z885⟩,⟨Z1819,(R Z6880 u44 44),Z1819,Z1819⟩,⟨Z2764,(R Z7814 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),(R Z4562 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,(R Z5526 u100 100),Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R Z7093 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨Z476,(R Z4967 u100 100),Z476,Z476⟩,⟨(R u96 Z1210 96),Z5775,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2226,(R Z7328 u44 44),Z2226,Z2226⟩,Z3603⟩,⟨⟨Z680,(R Z5130 u100 100),Z680,Z680⟩,⟨Z1553,Z6759,Z1553,Z1553⟩,⟨(R u121 Z2544 121),(R Z7608 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4247 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u66 66),(R Z5352 u100 100),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1902,Z6898,Z1902,Z1902⟩,⟨Z2864,(R Z7837 u44 44),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z332 71),(R Z4659 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R Z5582 u124 124),Z1079,Z1079⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7189,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3422⟩,⟨⟨(R u76 Z577 76),(R Z5005 u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1282 u91 91),(R Z5812 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2310,Z7463,Z2310,Z2310⟩,Z3670⟩,⟨⟨(R u7 Z723 7),Z5166,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z6791 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u122 122),(R Z7632 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4294,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z5371 u124 124),Z971,Z971⟩,⟨Z1937,(R Z6955 u44 44),Z1937,Z1937⟩,(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨⟨(R u71 Z364 71),Z4905,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5680 u100 100) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z7244 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨Z609,(R Z5037 u112 112),Z609,Z609⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5864 u124 124),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u63 Z2404 63),Z7500,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3722⟩,⟨⟨Z773,(R Z5201 u112 112),Z773,Z773⟩,⟨Z1723,(R Z6816 u52 52),Z1723,Z1723⟩,⟨Z2648,Z7707,Z2648,Z2648⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨Z263,(R Z4415 u124 124),Z263,Z263⟩,⟨Z1008,(R Z5395 u124 124),Z1008,Z1008⟩,⟨Z1977,(R Z7023 u44 44),Z1977,Z1977⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z424 65),(R Z4930 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z5723 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,Z7277,Z2200,Z2200⟩,Z3546⟩,⟨⟨(R Z649 u69 69),Z5079,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1473 u61 61),Z6725,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7563 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),(R Z5252 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z6858,Z1770,Z1770⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7778 u44 44),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4214,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z892,(R Z5305 u124 124),Z892,Z892⟩,⟨(R (R Z1839 u44 44) u52 52),Z6885,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7821 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4583 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1058,Z5536,Z1058,Z1058⟩,⟨(R u71 Z2023 71),(R Z7141 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372⟩,⟨⟨Z485,(R Z4972 u112 112),Z485,Z485⟩,⟨(R u96 Z1222 96),(R Z5784 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2233,(R Z7366 u44 44),Z2233,Z2233⟩,Z3644⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5134 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z6766,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u121 Z2551 121),(R Z7616 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4267 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z935 27),(R (R Z5356 u100 100) u112 112),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1909,Z6910,Z1909,Z1909⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z7844 u44 44) u52 52),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4675,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1087,(R Z5658 u100 100),Z1087,Z1087⟩,⟨(R u57 Z2089 57),(R Z7200 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨(R u76 Z585 76),(R Z5014 u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1300 28),(R (R Z5821 u112 112) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7477 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R u71 Z736 71),(R Z5173 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z6800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,Z7668,Z2629,Z2629⟩,Z3875⟩⟩,⟨⟨⟨Z157,Z4299,Z157,Z157⟩,⟨Z976,Z5376,Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6978 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z368 71),Z4911,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R (R Z5687 u100 100) u112 112),Z1129,Z1129⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7261 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3500⟩,⟨⟨Z625,(R Z5045 u124 124),Z625,Z625⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6513,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u63 Z2411 63),(R Z7520 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3738⟩,⟨⟨(R u96 Z787 96),(R Z5206 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1728,Z6831,Z1728,Z1728⟩,⟨Z2655,(R Z7716 u52 52),Z2655,Z2655⟩,Z4058⟩⟩,⟨⟨⟨Z270,(R Z4482 u100 100),Z270,Z270⟩,⟨(R Z1017 u92 92),(R (R Z5401 u112 112) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1987 7),Z7030,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4935 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R (R Z5736 u112 112) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2212 u44 44) u59 59),Z7284,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3566⟩,⟨⟨Z653,Z5083,Z653,Z653⟩,⟨Z1490,Z6733,Z1490,Z1490⟩,⟨Z2507,(R Z7576 u52 52),Z2507,Z2507⟩,Z3783⟩,⟨⟨(R u65 Z853 65),(R Z5266 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,Z6864,Z1789,Z1789⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z7789 u52 52),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4226 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z5330,Z899,Z899⟩,⟨Z1879,Z6889,Z1879,Z1879⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7827 u44 44),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4631,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1070 u69 69),Z5555,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2041,Z7153,Z2041,Z2041⟩,Z3382⟩,⟨⟨(R Z515 u12 12),(R Z4977 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5792,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2237,(R Z7409 u52 52),Z2237,Z2237⟩,Z3651⟩,⟨⟨(R u7 Z707 7),Z5142,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6777 u52 52),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7623 u44 44),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4275,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z950,(R (R Z5361 u100 100) u124 124),Z950,Z950⟩,⟨(R Z1920 u69 69),Z6925,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7848 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4695,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1098 u54 54),(R (R Z5665 u100 100) u112 112),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2112 121),Z7208,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3452⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5019 u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1322,(R Z5833 u124 124),Z1322,Z1322⟩,⟨Z2336,(R (R Z7484 u44 44) u52 52),Z2336,Z2336⟩,Z3708⟩,⟨⟨(R u71 Z745 71),(R Z5181 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z6805,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2638 u52 52) u59 59),(R Z7682 u44 44),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,Z3879⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4374 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z984 28),(R Z5383 u112 112),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1957,(R Z6990 u52 52),Z1957,Z1957⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z387,Z4917,Z387,Z387⟩,⟨(R u7 Z1139 7),(R (R Z5696 u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z7265,Z2164,Z2164⟩,Z3506⟩,⟨⟨Z631,Z5059,Z631,Z631⟩,⟨Z1450,Z6685,Z1450,Z1450⟩,⟨Z2440,(R Z7548 u44 44),Z2440,Z2440⟩,Z3757⟩,⟨⟨(R u96 Z798 96),Z5229,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1744,(R Z6837 u52 52),Z1744,Z1744⟩,⟨Z2659,(R Z7729 u44 44),Z2659,Z2659⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨Z293,(R Z4498 u100 100),Z293,Z293⟩,⟨(R Z1022 u92 92),Z5408,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1995 7),Z7046,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3323⟩,⟨⟨Z459,Z4942,Z459,Z459⟩,⟨(R u71 Z1175 71),(R Z5748 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2217,(R (R Z7288 u44 44) u52 52),Z2217,Z2217⟩,Z3582⟩,⟨⟨Z660,Z5104,Z660,Z660⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6746 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2516 57),(R Z7586 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3789⟩,⟨⟨Z864,Z5272,Z864,Z864⟩,⟨Z1803,Z6869,Z1803,Z1803⟩,⟨Z2735,(R Z7799 u44 44),Z2735,Z2735⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4235,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5334,Z908,Z908⟩,⟨Z1897,Z6894,Z1897,Z1897⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7832 u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4653 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1075 u69 69),(R Z5566 u112 112),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u56 Z2050 56),(R Z7172 u52 52),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3388⟩,⟨⟨(R Z545 u91 91),(R Z4996 u100 100),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1270 121),(R Z5798 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R Z7442 u52 52),Z2241,Z2241⟩,Z3658⟩,⟨⟨(R u7 Z716 7),Z5153,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6785,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2590,(R Z7627 u44 44),Z2590,Z2590⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4283,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u91 91),(R Z5366 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1924,Z6939,Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R Z7852 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4713 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,(R Z5672 u100 100),Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z7222,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3469⟩,⟨⟨Z599,(R Z5027 u124 124),Z599,Z599⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5845 u112 112) u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7494,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3715⟩,⟨⟨(R u71 Z751 71),(R Z5196 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z6811,Z1706,Z1706⟩,⟨Z2644,Z7686,Z2644,Z2644⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4403,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1000,(R Z5390 u112 112),Z1000,Z1000⟩,⟨(R Z1973 u118 118),(R Z7012 u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),(R Z4925 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z5710 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7273,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3528⟩,⟨⟨Z641,Z5074,Z641,Z641⟩,⟨(R Z1469 u61 61),Z6716,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7558,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3761⟩,⟨⟨(R u1 Z817 1),(R Z5247 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6852 u44 44),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2663,Z7771,Z2663,Z2663⟩,Z4086⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4535,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1044,(R Z5522 u100 100),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z7061,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3335⟩,⟨⟨(R u76 Z469 76),Z4946,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u56 Z1195 56),(R Z5766 u124 124),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2222,Z7299,Z2222,Z2222⟩,Z3589⟩,⟨⟨(R Z676 u46 46),(R Z5113 u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1518 62),Z6755,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2535 121),(R Z7603 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨Z877,Z5279,Z877,Z877⟩,⟨(R Z1814 u100 100),(R Z6876 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7809,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4199,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R (R Z5296 u112 112) u124 124),Z887,Z887⟩,⟨Z1822,(R Z6881 u52 52),Z1822,Z1822⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7817 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4571,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1053,(R Z5528 u100 100),Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z7102,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3355⟩,⟨⟨(R u76 Z478 76),Z4968,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 Z1213 96),(R Z5777 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2228,(R Z7330 u52 52),Z2228,Z2228⟩,Z3613⟩,⟨⟨Z683,(R (R Z5131 u100 100) u112 112),Z683,Z683⟩,⟨(R u27 Z1565 27),(R Z6762 u52 52),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2547 121),Z7613,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4259,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z916 u66 66),(R Z5353 u100 100),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1903,(R Z6899 u52 52),Z1903,Z1903⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z7838 u44 44) u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4665 u112 112) u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1081,(R Z5654 u100 100),Z1081,Z1081⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7195,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3425⟩,⟨⟨(R u76 Z579 76),Z5006,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1288,(R Z5817 u112 112),Z1288,Z1288⟩,⟨Z2313,(R Z7470 u44 44),Z2313,Z2313⟩,Z3671⟩,⟨⟨(R u7 Z725 7),Z5168,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z6794,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7639 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4295,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z972 28),Z5373,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6957 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z365 71),Z4907,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5681 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2131,(R Z7246 u52 52),Z2131,Z2131⟩,Z3493⟩,⟨⟨Z615,(R Z5038 u112 112),Z615,Z615⟩,⟨(R u27 Z1358 27),Z6029,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u63 Z2407 63),(R Z7508 u44 44),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3733⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5202,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1724,Z6817,Z1724,Z1724⟩,⟨Z2649,(R Z7708 u44 44),Z2649,Z2649⟩,Z4050⟩⟩,⟨⟨⟨Z267,(R Z4470 u100 100),Z267,Z267⟩,⟨Z1009,(R Z5397 u112 112),Z1009,Z1009⟩,⟨(R u7 Z1981 7),(R Z7027 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4931,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R Z5725 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z7278,Z2204,Z2204⟩,Z3547⟩,⟨⟨(R Z650 u69 69),Z5080,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1484,Z6726,Z1484,Z1484⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7564 u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3778⟩,⟨⟨(R u65 Z847 65),(R Z5254 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z6859 u44 44),Z1773,Z1773⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7780 u52 52),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4215,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,(R Z5308 u124 124),Z894,Z894⟩,⟨(R Z1841 u52 52),Z6886,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2771 u125 125),(R Z7823 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4594 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1060,(R Z5540 u124 124),Z1060,Z1060⟩,⟨Z2024,(R Z7143 u52 52),Z2024,Z2024⟩,Z3373⟩,⟨⟨(R Z491 u66 66),Z4973,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u96 Z1225 96),(R Z5789 u112 112),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2234,Z7391,Z2234,Z2234⟩,Z3645⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5136 u100 100) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6770,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2560,Z7618,Z2560,Z2560⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4269,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R Z5357 u100 100),Z940,Z940⟩,⟨Z1911,(R Z6915 u52 52),Z1911,Z1911⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7845 u44 44),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4685 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R Z5659 u100 100),Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z7201,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3445⟩,⟨⟨(R u76 Z587 76),Z5015,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1302 28),Z5824,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7479 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R u71 Z739 71),(R Z5174 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z6801,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z7671 u52 52),Z2632,Z2632⟩,Z3876⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4305 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z978 28),Z5378,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6980 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z369 71),Z4912,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),(R (R Z5689 u100 100) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7262,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3501⟩,⟨⟨Z626,(R Z5049 u124 124),Z626,Z626⟩,⟨(R u28 Z1409 28),Z6529,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2413 63),Z7534,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3739⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z5223 u100 100),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1729,Z6832,Z1729,Z1729⟩,⟨Z2656,(R Z7725 u52 52),Z2656,Z2656⟩,Z4059⟩⟩,⟨⟨⟨Z287,(R (R Z4486 u100 100) u112 112),Z287,Z287⟩,⟨(R Z1018 u92 92),Z5403,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1990 7),(R Z7031 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318⟩,⟨⟨Z436,Z4938,Z436,Z436⟩,⟨(R u71 Z1171 71),(R Z5741 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z7285 u52 52),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3568⟩,⟨⟨Z654,Z5084,Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),Z6740,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7579,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R u65 Z854 65),Z5269,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z6865 u44 44),Z1790,Z1790⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7790,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4227 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z901,Z5331,Z901,Z901⟩,⟨Z1893,Z6890,Z1893,Z1893⟩,⟨(R u56 Z2828 56),(R (R Z7828 u44 44) u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4642 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1072 u69 69),(R Z5557 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u56 Z2042 56),Z7158,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3384⟩,⟨⟨(R u76 Z520 76),(R Z4992 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u57 Z1242 57),(R Z5794 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z7416,Z2238,Z2238⟩,Z3653⟩,⟨⟨(R u7 Z710 7),Z5144,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1640 96),Z6778,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2585 u54 54),Z7624,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4278,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z956,Z5363,Z956,Z956⟩,⟨(R Z1921 u69 69),Z6931,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7849 u44 44) u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4701 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1101 u54 54),(R Z5666 u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2115 121),(R Z7213 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3456⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5022 u112 112),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5839 u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7488 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3710⟩,⟨⟨(R u71 Z746 71),(R Z5185 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z6806,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,(R (R Z7683 u44 44) u52 52),Z2640,Z2640⟩,Z3880⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4379,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z987 28),Z5384,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1963,Z6991,Z1963,Z1963⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z389 1),(R Z4919 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5698 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z7267,Z2171,Z2171⟩,Z3517⟩,⟨⟨Z632,(R Z5061 u100 100),Z632,Z632⟩,⟨Z1455,Z6713,Z1455,Z1455⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7550 u52 52),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3758⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z5230,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1746,Z6848,Z1746,Z1746⟩,⟨Z2660,(R Z7730 u52 52),Z2660,Z2660⟩,Z4077⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4505 u100 100) u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1023,(R Z5410 u124 124),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z7051 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326⟩,⟨⟨(R Z461 u12 12),Z4943,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1177,Z5757,Z1177,Z1177⟩,⟨Z2219,(R Z7289 u44 44),Z2219,Z2219⟩,Z3583⟩,⟨⟨Z663,Z5105,Z663,Z663⟩,⟨(R u62 Z1507 62),Z6749,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2518 57),Z7600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩,⟨⟨Z869,Z5273,Z869,Z869⟩,⟨Z1805,(R Z6872 u52 52),Z1805,Z1805⟩,⟨Z2738,(R Z7801 u52 52),Z2738,Z2738⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z911 u66 66),Z5335,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1898,Z6895,Z1898,Z1898⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7834,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4654 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R (R Z5570 u112 112) u124 124),Z1076,Z1076⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7175,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3390⟩,⟨⟨(R u76 Z573 76),(R Z4998 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1271 121),(R (R Z5800 u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2272 76),Z7454,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3661⟩,⟨⟨(R u7 Z719 7),(R Z5155 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6786,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2602,(R (R Z7628 u44 44) u52 52),Z2602,Z2602⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4286 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u91 91),Z5367,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1925,Z6941,Z1925,Z1925⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z361 71),(R Z4714 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,(R (R Z5673 u100 100) u112 112),Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z7223 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3470⟩,⟨⟨Z602,(R Z5029 u112 112),Z602,Z602⟩,⟨(R u28 (R u27 Z1344 27) 28),(R (R Z5848 u112 112) u124 124),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R Z2347 u125 125),Z7495,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3716⟩,⟨⟨Z754,Z5197,Z754,Z754⟩,⟨Z1712,Z6812,Z1712,Z1712⟩,⟨Z2645,(R Z7687 u52 52),Z2645,Z2645⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4407,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1002,Z5391,Z1002,Z1002⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7014 u52 52),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127)⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),Z5713,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u122 122),(R Z7274 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3531⟩,⟨⟨Z644,(R Z5076 u100 100),Z644,Z644⟩,⟨(R Z1470 u61 61),Z6718,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7559 u52 52),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3762⟩,⟨⟨(R u1 Z823 1),(R Z5248 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z6854 u52 52),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2664,(R Z7772 u44 44),Z2664,Z2664⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4539,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1046,(R Z5523 u100 100),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z7069,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3337⟩,⟨⟨(R u76 Z470 76),Z4947,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u56 Z1198 56),(R Z5769 u112 112),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2223,Z7300,Z2223,Z2223⟩,Z3591⟩,⟨⟨(R Z677 u46 46),(R Z5127 u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1519 62),Z6756,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2538 121),Z7604,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3808⟩,⟨⟨Z879,Z5281,Z879,Z879⟩,⟨(R Z1815 u100 100),Z6877,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7810 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4206 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z888,Z5299,Z888,Z888⟩,⟨Z1825,(R Z6883 u52 52),Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),Z7818,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z4574,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1054,(R (R Z5530 u100 100) u124 124),Z1054,Z1054⟩,⟨(R u71 Z2021 71),(R Z7105 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3357⟩,⟨⟨(R u76 Z479 76),Z4969,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 Z1219 96),Z5779,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2230,(R Z7349 u44 44),Z2230,Z2230⟩,Z3620⟩,⟨⟨Z689,(R Z5132 u100 100),Z689,Z689⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6763,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u121 Z2548 121),(R Z7614 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4265 u100 100),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u27 Z922 27),(R Z5354 u100 100),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1905,Z6900,Z1905,Z1905⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7840 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R (R Z4666 u112 112) u124 124),Z334,Z334⟩,⟨Z1082,(R Z5655 u100 100),Z1082,Z1082⟩,⟨Z2083,Z7197,Z2083,Z2083⟩,Z3427⟩,⟨⟨(R u76 Z581 76),Z5008,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1291 28),(R Z5818 u112 112),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7472 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3672⟩,⟨⟨Z728,(R Z5170 u124 124),Z728,Z728⟩,⟨(R u1 Z1674 1),Z6798,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7641 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4297,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z5374,Z973,Z973⟩,⟨(R Z1946 u46 46),Z6966,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z366 71),(R Z4909 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5683 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2136,Z7258,Z2136,Z2136⟩,Z3495⟩,⟨⟨Z620,(R (R Z5040 u112 112) u124 124),Z620,Z620⟩,⟨(R u28 (R u27 Z1396 27) 28),Z6081,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2408,(R Z7510 u52 52),Z2408,Z2408⟩,Z3735⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5203,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1725,Z6824,Z1725,Z1725⟩,⟨Z2651,(R Z7710 u52 52),Z2651,Z2651⟩,Z4053⟩⟩,⟨⟨⟨Z268,(R Z4474 u100 100),Z268,Z268⟩,⟨Z1012,(R Z5398 u112 112),Z1012,Z1012⟩,⟨(R u7 Z1984 7),Z7028,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4932,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),Z5727,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R Z7281 u52 52),Z2207,Z2207⟩,Z3550⟩,⟨⟨(R Z651 u69 69),(R Z5081 u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1485,(R Z6729 u52 52),Z1485,Z1485⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7566 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),(R (R Z5256 u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6860,Z1787,Z1787⟩,⟨(R (R Z2715 u100 100) u120 120),Z7781,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,(R Z4115 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4218,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,(R Z5328 u100 100),Z895,Z895⟩,⟨(R (R Z1844 u44 44) u52 52),Z6887,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2825,Z7824,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4603,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,(R Z5549 u124 124),Z1064,Z1064⟩,⟨Z2030,Z7145,Z2030,Z2030⟩,Z3375⟩,⟨⟨Z506,Z4974,Z506,Z506⟩,⟨(R Z1231 u120 120),Z5790,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2235,(R (R Z7393 u44 44) u52 52),Z2235,Z2235⟩,Z3647⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5138,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u96 Z1581 96),Z6772,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2570,(R Z7619 u44 44),Z2570,Z2570⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4271,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z944,(R Z5358 u100 100),Z944,Z944⟩,⟨Z1914,Z6919,Z1914,Z1914⟩,⟨(R Z2877 u127 127),(R Z7846 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4686 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1090,(R (R Z5661 u100 100) u124 124),Z1090,Z1090⟩,⟨(R u57 Z2095 57),Z7202,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446⟩,⟨⟨(R u76 Z590 76),Z5016,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1305,(R Z5826 u124 124),Z1305,Z1305⟩,⟨(R Z2321 u61 61),(R Z7481 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3679⟩,⟨⟨(R u71 Z740 71),(R (R Z5176 u112 112) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z6802 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2634 u52 52) u59 59),Z7679,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z3877⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4306 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u28 Z981 28),(R Z5380 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,Z6987,Z1951,Z1951⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z370 71),(R Z4914 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),(R Z7263 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3503⟩,⟨⟨Z628,(R Z5052 u124 124),Z628,Z628⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z6581,(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨Z2423,(R Z7537 u52 52),Z2423,Z2423⟩,Z3741⟩,⟨⟨(R u76 Z795 76),Z5225,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1732,Z6834,Z1732,Z1732⟩,⟨Z2657,(R Z7727 u44 44),Z2657,Z2657⟩,Z4065⟩⟩,⟨⟨⟨Z288,(R Z4490 u100 100),Z288,Z288⟩,⟨(R Z1020 u92 92),Z5404,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1992 7),(R (R Z7032 u44 44) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319⟩,⟨⟨Z440,(R Z4940 u100 100),Z440,Z440⟩,⟨(R u71 Z1172 71),Z5743,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2214 u44 44) u59 59),Z7286,(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,Z3570⟩,⟨⟨Z657,(R Z5086 u124 124),Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),Z6741,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7583,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩,⟨⟨(R u65 Z856 65),(R Z5270 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z6866,Z1791,Z1791⟩,⟨Z2719,(R (R Z7792 u44 44) u52 52),Z2719,Z2719⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4230,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z5332,Z903,Z903⟩,⟨Z1894,Z6892,Z1894,Z1894⟩,⟨(R u56 Z2829 56),(R Z7829 u44 44),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4643 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1073 u69 69),Z5562,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u56 Z2044 56),(R Z7165 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3385⟩,⟨⟨(R u76 Z523 76),(R Z4994 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5796 u112 112),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2239,(R Z7419 u44 44),Z2239,Z2239⟩,Z3654⟩,⟨⟨(R u7 Z713 7),(R Z5146 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6780,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7625 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4281,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u91 91),Z5364,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1922 u69 69),Z6933,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7850 u44 44),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4702 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1102 u54 54),(R Z5668 u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2117 121),Z7216,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3458⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5023,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5841 u112 112) u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7489,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3712⟩,⟨⟨(R u71 Z748 71),(R Z5188 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z6809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z7684 u44 44),Z2642,Z2642⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4382,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z997,Z5386,Z997,Z997⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7005 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z392 1),Z4921,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R (R Z5700 u100 100) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z7268 u44 44),Z2177,Z2177⟩,Z3519⟩,⟨⟨Z635,Z5069,Z635,Z635⟩,⟨Z1461,Z6714,Z1461,Z1461⟩,⟨(R Z2449 u112 112),Z7552,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3759⟩,⟨⟨Z811,Z5231,Z811,Z811⟩,⟨Z1755,Z6849,Z1755,Z1755⟩,⟨Z2661,(R Z7732 u52 52),Z2661,Z2661⟩,Z4079⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4506 u100 100) u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1028,(R Z5413 u124 124),Z1028,Z1028⟩,⟨(R u7 Z1997 7),Z7055,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3327⟩,⟨⟨(R Z462 u12 12),Z4944,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1182,(R Z5759 u124 124),Z1182,Z1182⟩,⟨Z2220,(R Z7292 u52 52),Z2220,Z2220⟩,Z3585⟩,⟨⟨Z664,Z5109,Z664,Z664⟩,⟨(R u62 Z1509 62),Z6751,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2524 57),(R Z7601 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3803⟩,⟨⟨Z873,(R Z5275 u124 124),Z873,Z873⟩,⟨Z1808,(R Z6874 u44 44),Z1808,Z1808⟩,⟨(R (R Z2740 u54 54) u61 61),Z7803,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4162 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4245 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u66 66),Z5336,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1899,Z6896,Z1899,Z1899⟩,⟨(R u63 Z2836 63),(R Z7835 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4655 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R Z5575 u124 124),Z1077,Z1077⟩,⟨(R (R Z2078 u100 100) u112 112),Z7181,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3413⟩,⟨⟨(R u76 Z574 76),(R (R Z5000 u100 100) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1279 121),(R Z5805 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7456,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3663⟩,⟨⟨(R u7 Z720 7),Z5159,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z6788,Z1659,Z1659⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7629 u44 44),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4289,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),Z5368,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,Z6946,Z1928,Z1928⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z362 71),(R Z4715 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R Z5676 u100 100),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z7224,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨Z603,(R Z5034 u124 124),Z603,Z603⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5855 u124 124),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2401,Z7496,Z2401,Z2401⟩,Z3718⟩,⟨⟨Z758,Z5198,Z758,Z758⟩,⟨Z1714,Z6813,Z1714,Z1714⟩,⟨Z2646,(R Z7703 u52 52),Z2646,Z2646⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4413 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1003,Z5392,Z1003,Z1003⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7018 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R Z5715 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7275,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3534⟩,⟨⟨(R Z646 u69 69),Z5077,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1471 u61 61),Z6723,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2453 u127 127),Z7560,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z5250 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6855,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2665,(R Z7774 u52 52),Z2665,Z2665⟩,Z4103⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4546 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1047,(R Z5524 u100 100),Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z7074,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3351⟩,⟨⟨Z472,Z4948,Z472,Z472⟩,⟨(R u56 Z1201 56),(R Z5770 u112 112),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2224,(R Z7316 u44 44),Z2224,Z2224⟩,Z3594⟩,⟨⟨(R Z678 u46 46),(R Z5128 u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1520 62),Z6757,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2541 121),Z7605,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩,⟨⟨Z881,(R Z5283 u124 124),Z881,Z881⟩,⟨(R Z1816 u100 100),(R Z6878 u44 44),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2758,(R Z7812 u44 44),Z2758,Z2758⟩,(R Z4182 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38100 ok38100)
