import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31239 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348770959400) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 8855247897879028072492) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854109071898132676) (lf 1130500273425743892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 202317723713584)) (node (node (lf 112710479093893) (lf 7896017195049270280216) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 8412634130898297126964) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 1130512370872401982) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121147481)) (node (node (lf 99516339626131) (lf 8486276978811053899804) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064422427) (lf 8486457139288823463994) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305045) (lf 6125012668180596998164) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 18143888187405) (lf 1035926877187244072) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 8855473100950141190230) (lf 15369674949) (lf 15369674949)) (node (lf 13208400242012121219142) (lf 8781650074967428808752) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457383))) (node (node (node (lf 1597603) (lf 1080976070084001868) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 8412634126500250615852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 999883787524096026) (lf 14027448523) (lf 14027448523)) (lf 16174948529)) (node (node (lf 1302673) (lf 7822338305145354944536) (lf 1302673) (lf 1302673)) (node (lf 7583703081) (lf 8855401024664405458996) (lf 7583703081) (lf 7583703081)) (node (lf 14564384967) (lf 999910175803162698) (lf 14564384967) (lf 14564384967)) (lf 2007261)) (node (node (lf 7822230218758660702340) (lf 9150404801462079504412) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 8634031101774372962380) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 720660605593452570) (lf 123160269340830) (lf 123160269340830)) (lf 3350935)) (node (node (lf 1302559) (lf 1026922976333217832) (lf 1302559) (lf 1302559)) (node (lf 14430101703) (lf 9150639028225121796196) (lf 14430101703) (lf 14430101703)) (lf 1974501) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1117021358502264839) (lf 11074183301) (lf 11074183301)) (node (lf 3288670245) (lf 9150548925446248644652) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298487312) (lf 1130511269615927332) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007251)) (node (node (lf 3288473609) (lf 8634040080386325397528) (lf 3288473609) (lf 3288473609)) (node (lf 3557187605) (lf 9150666023434607001652) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 7969714090555602108424) (lf 53332287332377) (lf 53332287332377)) (lf 3219847)) (node (node (lf 2214797333) (lf 8486466129995403804700) (lf 2214797333) (lf 2214797333)) (node (lf 516129) (lf 9150666036628746534988) (lf 516129) (lf 516129)) (node (lf 9445746397716005191888) (lf 8191210140623480274976) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244369)) (node (node (lf 2214830105) (lf 1080980466318344232) (lf 2214830105) (lf 2214830105)) (node (lf 1712265) (lf 1130493675550572552) (lf 1712265) (lf 1712265)) (lf 16175177963) (lf 3359103))) (node (node (node (lf 106507) (lf 1026904284635398168) (lf 106507) (lf 106507)) (node (lf 33538393350181) (lf 8264961099116549947444) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 138001863180330) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 1204243) (lf 9150638986443679940632) (lf 1204243) (lf 1204243)) (node (lf 450613) (lf 8486466144289054965814) (lf 450613) (lf 450613)) (node (lf 16711885013) (lf 666609713483513868) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 1269787) (lf 918828887084204072) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 8634112170965712289876) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7969786164642314584102) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 2617548835) (lf 1117018059967332392) (lf 2617548835) (lf 2617548835)) (node (lf 1053955576127045770) (lf 747674511809495052) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7449960527) (lf 819740903416971292)))) (node (node (node (node (lf 548883) (lf 819754097556504628) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 8264961094718503436332) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898083468) (lf 1130491477735243802) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192107217)) (node (node (lf 7526974222789667537028) (lf 8633886957998994522136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 9150503893848021368884) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 1130525565012131902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153058410315284696)) (node (node (lf 99516339658901) (lf 7527082315773431414812) (lf 99516339658901) (lf 99516339658901)) (node (lf 137451705688218) (lf 9150548933142830039098) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832803997) (lf 720657307058569236) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 10478020867438799912972) (lf 837769590141796392) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111747289221) (lf 9150666042126304673878) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 7969930293024530235454) (lf 16577847527) (lf 16577847527)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 1053958868151468043) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 7896161321232462676012) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 1130494776672829472) (lf 13893198023) (lf 13893198023)) (lf 958563)) (node (node (lf 1433739) (lf 8633995044390051610648) (lf 1433739) (lf 1433739)) (node (lf 131953275027628) (lf 8634085131775761973300) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430134471) (lf 1130525566220091472) (lf 14430134471) (lf 14430134471)) (lf 7449862207)) (node (node (lf 14429659283) (lf 8412553052910864777244) (lf 14429659283) (lf 14429659283)) (node (lf 105015911309487) (lf 8412679180088710447180) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 855768595756826650) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 6375858207) (lf 1116994970222805032) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575865442498) (lf 137998105485324) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1925227) (lf 3449251))) (node (node (node (lf 73735) (lf 6641530511643681980440) (lf 73735) (lf 73735)) (node (lf 10920688686960707141640) (lf 8855446056262632734764) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 132505178595533) (lf 1130534359360454692) (lf 132505178595533) (lf 132505178595533)) (lf 2056419)) (node (node (lf 5436219409) (lf 8486511163792654336024) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 8855274924974350483510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384981) (lf 747672307753074696) (lf 14564384981) (lf 14564384981)) (lf 3416479)) (node (node (lf 48930482233353) (lf 8855446047466539712540) (lf 48930482233353) (lf 48930482233353)) (node (lf 401441) (lf 8634040113371674230868) (lf 401441) (lf 401441)) (node (lf 9445746397715736690848) (lf 8191237162221244547104) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3424597)) (node (node (lf 123705863954589) (lf 1035945568885194792) (lf 123705863954589) (lf 123705863954589)) (node (lf 7181279307) (lf 1130507969201946632) (lf 7181279307) (lf 7181279307)) (lf 16175177957) (lf 3473791))) (node (node (node (lf 1155211) (lf 1116976278524985368) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 8855256909476329340980) (lf 97318390243469) (lf 97318390243469)) (node (lf 712787) (lf 138003205521450) (lf 712787) (lf 712787)) (lf 974951)) (node (node (lf 14161191059) (lf 819740897712603164) (lf 14161191059) (lf 14161191059)) (node (lf 450585) (lf 8855446061760190873654) (lf 450585) (lf 450585)) (node (lf 15101272217) (lf 6051252709085342334988) (lf 15101272217) (lf 15101272217)) (lf 3227925)) (node (node (lf 85231410240267290920763402) (lf 1026915279751708712) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 9150639019429028773972) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 8781623047872106397734) (lf 1876069) (lf 1876069)) (lf 3473761)) (node (node (lf 6644129827) (lf 1080992560946429992) (lf 6644129827) (lf 6644129827)) (node (lf 42336231399437) (lf 1130500272888872972) (lf 42336231399437) (lf 42336231399437)) (lf 132507192090831) (lf 1053928084040663068)))) (node (node (node (node (lf 1204357) (lf 1116991672963498036) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049378) (lf 9150404810258172526636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6376005711) (lf 1130500273828397082) (lf 6376005711) (lf 6376005711)) (lf 16175194289)) (node (node (lf 253969) (lf 8412535036313332006936) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 8486457135990288580660) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 1130525565414785092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 25502318652)) (node (node (lf 117110136316053) (lf 8486313007608072929308) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124077) (lf 9150611983537613340730) (lf 4094124077) (lf 4094124077)) (node (lf 6510338135) (lf 7231862348601457147924) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 86322065875085) (lf 1008906378532012072) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 9150612004428334268512) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8781650082664010203198) (lf 131407143297191) (lf 131407143297191)) (lf 3408241))) (node (node (node (lf 4630814725) (lf 1117009265149542484) (lf 4630814725) (lf 4630814725)) (node (lf 126456052375714) (lf 8634031084182186917932) (lf 126456052375714) (lf 126456052375714)) (node (lf 16040714439) (lf 1130511269347491872) (lf 16040714439) (lf 16040714439)) (lf 974899)) (node (node (lf 1695919) (lf 8265096191712208519192) (lf 1695919) (lf 1695919)) (node (lf 131953275011216) (lf 8634103146174271488052) (lf 131953275011216) (lf 131953275011216)) (node (lf 1777753) (lf 5460866824533992112136) (lf 1777753) (lf 1777753)) (lf 210014103650366)) (node (node (lf 14429905043) (lf 9150422815860589019164) (lf 14429905043) (lf 14429905043)) (node (lf 105015844192414) (lf 8634085144969901506636) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332287299617) (lf 8191210137324945391642) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 14966595743) (lf 1035940071326973992) (lf 14966595743) (lf 14966595743)) (node (lf 1712327) (lf 138001997799494) (lf 1712327) (lf 1712327)) (lf 1630363545429098538) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 774702701744554008) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532267570048622602) (lf 9150611975841031946284) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027432081) (lf 1130511269750145062) (lf 14027432081) (lf 14027432081)) (lf 991349)) (node (node (lf 14026940557) (lf 8486529178191163850776) (lf 14026940557) (lf 14026940557)) (node (lf 134152566636692) (lf 8486421108292781178934) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930391) (lf 8781397851398063046664) (lf 136904298930391) (lf 136904298930391)) (lf 3178761)) (node (node (lf 10268876937) (lf 8634112140179386712092) (lf 10268876937) (lf 10268876937)) (node (lf 5570601027) (lf 8486511196778003169364) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 972867685371428900) (lf 7181475939) (lf 7181475939)) (lf 3424599)) (node (node (lf 123705863938193) (lf 1026943867054456872) (lf 123705863938193) (lf 123705863938193)) (node (lf 113813212455107) (lf 1130517864806744072) (lf 113813212455107) (lf 113813212455107)) (lf 15906676909) (lf 702645114081869848))) (node (node (node (lf 42334217707533) (lf 8264916047727113371672) (lf 42334217707533) (lf 42334217707533)) (node (lf 129753983254668) (lf 7896044232040197341236) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 1130512369932877872) (lf 14295916691) (lf 14295916691)) (lf 7986798647)) (node (node (lf 1220629) (lf 1116978477548240924) (lf 1220629) (lf 1220629)) (node (lf 991285) (lf 9150611981338590085174) (lf 991285) (lf 991285)) (node (lf 6376022043) (lf 7453223273088327909388) (lf 6376022043) (lf 6376022043)) (lf 3391773)) (node (node (lf 711654513434574986) (lf 1116987273641295912) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11953940561512599404548) (lf 8634085150467459645526) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603345245796859940) (lf 1071967769371164714) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3391845)) (node (node (lf 124255955353763) (lf 6862999537914772619308) (lf 124255955353763) (lf 124255955353763)) (node (lf 1495237412451287052) (lf 1130512367516958732) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1080995317913796814) (lf 98965375057960)))) (node (node (node (node (lf 1335435) (lf 1008908580441292858) (lf 1335435) (lf 1335435)) (node (lf 1026919682631049348) (lf 9150422824656682041388) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7449731147) (lf 1130512368456482842) (lf 7449731147) (lf 7449731147)) (lf 16175177905)) (node (node (lf 385055) (lf 9150404799263056248856) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315822162) (lf 1130522267014070342) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2105589)) (node (node (lf 117110136283269) (lf 6863008536317934354460) (lf 117110136283269) (lf 117110136283269)) (node (lf 499741) (lf 8855491099955487916090) (lf 499741) (lf 499741)) (node (lf 778319) (lf 8191291198819703324692) (lf 778319) (lf 778319)) (lf 3506485)) (node (node (lf 990879889489084564) (lf 1080963973643681832) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504854511622) (lf 8855491120846208843872) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1892581) (lf 3506545))) (node (node (node (lf 13221568645) (lf 1053965467436007520) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 8412679162496524402732) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 1130525562998865952) (lf 62128917192783) (lf 62128917192783)) (lf 13651122103079349665842)) (node (node (lf 2214731789) (lf 8855392002071987912728) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 8855473082258443518004) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 5903624711100845686792) (lf 66526963769431) (lf 66526963769431)) (lf 141303889133792)) (node (node (lf 117659959230610) (lf 8486457122796149047324) (lf 117659959230610) (lf 117659959230610)) (node (lf 516157) (lf 8634112166567665778764) (lf 516157) (lf 516157)) (node (lf 1585320401054597152) (lf 7969786161343779700768) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293515)) (node (node (lf 1564831) (lf 1008922871206674472) (lf 1564831) (lf 1564831)) (node (lf 1777861) (lf 1130480481410842632) (lf 1777861) (lf 1777861)) (lf 1126030764565946594) (lf 3441021))) (node (node (node (lf 9740061028098951421958) (lf 918817891967893528) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 33538393350187) (lf 8855491092258906521644) (lf 33538393350187) (lf 33538393350187)) (node (lf 16175079633) (lf 1130525563401519142) (lf 16175079633) (lf 16175079633)) (lf 2040053)) (node (node (lf 11879587985) (lf 8634112137980363456536) (lf 11879587985) (lf 11879587985)) (node (lf 65425170161703) (lf 8486457137089800208438) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762043033) (lf 8781442887394336833544) (lf 136903762043033) (lf 136903762043033)) (lf 3178765)) (node (node (lf 14563877001) (lf 9150666010240467468316) (lf 14563877001) (lf 14563877001)) (node (lf 14161584323) (lf 8486529211176512684116) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 7969849213937586257956) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 1008894837821505680) (lf 1117015860944044072) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927853687049044106) (lf 1130484879725854732) (lf 927853687049044106) (lf 927853687049044106)) (lf 7584211051) (lf 1008889888743620632))) (node (node (node (lf 81000834017446539126980612) (lf 8855211858086892765208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8855274923874838855732) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1130525564072607792) (lf 1744981) (lf 1744981)) (lf 16577781975)) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 991257) (lf 8855491097756464660534) (lf 991257) (lf 991257)) (node (lf 190221820510234) (lf 972854491231895564) (lf 190221820510234) (lf 190221820510234)) (lf 3309861)) (node (node (lf 1286173) (lf 954862082686615592) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 8634103164865969160278) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 8191210149419573297200) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 55528894308389) (lf 8264952087519248678956) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713566560397) (lf 1130534357749841932) (lf 112713566560397) (lf 112713566560397)) (lf 1076488969238724782) (lf 116557561364520))))) (node (node (node (node (node (lf 286725) (lf 837764098019508268) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 9150395803058917769260) (lf 125905692565667) (lf 125905692565667)) (node (lf 8117504253868195217548) (lf 855765300913094676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657386792661942320)) (node (node (lf 112711552835717) (lf 8264952076524132401176) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 8486421107193269551156) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486509076) (lf 1130514569895690302) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1693419988264583256)) (node (node (lf 117108525670547) (lf 8855211860285916020764) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 8634031091878768312378) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 693635709294297108) (lf 15101305037) (lf 15101305037)) (lf 3375401)) (node (node (lf 10478020867438799962132) (lf 1053941275965161512) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14295801989) (lf 9150621006130030886998) (lf 14295801989) (lf 14295801989)) (node (lf 13208400242012121219110) (lf 7969876249829001691198) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359083))) (node (node (node (lf 873787397950750852) (lf 1117004867103031372) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 88859811120685952419553286) (lf 8633995055385167888428) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 1130525562596212762) (lf 14027448519) (lf 14027448519)) (lf 141303419117745)) (node (node (lf 1433745) (lf 7896125281440327368728) (lf 1433745) (lf 1433745)) (node (lf 7583703057) (lf 9150548929844295155764) (lf 7583703057) (lf 7583703057)) (node (lf 16577667287) (lf 1130525565817438282) (lf 16577667287) (lf 16577667287)) (lf 1941725)) (node (node (lf 7822230220957683957892) (lf 7527109337371195686940) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516155) (lf 8855392030659290234956) (lf 516155) (lf 516155)) (node (lf 123160269275294) (lf 7010483408616565243930) (lf 123160269275294) (lf 123160269275294)) (lf 3408193)) (node (node (lf 2214846491) (lf 1035930175722176552) (lf 2214846491) (lf 2214846491)) (node (lf 15503843527) (lf 9150639029324633423974) (lf 15503843527) (lf 15503843527)) (lf 2040037) (lf 3375481))) (node (node (node (lf 13221666949) (lf 1117021359777448042) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 8412724198492798189612) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078771728) (lf 1130514568150859812) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2056439)) (node (node (lf 5435957257) (lf 8855401009271242670104) (lf 5435957257) (lf 5435957257)) (node (lf 4094074917) (lf 8264979114614571089974) (lf 4094074917) (lf 4094074917)) (node (lf 66526426865689) (lf 6125057697579801018376) (lf 66526426865689) (lf 66526426865689)) (lf 3252619)) (node (node (lf 1677893641) (lf 8855401011470265925660) (lf 1677893641) (lf 1677893641)) (node (lf 4228259873) (lf 8265105231896812109908) (lf 4228259873) (lf 4228259873)) (node (lf 8302034753247350751392) (lf 8781505950983259668512) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3342673)) (node (node (lf 53328528777241) (lf 1117009263874179112) (lf 53328528777241) (lf 53328528777241)) (node (lf 1777801) (lf 1130494775062216712) (lf 1777801) (lf 1777801)) (lf 15906726117) (lf 3383707))) (node (node (node (lf 221195) (lf 1035911484024356888) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 8412535051706494795828) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 138001997414442) (lf 5839167571) (lf 5839167571)) (lf 991351)) (node (node (lf 1812111379) (lf 9150666008041444212760) (lf 1812111379) (lf 1812111379)) (node (lf 3691421721) (lf 8634040096878999814198) (lf 3691421721) (lf 3691421721)) (node (lf 14564368537) (lf 6051225687487578062860) (lf 14564368537) (lf 14564368537)) (lf 3244303)) (node (node (lf 1946378259) (lf 954857684640038952) (lf 1946378259) (lf 1946378259)) (node (lf 14161633475) (lf 8855473099850629562452) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 8781442903887011250214) (lf 15772442819) (lf 15772442819)) (lf 3375457)) (node (node (lf 2885984291) (lf 1053968763756265512) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (lf 7449960495) (lf 837755301926486044)))) (node (node (node (node (lf 548899) (lf 837768496066019380) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 8412535047308448284716) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1130493676758532122) (lf 1695823) (lf 1695823)) (lf 132507192107185)) (node (node (lf 7527046280383705464964) (lf 8855247886883911794712) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 7896161325630509187124) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 1130534361105285182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056427)) (node (node (lf 117108525703317) (lf 7822230220953321111580) (lf 117108525703317) (lf 117108525703317)) (node (lf 16778748058) (lf 8634085135074296856634) (lf 16778748058) (lf 16778748058)) (node (lf 14832738461) (lf 7010483405318030360596) (lf 14832738461) (lf 14832738461)) (lf 3244331)) (node (node (lf 88521223397525) (lf 918834384642424872) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 8486529217773582450784) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 8191291221909447508030) (lf 16040911047) (lf 16040911047)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 1053958870366240852) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 8265096202707324796972) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 137999447048224) (lf 14966972619) (lf 14966972619)) (lf 958547)) (node (node (lf 1695883) (lf 8855355973274968883224) (lf 1695883) (lf 1695883)) (node (lf 1080961229026328720) (lf 8855446060660679245876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068487) (lf 1130534362313244752) (lf 135804653068487) (lf 135804653068487)) (lf 210014640652382)) (node (node (lf 12282224793) (lf 8486340029205837201436) (lf 12282224793) (lf 12282224793)) (node (lf 105015911309471) (lf 8634040108973627719756) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 7010555466210603302938) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 10805829787) (lf 954875276826345512) (lf 10805829787) (lf 10805829787)) (node (lf 14027382981) (lf 137999045009434) (lf 14027382981) (lf 14027382981)) (lf 61030076604459) (lf 3473785))) (node (node (node (lf 319495) (lf 7895909108658213191704) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 9150593961442522431532) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 137999849701414) (lf 15101206735) (lf 15101206735)) (lf 2056403)) (node (node (lf 9731940489) (lf 8634085116382599184408) (lf 9731940489) (lf 9731940489)) (node (lf 16376045732) (lf 9150422830154240180278) (lf 16376045732) (lf 16376045732)) (node (lf 136903762043093) (lf 6494001586253917896712) (lf 136903762043093) (lf 136903762043093)) (lf 3449251)) (node (node (lf 5972959257) (lf 9150593952646429409308) (lf 5972959257) (lf 5972959257)) (node (lf 1441185969645944864) (lf 8855401042256591503444) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9445746396616225063072) (lf 8781623044573571514400) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3473749)) (node (node (lf 123705863954585) (lf 1053959967663112232) (lf 123705863954585) (lf 123705863954585)) (node (lf 7181295691) (lf 1130511267736879112) (lf 7181295691) (lf 7181295691)) (lf 16175177933) (lf 3506559))) (node (node (node (lf 1269899) (lf 6641602569237720039448) (lf 1269899) (lf 1269899)) (node (lf 96768634421388) (lf 9150404814656219037748) (lf 96768634421388) (lf 96768634421388)) (node (lf 679955) (lf 138003608223786) (lf 679955) (lf 679955)) (lf 974935)) (node (node (lf 1269907) (lf 837755296490520604) (lf 1269907) (lf 1269907)) (node (lf 991287) (lf 9150593966940080570422) (lf 991287) (lf 991287)) (node (lf 136904298930329) (lf 6125039685380314759180) (lf 136904298930329) (lf 136904298930329)) (lf 3195163)) (node (node (lf 102815008792731) (lf 1035922479140667432) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042086981) (lf 9150666041026793046100) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603345245797105732) (lf 855780690384781354) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3490145)) (node (node (lf 11208532131) (lf 1117021358502264872) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 855760902866583564) (lf 44535388872717) (lf 44535388872717)) (lf 132507192090799) (lf 1080949681804935196)))) (node (node (node (node (lf 1335429) (lf 837769595577647158) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 7527109346167288709164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 855768599447978010) (lf 7449747535) (lf 7449747535)) (lf 141303419363505)) (node (node (lf 647185) (lf 8486322012608304431128) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 8634031088580233429044) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (lf 2105595)) (node (node (lf 99516339626117) (lf 8633886960198017777692) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124061) (lf 8634112156672061128762) (lf 4094124061) (lf 4094124061)) (node (lf 794719) (lf 7305649324896429572116) (lf 794719) (lf 794719)) (lf 3522861)) (node (node (lf 121506572230805) (lf 1026920777309929512) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 8634112177562782056544) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870067985174806694) (lf 8191291225207982391364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441009))) (node (node (node (lf 9463472261) (lf 1008923973604081750) (lf 9463472261) (lf 9463472261)) (node (lf 126456052433063) (lf 8855392013067104190508) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040845519) (lf 1130512368859136032) (lf 16040845519) (lf 16040845519)) (lf 811091)) (node (node (lf 927837191354318986) (lf 8412670144302153367576) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3691421747) (lf 8855464075059188760628) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 5682227753418909384712) (lf 53332287348821) (lf 53332287348821)) (lf 17249018097)) (node (node (lf 14429905055) (lf 8633995046589074866204) (lf 14429905055) (lf 14429905055)) (node (lf 105015844126878) (lf 8855446073854818779212) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401457315920) (lf 8781505947684724785178) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293511)) (node (node (lf 1302683) (lf 1053954470104891432) (lf 1302683) (lf 1302683)) (node (lf 14027382921) (lf 138002266234954) (lf 14027382921) (lf 14027382921)) (lf 1630361895557480490) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 810731499300388888) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 8634112148975479734316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353741) (lf 1130512369261789222) (lf 132506252353741) (lf 132506252353741)) (lf 958565)) (node (node (lf 10805715081) (lf 8634103130781108699160) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 9150503894947532996662) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 792708304429465608) (lf 123709622509721) (lf 123709622509721)) (lf 3211529)) (node (node (lf 14563877013) (lf 9150620974244193681436) (lf 14563877013) (lf 14563877013)) (node (lf 5033746499) (lf 8634085149367948017748) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 7453277329477995986980) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 123705863905425) (lf 1035951066443415592) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206509478091) (lf 1130522262853320712) (lf 129206509478091) (lf 129206509478091)) (lf 15906480301) (lf 83572212170776))) (node (node (node (lf 42334217805837) (lf 8412490000317058220056) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 8264979113515059462196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 1130514568956166192) (lf 14430134467) (lf 14430134467)) (lf 16712130791)) (node (node (lf 29139004497941) (lf 6641602571436743295004) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120606761) (lf 8634112154473037873206) (lf 8120606761) (lf 8120606761)) (node (lf 6375956507) (lf 7969732107153134878732) (lf 6375956507) (lf 6375956507)) (lf 3490077)) (node (node (lf 837756402579759242) (lf 819754091852234792) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13758931139) (lf 8855446079352376918102) (lf 13758931139) (lf 13758931139)) (node (lf 15906676901) (lf 999913472794427434) (lf 15906676901) (lf 15906676901)) (lf 3424613)) (node (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 1130514566540247052) (lf 114912724082885) (lf 114912724082885)) (lf 1080995317913796782) (lf 100064886702120)))) (node (node (node (node (lf 1597579) (lf 1053944574500093959) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1130514567479771162) (lf 6375989319) (lf 6375989319)) (lf 132507057660081)) (node (node (lf 647199) (lf 8486340027006813945880) (lf 647199) (lf 647199)) (node (lf 3288703017) (lf 8412679166894570913844) (lf 3288703017) (lf 3288703017)) (node (lf 14564384979) (lf 1130525565549002822) (lf 14564384979) (lf 14564384979)) (lf 2105581)) (node (node (lf 6641530511650192507012) (lf 8412535038512355262492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 9150639005135377612858) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 8781623037976501747732) (lf 778271) (lf 778271)) (lf 3522869)) (node (node (lf 990879889489084556) (lf 1116992771199516712) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 9150639026026098540640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712081639) (lf 3539313))) (node (node (node (lf 10000375941) (lf 1117015862219309152) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 8486466138791496826924) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192781) (lf 1130534359092019232) (lf 62128917192781) (lf 62128917192781)) (lf 2023669)) (node (node (lf 3288473613) (lf 9150539907251877609496) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 9150620987438333214772) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 7010429355525432049672) (lf 53332287348761) (lf 53332287348761)) (lf 3162371)) (node (node (lf 117659959279768) (lf 8634031075386093895708) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228358193) (lf 8855473095452583051340) (lf 4228358193) (lf 4228358193)) (node (lf 123710025179345) (lf 8191147090228696973344) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 1826975) (lf 1026937269984591912) (lf 1826975) (lf 1826975)) (node (lf 14564237449) (lf 1130484879457419272) (lf 14564237449) (lf 14564237449)) (lf 1126030764565946570) (lf 3473789))) (node (node (node (lf 10268778629) (lf 954846689523728408) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131661) (lf 9150638997438796218412) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 1130534359494672422) (lf 15101206673) (lf 15101206673)) (lf 2007269)) (node (node (lf 14027071633) (lf 8855473066865280729112) (lf 14027071633) (lf 14027071633)) (node (lf 12819292327) (lf 8634031089679745056822) (lf 12819292327) (lf 12819292327)) (node (lf 15101272277) (lf 7969849198544423469064) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 88520954912905) (lf 810742494416699432) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235326147) (lf 8634103163766457532500) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 8191291207615796346916) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 1008894837821472912) (lf 1035953265466703912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634004080183119200394) (lf 1130488178260787212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584211047) (lf 1026904287253135384))) (node (node (node (lf 95118293082253) (lf 9150359763266782461976) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 9150422829054728552500) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1071953476190060592) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943)) (node (node (lf 83417800140907063963435012) (lf 7822194192156302082076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120508441) (lf 9150639002936354357302) (lf 8120508441) (lf 8120508441)) (node (lf 190221820444698) (lf 7969786150348663422988) (lf 190221820444698) (lf 190221820444698)) (lf 3162407)) (node (node (lf 18143888236565) (lf 963869282075574312) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295867589) (lf 8855464093750886432854) (lf 14295867589) (lf 14295867589)) (node (lf 61029808365639) (lf 8781560002974881234992) (lf 61029808365639) (lf 61029808365639)) (lf 3359079)) (node (node (lf 55528894341157) (lf 8412526040109193527340) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849485) (lf 1130488178797658132) (lf 121509793849485) (lf 121509793849485)) (lf 1974385) (lf 117657073008680))))) (node (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 6863008545114027376684) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898132620) (lf 1130525562193559572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 202317723467824)) (node (node (lf 112711552966797) (lf 8412526029114077249560) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 8633995059783214399540) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 1130517868430622782) (lf 119311307530389) (lf 119311307530389)) (lf 141303956299993)) (node (node (lf 117110136283283) (lf 9150359765465805717532) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455804051482) (lf 9150539925943575281722) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101304989) (lf 6051252713483388846100) (lf 15101304989) (lf 15101304989)) (lf 3408169)) (node (node (lf 10478020867438799962124) (lf 1080962874132037672) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15369543813) (lf 8855491115348650704982) (lf 15369543813) (lf 15369543813)) (node (lf 16040911075) (lf 7969885257028256448574) (lf 16040911075) (lf 16040911075)) (lf 3391851))) (node (node (node (lf 872488965) (lf 963886877818667092) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8855355984270085161004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1130534358689366042) (lf 14966989007) (lf 14966989007)) (lf 9445818464107209818288)) (node (node (lf 1695889) (lf 8265060162915189489688) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 8412724202890844700724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631495) (lf 1130534361910591562) (lf 122609976631495) (lf 122609976631495)) (lf 1153058959936815324)) (node (node (lf 7822230220957885309060) (lf 7822257242551085383708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516151) (lf 9150539935839179931724) (lf 516151) (lf 516151)) (node (lf 1008928926440472734) (lf 738675004102967322) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522881)) (node (node (lf 4228112411) (lf 1053944574500093992) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 9150666050922397696102) (lf 15503909063) (lf 15503909063)) (lf 2040049) (lf 3408249))) (node (node (node (lf 13221798021) (lf 702645107438092312) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 8486511174787770613804) (lf 2751766537) (lf 2751766537)) (node (lf 14027448525) (lf 1130517866685792292) (lf 14027448525) (lf 14027448525)) (lf 2023651)) (node (node (lf 3288604689) (lf 9150548914451132366872) (lf 3288604689) (lf 3288604689)) (node (lf 4094074901) (lf 8486340043499488362550) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769369) (lf 6493992579054663139336) (lf 66526963769369) (lf 66526963769369)) (lf 3318163)) (node (node (lf 5972893717) (lf 9150548916650155622428) (lf 5972893717) (lf 5972893717)) (node (lf 499761) (lf 8412679184486756958292) (lf 499761) (lf 499761)) (node (lf 9445746397716005191840) (lf 7674728328156437577760) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375445)) (node (node (lf 6509830173) (lf 1008923970718318632) (lf 6509830173) (lf 6509830173)) (node (lf 972891882010476680) (lf 137997836435464) (lf 972891882010476680) (lf 972891882010476680)) (lf 15906726093) (lf 3408255))) (node (node (node (lf 352267) (lf 1053925882802274328) (lf 352267) (lf 352267)) (node (lf 11068316686594672508964) (lf 8486322028001467220020) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 696403) (lf 138002265882666) (lf 696403) (lf 696403)) (lf 8121147495)) (node (node (lf 1220755) (lf 774704900767809564) (lf 1220755) (lf 1220755)) (node (lf 8120623157) (lf 9150548930943806783542) (lf 8120623157) (lf 8120623157)) (node (lf 136903762026649) (lf 6125012663782550487052) (lf 136903762026649) (lf 136903762026649)) (lf 3293455)) (node (node (lf 3959660571) (lf 963864884028997672) (lf 3959660571) (lf 3959660571)) (node (lf 15235375299) (lf 9150621005030519259220) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7969849215037097885734) (lf 15772442787) (lf 15772442787)) (lf 3408225)) (node (node (lf 2886000675) (lf 1080990361923141672) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 137998104870924) (lf 44535388921925) (lf 44535388921925)) (lf 110620845065368920025317422) (lf 1008892087766876188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919680415924276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 8486322023603420708908) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465227) (lf 1130494776270176282) (lf 5436465227) (lf 5436465227)) (lf 17248952559)) (node (node (lf 7527046286980976582794) (lf 9150395792063801491480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 8265096207105371308084) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 1130512371275055172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056379)) (node (node (lf 99516071190661) (lf 8264952078723155656732) (lf 99516071190661) (lf 99516071190661)) (node (lf 499771) (lf 9150593969139103825978) (lf 499771) (lf 499771)) (node (lf 1008927826794610844) (lf 7674566191972782178324) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3309867)) (node (node (lf 88521223397517) (lf 954863182198259752) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 8634103170363527299168) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 8191327250706466537534) (lf 16040911015) (lf 16040911015)) (lf 3211631))) (node (node (node (lf 4630618117) (lf 1080980468130512980) (lf 4630618117) (lf 4630618117)) (node (lf 100067236438178) (lf 8412670155297269645356) (lf 100067236438178) (lf 100067236438178)) (node (lf 16040714443) (lf 1130500274231050272) (lf 16040714443) (lf 16040714443)) (lf 974947)) (node (node (lf 1433759) (lf 9150503878454858579992) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 9150593965840568942644) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967038151) (lf 1130534362850115672) (lf 14967038151) (lf 14967038151)) (lf 210014640652350)) (node (node (lf 14429708441) (lf 8633913981795782049820) (lf 14429708441) (lf 14429708441)) (node (lf 860289795624386718) (lf 8855401037858544992332) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018337) (lf 7453340374375221149722) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 1319071) (lf 963882476215304232) (lf 1319071) (lf 1319071)) (node (lf 1630405) (lf 137999716098084) (lf 1630405) (lf 1630405)) (lf 58830516477995) (lf 3506553))) (node (node (node (lf 581639) (lf 8412417942723020161048) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 8634103141776224976940) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206733) (lf 1130500274633703462) (lf 15101206733) (lf 15101206733)) (lf 1859795)) (node (node (lf 10805715085) (lf 8855446045267516456984) (lf 10805715085) (lf 10805715085)) (node (lf 16376045716) (lf 7822338321638029361206) (lf 16376045716) (lf 16376045716)) (node (lf 119311441764505) (lf 7453232278088559411208) (lf 119311441764505) (lf 119311441764505)) (lf 3482023)) (node (node (lf 5972893705) (lf 8855464061865049227292) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 6494001601647080685604) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 88521223381137) (lf 1080981565829988392) (lf 88521223381137) (lf 88521223381137)) (node (lf 7181262915) (lf 1130512367248523272) (lf 7181262915) (lf 7181262915)) (lf 16175177901) (lf 3539327))) (node (node (node (lf 1663115) (lf 7527046284777389129752) (lf 1663115) (lf 1663115)) (node (lf 129754184655012) (lf 7527109350565335220276) (lf 129754184655012) (lf 129754184655012)) (node (lf 14430150867) (lf 138004682096682) (lf 14430150867) (lf 14430150867)) (lf 974903)) (node (node (lf 1728659) (lf 1008892084880736284) (lf 1728659) (lf 1728659)) (node (lf 434217) (lf 8486529194683838267446) (lf 434217) (lf 434217)) (node (lf 16711884953) (lf 720652909012058124) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 102814874558611) (lf 1053936877918584872) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021381) (lf 8412724221582542372950) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603345245797105700) (lf 972874282441244714) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3514795)) (node (node (lf 15235063971) (lf 1117024657037197352) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 1130507969470382092) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411994831) (lf 1116978478823964700)))) (node (node (node (node (lf 1597573) (lf 1008906381418037302) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 8412553061706957799468) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302214727) (lf 1130507970409906202) (lf 5302214727) (lf 5302214727)) (lf 132507191877809)) (node (node (lf 253963) (lf 8633895965198249279512) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 8855392017465150701620) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1130514570432561222) (lf 52232775721031) (lf 52232775721031)) (lf 2056429)) (node (node (lf 117108525670533) (lf 8855247889082935050268) (lf 117108525670533) (lf 117108525670533)) (node (lf 499765) (lf 8855473085556978401338) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 7674584206371291693076) (lf 6510338135) (lf 6510338135)) (lf 3178801)) (node (node (lf 88521223348365) (lf 1035927976698888232) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 8855473106447699329120) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175128805) (lf 8191327254005001420868) (lf 16175128805) (lf 16175128805)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 1053959969877868630) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 9150539918246993887276) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 1130514567882424352) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 811059)) (node (node (lf 1187857) (lf 8486457120597125791768) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 9150611980239078457396) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 5903588682303826657288) (lf 66526426882133) (lf 66526426882133)) (lf 17249018081)) (node (node (lf 100066162573458) (lf 9150503880653881835548) (lf 100066162573458) (lf 100066162573458)) (node (lf 105015575691422) (lf 9150593979034708475980) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457315872) (lf 7969741125347505913888) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342663)) (node (node (lf 12819095707) (lf 1117004865827602472) (lf 12819095707) (lf 12819095707)) (node (lf 1630345) (lf 138003608412254) (lf 1630345) (lf 1630345)) (lf 131407546245347) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 819738698689347608) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 8855473077860397006892) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 1130514568285077542) (lf 123709085556881) (lf 123709085556881)) (lf 958549)) (node (node (lf 11879456905) (lf 8855464059666025971736) (lf 11879456905) (lf 11879456905)) (node (lf 4228309031) (lf 8265096208204882935862) (lf 4228309031) (lf 4228309031)) (node (lf 16711885015) (lf 7453277314084833198088) (lf 16711885015) (lf 16711885015)) (lf 3227913)) (node (node (lf 10805780617) (lf 8855491083462813499420) (lf 10805780617) (lf 10805780617)) (node (lf 5570617411) (lf 8855446078252865290324) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 7969786163542802956324) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 725166411895472272) (lf 1053965465221333032) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206375243971) (lf 1130525561388253192) (lf 129206375243971) (lf 129206375243971)) (lf 1957999) (lf 918817896196046872))) (node (node (node (lf 80999653353768227677749252) (lf 8486276976612030644248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8412553066105004310580) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1130517867491098672) (lf 14430134419) (lf 14430134419)) (lf 16712130775)) (node (node (lf 46731190542357) (lf 6715389547731715719196) (lf 46731190542357) (lf 46731190542357)) (node (lf 335897) (lf 8855473083357955145782) (lf 335897) (lf 335897)) (node (lf 5570650139) (lf 8191093036038052151308) (lf 5570650139) (lf 5570650139)) (lf 3522845)) (node (node (lf 837755303000948874) (lf 837768490630152232) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14295802051) (lf 9150593984532266614870) (lf 14295802051) (lf 14295802051)) (node (lf 15369543845) (lf 7453340386469849055280) (lf 15369543845) (lf 15369543845)) (lf 3457381)) (node (node (lf 29140078370853) (lf 7822230229749414133804) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301387) (lf 1130517865075179532) (lf 121510062301387) (lf 121510062301387)) (lf 1080995317913600174) (lf 102263909990440)))) (node (node (node (node (lf 1335443) (lf 1053944576715079738) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 7896125292435443646508) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 1130517866014703642) (lf 7449731143) (lf 7449731143)) (lf 17248952529)) (node (node (lf 81605370723245044590002182) (lf 8633913979596758794264) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 8486466143189543338036) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 1130534361642156102) (lf 122610110881991) (lf 122610110881991)) (lf 2105565)) (node (node (lf 7822122132367603810436) (lf 8486322014807327686684) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074909) (lf 8265096220299510841420) (lf 4094074909) (lf 4094074909)) (node (lf 123710025162959) (lf 6051252716781923729434) (lf 123710025162959) (lf 123710025162959)) (lf 3359035)) (node (node (lf 990878240020267148) (lf 954865381221548072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036163) (lf 9150666047623862812768) (lf 14430036163) (lf 14430036163)) (lf 1974503) (lf 3359091))) (node (node (node (lf 11074117765) (lf 1117018061242564708) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 8634040091381441675308) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396644407632502292496) (lf 137999715483684) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056437)) (node (node (lf 5435957261) (lf 8265105198911463276568) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 8855491096656953032756) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 5903651732698609958920) (lf 66526426882073) (lf 66526426882073)) (lf 3187075)) (node (node (lf 117659959279762) (lf 8855392004271011168284) (lf 117659959279762) (lf 117659959279762)) (node (lf 4228358177) (lf 9150621000632472748108) (lf 4228358177) (lf 4228358177)) (node (lf 123710025179297) (lf 7674701306558673305632) (lf 123710025179297) (lf 123710025179297)) (lf 3490125)) (node (node (lf 14966841503) (lf 1035944469373550632) (lf 14966841503) (lf 14966841503)) (node (lf 1613961) (lf 1130488177992351752) (lf 1613961) (lf 1613961)) (lf 1126029664987136202) (lf 3506557))) (node (node (node (lf 10268844169) (lf 963853888912687128) (lf 10268844169) (lf 10268844169)) (node (lf 33538124898341) (lf 9150666019036560490540) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353681) (lf 138000520839210) (lf 132506252353681) (lf 132506252353681)) (lf 2007253)) (node (node (lf 14027202705) (lf 9150620972045170425880) (lf 14027202705) (lf 14027202705)) (node (lf 16577454263) (lf 9150539923744552026166) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930389) (lf 6051198665889813790732) (lf 136904298930389) (lf 136904298930389)) (lf 3293453)) (node (node (lf 119307817394325) (lf 819749693805658152) (lf 119307817394325) (lf 119307817394325)) (node (lf 13624729795) (lf 8855464092651374805076) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 792724797103882278) (lf 15772475619) (lf 15772475619)) (lf 3490139)) (node (node (lf 1008894837687255184) (lf 1053967664244621352) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053955576194228362) (lf 1130491476795719692) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 7584210991) (lf 1053925885017407512))) (node (node (node (lf 112711552868493) (lf 6715425574329711493144) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 7896125296833490157620) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623812) (lf 1130534360165761072) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16577650871)) (node (node (lf 99516071190675) (lf 7895981168451274506268) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 190221015138330) (lf 7969849200743446724620) (lf 190221015138330) (lf 190221015138330)) (lf 3211559)) (node (node (lf 18143888236557) (lf 1008905279020367912) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369609413) (lf 9150611998930776129622) (lf 15369609413) (lf 15369609413)) (node (lf 65428391780423) (lf 8191327243009885143088) (lf 65428391780423) (lf 65428391780423)) (lf 3408231)) (node (node (lf 55528894275589) (lf 8486313016404165951532) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724033677) (lf 1130491477332590612) (lf 114912724033677) (lf 114912724033677)) (lf 62129856716849) (lf 125353654517800))))) (node (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 7527091331768779194412) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854107422429315212) (lf 1130534358286712852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194349)) (node (node (lf 6346382602072256233604) (lf 8486313005409049673752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 8855355988668131672116) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1130522266477199422) (lf 119311307415701) (lf 119311307415701)) (lf 17249018073)) (node (node (lf 86321931657349) (lf 6862999529118679597084) (lf 86321931657349) (lf 86321931657349)) (node (lf 16778772667) (lf 8486466146488078221370) (lf 16778772667) (lf 16778772667)) (node (lf 14832804045) (lf 6125039689778361270292) (lf 14832804045) (lf 14832804045)) (lf 3162411)) (node (node (lf 10478020865789331144716) (lf 1116991671687872552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125908377247941) (lf 9150639020528540401750) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 7969903271426765963326) (lf 15504007335) (lf 15504007335)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 1008922874092453972) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360931) (lf 9150503889449974857772) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040730831) (lf 1130493677161185312) (lf 16040730831) (lf 16040730831)) (lf 974965)) (node (node (lf 1302667) (lf 8412634115505134338072) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 8486511179185817124916) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967038163) (lf 1130522267685158992) (lf 14967038163) (lf 14967038163)) (lf 7986864191)) (node (node (lf 12282175635) (lf 7896044218846057807900) (lf 12282175635) (lf 12282175635)) (node (lf 4228341815) (lf 8265105227498765598796) (lf 4228341815) (lf 4228341815)) (node (lf 122609909481630) (lf 6493992588950267789338) (lf 122609909481630) (lf 122609909481630)) (lf 3547567)) (node (node (lf 6375596059) (lf 1080966172666970152) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 9150666053121420951658) (lf 127008023044291) (lf 127008023044291)) (lf 136355549855972) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 6346382606463792283672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670217) (lf 8634085127377715462188) (lf 3288670217) (lf 3288670217)) (node (lf 123709085573325) (lf 1130525563267301412) (lf 123709085573325) (lf 123709085573325)) (lf 2023635)) (node (node (lf 5436088337) (lf 8412724187497681911832) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 8633913996089433210934) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509781) (lf 7969732104954111623176) (lf 123709622509781) (lf 123709622509781)) (lf 3350935)) (node (node (lf 2214797321) (lf 8486511165991677591580) (lf 2214797321) (lf 2214797321)) (node (lf 499745) (lf 8486466160781729382484) (lf 499745) (lf 499745)) (node (lf 9445746397716005126304) (lf 7969876233336327274528) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391829)) (node (node (lf 6509830169) (lf 1026938369496236072) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1130500272620437512) (lf 1663051) (lf 1663051)) (lf 15906726061) (lf 3441023))) (node (node (node (lf 614411) (lf 1080947480969150488) (lf 614411) (lf 614411)) (node (lf 11068316686594672459788) (lf 8633895980591412068404) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5704933395) (lf 138002668585002) (lf 5704933395) (lf 5704933395)) (lf 8121147479)) (node (node (lf 10403094675) (lf 810733698323644444) (lf 10403094675) (lf 10403094675)) (node (lf 450601) (lf 8486511180285328752694) (lf 450601) (lf 450601)) (node (lf 16711950553) (lf 693631311247785996) (lf 16711950553) (lf 16711950553)) (lf 3326223)) (node (node (lf 3959676955) (lf 1008900880973791272) (lf 3959676955) (lf 3959676955)) (node (lf 8338874188302428700867) (lf 8855491114249139077204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 8781559997477323096102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440993)) (node (node (lf 3422904355) (lf 1117019159478976552) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 792710508083281932) (lf 44535388921869) (lf 44535388921869)) (lf 132507192090855) (lf 1053928081825431563)))) (node (node (node (node (lf 1138821) (lf 1053941275965161483) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 8633895976193365557292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436465223) (lf 137999044395034) (lf 5436465223) (lf 5436465223)) (lf 16175194321)) (node (node (lf 7527046286980775231620) (lf 7527091320773662916632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 8412670159695316156468) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 1130517868833275972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 958525)) (node (node (lf 117108257235077) (lf 8412526031313100505116) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124085) (lf 8634103149472806371386) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 8191075026037589147668) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 121506840682651) (lf 963870381587218472) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172895966150788) (lf 8855464099248444571744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 8781623061066245931070) (lf 15503777959) (lf 15503777959)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 1117009263874179079) (lf 4630683653) (lf 4630683653)) (node (lf 126455515504802) (lf 8486457131592242069548) (lf 126455515504802) (lf 126455515504802)) (node (lf 14966972615) (lf 1130507970812559392) (lf 14966972615) (lf 14966972615)) (lf 974931)) (node (node (lf 1695903) (lf 7896161310237346398232) (lf 1695903) (lf 1695903)) (node (lf 131953275027600) (lf 8486529193584326639668) (lf 131953275027600) (lf 131953275027600)) (node (lf 9076798002144061571270) (lf 1130534363252768862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014640521278)) (node (node (lf 14429905049) (lf 8855274910680699322396) (lf 14429905049) (lf 14429905049)) (node (lf 105015844192430) (lf 9150548943038434689100) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332689952801) (lf 7969849208440028119066) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 12819112095) (lf 1026932871938015272) (lf 12819112095) (lf 12819112095)) (node (lf 13356277897) (lf 138001460928574) (lf 13356277897) (lf 13356277897)) (lf 1630363545429098570) (lf 3187075))) (node (node (node (lf 1122313) (lf 9150287705672744402968) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8855464070661142249516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948557) (lf 1130507971215212582) (lf 16174948557) (lf 16174948557)) (lf 1126035163149254866)) (node (node (lf 11879456909) (lf 9150593950447406153752) (lf 11879456909) (lf 11879456909)) (node (lf 134152566636692) (lf 8412634131997808754742) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272279) (lf 7969741112153366380552) (lf 15101272279) (lf 15101272279)) (lf 3383707)) (node (node (lf 10805780629) (lf 9150611967044938924060) (lf 10805780629) (lf 10805780629)) (node (lf 4765294659) (lf 8412724220483030745172) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 909817289648717860) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 123705863938201) (lf 1117010363385823272) (lf 123705863938201) (lf 123705863938201)) (node (lf 99740291179273090748661770) (lf 1130514566271811592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906676941) (lf 102263909990407))) (node (node (node (lf 1155085) (lf 7822194189957278826520) (lf 1155085) (lf 1155085)) (node (lf 129754184654988) (lf 7822257255745224917044) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295916739) (lf 1130507971886301232) (lf 14295916739) (lf 14295916739)) (lf 7986798679)) (node (node (lf 14161240211) (lf 1080949679992406044) (lf 14161240211) (lf 14161240211)) (node (lf 434201) (lf 8855464076158700388406) (lf 434201) (lf 434201)) (node (lf 9150593986187843240088) (lf 6493974566855176880140) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3375389)) (node (node (lf 6862900449933387776138) (lf 1080958476085461032) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953868503918561476612) (lf 8486511197877514797142) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13134604253569890156580) (lf 972881979022753834) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375461)) (node (node (lf 15235080355) (lf 6715425585324827770924) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 1130511268005314572) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411994799) (lf 94567328481320)))) (node (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 8633913990591875072044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989323) (lf 1130511268944838682) (lf 6375989323) (lf 6375989323)) (lf 16175177937)) (node (node (lf 253959) (lf 8855256894083166552088) (lf 253959) (lf 253959)) (node (lf 1071961176731410598) (lf 9150539922645040398388) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 103367511432038939215151174) (lf 1130517868967493702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056413)) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 499757) (lf 9150620990736868098106) (lf 499757) (lf 499757)) (node (lf 778327) (lf 8191093040436098662420) (lf 778327) (lf 778327)) (lf 3424565)) (node (node (lf 720662262378037388) (lf 1053942375476805672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504384708614) (lf 9150621011627589025888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16711999717) (lf 8781650096957661364312) (lf 16711999717) (lf 16711999717)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1117010364661170262) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 8265105209906579554348) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 1130517866417356832) (lf 1712209) (lf 1712209)) (lf 679987)) (node (node (lf 1140957193) (lf 8634031073187070640152) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 8634112153373526245428) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603545) (lf 5682263782215928414216) (lf 48934106603545) (lf 48934106603545)) (lf 17248952545)) (node (node (lf 117658348617874) (lf 8412670146501176623132) (lf 117658348617874) (lf 117658348617874)) (node (lf 860289795624386718) (lf 9150611993433217990732) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457250336) (lf 7010555469509138186272) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195211)) (node (node (lf 14966579355) (lf 963886874261880872) (lf 14966579355) (lf 14966579355)) (node (lf 1712325) (lf 138004682154094) (lf 1712325) (lf 1712325)) (lf 9224444023324234498250) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 837753097467265048) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 1130517866820010022) (lf 132505178579089) (lf 132505178579089)) (lf 958517)) (node (node (lf 14026940553) (lf 9150611964845915668504) (lf 14026940553) (lf 14026940553)) (node (lf 34638307680295) (lf 8412670160794827784246) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384921) (lf 7969786148149640167432) (lf 14564384921) (lf 14564384921)) (lf 3293449)) (node (node (lf 14563942553) (lf 9150638988642703196188) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 8191147092427720228900) (lf 15772459235) (lf 15772459235)) (lf 3391835)) (node (node (lf 1008894837821505688) (lf 1080987063388209192) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1053955576194228418) (lf 1130534357481406472) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 62129856929895) (lf 954846693215076376))) (node (node (node (lf 81000833945388945089052676) (lf 8633850929201975492632) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 8486340042399976734772) (lf 3288719403) (lf 3288719403)) (node (lf 963886882651390098) (lf 999895882152001584) (lf 963886882651390098) (lf 963886882651390098)) (lf 16712130743)) (node (node (lf 46732801155093) (lf 6862963500321660567580) (lf 46732801155093) (lf 46732801155093)) (node (lf 991273) (lf 9150620988537844842550) (lf 991273) (lf 991273)) (node (lf 190221820510282) (lf 909804095509184524) (lf 190221820510282) (lf 190221820510282)) (lf 3195173)) (node (node (lf 837756402512576650) (lf 918833285130780712) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369543875) (lf 8486529212276024311894) (lf 15369543875) (lf 15369543875)) (node (lf 9003074083391570215076) (lf 7969849220534656024624) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533)) (node (node (lf 55528357437477) (lf 7896017206044386557996) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082829) (lf 1130525561656688652) (lf 114912724082829) (lf 114912724082829)) (lf 1080995317645164718) (lf 112159514787880)))) (node (node (node (node (lf 1597587) (lf 1116994971498381370) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 8265060173910305767468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 1130522264061280282) (lf 7449862223) (lf 7449862223)) (lf 17248952497)) (node (node (lf 1187979) (lf 9150422813661565763608) (lf 1187979) (lf 1187979)) (node (lf 7583703085) (lf 8634040095779488186420) (lf 7583703085) (lf 7583703085)) (node (lf 14967054551) (lf 1130517869235929162) (lf 14967054551) (lf 14967054551)) (lf 2007277)) (node (node (lf 7822230220957885309074) (lf 8855256896282189807644) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094009373) (lf 8412670172889455689804) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340878) (lf 6125039693076896153626) (lf 123160269340878) (lf 123160269340878)) (lf 3522875)) (node (node (lf 990879889489035404) (lf 1008908577555300392) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503777987) (lf 9150621013826612281444) (lf 15503777987) (lf 15503777987)) (lf 2040039) (lf 3391859))) (node (node (node (lf 13221601413) (lf 1080992562758418538) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 8855401020266358947884) (lf 2751782921) (lf 2751782921)) (node (lf 12396716465226540220432) (lf 1130507971080994852) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2007267)) (node (node (lf 2214731785) (lf 8486466127796380549144) (lf 2214731785) (lf 2214731785)) (node (lf 3557187621) (lf 9150639001836842729524) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769429) (lf 7010483398720960593928) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 1253401) (lf 9150539909450900865052) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 9150639015030982262860) (lf 516145) (lf 516145)) (node (lf 123710025113761) (lf 7969849211738563002400) (lf 123710025113761) (lf 123710025113761)) (lf 3178833)) (node (node (lf 1318945) (lf 1053958868151468072) (lf 1318945) (lf 1318945)) (node (lf 1777873) (lf 1130491476527284232) (lf 1777873) (lf 1777873)) (lf 1126030764498763978) (lf 3539325))) (node (node (node (lf 83572548509828) (lf 1008889885857480728) (lf 83572548509828) (lf 83572548509828)) (node (lf 24741897609229) (lf 6863008549512073887796) (lf 24741897609229) (lf 24741897609229)) (node (lf 8855446076609906966672) (lf 138001460477994) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2007221)) (node (node (lf 7674638256168252833928) (lf 8855491081263790243864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135252682399910) (lf 8265105215404137693238) (lf 135252682399910) (lf 135252682399910)) (node (lf 123709622493337) (lf 6124985642184786214924) (lf 123709622493337) (lf 123709622493337)) (lf 3162383)) (node (node (lf 972865490711117960) (lf 837764092583575592) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14161600707) (lf 9150611997831264501844) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7453277330577507614758) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 1335331) (lf 1080989262411497512) (lf 1335331) (lf 1335331)) (node (lf 1053954476615417994) (lf 1130493675819008012) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449960551) (lf 85771235426332))) (node (node (node (lf 95118293049477) (lf 7527082313574408159256) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 8265060178308352278580) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 1130511271360757822) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2039929)) (node (node (lf 117108257235091) (lf 8412490002516081475612) (lf 117108257235091) (lf 117108257235091)) (node (lf 33539064487979) (lf 9150503897146556252218) (lf 33539064487979) (lf 33539064487979)) (node (lf 1558297153620230170) (lf 6051225691885624573972) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3227943)) (node (node (lf 15944730714125) (lf 1026919677798285352) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 8634112172065223917654) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 8781623053369664536624) (lf 61029808136231) (lf 61029808136231)) (lf 3424615)) (node (node (lf 88253503491431971867082756) (lf 8633886968994110799916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323533) (lf 1130493676355878932) (lf 130306155323533) (lf 130306155323533)) (lf 202317723713616) (lf 128652189450280))))))
set_option maxRecDepth 524288 in
private def p31239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfdc64e8c9319560134207834f1cd632bc21585230a4e14a42498dd49cdb1ebc3964e6b881e01340d3809d0dbe1b8c35e86c30e7e1cc421e8511072539a63758e678f621b8272fce5d1cbe39960d78e638d1a398614683329cbf31f406480c119560f045eb4e5d8372397272bce570dc9397661d83491cba0a3463e4e5d8d1a0cca72dc29106653966346817380d605ca722ce4502fa01a45fc4e4f836a38da3a8c0e5026902560dc868d06660254148828d18b608ec63e46c18f861e7217fc0c7195508661fb83dc812b06e404a82ff0ea21a343458321065e0ccc16982db015202c413a828d18b6086463e8c6d0096079410f8c2500ca1bf437f86c10d861c24371824f0aa2393c6578e4109e6027465280c901760f7465583f717f1393e62d804b0692393c61d809d0a7e03246554de580da379272bc21f1cab1b143804e5382ee007c1f08e5181620cca727ce4107961ac42d78e4d8f8a1e163db87849c931c0404e86c50dc90b3e1a48c7c84331a347244095812a393461d8e4f184a068417f87511ca208640a7813505b6316c11b823f18922f5c0208e3c843318f416782cd042308440098218859f1a3431e82ce9ca31a3431e8011003a039410982cf98920b3c0fc816713e1393e0d08e4b8d1a392a04ac1a10d1a02541994e4d83421a340d18c251c9701ac724409783ca087a04ac1a10132025c04a868d01520a4462d8c6d03ca0cbc169821f0dfa1b04384824d02ce392a17fc68d05fe0cba725cc251c9303ac0bb4e47813a1c543d786de9c8b05e40bd817d180e2fe4721c03b010d3906345841b082e38fe64e8df3194938461488daf83d608b217fc5a305fd1b2e0f5822e85ff1a2c19082ff0d96296a5dbc7c90f2b1804366c6cd0f290bfe17f84b106421b3a3d9c0a306651b3e33186ad0d9336bc6cc42ff864238445db868d0d1638e42d18599146a296c50c8a5708ca19a42a986ad0f821f1436786c90f661e143cf86910b620bfc31c46cb8b42166452e8a5712e219a42a986ad0f821f1c36786cb0f1e1dfc300823b0b05384665681b91c2238e471d84b505ee259271dc2f712c538e634b864b0c7a38e2708c68b0c96190c0978e11095e143c71d8ca500da10ac29183e107ba00541ab844d1b8e0f1471ec0d300bd38ee65686810d2e192c31e85a11c760bec2618e3912c538ee1e386970d2a1a2c43b8879079221b46fc837d086e100271cc381091138462568e109c6f1a3471ac06b02ed38463458df3075a0ec46498caf194a32b434b86950d26150465584010a560f9450f4805885e149a3a8c75114a20c8433186ad0f821b3c3d18e11195a1a5c325863d100a21cc261814d145a2f5c1de8488900b0cc43a88a510642198c35687c10d9e1e8c7088cad0d1a285440286970c9618f40dc812f024e28e40bb84b5184a28b40b2848b021623fa708c663096236623a8ce11064238d435887c70d961d4471b84b109a228e43358469093138de34986430c7a1a2271ac6930c8618f428b8a3909a21a22708ca430a26384465743318d1a0cbe19880ad065d38ce346868b052a17e405783329c6319741bd8507091138be32e84cb0d1107be0f7864e8387070c29a4e2d82ca060a715c6630d5d38a60848e278cbe0b323a7c74f0d9e1e8c6cc4e2585f221ca706c6910a6e38343da4e238cee381a708ce11037a0ccc05885229c431f043678e1f8f661a423a4c7490d961ee63dc86909c3b383c29a4e1b85421802708c51f1c22282c097887305ea25a270ccde7004538465218e1911fe07141758a510a1e384417089fa9c230c641908e1101e2385c3e0830b0d9e058437781829c330bac52882e105d227ec70a88729c27196423684cb1c25385e33686ae9c2b04247084e13822e122a708c6590599383e3a38e0d8f6e1d920e6c1cd1c17042c0cc4de98cba11b426685090216122a38bc6911bd21c5a704c65d02220b32703c6590d1138163d487489c071d143aac7c30ea938063aa87c30f4537fe06c82a69bfb1f0c3a743098d1a0c2235dc7a90e2d0d4634887b30f721b3c36587550ef61dcc27b856b0ada18bc1a880310b06078435d4dfb8a0e173c1c384008d771194235836f001a1ca43d786ba9bf31aac2ff8df78f821f0c3c747678a661e9c3d487669beb035402f4dc986ba37226f9c06d08520d741f0430b8d1a0c2a6f8c0a1014a148a6f7c0ab004537b632985711bd71a443b98de98f521ee26f3c1ed0c9d379621583e09bc7034c0d6815503a9378621980b29bbf03a423b44418a0610121adc40d08810d661ac835b0c9d377628985369bb7053c6ecc0e502390776281840883af077405081d69baf02b40ec4dd5872610f46e9c72d1ba31ebc39f4dcf81fa373610080229b970a3c2fb4dc980da10a41ec4dc78d261a5c2a54521979e13cc5ea451f8a4202bc28f453f836214fc6e2c4250a45190623984750c820b2c6e1c20d040a008a6e0c50b0d4936fe1e48dbd89ee36ee34887551b731f0c3d94db78f4a1dc63db87709b6b1a4438887970f7536ce28186a49b630f2427e444b8896116c0594daf8f4636b63e187c09b5703bc0b84da99b522d5425a8b729b5312e425f8b4a9b4f0c5c5194903862e240a6d2c46f08e2008a6d1c29f0c093686288846909ed367e17582f7132212e44c74d9d85d60bdc4cc4d9b853e09926ccc6510d05) (ReplayFast.packedGroup 6 0x30543c5814d05bd1b5638687610db90536024828b1e2a3c4436a814d00a91e2e60f86970d261a2c34680dd01b23074604854b0a620c8c58546d58daa1e843a086d10f5e1e2c14582cd17f61a5415782a70bf618843088c1d184a0a2420984430bca1aa429485310af2308c604822f036207ac0ec819504e13c4605a80c31e220aba78ac02500522f6c6058f13819e09a41534f118c423072166c24f05da0b3275ac069019e09a475a4f0f9cca3042166c0f10c7a0b34787824f0d163c4417b8abe89af13a426b851e9e231a2c31e86430d261a2426c84eb153e147c28b8c229e1f03c431e8f11059a3c3a363c6c70e853c46176824e913b0c8c44e4f0f8d1622240a18145177a0f0c60f4f0d8d221e943db87b49e1702847444f098e623c161a983928dcb2b1c3724f018c2a17d2727c5d50b2522561458dae8f4f1f143abc7b70ead1b96127868d065e18f432186930d160bdc17382f515f6225434484d909d62b8c28f851719110cc63d487a685cb1b9404e424f8d160b944c1863d059a0cc434689a506463bfc73281af065e0ccc727814f05b60b4c0518275182230340ea8c0f049e065412d8bda85cb1a2c17282ef10c90b9672583310d2e18f432186930d16192c0ab814f0d12307c24589eb137e0b9425a8997025e272a198c68b0d1a269419183311c963022198ceff0d163c144328f0106621f143db87570d1604bc4e58f0788d2145c27c4f059dfe04fc0a081471c962fec5de80351892017a781c7530eda1f2a3a3c7b70e8d3c0634586970d263c044f58e2b0a1e144c28b89d51396134c2a24f018d1618f432186930d12136427589cb1de2275277fce4b18293bf6617834918dd2b1e345868d06462b1a127c04b181e39ec0f2824f012d3bee0258097181d2b1e1928ac69df33bac60a4ef78d261a5422986249deb094c38587a10dfe3bce19280969de319ac28a86ae9ddf320c20c8c8a9ddb00ac02b4eeb867e3042725c1b31c953ba614a83329d230aec19383049ceb033473a4e778c1e17d2739c7c30f8238aa4b6c68b1cee0254748896d1ce617642ce896e9dcf303c2d58c1a9d230a6473b8e79012a192432186930d2a08ec1238bc30782189462b83b50bfa164c7484e5181a6394273bc68d052a39da290c52117793b9611d8c589dc7059c28d8c229dc3109c0594edd806a3b72766c41b082e3b3276fc0cb1d59393e0738e4e9c8702840538e4297fb2ff476f8bd902f62f6a76fc18102fa2fea5fecbfd181205fc5ee4edd8d16017c0528edb8bf216742fa4e67813a399c3844ed98196017a76bc68b18ca37cc6314dd583ca375276ac68b07ba3b241f1802500ed3b4e0f2857f0449088e0258097044615fc6314ed18f421bfa767c7a10da93b3662a8df318a53b2e064809c8e3b1f0c38e4ec98d1601b46f983dd17e20fdc64b4ec798aa15fc64a4e479c8e0a92762c2d3012d3b0e3458c0d183615fc6f98c189b7318e43488db90f393b0636f8707013a059c1294ebf9c421aba75ec6511c4238aa75dcdad0edd3ae664b8e9519513ade5f88e9517ed1b062b686390d821dba75ac03d010d093e12786fd0f621c22741ce830dfd3a562178e949d67068c0be809d00ee3ac636f87af0db13abe01f808a9d5b01a401980869d571a3434585d916253aa634b8033006a067210cc42104313a9e20c841d19291b167538e9d0e021af43628bcf0e663a6a753c68d0d16303462a85ab06a62c4c1ca81671cfb1cd4363c09d0d8e1b9a35ec6fb0e021af436286d10e6639f2361c6c30dc60272752c09d0dbe1b8c35e86c30da21cc473ece7d00ad3a8e04e83950dc61e843984ea1809601346294e9f8856149a74ec1e504413a6e1a98394843301a434582189d3315fc1ca4e979ce230b274ac4ad0a4d3a4e3458419083a31cc6f98c709d231a2c52a85df14b13a3e6f98c9a9d1b30646f98c1a9d1706bc1994e89806a017a743c34918653a162ec88669d071e843714e818692302273fc247177939f600283949cf7018c0328c0e9cf30a443468e7783720cca73ac069032a390a739c68b12da177c4b54e6f981e31ac2798c649cc706d41994095812a31f4167c1b91cc5025616780950d2a0a641364e5f895e04da6eac27900961a3404e86e30d860cbc37f82d3043d0b3e6ea81af059e30ea72ec68d1cb537566ea809504d231f472e8bd7048e375419882d31cba2f5c024809504d231f463682771cbe1af437d809705b6316a72fce6f1baa02541348c7d1cba2f5c06082cf18761b4472f4e6f86620b4c6ea809504d231f472e8bd700920b3c61d8c6d04ee312434683330522316c11e80970df61af47374e71831a3962737c2470182012436881d5032a301c013814300a5397e024813f029e014c0138c069cbb375401e82cf18763124728c15500bd0b3e6ea809504d20b3a6eac1b9012a398c656c69504dd312634687b381421eca04acc6d012a39747328c7d04b62fe40668c6d1cba399463e809504b62fe40348257189200f40438195180e06346128dd5028a050c65683c317ad375672f809518da39747328c7d04b62fe40348257189200f404583e304ee06bc03286970d2a375465284f3195e14fc65584011ca2124c73784ad193939be2068353009a0e4c39686bd0da21cfc21f829d00b20ef45eb4e51835e1a3472885269bab0f8c3458df307f2)) (q (ReplayFast.packedGroup 6 0x2fbe0038f6a804f05e47258e7b1e4606840248f1d1e56027437087b10e123b3414c81651eda30c45f780030052009c61e8bdf1e7609325f7c1bb17dd30c60be8c2b184e078c12f824c97df3b3478e8f231c9639ec0d080491e56027479e81651eda058c0bc86e10f621c2435f80af014e1a5c31e86950d16192c618817b02fa3dcc0728bef1ee23dbc7ba848906f20f84011840503be390c006825506a609346324f7581ca18f416581229ee7301c3548c049ee318f4072815317de0b2c08d4f6f815e0284053868b07ba02245f98f6789e62fda5f7c4171e3a3cac7918ecd1c9639ec0d080a1015a010c01d8be51ece2fba618c4171e3a3cac7918ecd1c9639ec0d080af014202b4053868b185630e47b38f4118620d5c1f04f6d882e028405681eb045e16741574f6b849a09547b54f3d9d9a02840568f3c9ed73b347b4c0a1015a0a9a7b3c049013a1b8c3d087310dc21ec4384834f072a15e411781df1e2e09327b2c013045d3d8e0f481e71b713d867258f5f81ae3b9c6124f5d89e63d6e3548ca49eb306ec7abc6a918d53cae1408f2a9e731b8c3d08731069a00840248f2907293c8e78e841d083606ec6574f1d9e46105a766cecd1e3a06e463745918d1616421e6c2810606002c1e682529e3b3b3420b8f2318fa3c74796c34118593c760d886a918f13a960248ea49d9b105c1a48e79067e3b3278dcdf319453b360d68c2e9d4f3a9c64e8415194939060dd8c888d8f0864641441f9c8e0d0c62f8257187d105e0dc81ad082e30a46278f2d035a105c61480bf1c9630340318e41034201240dd8c591d9a027436f87af0e7e02bc34580ad083e17d42fd86151e4e315a20bc41f035a06ec79c841718723d1c1a18c78882f390405780ad0d16107c2fc8579035a392c0d080491e3a1b1c60480bf082e3a3673d8c0f03ca392220bc68b082e106c74646c79e3a390405780ad0d16107c2fc85790bea06b40d0804900c61b1c7ab8f591c92105c20d8f1a9eb303040618c2d0c2a30da7abc1e518553d561a18c728d8f02fc79c841f1e8e3d541a186c69eab02bc056868b0bf2106c1a18f498b1631c278ec0af0d1602b420f85f50baa06b411e8f1d1e8e02fc30786c7082231d2363ce4b083e3d4c03181ad0baa02bc34580ad0bea3c7472081a100921b1c7a44f539e8e304278ecf1d18593d26057868b015a107c2fa85fb1e8e183c7938c749e73390405780ad0d16107c2fc8579035a06e40dd81a100923bfc6178f391912018c05f8f511c9208f47a44f518d16105c20d8c831be63202720c41f0372390414282791e933d1c6374e41883e06e4627827b1e8e313220fc1b9083e2f8e5f182870512313a5f1cc5b050a322a20fcf49035a06e40dd841f18b630ec6458caf18da392c612806303420124720809d0dc21ec438486eb015e0284053868b0606079412682551c8a05a4004800109e632946f983dd193a0f8c7598bf9043239ac655441f9e9206e40dd8e4b0d16107c62c8c89184631ac1818be308321074747ce8f19452f8e63581e51c96308c03181a1015e029c024868b013a1b8437187b10f421c2439882530b56328c6f983e119360d3474c478b868630aa20fc41f1e92392c0d080af014e01243458be301ae39ec6078ee7013a16ac6f983e10dc63b0c3c58c189e9f027436f87af0da2015a7a6c6a918bd2f8e20f8f4903420124031809d0dc61e8439886df0f5e1b640d681b9015e029c3458f4d1be60f741f083e3069a3d3c1ab843704323d445f18f5317e205f476a4be380c631445f1802b02fa01da7a9c0491d313d460248f509e9f029c057868b037206b420f81a10092018c04e8f4d07c20d346f986e30f421cc47a78f5198523a646194f4f8d16029c05781b9083e06840248063013a3d341ee83e30dbe1ebc39f86a9190a14bc21e4f4d8d523d0a7a5c2d905ae36e27a4c1ad0376392c05f80b70186302461c8bdd186e08647a04e499c9208823c5c34d0f153d1e05780ad1cd31a2c734479f8f6e1e7c31c4f459be63d0e2798c829e8313cc61a4f3f8646262279ec621055d3cee12a8e429e73079462f4f37892614a428f4f3584fe303a799c04900a93cc61a08c389e5f02bc056868b082a106464d8caf0b2316442fc4f2d86863132766c68b1d993cae1448c6c9e5315e41174f278a5e110a792c5fb055d3c8e05780ad0d163c862c685f89e3f107c7204f1d8c2230ea78dcc351be630ca78cc6a918d93c5e12a82a69e2b105c04e4f118ec21c3276ec6110be53ac639883928e6b1c8439a4e818c220aba73fc28f1cd318442fa4e3d9d6202726e8c7b10dc2027260fc303013a39a40b44c01813a10f46e886de97f731741818c6e97b301040f5820e804f00940138bff17b23ad46004bbd9d9e1b6a585c30304992556234851109f10b36032824c849f38dc073819e829b0a2c15340d79c96093c0a68c111cfe2c2c6048c1f029a30441668bfb0d2e1a4c34a868b006a017c76c80a301ae066c76e8c1d184a18942fe88df03822552585cc1f059a2fec5858bbd006a38f260fc14d18220b345fd824f183e056c73f4c1f829a3a046084b0b849e05341238c10829b0b345fd814d006a035444ec15100bd05360a68bbc8f171e84372c731072905360a682cf0dca0bd412746e5859a2fec60a81530dbb1a2c346889c829b0b3c60f86e50c86) (ReplayFast.packedGroup 6 0xcdc7578f6b1d3710340248e9a9edf1a2c2fc8579081a030c03180490502027437086e30f621e843848731079a3d847b5c58b19353d860248394882f00046518ca9004e1a3420b8eb29d5f328c20680c300c6012439887a10dc6027413f82db18b1105e000843119360d4c05280ab081a030c5ed806300921a2c0d28c6b0502027436f86e10dc61ebc3d887a10e7e1c2439883950af217cc2fd843f07c60f241f283e704a232445fb82551d5d0a962bc821f8c1e17c2000c21f086e0004149828f04ea02c405484f3034e018c34584171be60f7410c83e1069a13c47a8844f00921a2c2f885790836314c638823d0549106e024841b0d861b927a8c0c1016e2fa2372c0490dc913c627981a700c601247a08c5d1dae312c05b8025083608f47a7441785260a3c13a80b1009231946398c55018208f430782a583ca1a2c2f885790a32392210fc001052a09d405880a909e61a2c10f8f3b190632141ee83e107c60d34735421f80020a4c1478275016202a427884f3034e2f6c03180490d16105c10f8df307ba0f841f1834d06ae0a942bc85f10bf63d4462b8c75192e323c11e80c1083600ac7a74f51834e018c02480c30822027436f87af0e2b1cfc21f42a5834e018c1528c5718ea325c11e80c108363a92152c1a700c6012406184111cd6314c63881e5047a392210fc0490d162ecc64f8c7318aa030c20881e5047a027472486df0dc21b8c2bc87af0f621e842f887150e121bfc2fd82a504a6087c12c85531e95000627980270d161a340008f51084e17d420f8f6c9ea31a2c76d800117e613cc0d38063085a3d8273bce6518e52fce013868d0666317a401c4270d1639da000c4f317b6009c34a868b0d1a000421385f50c2a107c6328c731ea202cc0348bf304de096c4014f5198e6036c22bc3431869107e345806d08ae0f72000c321034e2f6c031802700921a5c34a868b082e0a04000806d1be610b41ee83e1016617d42fc83e3004200541a68357016a17ec20480cd00fa033c2c6859504263d4464b8c53186631c4208823d083d3d460d380630092106c7358c4518ae30dc63a8239083d000627981a700c601243458c9f0186104404e86df0dc61ebc3d0873f0e6200042fa85f90bf615e47a8858b19293d4620880c30092110c28883988003018c2798c9f0186069c0248411013a1b8c3d087310dc21ec438486eb0dbe1ebc39f86d1004e02ac0528431192a3ca41268f5102d20384004800107260154249813f026d3ca602481df001607941ca8f2918a93d460bc86970d2a09547a88087011a00fc2004f51993e10445f980730a2610f220bc4f3082e3b5a5edcbdb1ea20a547b58c889ea3009c3468f6b1d670ccc6444bdb82ca059c03180491d662f6c21b8f6f04ea0a3c14a86c718be3d4463780b7004a096c71e80749edb0ccc6414bdb9d66018c34b86950d163db4036842d07ba0f841f1834d06ae10240378f6f04ea0a543638bdb1e753dbe3458f6d085a3b6a7b6ceb309e6009c3468ee919053dae1818c6a9ec3327c208802700921a346418c9f052a030c19b82d305b6315413f8e5783ca08fc72b809c88af115c0594eb386063c8c18184f302ca059c031802700921a2c20d8eb3082e10dc06d842718ca3d0403683dd016e009405983e300ee09d471e441789e6009c34b86950d163194036842d07ba0f841f1834d06ae102420b8e6b18cd3ace20d84f300c601243458f61086e109c6328c2b1e8201b41ee80bf004a0f8c759827504f62fbc2fa4f6189e6009c34b86950d163194036842d07ba0f841f1834d06ae102403784171e8239ae0318bdb818639aa20bc27504f602cc0678c5c804f1a2c05680af1c96009c06080b70186105c6088bdb183a08647808f609ec71a2c2fa859118e2185464b4f5997ee08646544f4597f208646554bed9e72329220bc1ad082d1b1e6448c8517da13cc3634f4198d62f9463384f3043231925f7cc5d0c2a319a20bc027017e02dc5ee80c3186e08647a081bb1871009e20b8e4b015e02b4345802717de30646f985911ec13d0e64e8c331d4e104c0be8ec89e7b3cf462f4bef835a2fba79cc6a919453cbe18185ab09e613d41288253176a1a9c18f8f629e4f32bc2798e3e97df06ec5f74f1b9dae10646364ecd9e563ce25f7c4171d9a009c78d8f231c9639ec0d0804903723cec1818281013a3c9c37087b10dd61c245f74f1b815e02b43458f431e3e326c7978f1a9e871a2c2fa85910c2a326c2088c969e4f05e40138f2303723cec14083031c9639ec0d080490d16027436f86e10f5e1ec439f87091e4e3d0c64d8caf187237cc0bd817d194630145fb85ab1c8609541284f439e761a2c1a08c331be63d0271fc68b1c7d3c9e0138ecd082e02bc056868b0bea16442fd8615193630cc7938c969e771a2c6408f4519113c8e76b8f1d89e631aa013ce4b1cf606840248f1d1e46009c6128c0f1e760a0c04e4f3998be0a0c6454027804e06e47208f431c96105c73d8f23034201240138f1d1916317c141809d015e02b4053868b1e71009e7918f1d1c9639ec0d080491e56027479d81ad004d3d5e13882a69e7b3d5c6364f3b9e463c7420b80af015a029c3458f611e733ce41f040279e3a009c7ac8c6c804f009c7258e7b1e4606840248f1d1e56027437087b10e121bac1818bef97de05a2618c3e307b9))) (q (q (ReplayFast.packedGroup 6 0x190c345868d00020eac657841b1be6326c72b85ad0486322427881a302ce30e47328c791cf23b9462c85930afe268a278ccaf176a0a0c20e806300920794278857f1baa3922121c5ad00c6069418182428b5b02dc0618f58848732bc141868b1be6326c20e806d0092027436f86e30f5e1e8436c86d10e621bfc7598eaf18f2090c6238ca9043210842d68bf6988f1a4c34a868b0d1a10dc2fe86250bbe2c62121c049013a1b8c3d087310dc21ec43848ea5072a090c005834f188e093464881eb0aea011412a82129d5f1a2c6f98caf193610741418049013a1b7c3d786d10dc61e8439886ff1d661b843d887090e7e009c1458e6b19523abc7b08579045e077c2ef82529d5f0a2c036868b069a0f840528eae9d6732bc1418c9b083a009c0248c5903ca15fc112839507320b4c002849300aa04fc09d4e57875631aa6eac23d18f1106e00083ab195e328c20d80b5017e030405b80c3187231e45fb8ca91cca322463585ab06063754145868b0d1a18844d282ab048a09a46234dd5818632a41d88c3198b232bc32486430d161a3464d8bdb8b261b1e2bf8b12883700041d58caf1946106420d8c8918d616ac3638bb59cf23162363c001075632bc635828300c60584345868d09e231e411e8dd51dc62692278c063004e0124346828d1cca0cdc61c82d30346395a20dc001075632bc20c806300920694144809d0dc21ec4375870918d616ac1818f2f04a6001c0b443ab80020eac278841b176a2f6c05b80c31cf21b1a5edc4f100020eac20d8bb50d860a0c0368f1f034e018c024868b013a1b7c37187af0f421b6439f87311d6639e46378f3b17b6321461886c68b5b096c2d64eb380023c7c03181a709e20eac20d8bb50d860a0c024809d0dc61e8439886df0f5e1cfc013868d051639ac7678c851d330b6c19b4c93866632125dac1a700c62ed41458c92976b3bb41408bb519271aa4628c33f18f930c612d84210b5b30c42d64bb58d52009c7358f1f0092027437187a10e621b7c3d7873f0d1637cc64e8bdb1955107e05282ae88370eac000841f1926106c06080b701861b1c1468eb2883700041d584f1083e324c361806d0d1602c41f08357069a09d46f98f1f034e018c024809d0dbe1b8c3d787a10da21cc474c828d176a106c2bf8c4d18a200ac12380569d33000436180491e763a646274c9380da1a2c05883e1069a09d46f98f1f034e018c0248c93013a3bb605b80c30d523d12649c6a90dc61e843988f1f0092327428b8392883f0eac0138c93083e02fc06080b701861b1c75986e59cd6399461b441f89e2000464986c305061a2c1d58df31e3e069c0318049013a1b7c37187af0f421cfc7a58bb50dfe1cc403680270d16144c5ed8eed0842107c1ee83e1069a02cc37284550bbe176c5cc4bb59902314c5da8c709e97000478f8063034e13c464986c30506012404e86e30f421bfc39886df0f5e1cfc34583ab1be6009c7358f4b1d9f1a2c6f980270d1a2f6c7674f4b9dda325a7a0c0270d1a3c661998c4e9deb0b4c19b4e6b80da39aa776c283004e01243468c57190a07942bf833705a60892767c3331901324e00083ab09e2069c03183030d52324a20fc421083d39de1ab80cf0811324e64980b701863d12649cc5b03ca0a04345806d1e3e012404e86df0dc21b8c3d787b10f421b4439f87090e62093473b8c7d1926096c1ab8bf907f20f7a73bc68b1be632740368f1f004e2f6c6558e6b884203740594bdb809201b434585170a260e4c21e834d07c60f7a278c0270d1a2f6c2788e5b18bd322e34585d90bb63aac0b289508d87025464544f197b61a2c1d58df300023c7c0d38063009231b46258c5f050e13c473b86c31d9d13c60008c6d18960a1c5ed8c5f1e460eac036868b01620a341ee83e107c60d3473584f09d9f1bfc14380270d1a0cdc169823f04453ace7a8821918e9324e0248c5b18fa324c11e8eec9d5f0abc2ce806d0d1608bc01083df07c60abc2fd843e9cef02dc0618f4097b7000478c45ad804a01e21d5c4f300023c7c0d380630756319473b8c8305220a342d68bda9cef00047ae45ad817e030473b8c34875700042798ca518ca0a0c78f81a700c601241d5809d017e030461a8c731cca16b21d5c00109e632946328283004e1a3437187a10dfe3d6c641833705a60eac73c8c549c8f0cfc6394bdb98aa31cc5dac23d1ba916b63548c828757012411f8096854b0b5462a400180c6009c024868b17b60004152806d1be610b41ee83e119360f8c635834d06ae324401583ab195208645fb80b7082e09d4147829318f2316412d81e5047a093402b8ecf0e15105e216868b083e17d21d5c0630092030c20783ab04ea0a3c149829518f23164644823d034a3d3a1d5c40f01861a2c2fa85f90bf615e421f8dd31ec10a960008bdb00c6012465184170b5a09d41478293052a31e462c8c8918d603040f2823d034a0a9464d83ab07963bd21d5c049013a1b7c3d783ab0da23bb464842a5884e1a2c20a82a51c9116b640184178002328c27a8bb517b6018c024868b1952030c2068417016209d41478293052a31e462c8c8918d608f40f281a51c9202742bc86e10dc617c43d887a10bf61c2437f8e4704a6025c12c85ad1e95105e0008ca9004e1a3420b8c6b1d5e06947594eaf8d1617e42bc80011946009c3468f6f1912) (ReplayFast.packedGroup 6 0x2400084330d860144141842b081602c4031802700921a340b3809d0dc61e8439886ff1e8207942bf8e9b044a3bd4641441b8afe311c62644178d1a3aac58a43cd84fa0a1c6264051801202c45f940098002009c00480bf018601441e6853f1d2a30ca1e6c50f1d710866212842f192d01460008009017e02dc061835100d203040f481e7060602d4013804f0d160e44028852306b609ec10c83dd186e0fe429e83c486b70a2c0594051800210ac028435197ea14fc5ee427b87221924321868b0d1a090c2c9800b0a7e30d461d8c290b561b1a005cc9f195616ac00541e9985a14fc63a41e798ce14fc61540518012030c05f80930002012434b863d0d161a3432584250836327c61b835318ce0c0c2d580070f621cbc1ca83930bb6124c58c851f0b4a14f44d28b1b194e014425a86dd1606053c24540078dd61c2439b800680170e4432486430d161a345ed8c5680130004013868b04f60a041818009078e37cc21585230016079c1a8816303d21a2c2098bf91c7d0d46036868b000210ac1f083571be632345d880270a460d341ee83e3078e143c0318c5306b617541218c71047a0794015804900ae1b4436987af0f621bec383872b0442094c12683710aa609641a8435b8d1601b421583dd1be60f1c0b086970c92190c3468e3f0b26104c7648c9700de14fc2298f430336322c49741e780160004004842b04f61a2c20e840f03ce2fe4036868b08560f841ab80270a460f74121844d0502012462b8c75191e08f401580570da21ebc37d8ef283cf01b434580010856009c29183dd089a32aa005c001004e002421585230a52149c249806d0d160f841ab834d07ba0f8c6f9827b050206940318049013a1b7c37187af0f421b6439f8731082e3234015800b1baa058c638843d1d92096c03c416380da1a2c1f0835707ba1a541458e6b0166033c0ee400b801201b4345800108560f841ab8df3004e148c1ee83e3069a149c249827b0502018c0d28049013a1b7c3d7873f0dc61e843988417191a00ac37087b10d7e1b6429481e5001a058c21e8ed48013000401380090016079c1ad4289852616420f3c0010012002c20c840d004e102c144824303cd0a260138e9503d3325c638853f068630ca005c391082a103c7538c9f0a7e200c61a828f1ea9002613d8281034a000403180270092027437087b10dd61c2439b80090016001c1ad400b80120004013800b05120d540f4835b9d2a32521aac68b17f10a2601381e683d30004013800b0a4614a413d828100c60694024809d0dc21ec438486df0f5e1cfc181850f0d1637540f282530792079c0f482890be217ec1ad84591d710a2602485791c9208f47a441e9851e002c0138e6903cf3a5464e400b885e10cc64e400984f60a0403181a50092027437187a10e621b843d887370e121bac18180010a1e009c14480071766079c293849307261c2437580630012002c1aa8169049a0c7c6de41e784f60a0403181a50092027437087b10dd61c2439b8289000e2ecc2ea86e30f421cc436f87af0e7e0c0c000850f0162109464f8f2904a6093412a81e718e6311c12c85fd072a10fc1aa8dbe83cf029405882a6800f0c0c14081a500c61a2c34684f5079a16ac1e78253103a09441f1800703c607a40f382550d4e05a40bc831f00e636e45d48bad007a023a144c0010d1616b41448ca508662fe61498f20851309ec1408063034a012404e86e30f421cc437087b10e12000401383cd19360a222d6cbf904f60a0403181a50092027437187a10dfe16b462a8c73047a3bca5fcc27b0502018c0d28049013a1b7c3d7873f0002009c3458c9105160a2465284330bea200c29185fb193e13c62948442851309ec1408063034a012404e86e30f421cc437087b10e121b7c3d7873f06060004013868b0d1a0f342788e9b05120e4c2bc83e307920f9c2498f65103a09442938255014a10cc0458bf89923000434585ad194a10cc73f45ad84f60a0403181a50092027437187a10e621b843d887090dbe1ebc39f830300020f34278802700920a241c983c90926094c29381e50866316a278c0270092324420dc425086632aa144c04907263cdc21e427b834a0004031827b051201b4345842b004e148c1ee83c71dae103c2268c66882f01241c94289804e10ac291852900da1a2c1f0834d07ba0f8c1e380491dae3a9439687310f5e1e8439f86e3087a02746338275082e3caa13dc00104f6106c144841d1e350a2620d8289034a000403180270092027436f86e30f5e1e8439f87310b5a3194278804906a63a942128e5718ce31742fe8eaf88863cdc1c94ea5804e01246484e5785160d4c02480a5084a319c1c984930a3e14a479284428b5b106c2d680009bab009c74a8c52993702c4648c52709260e4a24ec6970d2610bc29385230166127406e8bef81b2152a2d6c28900c60694024809d0dc61e84398802718ca312c278802700920d4c2bf839b1d36124c63384250a4d106e0008c6d04f70694031802700921a2c21985230a5216b414985910bea318c64885fb08361cb439887af0f421cfc3718443013a09ec5f745ad804e0eac5da85ad1d2a3246631841518c92ed613d8285189916b601381a500c6012404e86e30f421cc420d84f19d2a318a20dc0270866149c24980491e0a31921d5c43304871a2c73f40018c92)) (q (ReplayFast.packedGroup 6 0x1b7c2f987af0bf61c5213dc04900ce39f474d42758d163a3a111c343187507a67498c7c834f31ac2178c62834706940d38c8882930a2c345858d1db902d6346828d004e0cca02ac68b051e3c02028c6c306a615fc751400980da0f72002c64305be04ea000c0270002002400280b5017e030405b80c3050607a41a8828d1cca01a461b8425016500160d180050002009c287805100aa14fc74a8e8718e101560138eb880a301540d180050002009c02885230a4e00240b086970d1a09ec111828d0a76037419b80b3095a04bc0348c3319322fc40cd814902fa1f420b1c1630d85068e0d18e7900a9068e21b80050002009c028800903461b0c02a82231d2a10dc34986950c4a1924321868b18a631c42c9823d0bfa0aaa111c5230a4e1a5c3498e650443127c2a541a380aa058e013868d1dd101560028001004e002474a8c80800b000401380510a4e124c291800900c601240b1822104460d543618e79083a31bc143828304fa068c0a4809d0dbe1b8c3d787a10da21cc402a80050725088e110816307220144004800100c6012432486430d1a088c3618593083a0c041e687310f421b8c04e81a302ce07a413a853f185215fc11e89a284eb190c1c886490b261a4c34a8c570c4a15fc20b422380a2058c11082750446105400080270a46002434583d701520a546428c83089a0f721ebc0270d161a342fa860f192509d634582750bea183c62b827918e90a1e642853b190d088e11081630002009c02885270926018c0248223013a1b7c37187af0f421b443988393069a00141a986c500ae31cc11e8c548447002400081a304460a54141cc850a7e30ba111c68b1db508860b18001004e014429185290a4e124c00480630092103c11082230d8639e462f8c6f050617f422187410e861e8439087310dce0e6404e8167188d088e14982228443103c0b18001004e014429185290a4e124c00480630092088436183cd050e059c04e85ad07ad0a1e32183910c92164c20d857c8443103c024822304ea0a5462f8c4f18de079411e81e707260d341a986c51905079e345872d0e661ebc3b0873f0e02110c11085fb0af217c20b1c3910002009c02885230a4e002403180490d1a079c0b1828b050e09ec21e86c31d4e13d41418615013a17742c846158d1a068c74c8c2e8bbb0d4c24980490dc61e8475844f58d1a3a6462f443d85161a5c349868b0bea1854267854a850f079c145802700020144291816300121a342c880090092014400080270a4e124c291852903ce0a2c11186c3081e10dc03186970d261a2c346835307261cb439887af0f421cfc3718443087a0f242ee809d02ce20741ad84cf17dd088e207868b0bea17e42fd857909e9079e02880090002018c013804904861b0c20e8223050e0c0439887a10dc602740d181e704f630d461786d3851a1b9213dc53f1cca32120f3c00900a2090c361841d00c6088c143804900020c0439887a10dc602740b381a3078e09ec0f34301883a0e44013852709260124180834d06a61b1476383988d8b1a2c353c06d07c10a1e141828718950c0620e8ea48447002402882430d86107400080270a4614a4293849300c6012418083d7044615fc3418c4f0506399404e81a31851088e02480510002009c29384930a4614a4004839104861b0c18083d7083a190c324859300c6088c2be46838afe312a2bec41d1d5613d61cc8dd308850f5e20e83910d161b7c37187af0f421cfc398843d07260e641f1834d07ae3b1a180c0090722014412186c3083a190c32485930002009c29185290a4e124c031804906a60e4c39687310f5e1e8439f86e308860864111c167013a09d41438f40843317ec2ed841680a3002400086490c861a4c34a868b084a10bc21986c300a2320410c822318e2189473c85fd18a6164c11e82ab93ca177c4f44223804e02c43468009000210bc0288c81066e0b6c000842f00a200246408e651866068c34680b1004e0cdc16984330d86102c031804918a60a1c11f809d1d06088a028c009000210cc361842f084a192432186930d2a1a2c0288c85055631d43128e7918ae164c2bf823d13c617644f242ab804e02c43468009000210940288c85066e0b6c0288001084a00246428e65186e068c21986c30816018c0248c57050e15fc11f8e4903ca319a028c009000210cc361842b084a102c287806300921a4c34a868b0d1a014414182ab0c4a13d473c8c83175e31bc2d585fd1632059c180809d0dc61e843988e9b0afa3afa2d6c6e30f421cc436f87af0e7e01241a98e9b072615fc2498c4d0a3e17f427842ab8012000421580b1004e1a3427a82ab0b233a6464142ab8b2213d4004800108661b0c028828308160294058850f00c60124345868d06a616ac1558b130afa176c58c85a10b4a2c3c1178b1b0ca6077c71582531d821f0438587af0f861e8439f87a30e62110c34184b907250aae2bc8e9b0b3a1cbc15587b104aa1c241284591800210ac0588009004e1a347b6840b00c6002400084330d860144141804902ce027437187a10e621b7c3d7873f06a63a6c1c984930a3e14a42ed844289eb002400084330d860144141842b085e102c03181610092013c32486430b2613d42c88c551d8e08fc3624591800210cc321842f0c92164c00486c30162009c345868d0b562c4c2bf8f1889eb) (ReplayFast.packedGroup 6 0x79404e86e10f621bac384824d04aa096c12b8bb9178201a401e80e11cea03345dd808701c605e40b440e18002035e1a18bbe800b001406b8f5f05323d4a06bc0e100022f241da80d681c3035c00080e1076a2f3a0d0c5ab158d03860d480d7000a06ec0d083b301c1068600281bb035a06a45f180d707220684031868b0d1a3c8c18184f3195e30e465484190b56001c06387b10dc2206c04e41a99e8e00120d3c4e90a95068e3468bf7187232a40be83e71245035e00280d7190613cc72040d7800a02bc12180d7194a06ec79c40d7800a02bc12181bb01ae3cf2070c00117ae030e3548bd480f338f403c40058c92190c345868d000a030c7af81a50346320c6278c5f0d863a542d58593190215fc0b38b128187030c60a83ab0351030e1d581a280b30ef42004057990601462798c88804f000429040058d2e1a4c02c80271ebe030c02880d501c23a5402b8155000a12840ed83b30a81015e02c80271ebe01440708e950722030c02b8f3b1d2a0e447af8e7b034e09d41818e9507221a2c34684190b56206c279800718721ec4370809d018e0ecc75c41a79d2a0e4479340e1818603840bbcde31d523942070c6430c92164c06180d50d2e1a2c34680e11906313c64086c30afe16ac589816512a23aa444e819881c3190c32485930d2e1a4c18180e118aa3254652857f0d52105c65185230a4e127c0b1c4590a95038634b869301ae148c293849f0782152a06bc30301ae16ac3548c3081af13cc6574051804e01640618051000a0e84061800502aa029406b851d03b5014602c80270186102c02b8e7b02c63a542128ea100a2320c62a8c950132329404e86e30f421bfc1528ed280a3009c73d80590186058c74a8ea1084a143c205805701c2313c640809100a1038618180e100163ae2070c3030c8619242c98ea108161a2c34680e10b56001c58987b10dc202740638c290afe30ca070c40b014a190c62d8c3b03ca031c04e86e10f621bac384824d04aa39140b480e101c6301c0a882df0269058e06b842302c62fb464141638816015c2798c8918b232bc61c8ca90096031c6e8800681af0f0421a40c380021924321868b0d1a2f0c5e48bcf17ae0c0c2d585211d2a164c3638bcc800b05540024027804e090a04ccc9f018e30d2048cc85018e30ba033c001177e031c5e8405980ae39ec0008bc518ca312c025805918da1064048815500ce026404e80c31cdd026604c8c6480cf00045e2815518ca31b420c8c4b0096015c033809d1e7a030e29f8c67017a2f9405ac0331db10246632805918da1064625804b00022f1402b8e7b1856024404c809d0137031c1e08c66813331b420c8c4b00961b8c3d087311e7a3a542938c6309260d4c1e6839a812330ac6328c6d0832312c025805700ce02740638c67084a3d34635406798da1064625804b0dc61e843988f4d034e0d4c1e6839480b3090c6328c0f08663c7202bc057050209fc6274057850a317a013c0a5051e3a02000c68d004e035c72d80d7004e1a2c346806700da394c0008c0f00b200046088c0d047a1a2c0338df318320f1c02b809b0122026406b804902c6025476186bd1d39019e72580d7004e1a3477483d680b3015c048805880af035c03380b500ae009c72e40b581ae009c05f80c305ae1b4c13d405780ce01b4013868b0d1a015c0bb801f07c202c405a405780ce01643458df301ae00040248c0d1832304411e827900ae025420e857f1d19016606b8001004e0124346828d1cca0cdc1698e4b181a302411f814700b21b443d786fb1e6a3bea033c0d7004e1a3472d80671c960b5e06080bf01ae00047878c0880cf019c72580011e6a30320b1c68d004e3ba406b40679c96019a05ac68d004e0ccc06b4067816a035c19080011822306c60680670832058a033c23d0002306c03380d7004e0124346809d0dc60f5c60787a1052a1bfc7628336816b02d406bc00101ae3bfa10fc40b082a0a2464040578d1637cc0008027009210b4362801f06ae38dc60b8c111832303473d8c0f0056030411e80570da21ebc36f86fb013a3a742078579043e307213ecc7318ba16ac63e427b804e02fc0608e971ea1035e06b8e4b00023baa06bc0011dfe09ec01386970d2a1a2c18080d7051609f421e83d7086e01b41ee83e11cee0d6a06bc3010002009c345868d01ae106c0368df307c2306400f817684eb1aa413a40d784f62f8c1808001004e012434583510a4e124c20d83c700da0f741f083e3003e0d341ab8e37182e30946068ec3005610741cd872d0e5e1ccc3d787b10ec21ca435f870106e20dbc00080d70aa22eac0248e7b181e079474e8ed3001a08e416c82d708ce1b021a8c27b1c960d4213ec6970d1a09f221ec00101ae009c60e8c251cd63b9a20dc27b1c960f5e0008f5e860309ec7258300879b1a0c63643018002309406b8ee708560c021a8c001184a0c063548c22850b0a14625427b84f6000477f427d80d639640bb80e706a202ca13dc05504fa09ec121427d8002009c05f80b7018630dc5fa8e71183909ee0008433035210c4216840b06020a0402a828f079a09ec13e43cd8002392c60c427b800209ec7258c1a86a3033c06c819e860300047258c0e850f39b43684055884e015213ece4b183909ee00080d7079209ea0d4c1a91c96308a13dc06700921a2c13d809d0af2)))) (q (q (q (ReplayFast.packedGroup 6 0x16841dc848b071d01460018001178a014402ac0331ca10146002800300022f140d480d905161a547ab400b82920012001c00b00063bf2005c0030486000c06283c10015009e0f582128017000c062800b047a0c0c01380d700a21a5c34980a1014a0882028c693047a035c34b805f09ae152c28f812f012e06841a48c3a804f1a5c34a868b0d1a00d40198ea900722ff4203892d0792248a005c00500060d5421980d680070014000800b1792019c0058c8318be000c36185ab00022f2461786970d261a543458c8507860ef4643854b080231fc29883e51661002e002800100162f3c0338027001601440008bcf000a000c6528c65034a3b341458e7b00aa327c04c8413013a016402b4051809a014464a405781aa0a2c37087b10e120242005c003004e001473d800b00ae026c033809301aa3b3414586970d2601542fd80b90b56001c3d8878d0bca06842bc822f0026017c1e1854b025e147a05cc2ff1875026e04d8c2a80af001473d80030016019c02b40919e2e2c2a033c62100a9015e0028e7b004e000c00581a51d9a015c181805500ce0ed403cc68b0d1a3a9c04e804d103616ac64e406781aa0a2c37087b10e120a9c12a8b0b00b3077c2ce822e80af3b346368c670832015c1da8c6280af01341a9809d0dbe1b8c3d787a10e7e1cc402a85fb1d5d015606a828b055d002e0d28ecd00021a2c3468bd7178a10642d583031036001c3d886e10e5e0274033800b179a18840008bc5060616ac345868d1632163c10c400b88320d4c310868d0d16206c58c85db0729000e01380050516000434580550866002c2fa85f90bf615e40018bc9190630bc10f8c85012232040268353072a1cb43d7873f088610fc29883e5190e0eec63f4003800a0a2c3458027086617e42bc85f50bf6002c02a8e7b034a000c6328c9f01323254140804d081e027436f86e30f5e1e8439f873108863cdc1cc4003834a0014145868b004e10cc2fc85790bea17ec00580551cf6015c06a8059054e095405d8281060603240018079186e30cc05e835317ba0e54789872f184e1ec40f18709161501e6140825500aa002c02c828b0d1617e42bc8299018e02e47b180e106a6078c585870f0e6a0e52001c3030502095402c81a50bf6027436f86e10f5e1ec439f870904a22c2c00181e3079201e421f80e1988a09a45fa40c988661a343e781bb06b502ee02c8c2b18ce318c063804d06a60e5439687af0e7e110c21f853107ca31a41dd8c6080b310542068c9680af00045e2806717a22f34140840d009a0d4c751402780ae009c79886a9068230ea013c0050516009c06a8e80801710c414440058016001477c405183763a52005c00500021a4c34a806300162f246418c4f18de012c13c80bb037e03843618eef00a206c429f82830c4a03242fe8167050a1b7c3d7873f02aa01620b3c6c3189e19243218e950b2632042bf8167082d03860df8c4f18de00045e4805103620a0c0708c3f035300dc72840e18866149c24985230a52032420682790096078411a8e9519020d4c0f383928177002c0028efc80b3034c27881da80170164002800b01c2314419f86930d2a14fc31286430d1a313416f82d5158e0c8c05d41a3885e164a070c0051c8e00140d140c38002030a005c0050486002c0dd81a881771764564409784fa2b1a005c0050486001402c8bb5034a018c14b81e90352038404b8069019602cc2058425085e3a843c5830300160a1437087b10e1202ec0f2800718b502ee12985ab0445025e002805903d2025c0028bb50175002e0058c9683d32ed4345868d04fa313462e8bfb03d231f440d86a9064a001c63c87b10dfa3a547698c7083470cfc0d1424388ae31ca02cc68b00b202bc0568eda80b30014723800500b2090c19f853f0345090e19f80051e5902ee02581a500c61a54345868d04de08f418181e51e5a0d0c5ee825b0176285c12683cb1ccd06a600280d7834613cc1a18c38818b000406b8bc680b3001402c833f1899025e1a18c2880b300140d4804b018a090c21985230a7a09ec13a809700b10a162068eca80b300cc03480d30d2e1a5402c808a812f0794181804b176a018c31e86430d261a3412a824d0e160b7c34487a105aa1bfc04b82f7159509d6219852709262ed40d2806318ba319c064827484f710cc29384930a4614a4287804b176a1a5c34a868b0d1a09bc202827b06060a1463a8bf504b6285c1e48a12850b012c0d28063081a0a145f480c9013a1b8c3d08f091d6d0a16206804b034a018c05e83e7180109ee219852709262ed40d2806318ba2f9463380bb04eb103404e8e950dc6318c3d08f088487012c5da81a504863c7418181e509e632a420680d300c631e4064809d0dc21ec43758709049a09547568e7502f23014071816884871a5c34a826f080a3c741818f67048613cc65442438d1a0f9c509825b034713cc63c40c5800a06a45da86970d26068c121804b034a018c11e830303ca031437087b10e12093412a8274818b09ec63a8c371952031478a427b881a027406480c7185909d601980cb00d21a5c32186950c963ab40458199080203940a883bb075e397a0d1c693000a1a5c34a84050336068c121c4330443148c1108526834708f418184f3034508f63c58c5c83532ed40d2806300022f0c5e88bc5178e012c064840d0606) (ReplayFast.packedGroup 6 0x198431d864309d61ad428281cf0dd61a942a5850f0b9a10dc3858a788e23118c25983cd1b420f9429946e9862a1ba2387c6ff0a2a1d14384cdad0d551ba63878709061a1ba407886770cea198431d864314e2297c53c83250bb60c5c18c86ad13e2241c3e2810b0e8e29bc37f846314e60f5c35a85050d4a174c2e88a6d06d629d2387c709061a03c433b86750c76190c359831514e2297c1928317063227c448385cd02161a9453785050de229ca386c5db087637e2385c5db1bf11c2633b8e29061a0c6448c82e711d51c1e18c89248e03153c1d746ff88c612cc1e746fd8bb61ab237dc58305961dba378c4630de11ba618686e88df312cc28a8ef10def14d4379c3530f951bc62598ef1079e38143e346eb89d614142a246e98ce61bc433986e902222c02171c6f316020b8c37584e511351bce37886e99c4e1ba433a8b0708c619dc56280f1079e1d146d686f30deb0c9470b46f38cea145c58342e385c629dc7138117063224aa171c67705c62b12374c4b1063224ac714889b0dd22c0408b86ea8de30c5453b46eb8c8e08f4713850914ee0c7449546e9898612dc58b8675160d1b9e28086a482cf14040f4412581ce059a08fc1250022047a372c5d90d591b8e1908ef08dc30e6c3b246df86f6087a36ec5c10d491b661d986d587421e1a369c6b30d491b4613e86cd0c091b1e33a8e068d87145477883410a691b063a38771076618cc1e644ff8a2e13fa35fc3810d7b11b410c46a98702087a0b1c6b702c516ce13e82ff0b651a46236823c8d131e942df46838f4a3662324c4db03d118f61c382208c7308240a6462389621502310c3cf060e1eb46cc461b8d6e1a9230bc5570341185619083088c1f0d5414445e58a2613ea2eece05079d16fe3318d988b7b0a8430245bb86d20eca2dcc11503cd16de2ad8559004516b61678e1e8b2312fc1e783cd01e20da40cf8409037e10dc29c41d18c761a920e4c1d1039202ca2bfc10b047915f607c81868aef136c2a045719e1a36622b7c31704f915b61988786830b07140c2445d884a1174059456b822e08f22a4c46509f9150e008820e8a7f0024353835703b90e4e2ae81a0850f14140cf402b80560e4c1438f328a7b06cc0b9453b8ba6101a292c0a50146103c2ae85f48a4313a427ac5490d3a150a278ce270421108e2e1842289af133c2a040978aca025a256c5090d490d7e1b0835f0c9d0a060328281183d12862818400893f0484284819a893b119427b442f885e0ea2248c1b9016501de01283eb1e662ef403b448f837604d2246c5c50445122e008805e8913188c30d86a48907141c352448186160cca23fce27042910d60de843488fb17dc2fa84678aba088a22bc4c908da38c2112c34f0449110e2f480b2887f039409e409b8372026a21ec433081d0b7616e864e886b0a546f044238aae088a20ec5c10445106e212852488330fac03b44178c3a185c352441586a213da209cde70425103e14a85f6881b1b5403a43fd83721d421f3c39105110f866f5839687bf03441fe808a87bb171c137415b852a0cd2069c0d302b63a221edc1370cfa0b7a029c10d1b9d01260248052872f194c2b7416980c605a21cac04d072d0e4e026839480eb018403a4225809a0e4a025c04b044901de03080768593195c16443d98caa120a1ebc65509010f3e32a847e879b195423e43cb8632240a1ddc3171b350ed632985708767194c2b543af8ca615b21d5c7a90efd0e863d4877285071edc141439b8f6e1bc21ccc7a10dd10e46393872486e31c9c38f436f8e4e1c6a1adc7270e250d5639386f486a71db43b543518eda1d7219bc76d0ea50c1e3b6874c86071db439e43018eda1bca17fc7970f110b663cb878085af1e5c39d42d18f2e1dd213dc7c304f50b3e3e1878285971f0c3bd42a58ec21be2006c7b100190a5e3d886f685131efc34842858f7a1a42141c7b50d2109f63dd869084f71e7431c400d8d7e00320e6c509039909e62848e1284eb19d4717425380da0f62047c069011d022e034808a84a301b41ed424d80da0f7a121c68b0b7108f632e848a84471a2c2de408980d20222043c069010d0236034808c8443196c2bb421f8cba124210cc65d091907a632e848883cf197424741df8d1616ea0d4c68b0b7d068634585b682ef197c16841758d1a0c1a0b8c06b1b5505be035817082cf01ac0b7415580d605d202bc3c700ad053632f82ca800300045eb414980022f4a070c00117a1035e0008bce819300045e640c780022f1a062c0011789030e0008bc2817700045df40b980022ee204ec0011791026e14a8ee0813306b40a78750812f158c01140938d721a92048c7970e2101e62e9826c80cf174c2004059847608fc66a4057859e000a02ac0371be9014601a889c800f113c20040058002096c5e240039c96000c77c8003000a05247af4003800e000c00081771791002e149800a800f000c0bb8006801716341194007800e000419f8bc6800f000c002869500163b3402880070352015c02a827080af03640a6400786060a2c0d28e7b00021a2c3468bcf17ae106406185ab036214fc40e8007093a1ec45e686e10f1a0d4c03c800117a202f45dc868b0d1a2f5c2d5881d0832036414586970c7a192c15382af04aa17ec12885e50e1a15e43b0822f0e72004c01083cf07c60f940448bcb032a)) (q (ReplayFast.packedGroup 6 0x24ba140c68d142506960d282808b0319a42c0470f8cd61c3a5fbc3131c592fd62e3826c902b176440a495185f2254244ec65d11390ffe06883fe847300a411c4419817a106227fc46909fd01de05e80768c9314043244bab836e2eaa562c50b158909fe0d6827e97e706f40ad41738d1a055400f868b02e602bc35381b50005185e2e1861681df06dc07744d18d6a13425f8c1b702e12fb62e685c10b962fc40528bec97e317042e5800897df0d5c0f34bed811600541264be98d461a6c2bb4be5885600225f1c43b0a652f7618a827c97b71d5427e4bd783f20eba26ec4dd1c0d2f5633586aa97a7202c04c4bd1899207a25e7c6531c3d2f362ec8600979707dc3804bc9851608ca5e3c01d002208525e2c1eb04612f0e09d843f02bd2f06068808c977f10cc5dec1bd0a45012e0f2804a8e0f0c343834bbb86d61cc25dcc31d063e280a5dac5010479201606e80d909e9035606a82ae80932d941b58b3c804b009402444a5894a20125d9c3b517631fac3004baf806a03940a8811c975b290c1b58a2a8d93193c1ac80b78ac2008a03ac6630d921aaa024c0b700ea0122077c0ef1c6902fe0a380bf00912eae2158522975317142b183d50341035e28286b701ad17ce0dc83348be317c405885f28df7153c38085db0df52c66145822e962f12dc25d84bd16ad2c5622f83c49627141c0f34b0f831a0222390c46507990b36390853880cb0b3478880649617142434845818bb61602583c5db064a1ce206bc5cd0d49015e02b80d69607153c1d94ac98a0e1a42563c6630d552b162e98085081129ce5398cb9196205f465b4a7394e632d40bf8cbc94e706040bd8cb2869f118c1e6402b869e00aa538c6690e1529be384876294db005400d802114bf369410c4a1783de08b2509c0871b82022a4f4c0cd031a021a4d2c3650c9d09fe0a78136809709fc025495185ea0bbc4c34937899e112c2a0492f83360a1c0738e34925b09f417f85ae8eb70bfc3ad492b84520b7a426c92b125a213407b8936925b03cc07c88b29257221448780f5151d249611780190165240e3328d98913b11b444dc67d0c9d20e62708e30903715441d948198a0a151a40ac513102a18cc31785af1c9a1aaa40ac5130562200a409c5570485202e33e84ae8db317642a886d90b5d202608281769007144c27b47f38ba60214137446780da119a3b5c2990c011d4e3b587528fd70e843c947e980d2174410482708fcb16ac6b147e386d637b23f0c54f0ca636e23e8c4ed1c0d1f3e39085348f87135436347c189ce381a268c4d10d8d1efe6d686ac8f7b18cc0bb80f107ad1eee18383cc8f6f142c20247b5844606a42e085f68f63138c11e47af8baa1ab23d4c501098e1a423d0cd0502fa33720c3c28906aa061a3c1c78303ea07ec3fe47838fe207dc40647818aa20eba3bdc24b0f061dec0be817f1a111dee3c1806919c205ec676477589821d3623283ce893f01a400b800f00d6127c0cb432d80d201ac6718d2504b6349a0abc7810eea055c3a68017014e04d409e80a9065a1e843bd45858b0a193a3d0c7a10fda1ea43f6831305761ebc1b8816506091ebe18982888f5301a403586550cae2fac6098831102205fc0888c028f4302ac05480a7013e01b426c86c70d361ad4359852303b211f40ef87a102ca1f943f587e90a2617646c847a180da01ac6948d2d1a5e34c46918d330a5a16ac41c477b802e029c09a813d013e205c26c86c70d6a07643bd479d84fa1b342ff47978b9a09ba3c6c79504f91e2e26c86c68f1309f416883b28f0701a40358ce71a420604681478186461d323bfce210d591dee03587e1102a05940e28d228eeb0bac17b87f28ee7144c27c476d9a5e34fc0be8cfc82af005c053813502ae38a43b5c2eb05e220220abc017014e04d40ab813d00d201ac3b58099033a1a74363881705ce20023b5c017014e04d40ab813d00d201ac0cb819b02121a743638753902e0b84408474d802e029c09a813d00d201ac3a987e302ae1dac04c874d103e1b1c34e819a8ed7204c71382e11015055e034806b02a6055c0cb47618d9a09f23aec4650bbb17743dc47498e920f322b8c6510ae11d4e0bc8813002e029c09a813d01520cb4055809f0e9a207c33a84d91c0e1ad40ec88190a46071419285131a811d3617588128e8b0a2c3654743807e022a3a0c5df05061f1439c473f9b4212e428882e58eae1d9429a406580ca09dc1724239847207840ff473d821a05da39dc73b0a5614c46a4473b9b2a14bc6a347398cd21ab239bc01f0e22369408e44ab9ce61e8a1b0c47309560d843274735873a008a2b5c505098e11b42b547318aa20e5a396c0b30e5701ac18547298d9a1eaa393c7a709f11c96020812080eb2ef403a472186a60a1238fcdf31b921c6e2e2824287ff0ffc04585cd08bd1c56022802283c7078c12f82cc8e23157c386c67b0c9d1bae05280a30be91ba60d980eb02791a16190817485630d443e5875b05fe17642d7862d0d550aa615880a3055118ee2858085033d0b8e18686730dd20b8c71386770cea198431d86430c8e0c5c18c831513e2241c5388a5f064a1bac53985151de21f143e587470eae0d4c38687110d4a1a1411e8a6f0e270d1c37c47118a12142c537871114d91c362e685d314f21c3453646eb8dd2389c18a8319120e0c5c4f8867305c6) (ReplayFast.packedGroup 6 0x2abc54d8679191e2fea509ca811cae37222f1c3a10e01103622c852087b309f43dc82d10d760b2431a83ae83fb0c7471b41e387b21dda05ec31506d61954031827d1426178c16882d717760fc41f681fd03c602f42064e8f8a2a1aaa618c6a30d3630c2746c2ef116d3a2617788b28e9319543a44e878b4a16747324e8385da25a2311c4530c453a062d28abe9cff114c2a04e7d8d0a1ab273dc3190caa018c2ce85df0b4a2aea6f0c6550632378473d85df154d378618c8de09cf7114c2a08e7789622fea71bc0731c6d39c6168881a9cdf195c736c31b1cb139ae01e808e8fc70c6c0fd87e28adf395c17f856e921324244878e69862e399e1b58655050a1ee4509830307420fc412f8bba9c6f19541b58e36934b0d8c4d24e659cae295a72fcb3d1cbb09f417f8e56986311646184e45814a391272dc4b5097e2db272cc1fb101d38be01080151c5d390605880a51c81395e2a985df0b5d394e2a887889c970dac1d94e4987420eca723c3a1177538fe4ff831f1c7d391635980b11c830a9c6e84e3f8caa27fc5588a8506d638f60398e37850a0c0c1f84e2f86ca0d5c10782209c5b00f40444e1d8b3a2a42709c2e115d5380e4058e0098bf317c1788c049c031cfc6fcc33502e937d66318916830b0d541c881c506320c2c0ba8161064206141a5806f053209ba6f1c0d10111378625f865517f50f6618383d88d131b043444dd585da26d26e9c2f712ed3746210842d0c4937262ca8a829a932e2c2598b769a53145470e86fe98571a343884c0585da27621fdc98705ce29aa0c3c5a1030e0fec1388bc71b550e6e1cd81d582de0c2a0c3c18708a61adc2a38541180a0c2c69784e903a930160d581af061124361958174830f061c39fc175073706d4185418786161a3436983c702c234a40b7801f0d4e05d40588321066a04c40c38c050e7e0e6c5ab8b430a2e3af21cdc65705e230ac5a64187803a0f1c486839b042a09c403782f1030e252a1cdc3c7121a007418a8dc905320854138806f07360bc4631c2ed11e1243632a8c63121a2ab454c83190cc63522631c65517fa37446318c909ba3315c3318dcf8a263afa1cdc1c5030a0e6c1a54c5798ae245a6e4cbc704d936ae1858175125b06d40b744898d1a1222414c1f3101d0e6e1cd872289130fdc244826e901f15443f3cdeb075d15f614a862480c71544496406180c6018440787e71052300c2be4d2f814234ba1f9c50707e610840f4846f0d4d366e34686a49b2b0dec5624b1b963605944ab43bf877e2b126c9c06d1b4a07a411e83570206008a243c06d06ae121c011816d0339364628b84f69ac719ac6a4c5171d7d351e353842108112fbe036802302362fba6a2c507002a0e2404186a708921022699c0af066934c62ec851700e9300e18a8c029a5f05bc052801f0d4d34b61788ba09a53004400a8d2782de02bc35345b98a0e0e242dc4d258ca2194c55a4d238a0e0dec71881e709c6046a690c01f002a0482659c2f712f131366598c4c9a3318dc27e4d0f86fa2b12686c1cf1a130bbc4704d038cb21ad43524ced8eaa0c5470f4cd599aa14d2670c473004533760b0854899ab06fc65ec0f10c7532e65608815155932de21b8ac4996b19b419286ac98cb31945624c5b8cb602142858c5a8b23142c3d287ad0e8e0d4c2c84cb388ca142c63387590eae38143b285909963073c657c2f91111241e18a8906995719e42574ca98cea12ba653c2370b0532961eb8ca3860e1dda646c465097e319c646875892230c644884c9f862a324264ec2ed13d9326e0b08c62993306cc075816e992f0c945334c959b42380c37f4c938a221f3a648c319122d323e25884ae991b381416283ce8b6718cc2d94c8b82c20c22644c315190f195c6404c85838a0622641c54f0f1132066dd8c6698ff1e1463ec7910bfd31e633485db0d5508d63808601046a160a638cc7116cd31d62cf8ab698e719d426a84ae81bb03741574c718bb62d82637c2ed05c22662636c5d90bbe2d8a635c5d90bbe2ae2634c2ed13c1319e23288029217119440184bf121511d623a864e98cb0ee42a04c6188ca31842a44c6392161522630ce0307992dbe28b8b6e98bf25f417b8aac9217198c4854c5d8a262e6a62dc41708113166227840895b70b8456d4c578a2631560e287ce98a70bb417889ea98a30bdc4bf4c4f85ee239a485ce011b311b4e32c86d28e7f242c5468a971516071439f4c4d85ee25f2377c0150429151e35b85468afb15f437787550a91312e17689de988f0bb44ee4bf997f22afa622c31507cf0f9c1a54c3f85da26fa61dc44f158930e62ec8074986f0c8c5884c35860e1eb42df4c33875a1022618c4e70a8130be2cf8abe985b17643674c2b8a2a30a63358ebe984f0b845784c2585c22bea48ac3191229308e7788a9e983f0bac531438b8716307610582209837194432a8a9698330bdc4c24c178b322ada609c5db0e7130461788b9a981f176c03a456d8ada240a606c9bb05e62d7a36ac6d5075d302617689ba980f0c644874c05862a0c644854c038632244a600c2eb14cd22be25c88ae830707140c14a138aa216ca0c3c655063a03e40c3473b8962284c29585310e7611ec6874a139426364c2968d4497fb12fc2598aa297f70a0c344490786320c344834bf985ee260a509c47b1a3214b4686492f8a0a))) (q (q (ReplayFast.packedGroup 6 0x30c605e8c3098d307e44b54c6583ce062c0fe4c5b8c6e200a626c4891b290e6e238839b1819311e28385cb0cba1adc6cd4c458b960e1c62d4c3b8452164a243c4871b2530c61bd85070ca239dc0f44c0d88de11c4693830896db145c5b643f98b960d5c1fc86a704e202bc5e381d4980b141c2e5838707ea38bc20486a7014a02bc043801103a92fb635d83a105922fb41cb45ad8b2a16b45414bfd8cf2193a5f6c36901e2079a56dc32902e92a0e72b8b96830f38ac071c1610c29003656d85cb001a038c5498bed0cb21acc0b481871c8a1a9c1b1836515052fb600680e317da2da25fcc5c91c5d2fb6071800d05e22a4a56dc00d01c609341b2836315260bc45b48a8390322b6a507c5df1cae393439c40e38b4a038a49ac5170fc5206632c868d0cee193a30ec3eb19e9038e40c8a0f0b92038a1fac5c90cb60fd430e8d9a909b144c3f14819909a003440c83151506195c1e380630bbe24d2541c2f11031283e0068a0f10311d9e3b385be941f0f1c1788b570a261f8c49ac59d16c9242e05880af1bf121360068c0d1033003454b800d196515b62b68e568fc7395c726874a8f772e6c6d08b8689af1eec3bb43998a0a075205ec319062e23ca006c00d073230c4006869b0b96002421086a30732151c2e6824d002a172400f80af17da0f1c05e84d703aa15042588d2d0caa073c090819d02c231842a4836b06a2288c18d828489af2afc71f84d6817b02f400686a317da172c1cc80090842151c1268015003e02bc1e381d5039e04840ce81610caa33b42a440bd878e00342e685cb0012093405885c90d3e0d8c057822d01791bb618d81fb1bd90e662d28398817b02f44fe8aaf1cd22a0a1ccc00d0b9617242e683c7073200342e685cb0012093405880af0d3e0d8c426822d985637e2017c22d0b2500362d2800d005e1bb402686b70fc62afc4ab8d0d10311f8e02686b705e2135e4898cb110310e661cc84d7171a291c3f18b3089af195426b8a5b06363202484cc5317f11bb601783c7073230446448399957e242c55442d785e22ac20b4c68d1b8103ee2898d5a817b177c3348bfd0f8a39f2017c5a5017a00bc071c65b0d6e366c2828503180d00be05e804d001a00bc07d80e2809b108402640fb8d6e05a428180fa82d31adc1e380091ba20a6435b82f10caa05a440c81bf02ea0c846224169926a2414734894e81c700bc05e86b701c6140c22980fb8a8e3904353853f002a27a418540e3805e02f400683c7001209340528421003e005404580e314062ad47348a8881c71adc07185051032073c2a081210962326c0ce40e3921223ca017c0bd0d6e00bc60283c7001202c405783150caa283c142402f817a1adc0068c050d6e0f1c004824d015e108400f81d50a0a1504258802f156a2a2423282d6805f119417e85bf0f4a1d1c3ab83cf079a13dc2a480e3005e146c0b486ed07320be407d4c058a06114c6328186941f0d442a4816103f921361e3884d0caa30146448a0f172d30161e382f110992ff63ab8cdc941f0c5472e484d8caa15bc633851312160d4455d87cb0e9515be4fc856f154d02f62d080bc8e97177c33486aa8c4711943a4441186d61b0216bc36b1ce21d2c1e640bd817a0f1c20882d685830b046dc44d78caa319c6468dba8823195418a82b886db058418542d78caa0b5c5018aad062e320216bc655121627e418b82b99c3e1d5466e42b7862e0a120fec481061102f600681fd017a0bc460283c7030e021413881f318d20ae463340bd84aa0bf41e382f119122e4405e8b3483fb0f1c0fe8187056e021455a8aad04e2319c0f982b98eb20e84398836918750ade1e38187010a31320fecdf3078e002412680b106c60adc55a8a89155a11940fe84b11c062ff215bc90b154a29fc23281fd096212d47018a9883fb0dac1e6874b05a20b5c5dd83f103e601860378270801b1684006404d88a60022006c179109a300c1e38061191e1a3426b81fd1c8a1a9c0048021003e005410b8123089e3914353835706c60d3407c8df3078e188c6238a0f0caa07ec3dc8d151a26344468b86bb1c0a1044026836d059218dc15c82b7079e003424a872f0449283e07c8a47192a0b8451e8a0f09aa202a311ce451cf600220fec0f90caa0f1c1788a5b174207f423287b919022cfc7028b9b079e1adc281862289af05e46018655078e38fc2328e1f0eaa319c27b8aa90a2e1adc281845309ae2a7a647c179030e301a426c179191e061c426831d0caa0f1c71b8e591c5e1a9c7228e410b2a1adc70f8755059e395c6338b969cb338dc0bc8c8f030e213418e80f91cb21adc28184530a821d7625886550eb939ee28186d29cb30c7432a8e7b1c3e0b3c72c83c71d0d39ee1e385a50caa32045c84e3785e22132509c30b121a05ba426c1791426323c0c38655078e0c643dc8e1f1c0a1d541678e37109a0f1c73d4e37878e38bc3538e450b2a395c55d4de1815e07526e4c5031cfd337666e830a94270f1c5098c8f0b3a195418c8e1f059e1d540318e5718ce2a9c28186b71bc1323e0bc8c0780120934057801f03a9284e32a83c714260c643dc8e1f1c0a1d542d0884d82f2119463384f7154a145c28184530d6e2a6c2a084b109a621341e74a1382f2284c2d08c06942709341b186551be60f1c70f82cf1426168432a8e1f059e11946df8e570a2e) (ReplayFast.packedGroup 6 0x11ae1e384610cae0c5467642ad85e237cc32b83c7148e2e6c18d82ad082b020420a8b70855b01341788b9b08de11b43538b71016202942168517148e2e64156829f1b02176c205c59f172501c6038838705030d5c12640719be60f1c244828100120934205842106c601c21f7ce1f0cd2176c28a870880e3195c31a83151c3e36b43aa8da100e2165c0408b7f034b144c63c4071850a0c0c70f875514b6210459f843b0a26200c2f283ef1ae618bc235807100e6069475f46358cae29645d3831b010233b42348b8485030a04244461f88da0202140c507050207a425886350636187a31ac4e114b5187e32b8e1f0eaa0f1c28988030f9e18bc30ec3411d7d0a0628385cf1be6197403683c708c2191c326846f04421a9c0528421085a102401e80871b4a0a040f5830b02ea164c0b08191064213f410f83510d0e1f2c5d38c13174512262d18b9a882b11a41fcc2850a2e105207dc1fb087603ea116c03b010d0136006804d005e0fe4740802f045a0fe4554824d06ae0d941b1800d0ca20f1c3318489180614240f3810b195d1226289868d1c3e3afc3aa8c971b42227454f43f9845a00bc00682f10b4a195c1268365078e0c5470f87550f760fd4612439b94b62e8459f81fb0dda144c30e8d5a845b00bc00683c70a0e08b42d0861f157e2aa4692863513fe18dc1cd83f9091118de2e5800d0a0e00bc4ff865d189918d618b8e1f0eaa368422b8a9e8c3f0034017822d18a515be085821e8adb36b4371448983ce284c60044878b9a366a1fac68d113908b632e85cb0a0e08b2017c5a5005d08b63598d9a83fb07ec0fc89668103132c654402f801a00bc026c5010d6e01342a3854109be311c004824d016202bc010801f002a0d8c1ab8c6517dd00be040824d06ca0d8c0108009085a02c42b68df3001a19741e381fd155a144c3f18abb185600bc5358679154636841a887cb0d0a385a0fec081049a0d5c1b1801500420024006822d07ea14240f385a10b9a02bc058821504e206440fe44498c6a0b22116c0810ada00341fa824d06c60d5c28481e702162fe400480b106ca10b405780a51be619741e384490a120054045865d03b6066c0b0822d0cae0c5470f875504fa0bfc3dc85511cbe39940fd8bed0c6e36c2224c65700422cdc5288b91109a0c6c2898c2b005e36fc33c846916f90fd60408c0682370c6c48240818ada046c556800d0a0e172c32e80811b360fd430f87f287eb172c283865d0912144c648891707360fe40e281e903ce102425880f100de14d43708188810315b408d8aad0a2600341e38a03062e1f8c55d8449010211844018351050a1654692408194060c5c55685130cba1a341fa8d2505061f1437a8a6b12160202224c00d14060c5c2898df3078e30146928c570506387c25887c50eaa1bd46d084f714d62a8c230880a8237003408d856f090e11bc35384491b29121e08d856f010a172c32b856d090e113c562836904e207cc39882d117b9121e346800d188a02142e58d450a0e19741e38b910a2612241388ac5090e379c18581750cc2058419086af0f4f1e9c2f2456f8236003432b856d062a15bc23083c706da2f6c70f456f862a195c28383c7183e0fd42b7855105061ee470f87c50eaa384c62d8bed03f62844613c5130de915be5c88af10a2619b465843f587ea15ba60fc3150cae141c32e868d078e0204227856f121621342a887b904fa387c17f87551cca0c2c0fd81611a322fb2426cb91109a2e7a485c67b0ac2193a2b7c5070b960e1c647411b801a141c2b683c7023615bc1cd83f903ce284c18a86571c3e1d5470986158a26200c2f2862f0b77058430a8ebe8adf0e6c18a86570f720e8414187650aa215bc2dd85070b9607a40f38e131216102401d8e43010e028c69783350611242e25884370a2614ca2b7c3150cae1ee41d085510b76141c50981e6863b00ec0678086823715b4006856f07360fe428381e71426309c28383f903ce284c0f484b10b9635141e3859512161a9c00f811b099a195c60687e312a62e5c18e8c54981b145c2898b7487f30e1c1fc456f801a195c2b68df3078e301418a8b91129e144c0e282831c3e1f3c3e2875509621bd44018da115e211844058b7c8adb0bc42b7824d06ae0d8c00a801f0042002405780b1001a19741e38de10a12364c0f384b1021615b411682f9110d15be0068c1f003a008435380af089215bc6ca81d48adf307c01086a7089200341788c470b9630341bd83c700421a9c21680af0162141c3288df308123164644846119ba15bc64d8ced9b76200a66ecc3b1bf131661e3856d141e12c4190821f03220c2261dc64d0c8e30ea60fc00d0a0e172c66e8d45183e02142438c58983f003403685cb19ba35146d2850705e2307c2b483f903ce284c48586a7003e348a60fc5cb0a0e01b46a28da519da0fe40f38a13183d33b62e5850700da35146d28651078e0e1c2ca81e9096216fc3d283310f0a33b267ac2f712f533b63dc8e571221284e50980e7061533760068081181932c61928ebe99370c5c4fe4c95862e27e2647c4091913079c618c1910615020628385cb00da113c185816d186236940408389081130c6283806d0b72008c1ab84090322079a606c00d05e23224618846f181a1a9c646c0b11a6530c6618800c97f719445fd4c89801a0bc461884711425)) (q (ReplayFast.packedGroup 6 0x18743e74cdd99120f3a65ccdad091132c618b84fe9953369c0384c978eaa13e2648c1c70f9d323e18b8dbe991303c47134c4d857a3132643c51518f1320637a8af918f22bca632cb1d03862d5262dcb33172a0f2472b4c4d8b460032481c78f1b5a1ca634286b08c6b0df4200442b85061f143554251885609422d9c6350e52240a006c04d0b6631340068a89155a306c501831704fa1b342d08ac10876368a626c00d0b66013460d8c4d18aa144c2d0857313e6176470f8dad158d27ce30a89f298ab2a4c2898c01097e3af41a087ce989b32545548a7f050a387c1a88dad059e070c2d08aaa8b67003417885b2950710ec62645b3862a16cc62d865715060fc6142835118aa0fc42cc8b3c9507387c1678b35079216645414c5b8cae0a141a88b9b18b30db43b94c558792319a2d9c04d18a90fc6342874087db0f241f683f10a56097c2d984f698af119427c4c558cae2d5c5b48a35164a0c6c0384c5388ca36c2626c5d90bfd1dce2328772988f0c5418b8a02988b0bac17b8972985b37cc2574bab853a0992006c3f50d720df4006442585da21a2006c30b0a16173c026816b001a148c5d584250801003628585cf0cb61a34006841708011d0e0068006809b0e0402641cd8a12042c0e687430339309654c8a7f15522ab464a84690a2e19446df49f3862e27ca611c31713ed301628484b1043e042c6028aad154612ec4464c07822e389a026c5a30a1216b40264c01862e27fa2b9ca87157a30c4038c3c900e1024e18b895a809b16842b981170216024c0268685180130164408883097a2a62600cc07180219444408c249803301460086510b7e1e943d182831b5a308c6168c31862e2802440c4c5097222022b9c509043e1b8c0f384610962024c2d0804d0cb61a3435c86a5183e05842b94c2594fe2aa464a84ff1555307e5e88309035e0662600cac1157e185454445738ae605dc6008c07957e2a241e48cb8812716840494c0595322aa45568d311555300632885bf0f4a1d5c141831713fe36c44f94bf980d60c2224fc09f014e076c24f4bef82da0c2a5f6cbed1b1614c46a04bed8a5a14ac69e4bdd9a7e36242978d8c97b701ac034819c97ab076c0cd44fd9c3e1d544aa84fd11820f244514bd18332067406681da96770bc456fc2e105da266a49acd47080d21361908e7290831764563461587922052205c509081516b62368bd0809b0e0402644898bbe1a1439c404d85e2122402683150b5a144c32b8e1f050a36b43aa83530c2a2104038874b0792213446cc5d90d561ac43178321191613e2426cb410b2e2cea420c657050a0d4c70f87551b5a144c284884118f2213421d8e0d0a6612c40a5821f021623842cb88d8909b2cfc2cb8b38908314245d38637170a1eee4aa80e31de1185628485cf1bf6101c21b8533096230c410f45ad8a26195c284868d0b2a16b430a83151c3e36b43dd80710e960f2459e47bb8cae387c3aa8513174619a475f8321061205844aa8b871bd23422371c5090216138c10f45c987921f8a2d6c5c90da512261c086e305e216b402685090f76210418d8a491496287c31b83c90911210632b85091082176413e8e1f05fe36b43aa81c3166a18dc593851717a9070e2ec83c9038616bc1908633061205846d8484196662e741e486371c3e2dcc3aa856e8f77195c18a8dfb086e1eec2ec879c8f7714245ce86370b2e2dcc5ca85171c421d2a27fc3c904fa387c17f8dad09fd1c2623081e88dc70bc45cd8381148e0c6c32b85090c6e2dc4370c66b0a2e1b263428ebe8c6f11b426581e88c6b176c2ff45ad809a185434685090b921b4c31a85ad05e2292a2d6c68d0b921b4c2d683c905e22cd22d6c31b0d1a1724369865705e216b231ac68d0a1217243698c108c2b142432d868d082e37ea026c04d08562eac2918555837a0c22026c2bd00990fd632d85cf02d1024e32d868d0b9e142c049404d809a0f1c32b831500e3387c3aa8614809b01c402683f4891328dc2348517056213da1facdf30a12195c34683c707ea292418a8555049a008400a836306ca364c13e8e1f0912132c17f8dad0eaa206420a45558cb6173c35286b90c3e165c51b8935148910560e1832119161052244c2e109110fd61e3855507e915be2348d908aab0c6c32b827d1c3e36b417f83c709ff05d419081c28913195c13e82ff0cb61a341e386b90d4a173c126836305e22a0c6158aea87eb0c6c32b8e1f0eaa09f417f865b1cae2e542aa83f505c22ba21fac68d0cf60fd43278b7308c23642235c5d90cd61ab220ac32509fe2b7a205c4e50add070e2ec85af0c5a1ab2038c315078e01c40e1840b190e195c5188b5b063607ec1e387b91c3e144c1d0875509ee18cc1d7440b83862e341788b9b148e07ec18d86570f720e84380840a873712cc69442ad8bb6180210bc43b0da1070e026807103860bc432b83c7062a085c18a86571c3e36b46408b690b2e0ab215cc29f0c010ab60d28b60842f32045b341c38cae0f1c5a98a4706360ae207dc68d0d91020628a81c280e301341e38df305e201c41568009049a02942108021002a0d8c10b808b082a0e6c04083150cae18d4676846916f228f407d8b2a882b195c5238b9b06361052156c37b0a0e01341788071055a11ac0f380f1078e20e432b8a5b17420c6c0fd87b91c3e1aec3aa8c5b0591) (ReplayFast.packedGroup 6 0x15b631784f8842f194c2898217080627fc51e8315093f19ac364440391b20c544f942178ca60a7c18b840305061f1410b8d5b1655100e46c831b13e50e4632980e31c2a03ec13c85130806180c24f8a2310ee10ec1b581c709820e446ee449f8a26176440a89030792180415089608807194c18b88d905061ee43918e051a5e071c45488b708ca0dac64483d681f7385407185131a8a100c5118a3d10ee10ec07d8d728807144c2ec8815079221b450e81c7097619ac53742cd88760b321c8ce0f0e410cee2608c6081f712ec29981610ec615b418440e3801a1a342858d270c4e03ec0718a4f0a260c5c19d8ab30cae0adc1a882ef11aa37a41858d1116b90cee70a827911aa2d740e386551799038e07d800d0c4e0cec1c88de9080627ec5268a2d062a17640714403862e100c5588b5b0cae127a201c317053e17640718a8f0cae1e321c8c33b01f600341c88ab10cae0c545144391801a03ec19d86270bb20e444fd831501c6115c5164391801a176418b80e308ae3a24547433b81f6003428586271c2a09e408a86550676293446985130b290cee70a85130bb2038c18b877510e5038e32a80e2822b28b44598b5b053e0e4207dc68d0a16349c31386530676100c07d8de9022a2af452c8b670636127a08acde90ca604540818a0118b30c5424fce1f0eaa316208ac653152a39b451940fb8806142c3468d270c4e0cec289865301f62af452c88df0636071c3e784c108ae2d9a07dc50b0d1a349c313833b0806127c289865301f6040c43c8a01038e130468c41038ca60adc1a88c5881f71a342858d2701f6115c51940fb8a26194c33a868d0a16349c32c8317050609f43e282d10e9634c423684cb0c6e1a44081811506d21cc407d81fb157134c654a82ef1171100e285868d1a4e189c19d85131c2a09e420188790eea28ca5e6c4c10f9d100e346850b1a4e189c13c8e150676194c15b835118b222e417a89c08677194c3138403179a0cec4ff83151c3e1d5422b8c3f98b228c219dcbcd0a26100c31385d911b20cec61f48d98ca60a0c70f87c50eaa236261fc31508ae27d25e6c4030ca6189c18b82831c3e1f143aa88d9145237a462c8c3f152528a670f87550c4e115c62c8e8d1525236628988d88f370c5c36ac65305061e4414f8bcc8807142c3138e1504f2144c20186030daa21dc3bac1c7098214d43b287298e8e1d5c3ba877301e2058460f46d58c4e09e428984030c06194c2ec80e30677240c300833b0d621f143ab8c588c0728c42ec89031c36258a201ce150ca6142c18b82831c3e1c8c3aa8d2f038e316445b8815191e0eea1c8c1c70bb2180418b83910f35038e28982831c3e1f143aa86b101c61dca12cc5510c02096413086d50b610eee1e3829f062e194c144835b04ce01bc1dd827d05a21cc42d583690806180a313c30b02c21a342858d27001a1ca4289862716f619ac6c589548c4f0c2c0b08513145234c4313862b09f2362e1a887cb0d0a1aba394c30b02c21a342858d270ca6362c70a87290a2636341a8828518630c546184d8d92aa1dcc27c8b4b08c234b2394ce150ca636342898d73147a27dc2ec83151c421ca26c6c6530a160c5c28982831c3e1f143aa89550ee613e4230862f1a5a1aac2ec8b489b170c2c0b0868d0a16349c6a38513145228fc43c8955038e12ec1724a298a2635cc51e85d90e521f143ab877309f228a423088389ae725541a887cb1ab71a147784a6f94de14d26a3c6531a8b0c2c0b08d309a6715b40ba4391872234ba698c3171c3e1d5428984f90c5e1b22697c29f0d0a0d2a696c10b09ca08f2694c2ef05c20bb442a4d278b961b4a2d8c5510b6134963348ebe9a4707dc4294403886e100a68cc3150f9d345e10e858299bb0dec3714cb98a921d6e3ad85ae99630f5c651881a9953391c3dc4c8f83e60532630c3c906d60db46304c5b93760bd44594c4d86be0ea2591c653101d2c861b5872119460ed258ec4731b85229617b898a91430ba44c8484181da04e21f8c0af08bd070e45089aa801b168459085a10019013614f83170f190036420804d07e219fc00681c316a6291c23283170ca21ee466e84c30f0f38a446541c390820fc4328804d038628ac58e8cb116a9070e42083f10cfe00345918e2908ca229450f8871098633743ac87870f8e070a452c4650ca2313466e84c319622292626c3170f712c8e3288a49062e387c167859918b521062d0884116430fd41f8867f0d71286e3c9860090830fc433f800d009a21042d086510a2634345188b2116ce10ec18b8e0d038e38a445b48418b4201341f8867f001a343428986511646205442083c90f8a323c50d4b2399522c8a1f8cc4d07e232e45548b9b1c2a232c17a89d499730fc42cc85a31746296c28985a113d62e9c14e85db176e31e2648c9bf05ea22da301c29f0c061e44647c31705050fc61f885990b46292c5cb85df0b4227645ce829d0c0232e43c743f187e20fd42d185a10d71165618b84c119210fc602685130b460fc459283c9102a1f8c2ca43f18b46144c1f885a1191d0fc632a85a3102a0f24513831707e1323e232865514ba323c5a048a185ea228268ac29d0c01344e239864e884310840044d1182c21dca686c51308ca12fc66e87590f8e061c3b94cdd9c0a3372684c3c706d210022cacb650b2a2daa676c663062e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21aa181c55109fa165426284b10676194c01785bb0a120fb46f4846d03d20adc18b845706d20c0c1a887b9072e21fa1f6c5510972194c4408c05184633741b482b70f7229f41818351072f0e841f683968b7713f42ca84bf0676194c2898317050623643e28a950e9638722d8c51319d9165627e85130d0a3af471587cb06a60d1c29a457385e213f608184fd005e0cec3298573157e280c18b807108ae2a2227ec02f0676194c27e8573862a180a27fc369043d13f63298a0315460c5c3ba433b980e040c686833a88d7132434843bb86d21b8a19dc1030cc6194419d8a310a260c5c364433b820638a43288259098a21bc18b88d9050622e43e284890b3a22d212cc66304b109de2e5844f0e86100428783c709ed040e006802f02062e445af86551a8a294208ac2b706a21652081c02f0206292c08a8aad03f60c6c5918b9a820709dc08a802f0ca6040c62c8a028207040c13b4115805e0cec5cd8a4b04ee194c18b8115056e09f4285835105a205340f9830b0e6205841b48549078e0eec5ce85cb000d078e1b581e317750cee13b802f1c52040c52d887b0982071c289833b0a6a289c3b2850b0e510b3e239871084ef00bc13b8a97146a39bc5b442779c5222ec17a89c284bb09741788aa484bb003471482f9118d0966647827883cb194c0f282831c3e203c3c882cf0c02095c2d841e584b21e443b887850f0209742d8406583ca09dc0324415897e0c5c2b842e58ca632a213ccd991b6e1e0208acb9b1496045459a41c3898612d445e4115862e100a031cca3177500be017800d00c604545a78c0702972a9417689d0822b169408a41458f7e1e3a08ac02f001a018c5c78b8d0bb2290c14f83170caa1e32031c02f00c6045455482ed13a90456031802f1c2a232c5238653062e052c5988e1f0eaa05145a98279022a2dc40b08f06828b194c18b87b91c0a11941b58623028a0f5a0a5cc0700c600bc346850b1a4e2e6452383171c2a232c3298b5308ca0a0c3dc87231c0a34bc71380f102960f3a031c2e500c6070c017800d07221d8c1c88653082a287c5d68e52882b194c1c88e1f059e1d546d68415080639b453f44158b4a3192172c02f0ca60b942d2841480c7018c017839108d627e42a8865304fa0b445eb896688d7018c017868d0a16349c2358e6f155511ae031802f07221b52031c68d0a16349c329802f082a018c70f8dad0912167c52240639c2a1a342858d2700c6233417a89d680c7142c0a681f30ca60eec2ec8062882b0c5c52485d912ce323c17fc2a117621e0210bc66b08d2145c39386ae838700bc0e18391042e05d419086531ac62c9c27f85a516e5085e01781c305fe05d4190850b0d1a349c1c886531c3e09f46d682d1082a358c51b81fb0e620da42058216882b2a642358aaa87230c5464a42ff8386194c17f802f13f228dc18a86e085ff00bc0e1868d0a16349c0ba830b0642058417f43658f8a1dc43c042ff862e194c15b8e1f06a236b417f84650a9213e428b8a9916e607ec1dd42ff968611ac5aa421785de22f20e1cc07042e3854329802f03860c5c172c8290299070e50f81c31455085e603868d0a16349c01782e50616085c0b08a2b141228dc52485d9196a119428b872685cb38540ba832b061605b409b4217805e142c3468d270a160c5c32982b704fa387c1a882ff1b5a085c0a681f30776105210bcae916e6145c37a41c3946e21c425b8c60822b142470a8117183d03ee265869081c71bdc357402f801a038c10b802f01f60454172836503862ac21b2c5130792185403887e30cae2abc2cd8ab285cb2a040e1c6570c05045607d8e1504f2070c1728655022a16945ae42e580e21c8446941c3914e2c7c0e18513038e19543e740fb862e288452686150b4a293a017c00d01c6085c28f82e501f6144c1b283910cae2ac41e48615194200bc5594391850601c43e28d5b16f10d965948a810cd6195c36440fb801a038c10b82e50a3e144c1c880fb0caa0d946038b5a86cb18ac32c868d07921f8c4018ca106a209341b183650f96193c40c86f50ce62bb207dc00d01c6085c1728e150a260e4407d84fd0b750e4670a8b29114e071c25d87cf0caa301c58f42e5842e003418a82e5062e27ea172c00d042e1a3c0718e1501f60c5c5108a4d05ca21ca10bc0e30ca6085c1c885730ca6180a2b9c3150b4a15ca3ddcef1067b0cf429a47759c3e1d5414187c50f751d8e32985090c6e189e1b48e528723085c32980e31c2a0e4413c85130c4e1d8c3ba83c900e21f8c18b88750b3621e23bac5a511bd1d8e3298721062e1d8c2d28a588ec70cec2d28a328e43071c28980710f9e130464846278c4e169445546278ca6071c0e187cf062e169451241c38982070a201c3c91ccd0e4670a86530a260e4420185bb062e21dc43c83c90fc6166c43a45bb850601c43e28d5b1181100e28981c709fa0c5c172840314790b960e3851307921f8c2dd84bb05ca36822ddca3f0b3628ea27ec1c70a260a0c3e787c5096212ec37a8071170a2b8c3598e228723144c70a8391114621b43358469062e16ec27e43918a26071c1c88a1d080712ec29a8d330ec50e460e3831705ea1f3c25d89ac842f194c0718391042e144c2018d47144627fc21d83151c1a387c0e3875510ee37a461f46039c3e1d542cac51302ea0c2c19081611d7e) (ReplayFast.packedGroup 6 0x2f366d780370146017a5ddcbd1035a06625d6c0350241212e214835d0751107e0e381c510950a3e147841f1b9509461ab82509027170c4094ba181ca04e25cfc1b902752e3633c83a50b252de6088817696e3008c07e8e268aef140422c86b70aed2d9e23184b5186a0f3a5adc6530ae218b43f34a2b8222138c10c4871945621c425f886e969f28d452584c110f528ae26284c314551c4632f8710968b17641cb8780966f176c5d8870096631bec16a8b1e9653141c2044b278642086c16f42d985b21f2258fcc131d761c0258ec4e90f0d2ba62a882d114a20eba2d7cc7f0b5d2b8e6f28c2c8deb011413145c98b92195c18a82830f8a32043a586f5132917264c189770b92260256fc19102dd07be0f782308e3f0d746f9871f0aba0ea253fc55d149d29f61e381a08aff14242bf4a5982ca255213bc50904ed125e231849694a307cc13642358a9e1f143e387c90ee20eac3668234949f171c12141838632060a37dc6690df528162e08a048dab021436a4a4d8a1234b2003c507000d02f618a80bc8c7b173c31e427f81ca09fa524c67704b91cde0108736948f194c1414a3f89be2ed251ec1c50a6912ae25585be946f144c70b48df80d601a446f4a3180d201b420340cb8196022a3bac7751aee0d2469f4a2986463afa513c2df02560cca2ddc6630b7528962878544944706ac71a4a218086048250fc02302da0c221b3c47306cd1d0e33e8d12884b10941788742943b375454449f18496099205cc30d13e10016063800501712826346861a940b179c12149ff8c621aba23ac67908e927ce6788d5304b6353a46fc09f014e2f52131c06d11bd097e0b681010339095e12b8d6d19f6097c6aa425793e6095c1318cf893e733cc12d8d5092db0c941918a0492a30c8c182492f813e02a4153424f8d4a093c0cd4903851e090a20cc7b3051a0a9a002c00512d900b6016841881d706cc07581348a8700742a148df86ae008a362c6c5000523661b1825291970b7c0dc8136918f196c44d865b0f822c7216bc0a105ad23064f382ed157522f632b8c1a8b7719ac2dd48b9852208ba459c2950bf122ae71483da914f177c43248a3864a3cfa446caa311030bb44e7487f85e232ca43bcd771ab2095c6b7486d86462c12076c0ed0c9d20a6191874090330bc44ad43df8202008a01fc03f07bd128e251849b0c9d2056149822e901f06340c8815e8fc70bc467a47638a261d8a3e7c2f105ee25d23e0c67d08e91efe28989908c37141430d47b7810a1eda3d8c10902ed1e1e0e784f48eeb0cfc1a08d388ec7145c5a145b98b720cfc1a48d408b7335e41a08d3a884b16e44a884248e87254417b88528e631cc417382e910d11cc644c82f513351cb617c82eb05ee2152394c9c305da2a5a393c32506462b2a390cd2912e60ba442947098a0a340a37bc0e90c9d0c0e33183028dab142c29d46c983b6065a347c97705ee2a220e4c1c9016601ec49743fb8d120fea1c5c65b0aae171c1218223085a0e2c129836306ae1a3c11082090d92168c1fd461385ce29a21fdcadf07f50fd656082a1130d0e2e2ab85c7044601b412180850a160fd41c587f307aa09c4147861304060abc06c802302da066a364c5570b8e090c111842d0cb6094c1ab836304420824344868f8b8e1a2c486871102ea0ca4207872d0c2201ec137468985e23112315c76f1b5a1b92313c627096a130c460453f897a22e21e8c4410a7e0f446f24627969212f445b448f891e12ba311c0d30789180e18a8c008b7719a45c145b992a222322d8c0a301420cd22cac1fb03f225c22b9c5510b5d13e61468334893f0dac344444785f222da201c4e902c50e5e3b88c7c8723325c70f43038cd619b457242d7814a149a12ec6b509d6381a12cc677034f1ad43e04115864a38846094103889a069a038c46508d22d32017c455088e02ca006c259001a01c4017825d172101c6006802f04b201c45d082d7180e0034017825900e22e845ad8d0d05ad01c6181810304b2003408a8de9072219441cb84c510e6221422b831b00e2229a1c8cc07022b040c12c800d072219441cb84bf145a2a3c18d8114872f194417885b113f50e461c88e29072e12fc26288b2872f19442d843919a1a28b2181c10304b2003418182f1072212e454d4303980e040c12c800d06060e5c1788390872f1944714851319da38921c8c65113f62a6c28a8cec8607396c25c8b4482070964017800d14a20e5c55a831b0cae040c32e883d0d1a2fbc28980710506127c59b87c516fa122437a846d173e100c578427782161ec212cc259060600bc608827704b20c0c01784f9072237a417788ce89ff19e432780b78abe02da003c5cb06f6001a1c8c02f060613e412c82bd0722194c5ba8469181a36fc59a82ef19ba233a27cc10304ef0bc412cc2770606096427c802f05f2220c6f48cdd1849100e2dc8c2b056f242c0114277980e09661818259155213e417c878684b30c0c12c89f9151a194c1c8846508061e6c15b8a7f15560d44285862704ed096612c84f9060638a417b89b90986217a12cc25909f1061e28b818689fb0da438444f9860600bc1cb8aac87db3c0c24c4397980e040a19dc0f109fd0c0e2b98302830f1e943d187571b5a061c27c430389fa0cec32985950972131425f83970606315454f8de911110e5e4fb89f51bd2)) (q (ReplayFast.packedGroup 6 0x176c0de411f8a4a047c31f84b30982112435d852b0b4621ca35dc5a3147114ae2958449025e168c1738a0a889314ac36f84490b3e130435d8875025e0b9c50646df889212cc2cf8a3b0d77176c30087910ee2323c38044498966130435d84490a5714ac2cf896a88931124435859f13fa19a42ed8235196a04bc4f746bb92ca11244fb469f8b8a05a2224c315089118fe08f85a30b3e28b44b18a2f0cd2176c11a81a4823f047c25f8e3a823f14a451a84b31482047c31f812f142118fe17389708c170bb44b8444983f2195413e87b91bda0b4435d847b08922f5a2f5c5c31215149629284bf0bd60a844b84609863230122f5c59f0bd60a844b545eb854214ae2d189690caa176c2f587910f8a17fc2958c788bd71dc41418701062a07cc0a6895a8b0b0eac33845258bf628ca269c3450f3912b6713814d021a009a22ec54d0c5a1ebc121443d897209e221ac3231de1107604b841c837b2edc35840f7852a06f436f819b06662efc2198527033e05b40358435087a22cc35b845d0bd61704256865f0c7e134c090872514422eb41118d2101ee094a21ac43517e610cc0de82950dbe066c19985270cfa067c0b6868d00d6161434f85251952193a292c0b70a4a00d4304860b01bd32a60de8433094e149a405c45b0a95161614a81bd0dbe066c1998bbf17e610cc293819f02da1a34035880b0aba22741118ca9005e1024021868d025e129c090865f0b0932a646c82530e2204bc690480b852a06f436f819b06662efc34684330a4e01ac2fa861b08ba134c65446df8a0a2efa21ac1bd052a1b7c21a4735901604c439a48f7862e0c3447b4d91863e0c4c50c4d8d8026007408e4ce18226040405b408d819a0232658c5690b4d108e1b58cb081d303a4670438b88460e2c6d542b78e220ada6c5c6b304e935ce2db82091a8135b6073816e9ab700ec6f141ab81ce06ac0b74089819a00ec0444d538d6e17aa537c51314dd328600e801104252ec62ed8bb11795325e2e38270985b10ec2ff4b438b961adc6d946e78d6e1b9a36ec113168517ae34586dc888717ac2214b43840e05da58bc1d30a4103d607a85dc915f2c5c45784c3098a2d0a462cc97194122be58b88af16e9077622681dc915f2c5c2608b4c8387070c46788bb096623120e1c8af038622c2457c4bf115d13ee056822e85630f2415884fa812b1a2c61680948fd7153c2ff87eb076535462368c7e9a9f13343484d47863e38f26a2c65f0d4930461bd8c109a8317441104d3b8baa204a0c3c469030d34c61b483c70da91dae2e38a7f04da17543b543cd88c60dac1e64d2f8b8e088a696c20104e1349e103811902ed03460688086895b1a3425647b78ba61eda355cc0d0d55347632282de95bf039c56f4d198d3a067a68bc5f10bee10b41114c3b83d616225a7ced100951b5e44a8270854b0a9436b490b8aae088238acc3b1215163e2c7822e886310c41d4458986b21c522c2c5890b0927d60a68e27133b010408e48f385f22342438c9b917aa21be191899c823f21c45a740f78812011c285811e81e721bc07988fb01ee23ca079c0f301ea27d2437c86f108e03e44354d138cb6197c0f582148e9f1d3c24c4d0d89661ca2022c045071d33de0e584f491db33dc0e0c1c7038223b267bc85f038a21125fbc1c517ed2ff62368bfc906714140e78402904f045c2848bda904b209425a84bf1065209641284b9104d1fbe17887f08fbf029c04f81d88ef7118c25a83ce832f01a403581970fbe1fbc3bd8d1299cf173c686481d80da01a4035807319ee339c1e481651039344e3ff8cf30ff9344626d81629a1b141c1c38a309a0f0e042d64d058a02136c3544d03801e006410a4d018cfe10921f3c30d07cd33fe03483dc8eb70f243ad84f699f71a7446f4cf98b8e119a3cbc0690f2d11f623e81de8f431e8467f4ce999d234740bf8d0499d702a405386de99a305fc675481190020bb440847b5815602a403687b4999333242d58cd08dbf1cac19946d989c21b7a369c5cd0da506d6146830b036a02ca202c409080a0da41e386d88847155c00f8a4f084633d6216825299e701b42114c1d8ba20e3460e4cf197ea33b613880cf011133962ad82030c791e36328878c8d430c7c14146999b6a099a269c6a10d32134c2a54cdf86d6206a659ccb3152d2206178888099670dac5444a438cb2197c1fd49f992fa2a940fb89f883fb07f452181f513a132a632c865f0849178e2f187b8926f147449b4ca196a2131445a4c97897e130c4644ab585da2ad264ac66d064e0c4c3bf436586ca1b92648c55d048519c63388d1695d30a6457444ad8cba12b2644c6f70045320632e82df037203b444e813693e30c444f846c18d821a0a047c03b011d31fe283838703d131f63e080228aab06dc2aa4a3392c60a845194c658d46066a1f6c66b07da1aba630c4630cd63bc428a84b307d9316626f821e98ab14140b74c458d4609ba065c03301951b163628357000530fe3d48501098e010c0f44c2d886617d2502c55d1409128622984a08bcf179c1c94c25830205ec6724c1f9706237425b8b649837191c16f456d8a2636b43aa856d0d553046283821e980b1954141417d99be34040be8d068beb0a542fa4c018bde090a182c4db17690aee15d830497db1ad42a54bdd837637125eacbed17b92f460728f0b0269) (ReplayFast.packedGroup 6 0x35162ae871a9a4317b42f780b29a2700f410a47898ca61e2263ecc7d061534461b480f10d7933a62c4817699c711b427f4cc583ce05dc238846f040e3732657c0a31bad32a60d6813a9447288c0ce4ca3855e09aa0f0c1e11589322613682711777033c1574a2f81d62eea077c509145e042c26f81cf0a8a03bc0cc4c7d82de35b4650817698eb197c5a146838ba63512273c097149d135e1b584e70c5a18bc26b83b28823104434147798ef21e02628c2d1075e15341214ae98ba6021413848af8d9a2ba43004779915e1de261fc1f301e205da61ac0970c9d30be7258ca30799288e511819e87230c641c8452b86f214aa1efc11307bd305e07281369823118c2ee43e587ca13da602c5d7006109ce04285d304e51be619286f8979b08ec6624b198a023442572c653190527e6188831312091e86284821e83fb07f44fc417b82f61e820c0cc0d05e22afa0bdcce9030205ec6714abf8a262afa536c50108ed22be1ad89f090e339e4001474b82ca085a3a1c2eb12b91cee14d82a114b91c46329865516bd1c0e26d8501043d14a63a18c7c838722bc0e143c387860bac17389ce8787263c17b8ae484370bdc4c6404f809e07ac5e6822f016202b405488b9178a2c6438883c307820ef401b8e5102a2049c097847f0046168c536852702ea2f5429487750e7621c417b886c809f07ac5e6822f016202b4054881511722f1458c871107860f041de803703e6086c0278c0508fe168c40985a11ca2049c097802302ea29b429385210eea2dec3818871138a12d44ec4703854209243818dad05ee30343a54c0582a21c4221ec66708792f4617b8726979b00dc2cc871102a22f4255bcab715e20bdc4c94ab785d60b9c4f048e991d20b9c17b892091d323a417588f08e2300dc68981eb00aa2f3402f80b5013e028c365867b0b32161c0138bd1195a2ec41678ab686c70d8c3884c018ba6077239bc30b0e6d2ff625a84bf13892fce293852097a307ac23f4bbf85ee21125dbc9ed053e25c25d8c15101ca3c2c09b40bf848a02fa5d6c6b30d8d06c62a581b10a81025604a8002974f154c2eb875a82c7058c22c862283a734bc2168a4e81bf074c06f4b7b9b522e745c484b316d52c5e5c7851516f52c3e2e38565048514fe25a853e957f145c54c4abd8ac6159434f44838cba120a55bc03519112ad6185832e8c1f26444cd84bf1319060e30781828c7b31fc326863c9563138c6084aa98cd2144c3574a9f8ca6394a549c43b0c0927fe1be85ea8ebf1d7c1a883710f9627fa2bec333051a15f2542c46d02cd27fe4ff86c08e7336b439c498385e231424a8cc9d1581244e55a89e09117222c43382ef1309222e17682f51115242e1788dd28e972e5c3a58b9a910b22144bf82ef10c1221617a82ed11091a7e07f810f00450a5e34f8296913719ac747471f8cba2ff2214c4290e3d098627182609113116c58b4005995a001236cc5070db112862e584a08fd71584600476982a22f4239bc28d1d151afe26486be8113065404441ab831606aa2f3c5c10bcd1cc62368c3e8e5f006c39b46c1861a254235dc65f11351aa639687308207140c08140cd819a2c3a31ac0411c3106ce03581b3089516f628185cf089a18d229ac6b71b9108ce148823285b3153c25a82d889cf0dac25f86c0887304446a743438a12042c0ffc4e30d5100c6018890883c30a6421b86048063167c55b803109ce2aa433481ff153e169426a8abd0be2176c28981e11b2d07fe2cf8ab70cd200c42738aa90a2a07842d28abd0be2176c6438d970f9613842768353152607fc444429782d20032018c5a5006105a62e9816880632af42738aa9052e144c2d18ab118ea19a4018429789ce2aa425d888909662a4c1a18a850b4a139c5548abd08760a5c3e287cb0eae0d4c4aa8ddd02c206fc0e28913069f1424705434389ce2aa425d888909662a4c66e8c030b4a2af414b87c50b462e9a15dce1f0e3a0aea19ec5db0d750b66485834e83c3139c0f084930a3d0a5e2738aa9190e31d2130c10f070608620f0c7eb153e2af40f08ab10b462afc60b84e7155231e42ed87c900ea1b3425884bf152635446168a8483ff071c260853483c32a7c55e8031156e260c0ff8a9309ce2aa422b8a850876078413087650f221f1429b860506861aba130c4e71552194c1418c031bd222242628c2e844b08a40f841ff89ce2aa40ff859f157e15c425585bf0f5a0d4c19e41ff89ce2aa425f8c2e83c3139c55485330ed21b342de40318ca6139c5548c790bb608d42a78a7105b21f143e387c908721dc41d586cd0e020ecc2c18601006208940f0872f052e0a0c13081fe974f291c55842358bb608d463c45dd8caa1772533c137149204f251dc37503d128e6085815e945f137c2bf4a2182ca0e42273c4e70d6a24223cac33f0f29139e2738abf144232ba273c4e7145d03d632a80f494670e9433c846d095d28be510888905f22afc1748e070cee299a510c98305ce299c5248908941710dc29046718a9e19c2485cca307651b9e32e86e6916730d41a747eb9d0219fc48447af8f5e2e942ef8ba68f5f17642ed8ba285b706e416d87508e4b2dc40868e268d330c7c03986988dbf0a745d842d98a9e31e416c8580872f17641cb881a8d7705142ff463f8bb61faa295c50703d1123e072848e8a4b0ad418782c88893))) (q (q (ReplayFast.packedGroup 6 0xc2a685c08506e63002684c3751b5124a63838d3d125132fe18c8956997723842ec88e282870c5c6844141828232ec0a38d0a8283050c0a08cbe99d3197c6744e138232257a2dac5650b69375608c8dd49b0f06ec5e145b58b6a3322626c35f1bde3132511cd87144537ce2ed88dc9b0f022c0508e34913f0c3444f4d09861a2862638cb691a122c12636cc6d18e133de2b1848c99db028c05285f68b6b17c404b85b50152384a47dc9a50d16002247cc317063224122aac55519ed21e61ae822290eb1c1c25a892684db33b413644e5900e092c40f423d89ca08f434e8e06893f23fc47c849f11f521ce43a8879163e21ca4afcda512bd350e2a787e68b57361c6b785ab1b1d34f624f8df28fcf194c3f34d379a6e350c2fe8d3c948b0ea41e2483b8b761aaa08fc11f148920964128831107612cc41b4e1997ba0f1219ec6690679384e2b18cc91bde17da6c8c7af1b2d12361ea848c9a9b23745b284c1172d27e63348dce8fef1fdc3fe87ff03c61fe2362c14d0402378223ac6970d2a1a2c00186c51a99119e23384748fcb27e46c8893080b301643f2417d94e608fc0be44af82a612ba6ecc679016e164a6cdcdd913d511d6345855d08ea366c0114dcb8d16157438f4d6183d21a8c1104d5f83ee1a626aec06d06ae3342203c00b10250a96283840684730a9411c4d179a2e090a667ccc91b96345c2b18dee9993090c0ef806d012d016611d823f00b11f9666482470fc9234e469823b047e335a469cccf048e3582454c8b711a62c8445448c38626230a6a6c4090011336600f80150239334e73a8256999b091c122823f1a991bde37b89f480b3016466c85ab19a51f966ae87e51abd33266648ccc9bb30f244da4d09849628d240dc14d1c4e01046ec44a18b6e22720d8c5030d6e14d422984a103623a7a252c501043e059c35b84590aee058c0d884a48f0b1dc43c2881b1a1215ca47ac2eb11ea0bdc4cb4c8f8bb2177c57a48f585d638647098689191e19446ce863911ea0a0c3c887c50cc617643728e1d867e1802687c44d1a1d38662d08c8e9a0b044468244559cea021c22a854a991f19fc55b86891c32323c59146c182ca1b0270cc6891c321cb210dc2eb0435386633f83191c5223a2307c2f70c1d0b3616683490da1384e3968e290d11383e0888ab09c1701a404f80a91ae70abc137421989c60e04110864d043135b63b8874707670ecc31983d69aa312d42084a9988c6164221cc5070871287e18c88e880b7143c21b8b1c808f016c02348fd86320c5c47d84b511f909ce50f827300452a362e784e90b320df42de844d03ba212c76f83c495172a6454584b9151933960858d2689fb140426f84fd077a087a63fcce719ca0e2463f4bb590960f1227ec4df176a057c23881cb027909ee2a883b309fa09ea693c30b0e7e35b2182c703060a2f961008176908f0c6418b8846901308241c08808958b2f94001427382da2ad2131cac504c61eda0f0c1e104e528e62808d0691f70c6418b88fa8c37197c30d491986320c3448c48f586320c5c47a48099012349c6b944d78e56354225fc4df147108d625f84d6817f19a411a4029805202fa388c6510e21380e6e08ea89bf71a541384dc1802205cc34b868d006600d451142b78cbe0ada0dac069036933c62e38cf0983f370460f4d738fd235ca6fcc6b7090d249e18689269617045c58548f9862e0c6447c4df386320c34491404386b2010c1c7495f860a192227fc65f08da1ea4398810509fd25365ae860912990c161c183751b5236941824311862223ac18f895e81270c54049493d863224f26f2c319123924a61868319125129e6186831514f12d2e34d826c946704443d448c388d2145c510453f899228ca0dcc1b91785130e29f8b4b0986230a54cc4bf096a2a6238ec3130e39244618a89109a3f03940af4cd19b52389a612c3830082087a51dc4e3047a138c51d869e96db144c5b6417d82fa30946688d1e96df144c5b74de386320c5c472490186320c5c4804de187be389a05cc315062e02e24cec14d1c4e32844ce4a3d947a09b2241c5d30905338e32e8ce29a9f1a7c6a746ad8cc61ab26eec8a30d590c46189831111c9285618683171429067e065819e9baf00f4020819e9bab36940f44a3f9b4a28fa0aec15d0a81374e25a89c89ba3270425a89cc9b9b090c1948d169b9308bc145826c9b6f028c058845e97fb2ff46db4a3f8d3e28fa3e0c65b0d16155c3e04dc5862a25f251ece2d04dd1e8607e8dc281df145451e403f8a02197435b810b039e137c07787a10a96121c01f819e91ff0c5c18c88fe9b8337045a384bd116931d63468c749b83130c25a88be99370c5464d43ed88c614541f64dbf85e22a726ddc1530ee936e6010801504252d665bb8b8b0dfe2d62493c319124d015e02b80049b6f26dc25c89b8958f1d8c563432b86520cac059472f802a1cba6d4c1191b510de62838389047a07a41bc869e8713141c2378da50d3e0e2410f4db58ac219342af869f0479344e1368d1304dd23de18c88f69473073c51c4da9820a008a07ac46301e9222616b88889b4f07cc078852481db03b446540e38646145407140539c4e014c0a64d9b88e613fa6cac0e70239364e190845c9aa31b74185816d09cd2a162638a848e3b059438e48af8bb222ba38ece1f0e3a3a42341c5030d05) (ReplayFast.packedGroup 6 0x22ce33d82df0b2604ac77442358cfe06d462f823510fd0e36704867f03e615a426d87e318be10f4484855d07191e162ec87848efb2ea401141e78efa1f140f348a5868a1efe19c86011bee304a396cda514751bbe04982a11861183e4dc89c1136e22944d546038b4e0e8c1e243bf89b618d21dcc3b9077d074632181d085e72ff41798a8a885b171c1118243085a236226dc0210ddd12ae187828288730bac344878d0e5a198c26d89190c0612ac21c8d9f0ae112ae33f860f05ee1efc45184aa8c07136c47a85c50cc6194c48c86031b3a0a0c3e282f71bba17542ed8c911329180e26d868911ea140c32f8d52857f180c3f0427b8ca62c8c15f827a8ee705943b946fb84761bea410c0bd0baa176c53f89108fdf175438d44db89b620822f7ca7f0bde380226dc7ef0d1216040f984db0cc61cb42b88ded1b3e0da41b58e350435229628a8be290df171c6c981748fdf1fbc410c2eb11491fbe344858103e61cb426d8b5b1bda12c41b4836b04361404088821e89b719fc50f44a589b612920b7c30b071a1cfc00f816e8f9f1f9c6f6854f06d626f23c6cd271c4d1ce638087390edd1c3618c8315121d1b8617c88208b0305342c083150632313a22dc51708b519c63338d508c970be417b88588c070afc3f345eb85f22efa2c0c14d0b010f5e1b583d68b0321bc2c0867f0ca2109409786e10fc5160617b82f110de19fc32884250f9e239c09788c30fc51586678830b02ea0044496452b8aba1c3224ac32308b90fa62ed8670849b153c1d083ab194e1c02125c97b13ee2f2c54e4225853a357a0f3cc79092a16020bfc853110e2f2c43540f38aca07c201cc561044900d6237852a802b017c70180b5006e37ec01a81770d2e192c01c81e717fe03cc345868d187a310400a8695126a09346218bdf07d23704605817f1266092c49141838632060a07ac4b701e916de1898a20836b242c50e40cf819e06d2244c2b3056a262222dc4690eb50e3669781d304a50b5e4e58b67137d08664ea89b3046a26fa08fc1f91401037e2878a0a80bb116c02e80de81ff0b5c40240478b32053433f8425008e0d0c07f4047829a19fc2128603071a086407f886f029a047c6a080470f82049c2db411f829a08642f5811f0cc616fc24485708433053433f84250432180e301886e8433053433f842510de0da40a6812f0431180e0a6812f1629047e05c8bfa820f047c52a404780fe041c0234227844e3722244c7a31b5a180c2448c9a898b175453e40ff81fe0e360a68d0081ff21bc26280ff029a19fc097866518061f8c25c8c5e81ff1314459886f0d16170c1c680fe898b16840a684c50fde241c0a688b31472199433f86511c3e36b448482f705e21e344c247ef829a22cc51c8651070219243f1864d1a8202f4370478d8f1a0cfc37244c5898a22ca3e0c2f70fdd0e3667985eb0f820e32459c14d116636fc3328b15180736643d18dad18062fea6dfc14d10de19fc5a9c12f084924ee5a980ef1275245618a89149807300c48384891221199633386651b7d313617b8bfc9167053433f842510de053409788b3162b21fc25a87e2916717ac1b4814d043321fc45987e281ff138c71c85a10702196c10c8221021e03fc322855b0ab216dc6f78c4d02a2027c58a44a18442372468e438d871a12823c6c5d90f19185e1e3861699130f046c3413d82be06b409e486f829a1a22113c22719111bf64de886f0dfa27026b5c45302b9351e1b58d46810312ec0404d47878e351a61dcb2500e628d261ac4b517f52ede42d877b10b920fe3458c348fb30a6c6b547d78202197c10083df0b120d8c36a47d58fb21f5c3ea82350fb520b646f86a31c150fc605083f090430bdc430474f907e2084211882c8d9301a404f86c88e77199c3a742098e762eda022c2090cbe0d640228c3b0ba635ca71ec8010ff61fe425a87f68feb16640134197832e1fd2233c5c708cd33fe04f82af19fd2c660698b189ae701a404f8d72994701a404f80a91945159e00c801b0acd38ee32f841280ab02d402a826e9c6f36dc06e4cc5897a21a44e784bb13b12f96433843b10b125a622584f4904f2c3458284b31611045e4138117198a0e0c1ba8be5004525864b4896112c635444b24e3588da28aa57bc2e715ed23ae186831911d50b664df89dd1366278c4e5836b05b10c161828e1300422712717c36b190538ae715885c938b05341008cd0898b0e042f544bd897a131425c885c897b271425e885e9c5712d442d480b81a6202c02f4e25870228aa6f9cca11991356e5ab836b16692d3618c893e94b32d3452c8b5697ef398c745819a96ff37cc4714b778cd619a45bb43e18ca60f825b0cb8316ca12cc5cb454b8112356c2a5493186320c344984b398a9e3292479c1770616064464b43cd9b321e943a3877104f21c045bf8b39079a2d82317c5710c5a19943f388f28a8f1944142857106020c1c317866517ed110e2218242891b025c246802282bb05742a34e21820a046432f802306b23752593cb1f164e1bea59bcb1f067e2cda45fc54f075f0ebc16887ab117e366269ec571117f199433382f9117d160e2a7858281a303442004bf7879e24e45808bf716a11e162ff84370f092ed65da8400997f255c65f818317352b26236852b1b522b22594c5cb089e0dec5944ca586d6329472540eb81d6)) (q (ReplayFast.packedGroup 6 0xbdc2a885d908b6217211ac68b0b8e0d8c1c9416f807e006c0a6820103e6389c33f80070ad2169c2e686b7046a116470981ab02de141408081d1119506ae40a87450c4905be2f583190cfe34f43f3854f183d00fe680801b825e00fc2ce8007003600fc7138111021a38a422c816f014e02ac6ed8bf282df001c00d803f111213a40a68e291c4e014c0b781ab06e606c20d5c6630b9a07cc07e811101e2197c16b81ab04f20dfc43a8b2286ff13a422c8df90612155462a42d78cc60f320d5c32108b21adc0f9811101e209e43c0876f1b5a1ab435785d50a1e189420681ab0e6d09e617b82d682df173471380fd021a025c0958442807f006c0a681f31c4e0444078867f0ad200fc0548cff1c16174c17b8e3c807f001c2b4867f09d2169c00d8e2700a60e7c01f85d30a0611341b983c50802034c6e38362807f006c2b4867f0b4e0534713810d01fa02dc029839f03e604440788e29000e00fc022832106fe198c0b7827908222d9c595437f8cbe0dfa022c5a70cf6053471380fd111213a408882df0256053c5d8822b0166112c3018dc700890dfe340816f096a0dfc596836516550dfe1b583b51bda1ddc43a8307185611841eb416f82920d9449e8b2282930bdc4df403f9c521a2c2e3816f06c622cc2c6839280371f8c00d8b15007e16743f1801b162a00fc43f86670f82001c33f8411036a174c281837f02922ba41c641498cf60e244958148871b19fc6cc87ab0d9a21fc20881b50f4a24243c2891517f505260a4867b07120b7c093858d0ef90e2619086cf0baa29fa1bfc0070ad219fc3f18667003621fc58a8411036a05243e0803f0ba619ec0f98279121208541148b0f0fd60b7c44485ed09210526041837f180100fe43f84630cce001c33f85690b4e13a420881b50a6a143c39d401b8f82001c2b4801b007e1cb42c0403f8a02137c6da84db184a28fc114803f00fb12fc1de86e2807f04ac33d82df1112140464c830b116639841d683b10b1610a41d180670a4e2fa451e401b800e140432e867f0ad2169c01f8df9094a1604483836903e637b2003c01b0b3a006c0038e27029a080403e8149071a0ebc00b8388875f19f40a6820103e6389c020865f01d2206c080883f075e113c13143af8cc6192c1db83af05ee0ce43e743b784f2104422343af918a1ce417c82f7114d0e362ce8105029a094c1c4c0a7015233ac36583da84a71324236814d008233446848735073a37c402f8e188293006c2ce8007029a07cc03e801b02920804713804104a6113c40d82d98202098a129c67f038616fc3d18dad0f4a1dc4331864b08220f341d7870110de2d1c5a88435160108d671380a7182d052600d859d000e01f42b48219180e17ac0a681f30291086617b84bc82930c64317407d825e001c71380fd022238a40a681f3008203c400d85cd00fa1cac3cb87070c222c8c664882b16ce20d203ec01b0b3a001c0298e27022238a40a681f301e2198c03e8c4d1b3209e43d287a30f5a1d1c6d683530e9a2b1c2ea8ba912762d2203ec0071c4e044433180fd029a07cc020801b0b9a15a4626827900fa332417b82d880fb001c3318e27022231346cc87a31b5a006c308807d029e36ea03ec5d506421ab2003c67f084a04bc00d859d0cfe001c17987e318be21fc33284631b321e8c6fe85150931001e00d87c10b3a138c00d814915620dec22780071652212c03e805180a20f120a4c2190292160210cc4e3043215fa0a4c01b0292098410cc4610cfe1f8c62f818109721cea0a4c56909b62f1c0f9867f042a05243f18c5f087a24220a4c41d161e17a4129401b8cfe15a42d3823502920e941c4865f029a389c0f98207040203c4233838d0432005c03689f500361b541db87b68037027c02f80ab00361f541c7845f05f60f1425887f6843315a433f85a7046a05241c48e27029a081c100838d01d2086440d83b90202098c29fcbdd0e6908660a68201040e389c074838d0cbe119c0f983a5092615e42b482d30cc6206c0808de1056e0d3434a8055018a03241ca87331caa012c06182db096209e445482fb04310b6e074873505b62b121c6c3a5099214fc0828df102662f7402f8523078a0dd46f74149829205341c44149846a15a433f85a70cf60e2432f82070402389c1c681c309de206c08088cb0456163c2c3804f0292193c230860f0a16098c3eb85d3076e28c2307c67f038613bc0a480f10cbe19ec2b48043078a10dc33f81c30b7e1eb41a987a50e8e0f3c307876305f61d9c458438d871208d40f98c070bd60bdc25e831916b50e266808235825e0e340a685690cfe0e3411a83890ba61dec04282f30cfe1f8c62f887f0cce2a646cc477b85e619fc3f18c5f10fe199c6cc87a50e8e1dec5fd851500ea24541628c39104200c21c4c5d30b4e138c283837b1c6228c401c8388846b0e342b4867f0b4e160471482350e5b042c371850917b60e0c01c872c91b30c8460d459194fe088c2f688d8871b15a433f85a7071a242c2c88e2701e238a40f98a13189a2d6c383c70716ce249a2c8cc4d0ba619fc0f98569178e1f8c62f887f0cce118c6cc8919010a164248ccb5b120e075609581d4921715a433f85a7071a07cc2718ab11c620444087864d0fc6317c10a8ce5087a08a4484871b0b1622ca1c6c1f3071a08d47148e27189a284c2b4892916b5) (ReplayFast.packedGroup 6 0x1a6c2d2859f0ca6382409781fd03f6024c5918a470f8a0dcc17680310f721f9c1d0854d0a9e092c68b8adb154e10d453b4093812630c436f8c9a86e71f9c0e6854f130107ee32981f7023e07ec23341fd8cee1694704859f03fa0de418a82ed148e1f141b9896686f3280459389fc86e725944b78c8712d507f62cf86530ad207f408f82b90bb619a41d88b0306d2102c05e851308550ae663489fc853f0de415c411f853e047c4b7429f83ee07ec4c2417f86e612f42cf86770b4a05fc154856908be13543e18693133a389c0a68113004e38ec16f8321094e130c17a829f13a62c7c4eb429f8ca60a7c4b789e50a260c5c692429f853e2c7c4b544c38ad221cc26188cd163e2322261c3170ca60a7c4fc88da853f0c5c523829f062e1c8c3c8834b1b4614c42978d7c88bf12fc22f8177194204de46586cb015a04da25fc14d1c4e044c0808027119505fe2cf8653097e12c417a82ed062e37ac0bf44bf812612fc1778d43130112fe6a18862897b19dc2b484e10b4a381c349869d0b3e12f4713814d0232388401381ed190112f644584bd09620bd417686df110d12f625e82ef164e260225ecb2710c512c617a82ed10d5127e1d1885c8937126c17a82ed1105126e42f82ef12f9124617a82ed10910dce2d281f3029a0dcc44582ef05ea07cc0a6895b0ca6167c233c9810bb6013222fcd8d089f113c45c80e4889f0b7c27d8c16846f08dc227445b90b20dac42d444f999a2f346614237848208dc1228cca86e70dcc22742dd89360b72227c85103f221aa223c5df0d0a1ce2221c5c70886294429244438e320c040c4806f07b910f64828a1911862902216c62d0aa2317435744298be2364220ac7910f8a0e4a1ebc2830f8a1e441c982ef07462a72031c06307ad10463298e2e87d719ac28b842a87bf194c1f741e78ee2079a1d9c6531bda1ee416383a11c0a0eca0a2c14505710f6618d82c514ae292c5208a5d0bb61c3a1e6c5db0f390eee3b287c50d850ede25983a2857f153c15f43b18ede1dc46d6879107250b0623182c118210ebe33485db04fa1e543bf43938bb60e4a1d1c66b0a2a187464943939c3a304a132c26518e20dac59f89f115fd0a9658d8cbe81a3141c06882a4871b2a7c6f68c83006207ec5294389955a2a8c21a8a7a86ff085c5514039877637b2003c039001e00640038569042605343e0437383f6348a1b1c3a51bb107360fd86ed067603ba0d8cd1101dd05260fd80ef8ca60f6201cc039029206c407780070ad20be417b8847039a267433e865f08da1cc43d48a85020a0da441f8a9f10c9073600382f905ee211c42e81cd186a216a0e6c2f9000e211c2b48501039a12c40a681f31942309401388cb0c8e07a41b48dec839b001c17c884717f506c601c8149000e15a4603814d1c4e07cc6dc8ca100820f7c01381ed0cc6001c32982f905ee216c4288317036219f416f83210efe37b459185d506d6219438d864a8363232c42e867b096a22fc43140ef8072052407781cd0bd6198c003865305f20bdc42381b110a223b414283011c4e03c422b818900e6192a0e6c0390292198c0038c0703630be417b885110b6105442f40ef8072001c10c85bf0f4a1eb41a981b10bd6194c35080ee836300e40a482190b7e1e943a38c071c4e03c40a8c2f905ee2eda0a4c0391a01039607288ca807304bc0a88039039a0d8c71480070ca60bdc6f18373096209f40a681f3164637b41b481b11ba2052425a896506fe272a0a4c2f70ca6258c0a4837f809a17141bcc5d518a10dce00380391c520bdc6f18bfa86c7198c7148c4d06c503be17b896512ce03bc4724363800e0bee17b8de30ae1073601c8e0f02a100e601c8b15000e0bdc0498bfa8073054400381cd0072138c5588b2906f600d476f822d0b3a0b6a01cc67f0ad2169c0a884e306f2001c2b4821100710b6e05284511489073666e8151800e073416d8e290b0207cc17d836311fa1f9c2a7859d05ee054217dc58103e6198c329856905f623f4523879104fa37b404882f712c2374414f8da304ce0fac4d684b513550d8e5ad878d11ed0bee2c081f30ad2127c5ad42db839a19fc3f181b50ce221fa0e6ce09039a001c2b4819f0422160213bcc6b0061067e28081cf0216067c25f41cd9c12001c2b48211000e19fc2c0810b0a121b8c13b8c5f0fc60e0c0e684710cce12e45118d9902ea1e8c0c0884c843f0804713804112bd05be345852a82a31f3c4d8409585e20bdc4c0403f82a2087a00dc2770c9a10b2003c03f0cfe006c003856902de09e42ce8094856f1adc2e6814d0402389c32f856b0266131c54285010dce2b242a58d5d090e000c7308cac812b05bc01f814d0402197c10385690cfe001c00d827908ce19f40f98e2701e20e94267809500da027c6758e0b00be0b7c00185d30b0e1c7c02186bb078a118421b874f168a1f7417d87fe812b133c1d2814d0402197c10384670cfa389c074895f0e6a206c098851d1bc2338468582b711f60b6c727809484f319f40a68201040e197c2d385cd0d6e11640d582df026204cc675857d12be28244fa416f803605bc16b859d04f10b5e00b80a7026d09e601f814d0402081c00d800712be09e4325881b1a16378213cc007007e0534100820712be05bc33d801b0cc607cc713881b02023784465858d046a0edc261862705f2)))) (q (q (q (ReplayFast.packedGroup 6 0x317c6318c9f0ca601dc163836d03050486028800718c6327c090426780a2317c0038c9d193e06c4329856904ce0a7e3468c5f0d72120c14181b50f2230b45498a830baa0a644848b0f0b8e344a08fc4cd023d099e0288007193e194c14187c505da05fc0288007135210d4126c12f11010486329828506a209f4168824d03f22f5c077863301f22d5c0908b04849b27644e187731351092e4a5894512ae1aac2e384c51b41076e2db8b0c8363014400381db1582261c501829d03ee06c2124c1f70ca6291c13e8ded012200b20edc051000e16541048c9d0363001c0288c4718be194c5918a470fce1b4448487910a9a10ec30087ef036901de077872905da03e4478402d8f221c1414e8bab0c0a099c01680770db62d3c124411b9772046a0bfc051084905ee3298ded0da20da465b8cb28243144c2db411f836237b2049c3c71b7901462b4867700a2006400781210126047c3598e0702a611fc0bb411f8126048402886770ad21f4405486770d3633ac6b984ad05bd024e2d280510ad2340c33b8ca302f6381c34d859f0126047a0bdc4ed0243014405380170ad204840bd84d114cd05ee0bd8017001e00640a682131c4e0474053809f00da01a403586770cb2076c46f8cfb105a319434b8c451c0e166c16b86110e8a077c455856705b905ee33b817b0d6a13720bdc0ab014e0b5c13a85230d3a187c1d68636824319dc0d3817f0ad20144681809f001e017c0538069002e01ac125812103b61b24248817b048a29ca125c17f00a202ac0538569049a362c291824a849b0b5c028424b9a0602a404f806d00d2328c44582af09621e0c196829d13e613cc6ab417f80a21fc417787d280a319dc0d38050820f117c713844f0402053205fc3971a6216ba028c1070cee196402880bf1c4e014c704824b02fe13b4703869306b20d7c2cf814d00a6389c0788e29025e2ec41e2843703e60a7c1268b9516e625242a78463063232945918b3319ee2e62126c653164e274c1268946853f2d445938b54849719dc35981531c0d05fe32c810700a202fc02986770496381c349835f1c12389c714835902fe03c4329859f025e2ec41e28437053e06f44e48941049a2e0214fc653137a2d8c49c824d85420c64368424b89da01420bfc14d00a6389c0788e091c5219dc097854f03e62c9c0bf81bd12860c642088b23165a33dc5c241bd8de20d041cd417f83e624f43f340bf8b4a167c05f817f154e0bb44e9417f82fe25f40e38aaa82ff0bb41bc89d6817f01442d2859f017e05fc32981bd044e04bc54e41bd80a216942cf81bd017d08f61b583b282ff05fc0e3812f0ca60a7c113c4b3049906f6176817f88f2194c0bf8981062a04bc125417f8ca605fc4c284150bb62294141417f86f205fc09789cc82ff0c543348463057d02fe028859f0b4a041c329823d05da02fc5488ab9025e0a8454e85150cd605c4488833919ba06f400d827682e3167c2d2842b1d7e09dc191817114ed02fe11e85a5017e071c0bf40bf80a2169411e810705da04bc05f8515038e2a8205fc54f0cee13b4703869d0d36167c2d280bf044e167c2d2891514f2293466e817108c22a1c01882770eb5089e334854f0ca61f9c6418ebf03e60da41908227183607a211ec0510b3e1694329823d130a260420a812f06960a0a11ec051025e167c2d28653047a0d840fe8515062a3afc190832302ea268a1b0c0510b4a167c11e8107062a0d841ef89c086c30c54337859f0b4a194c28a83df06c2269c1df817182e2337400d43bf855610aa1b0c315145108f632989c906e627320b8c677025613b4703869b0b3e16941858adb02e2345c55e823c853f0bb4550417f85da2a52028c17f020e0a7c33b8e27029a080410386590b3e113c26a87c301d2206c39a86930d8a0d841ac8df117ba01421d8c2f5116a22dc15cc5df16460ce439c417f8b4a222c1d8817f038e167c15c424d87460ce438941c78cd2176c12687930c02090437d417f8b3e0a7c1d889790936214c26081c70b4a222c0bf86690bb629ba1d8c2ed0b4a222c1bc859f02fd0de63298373862a0eba14fc1070cee0a7c71389c5004213841ba8e070d3a375214fc6770b4a222c2cf829f05da0ae433485db164e09341208a1a85730bd4443429f89c219dc703869d0b3e1a4c34d85a50ad2041c32c829f0b5a11b4235889d06d20eb4639854d026206ec3c483bf03f60c2c138cadf04e10a7e445849b0ca60d2c14182b90f8a0dcc14f897a86e712ec643886286970c544bd8981068a0ce428a844885730f5c24f429f85de21720fec6690cd627220fdc30d062a25d20bfc86305de2602083c67702fe13b4703869b0b3e16942b481fd020e024c714812f029a12b471381f3175e07ec1e589010dbe378a0fdc2df06420aa4523872303f60a6c469834b148e1f1459186530fce18b42a7845d1d7e14b45c941fb8ca6350c125409383f6024c52387911646194c13e87e70a9e0ae41768031053e2ae215cc9e3053e2792125c9d313920edc4de410783fa19dc0bf84ed0b4a0aa42cf8569023e38a40a684ad1c4e07cc5d7810707962c9c4804107948e1e443e2824b11a6350c083411f823e0ae46188b2719350ae652387910f8a092c1768a01082a27f2125c96f072625aa08fc653023e0ae42ed841505061bbc3df41fd8cee05fc2768e070d3a) (ReplayFast.packedGroup 6 0x5fc32f8e2702020534020867d0d8a11cc41f834d09260b4c6588579059e0e9c61586950d2e015406280c9072a1ccc72a804b018608ac2c68001018e09a415780dd17ee029423a400180020a642fe87f310e21084070417f83e615a4013821303da19f409982df04121ae46588b8d0baa0a543008bb309020ccc3c78161052e15b46ad414993da0bd447140158242006c00a814d0402389c129881a802b048400d8051000e15a410482a9030632c40bd81f3194201044fa8027016e372c6718b8d0dd600540634121803601440038569024238a46038e2709de070c078819b02921b142d380e50a3e30342c682351b2e32ec2ec8184829338a425f867b0b4d0486028801b000e05fc713814d03e6081c0bc81a101fa044405b8d2700e23034329893102922c8c5238e1f0fce1f143aa862d049604843b981da834305e400d817f1c4e014432f800701ca0684346872f138a206a0d0c931029a08040f98e2701e2194c40d858d1b5208d459182a483372e745b581bd17110666470818585ea27aa0bfc0510036197c003856904120aa40bd8db9194205e433d817f030604445d880c71bbe18d20c1ce27003505fe33d85691942006c46580270082389a0bdc14d0035039633d80e482f301446584149961a209c1d18b08824324fc52c8b0481df194c3f387b90c66153c7028b6516c20f3a040c08b000901f66a685dd16c901be465867b11ba2e5c4a980811705006e02880071022006a01cc08f02bd006e01c817f00a2001c169801b130e01bc4198ac1038e2aec0978aa30cd603bc09081b500fa2a5c6598149067204ac0bc89090c56337a0bcca7f111234820a4c6531bda05ec13e81f300621b343b540ef930e20cc56081c702f204fc5018c47049101be0288007193e006c48b817f0ca604bc55184691ac6230c28b832114f6322c1c8401b80a2001c01c806f02fe03bc00d8729024206d418a823c824313a428281cf0ba60214226844103361e1c1e883d3036e04bc293401b906632740e78cdd1bd20d3c0da801b110205844848517056103be0288007007205fc41984e90ad2084462385950c160aa41048d5501de1ca40a4847b0dd903be66e819e80df05fc01c8121000e01446318c9f01de1ca411e81b50ba6113407c80510ca60ecc144836906aa07740378189037e0d0409785211102143c61440ef824200e4280817f09d2001c0288c9f0ca6060c09788810f72387c33583a104f624240c280ef067637b20c2c051000e194c63181f303f2158446189a883071404274837b08ae38c42268067110211841e383f88243001c028803902fe13a43058c63193e048428081cc82431ca407c814880ef171c03b403980a200e40bf8007024204bc185817502c20c841bf417b96462a7c0f98ae9196504860bf812f000e014401c8a7b061a0e2452387c480ef05d40c283210f9a3bc2030c3230a261dcc0b2875e807301dc0288c5f02fe018401c8909024205ec699824c82f7194c3b787810586387a090c0511212001c18a8121110237a4394823d164606d40f98ae88243001c028831518be194c33582ed13520c8c6e7403980a205fc01c830b02ea05841908217049900e60bf812f00a2317c01c80070ca6220433582ed1352066415a87c5140a279c2a784690f3d0186028803900ee317c030800700a2318c2e6817f025e05d419088811de2047e0c287cc80c3014462f800718c6327c01c80770b9a194c08f890916460a240f982c706aa0184642411f800e014401c80770242327c2e6811e8243317c6318c9f0ca607e416389a9038a0c8c221829907cd01de0288039000e01dc4c38a0303ee311c0bd8121001a1f9c2a78a05157504860fb829b14f60c8c3bc80310b82291c3f387c508b901de0bf803900a2317c03b80070b2a311c0c1800d0b82014452387e70f8a1534319824d0ca60a141a881211135060e02880070c16060c7378908833310d44d4418380a200e40038c470b82001c0288595023f291c3f387c503c101de00380510b2a311c01c817f164624242e08c5f148e1f1459189090ca60a143f3807706a215343168633023e1aac090c5d5024206820bdcaad0ca6245c5dc8b23050a1f9c01883510c66153c55d85e702430f1c401403982fe014400381b100722ab40c18121152e001c028826702fd04860bd8051000e2ab45608de903322a8c003805115822ab41fa86050f320d4c09083470a2214da090c00700a204820bdc00700a20fd45608aad0ca629ec186829f0da205ec21d81f315d22a2214fc30d07ea2b0455686530da2066621d8cdd1511060e003805100722ab40d8817f030629ec0cc8a9700a2001c133c653044e04bc551419980a2001c64f812182422b020c1c051000e00e45568917038a0fd4329832307cd00e60d8817f00720bb40c18051000e270c0288c5f0ca6089c1264183862a01440038c9d0243194c2b4829e8073014462f81210362001c01c8c9d03320bb418a8a470eca270c0778ded030611ec1b4836b037e06d465b853883c30bb424a89a883330c540f981f913860ecc574836b036900e60d8812102fe0144003831518be00e46f488810216142464e865303e60a141a8851112aa05840cc81bf15d2383421d81b48307194c4e189a9061e12ac14483b30f220dbc1b4836b136a07846d3863a8243014400382670242)) (q (ReplayFast.packedGroup 6 0x210a000c027025e01242ce8051003600040138049005e38a47138d270ad2014c2af839f116608ac0958333008900be02480270002006c028800702f616742b48055194236e40f98e2911f219ec32f82090552382471384ad0e4a0b7c5d88153018e18d4536802f1cd6010c02e805706162b6c19581b30c0500be0a9812b04fe07b433d82df005e22cc3d9822d0206113434d8c32805f0c2c56d8bf1005e13d202bc65304fa02446f68b2304ca296a02ac5691b72197c345867b0aba193c71381111bbd012600d80271c520004028800702f607cc02b8e2701e2044402c817900e2018c02a80490aa22d344988ca5088e2cf2031c5cd0d6e08047138e290a061a0c63a845300fa07440d58eb505be289c14a8ef680b3389c088805303e638a467b8d271262012202bc17b0036009c714800100a2197c2b48db90306043408880590b4e015c05180ad016208b41d480630a060e3c29384e908b201ba031c56900fa0e3c031407d8d6e114c6b585cb07a1015e2b485a70d6e015c2fc84310866109c0ae8503071e13a4037c6230819015e2b485a700de140c5a180571ded01be35b8569071e13a422c80630d46189407f82a680c7116427486b700c610bc2a0406389d2058a02cc569194236e43458cb10b822d0c20e8cf51be501266f687e70a9e012202bcdff080501565b48ba316722cfa013c0010036197c2b480550cf6016402b8e2719c2009c3628473059e0e9c615813300c608ac16f82950b25018e3498505126e0722013ce2719c2044c080814d0cf6197c6dc8213004e0b7c09980630d1a0ccc14a8b8c80c704cc33d8635094612a42538715052a12040c5896880af000400d8057060a206a02bc05900aa000400d8569133a19ec28087a909fe11b43988dcb098e1a4c405814d1b72009c57182df00ae1154735405980aa19ec000801b00a2001c2b4805900de301c0a68e270202044c25f81f3040203c4011807100fa0374685806301dd01f643489cf13d6270c25b81e31a1626d2037c01b1036006c037814d040e015471380e50452257c000406f803615a4037899c80c7018c062401590d20054478406f80aa006c2b48e27029a039408c802680b3015433d801b0cbe15a4345855d0c9e01640a68e27097e1f5c2e3859080b30154345801b0cbe19ec2ae80ed0452000402c86f71c4d016632f868b0aba193c6d28471023233a438140558002006c028856900b201bc603814d1c4e044c078805504f219f400d80510cbe001c32985690096169c01382df064201f406e80ef01861a3471987b308323bdc02f8080818715a42098b4308c2108c062407d93ce27ac18b874080ab006c03780010a0a014432f856900a901be00d881b00de006c000805900a2001c06182b7029a07cc03e40c3800201bc02c8133098e1cc423687a90a02006c33e8569029a31f46dc8e3b004e2b8c34982df10161ecc116805680b30004028801b0cbe001c2b48059180e053408381f30c86030c03e80d71686012c07180dd018a0384077c2f51175038e4f589c3136a038618b82e4818715a400d805900021414028865f00a90166000818300de0144003801b01e2197c3298059029a07cc100844f0c8601f42e68b430dce01c406180dd018a1e0421182d1169a09f2061c077018501f60a487af00fa0bfc06e405980a2001c00d865f0ad223e42d386b7029a26740f980411942140458c80271196190c0e88b430186037430c86070aee1294128805880df01bc00d814d0002087c40d40c99206333a037c001003601442b4806f133901f659b89e680df197c28080559aa6169a00ac9cf01ea270a000c015025e00042ce801b00aa053410082071c4e0054074867d03e6014432f800700de206c080883f00fa037459187810ede36b417a8339119e2aa446e407d93ce0ae44f5406f803601540a682011c4e094c00ac0150b3a000200ac01b029a389c0788051000e005471481111a4e07cc0644015803601540a68201040e07cc71380f100020144003844f0c86191400a81c300de038407180c500fa03bc59083b081df293c185861103220f7203ec07d05ea227a071c65f0a16105c16c40e18036389c078814d040e07cc6ca830b000e0144064c93101dd005600d8055029a01440038c07002a01dc17a8319109d01de18c88f0802b00540f980c913b223c44e78b2300ee27aa00ac931002a03260f980c8818b0bd4456404b809625c202ac055025e00042ce805100360154714800702f638240f988f91c4e03c407740558002014400d80070ad2015433e80c5180e053471381f301e2044c01382df06420384502800d0286291c3f387c5085903860f980e100960c5c03e40e192e20c5c06140c580020154028801b000e15a40bd80c5133a07cc47c8dcb1646066206ec2f511c1031600d8569018a2672064c7e70a9e0bd446e40c583e6014400388f916461f9c2a6854f113a1a2c5d140c39a86279a03ec7e70c66153c03e405580a2006c32f80070ad20154603814d1c4e12fc0f980f10c8a19ec061800d061624342e08243032606440c5860d049d030e0a180ee80df27644e181bd139d01560038051003623e42b4814d1c4e07cc6508041004e291c3b28d4300dd012e17a887a802b23b44ec81fd198a273c07189a88003006c028865f000e04840978015180e053471380410292) (ReplayFast.packedGroup 6 0x10e01f8a490002382433b88ff09da381c34d86931c4e053425680f1021a084c16f8e3b176207b41908461008637cc14a8d1680870aa40218b77008a2d745168c6d028901165bb86551a923afc3bf85db162d010e2ee88d3137500fe0008027005b1b844f082f511ad009e33b81071c4e041409b814c803300040168043149201142cc812f005a010c5248001008a00fc1a180a30172118c00c866b1a1e20cc04d88bd039e0254024805100de009a028c5db162a16cc02d8074807f010c0168001149201142cc812f005a010c52480510172017401f40498bb60f3406f842a807f00b40218a4900320004022803f0146118c031809b012a0124037c1b50716145c5d38908809322f448383ae807f012401f864880c700b40218a4900021684022405d803200b40218a4900a2000402283850ba215d41364051805a010c52480b9005a010c5248001008a13a400c8c7f0146118c2d085bd078e145c04d809518f21f143ab84f6808b260c489404380ba00b6016812f008900e629f83c4805b00b42cc8038805b010c19080390b46011401683430146031405c83ed18bd010e00c8039011a012403185a318be011401683430b42026c45e80c5012a01bc1058043024e01440da8e370876032c19c8d8880a3008c67b82630daa242421b8050808700e400c802d0b46317c02283430b42026c062809501721fcc021408d8072168c62f8045005a0d0c2d0809b018a030a031c0390b46317c022802d0686168404d80c5012a02e400c83b9008706d421d804280a30f1c2eb85530b5d011621285a30073000401c8001008a260c2cf8912808b00b400c80011306052c4428045011a244c03185db190e14543e287c90f961d1c3668353185a034466e80510966335437f40d1935e0bb4540408d93b60bb4557402d805a168404640b98fc62232046c02d0b320232051c87f0e510236046812f005a168c05c80c50145032e21d82cc818b317c1798d0d1119028e01685a3012a026c2ed80b9030201d445e8c5f111a327c05140c38b4602541be81b5087616cc021888c8173023401685a30136317c00c84e318fe06d421d8095030216ec3854095812a230204dc09112a1024e4388588811b10942d1802c80b3156402c4081981a10a2037c0490ba2128202cc131004501262e8855b0406088201fc64d183a3692016c001005a260c2d28912805b00040168039825e2212016c001130600b40008912805b0004022814b0e1a00b400383b700a100b6000888500b2049c0ea80010a3e052c0aa802d0cae243c55f8a7502ca3082016c001110a01242cf80450e1a00645bb851307de0bb40b84027861a0c5453d4019807e04bc00c8001005a16844c14019805a1f8c3338001130600fc00c84e9004e00e42828343039e21fc58a84630c42366407887a302be37f40658d19144a126201cc02d004e00fc00c80bd0fc600e458a8bfa807302f40008983008e13a4328850103fe0e045ec816711b2358a013c03f003213a401680910002260c2268a8d004e16643c38b15012a143c607402d803200b42688b52805b00e40168019007e2924623888d00de067c45e87290b32292441984630a2e0fac6de85d50c2e1eba037c019007e292401c802d111a311c03788bd0e52118c2268b1d0b7a143c049406f8a0a042c1c38c58807f017400c4039805a166400c805d025e0064016805d149202042d08df500de02f4154820912a200e421b8a8d036a2f04039803e807301bc10482a90b7637d405e8a8d036a01cc27485210072143c6778be70c390206016801900ba29242d082a904122544546806f037e37d405e808d036a01cc5f38283050a1a641808189058e105455d405d84b21092017ca5d12b21a645a0402d803200044428a491225006600c802d084a04bc0408c5f0fc612e43338d9917f60c6c05c4019805a2d4c016800112261684016805d0002244c16985990e5222f4212813f188e317c0178019044e2a8a02ec02d00de254415482090002244c6238c5f084a0d0c27180271bea06d401c8073087600fe5f386d080733b7c0468038806b387c6d6883b0baa204c3d7402789c60d0c1c085cf0c7a2ac42838599006a150c6128bd901a2009c01f83f31769009e2718ab10a0e07a4087803f1836332416d809b176900662dd805d050a387c19b8dad00322e945b58b8916f60b0428a889b0af6125a00cc27d0d9a009c52080191705009e1f78a5716ca2d840fa8463182203e4013402f93da273c4f3802f130d02e605c81871845028e1f7828316f60eea048c2f11831020617b881880fb2e0c5848829170d01c614187911a2a17542ec8813173501be3058a0280bb0c6c1ec8a34805b000402e802d0b46018e2d2805880bb00042d1814a805b168c016404980020172016c02d0002017402482ed0b3e04bc55780450bb6321c6fb8d1480bb25fc32b83730b3e276a02ccc4b1565015e2ed80558ec23452021c515008501466048a8e80933a0c4fd404595360bb44e340438a661bcc63c402f8cae0fba016c5a300022212013c28305121d241ad802c8037195c4bf4019853a0ab2007cb8f18262e2a003c6550cae2a3a000c569000e014400d80010032003c395881f029a07cc109802719f2210c1868b22804f006c0008019000e01440a681f30e56207c054822f19d60c3468e87b51646))) (q (q (ReplayFast.packedGroup 6 0x363c06080dd040e29fc5b888f513d6007c2d585e10dea0d746c1802b1b09037606883fb019605d445180e5112a35dc5e28d6f01ba096c67e803d0fe903763a1897081a303441fd80dd112a053206ec0d101ba2f1407240dd81a2037407080e50b3a038a072c14d07f5038e06883fb019605d46d7804f0526336c39388f51b3a29fc14e896c81c30fec66b804f0299037606883fb019605d41238bd11aed034606f80d101b9037e5e4828b0ce6166c5dd8e0705521a6c36b40dd81ba167c1188233002639443ba40dd99ae090406c8cc681a3091c12280d11aaa03662cf8bc481a3167c5e440cb9c220532063c00115aa0b9c4dc40c580020b9c4f740c38bb617644f140bf97a613d205dc2ed00020b9c43e40b98aa202142028437017d02d6000821a8147028c4f340a78ca60892052c51318ce131421540a380022bda050ce0102ea0a5426b409f80022ada003c653000d027608d8bb9122d02562ed866d1b5a0b2c60982d50b05024e2ef8738811b26bc4ee89df0c2a2742040c0010d1101f600083fa80eb25ec170898e80e304fc037c0010d5101ae09d81390142122a031c0010871016e3f7805a80bb15446d88e490eb1016e18f805480b3155c2e7822280a30c3413e404b82e6059460a404983ee266a001c32f000500b632d802c808b0e9433c848e808702b405082ae807f3804146817480731ad434140358ca619544dd402f81b20aba016c5cf1b65005e21385f6801f10cc0d140058ca60e32000c00f025e003c00b8e29000a1cac000802d149233ac0178cf30fd223dc01a80391a0a2fec25a82f70ff100e617b87fa806b24bc400881f100e006419187d8805b0014000802d006a166401740358b3e00b600280ab014e005c675800f1c5202a404f8001124a0b7c60d8d1d0cee1ed40178e250b422094395802f0fd223dc05580a7013e02a449287df00d201ac016806301e22fec0ac819702fa1fb2017c7fd05ee20f2016c8250146209441b88310fca304200cc4e51085005e0028001002e168c3e08810802f203417687fc801f003c2cc8005015602a4053809f002e249467583da802b1424683400f800a00043ed82f50ff900160028599002a04bc01f8005802a04bc00c8015001e389c31c867d005a0534020802f0b420aa4002402f80be013c62482de800b031c19f8349013a02ec73a8004805b0064007801500ba389c020820500b2231a007c0150002003c349812f0f8600b2007c015025e003c00085a50059003e00a812f0002006401680150cfa1f0c713814d008203c4268865f0d0e00bc62d803502620b7c08e800f0d8a0804239839d06b21cd46f8805f0071003e34d867d042638ec0f68461001e3734006400f8642195450a8043060e0f3c70f8dad001e13044688c1311a9010e50a8284806b053402086cb03d602b405880e90a461cd2017c67d0cbe11b46f38252802b00542cc80350032014407e8015021a02dc714804300a600bc1cf8d27116500be00c803500a20444078802f00b603f400a804300a600840a6867b0cbe08ac027804502560e7c22583c506ae024a022c11101e213a402d4043803200d4028811101e238a400a867b000223fc0178711008a010c16f832105ee358c5be4043895a006201fc0010b3e00b201ac001005a00be2cf8015805e006400a8e29180e00d417b82f91c5500d60a68e291c4e040409b866101e2301c038402f80320054714803f0b42006400a8e29029a389c08081370cee00fc31c804b180e0c5c0a4808d01de0bd432a8b7f0099005602185a10032010c31c8051002a00bc33182fb142623f4040402f8032005433180430c720174028820d040a04444af821905f5005602185a10032010c31c8049002a23e402e8051041a081401a808d0c72082415488f9005e17c43d78d2718f60fac03e402f8c7239ac0f98a13041201d40378655005e34ec026403584120aa447c895f006a147c6068c76802b014400c804301e2012431c80b9002a02945468c4d1a4e0252051c6630ca2366419882f701450296331837d0b9e03c431c8cd90b4202d42de81dd045a029467688130d4d02d60e180719b321e943a38150802b02e40218051003201741068205009218e400a80fd151a16841548209091a17c43d7851f181a360200ac37d0c72173c07885a1055223e402582090292005407780710b7a0774226884b016a1d741e240718caa13bc0e181d700e2304420f8d388173010c2e78051003201741068205009204444af8507089e168435c81d081470c443dc409591ee151a046c9c313da279c32a83ae81030bdc33186510ae20a0c6e887910f8a0e4c6e986fc80eb24fc592886d146a30ec14d869917d610645f3406f946a195421e40638a3e2fec04040498b46010e00c80010086012471380f1008a0bdc4a78b7d1a4e30dc3a58b1080bb053400c405b8002016c17b8b7d16be06f45c8405b938e27440de89ba80a3389c00c40498032382401f4045938e27845b389ba8087169400c803f1492000470486770cbe010c713805301e200840a98bb11c0e1a4c1af8359078a10dc0228db7045e012416f4045803200fc33b8043029a04ac52480530cbe389c0a98e070d260d7c5d88359078a106c21b89a50d3a09fc07880011c1214ec134804500930c845bb8b6d0d5e1f143a38b59067a2532022cb6d0b71) (ReplayFast.packedGroup 6 0x1f0a06cc6b504e9035605d80c188d2145c5388c790f8a1dc43ab83e5160502ee01580c1130900ae000899901aa00044cc80bb13da022c4eb802b139a036470489c081b30c94630408b8002266404582eb13d903561748866811700044cc83250116269c26889cd06da085a069c0010e4103462848116819b00041e140cb800223a2062c001167502460488ac08187158c43c40a78aba16d2045c0a711de0594000899909a2022c4e640c1800231ba053c0c110ce0ba405340c18a0a073c06080bb13d9030635a84d1017102ee0008d9c817313ac5248bed19121512053c001133100ae2d2859f13ca13444eb832500561f14554402b85a6169401582e910ce38244e08e290c1223ba04dc3250df21bc40df8cbd11d9024e62f80930b3e2a9a049cc5f0b4a2aac0008a61160e1f1c1d585a3154a0fa44be408d811a00044c882e112f9023600082e705da2982045c327042d015e04d82bd00ae27b2043c001010d0226581876f1b5a2c1a043cac305ce267a041cc05158101e62a883e080e31384271806e80cf0dac2a78b0303ce30ba030c5ff0f3a1e4c314858480bf1564110405785ce0122028c65f0cb201f2025c5d90a16174c05c4049800201c444c8a6b00922bc431c8a11133638247148add1242195418f8a110b42166457e8057014501260008a6b133601c444c8049142238a4025878d1595012e0008e2912420c4c329881700962bf4150805f15a6174c7048add00c2182401480510da22bac3c88369115e10dc281860100ce102457d85d501060f545878b7080bf000415083130ca6205c368843b15d60c1402d8adc8097000471489210626012c569805b1c122b7202dc36b0051012e17e8001065e1c9c71489210cbe382456e806115d6012c5a140498002266c44c804915fa071c3cd80a315f6157402d8e291241016e3cd8afb0ca6029c02d8ad2809f042427887b08093000444c8e2912420c7c00080490fce153c2ce80a2808f2e844208b128077000417a898c806f348453f403380020bd44c540298ca637b4142878903e60c1c3de40258cfe01ba009c9ff008d003605d8852801702640098037114600343b48cdb1a7e051c0058109020201bc01d87748017003400980371146002c3b48cda8017003400580990ee9002e04c800d0016004c01b88a31aca0af469f8029004a00cc33f88e90a7a1db2012ccfd00860aa409282550eda0092019c0370026228c00682bd0016359469f80291146003467e853d0eda00cc0128bad04aa3da421f40299d6a0c746ac8255047200a201dc75102722eb402140378ed2003400580370682026469a823f198100de6b2823f19b500ce00688e90e4e1db2009c175001b003419780131c521e32018c0c30555004e00683fd1c4d00462cf8862801b01f42d28011001a01f464683210016167c2078013005600b42ed8c131a961f2436683490c0100b64c082e11329004e00982ed005a176c03e82e70b3e2992016cc6f0c2500ae6378984802700c414680d48023003403e832f0b620c8400581af01a60cd414a828d0026017c2cf8011007607cc0158caf04ba134435a84fd0782168c2d286450cc22f1c1cc8a4f0a82143c016803105da09da018cd69047635fa016c007005a25cc4c28981166225fa016cc6f01863afc1628d1a805701f42d18c8d001a00440d78335051a1fcc2d8801300be073c197807d007607cc2cf82950d1a2ad410a818f031a2c3c3698bbd04de1a6c363802b18de0bb42e4808d166e2dba015c277157e365a008c00d035e0cd4146801300fa00442d1821104ae27a455a4013806600dc13582570023030417680c4801b01f4197800b0be60a5414688d300261c84018802b005a004409e86c709a21a6c657804101820034409821104ae203c185404180fe09ba016c5f3051a00b4197801300fa00c401d85a3042900ee1358079019a0c2a016c32f0be60a3400588d3002600c439080a9052a16c410780c104ae021c04581cf04e62ea4006402b80fa00ac016820f19a60302016c68d005a08541358079011100b62e8826f032a022465786b5005900c62f9828d002602b403e8bc30d8e1a6c01885a31a2500c603e85f3015a002c14688d30e422f0c363869b052a347c0af802b19921344009832f0b62083c00680c1045a095a015c041007609ac06540138be602b400e8013027e04d2009c01d0026002c2f9828d11a60a54056807d00620b84694804f17861b1c34d86b3199231bc0158996809f0074009800b0be60a34469829500fa0cbc1908a43009e04f406880d91c0e32bc09186470c8a19cc28081e903e226542ba81f30422264c5878487163e024c57c4031803a004c00585f3051a234c14a80ad00fa0cbc1908a4310a600c4027813d01a2381c32386450ce607c44c081f301b232bc091850103d215d44bf8211163e121c4c240d983162ad2068c6b5156a062c657404f803a004c1468295065e1b1c268869b195e332455a800d101e09ba018c01d00262f0c363869b0d6633244c28031005717646bf83491a95002e015800b0b3e08ca005c04f029a013c01580df01a2036443b80c11696381c339800b0462363c58780c30b4a0aaa06cc0d102ea228a065c2570183256c170895c809f0364015c0d107f601bc0658175027e228c0728daf03d62f1444a804f01520a4c2bc8d7719b6)) (q (ReplayFast.packedGroup 6 0x3e2034c06900f500662d18018824310ec347411f8d0a1b9208ecd751a5613cc6bc403f80fa009c01f411b804e033206bc02700d9022e013808a8027004c06b403f802600fa02cc01300b101ce00980728033004c00c40838026020a02bc01300ad012600980488147004c051409d8026027203bc01300ed04660098d5a822f004c4984113802623e2087c0130411042e0098726820f004c64f410580262e22081c01316e904060098b2481ff004c56940fb80262cba07cc013168103d60098b3481df004c53540ed80262762074c013100103960098b9c81c7004c56540e1802626a2066c0131369030e0098a02817f004c4b840b58026261a053c0131335022e00989ea8113004c490406d8026270a014c82f002719fc03e8e2700da19fc0658089013e01bc00080291a0a02d401385a1011613a40708de311ea004c2ab8cf30b8619443d0800b06ee166406184b5019a0a14320836706a20f1c24e85490a1e05840b280bf086e0c2c1e689a28053000447a80890cfe027c009806d0d1633cc2e1806f1c4e1e8408880290b421ae428680a681c3022433f809f01b318e403e40d795fa2bec30a8ad2812b05b404a8d2f03be01042ae828e809b01344e389ad082226da028c05102dd035602889a481a7014425140c980a2035a05bc05102d102ae02881ee8153014450b40a780a21a92052c02711420032023c0a500020dec22b8e09008d029605380a51072191c0d340a7814a029c1bd840b00e1029e052883908c2169436c85a30002115c053859f19ca241c0548093004e02ec4bf898107be25ea054c907004e122417081fd132a1f844c940a786f6000422b8046814b01bc558811100f9020601388a280ab015465a401d803a36aa01fc0810002266c2e6830b02c205d4190868d007e38042d8826f052a0294716861b09ae27646cd87a7146d0296000803f133617340ba832118ea1fcc4ec88f1023e28da040c5cd06161cfc138817680ff06e4184407b80f601fc0ba832b0616074c0b6809680e3009c069405b804e003202cca6b043a261a02ac7c90d9a386a026c027139100ce103873c804f0b9c176802705ee0122014c3d500b1009e0008029004e00a403880010b4a00cc00085a50052168c577859f15ea01c42a7814d03e61f9a019c3191c2a247a013c5a5004d00a6038800100b600a4019888f1c12167c5668ad10caa071c2ed8acf009a18e450340298b46000403880a51c12167c040802915da029c1d74029800217ec052859f00e2382404081c715b200a432186450cea38a45708de5123a1824113879115ce386c35a8683191e283402a8af2805302942cf8001038e0a840388e0915b20204276825d1c0e2b9c34d869d014e00a45e786d106d21d5421b8401078e319a02dc5a300b602962cf80a50002071c17a8890814b000417a889280b7000403885a31c12167c04080a7050602941d7805b15d9029e2cf8071000238546f281c70632246a052c001082a2b62040c6530caa2b5a038c2ed00020204535859f14ca169453481c70b46298a00cc809180e01c43958ce7100e1fb4679882300322072038c071020a02942378dc3029901c61c08177041a08140388a5e814b0e0404dca2b00dd01563f7805480e72a2448b8073140502560538d2e806f000c063402180f601fc042816b02da2fd401b8021014e0322044c081000219fc031843880db020433f80639c5201ba025c06d015202ac23e40038096000c037404b8096000c264800108da19d43e1869d08d60eb4247404b800616b434e87c300dd0086010804a8007000c2d6869d04ea11b4515807c8097171c2b2804a8007000c5bc8de908ae000c236826104da1a6c13a807c80070004001806301120dd423682610cba02546f381290045025609486750002018c044837508da0984011820100f902265fc815680c704a46f480011b560cba001c45700021a3434586970b5a0a04001404b848633d41114039812a2f3a00dc6530035003e05580b7001d009e17a82e7112d0096236848e802303ec34e8274801b034c0a6802510be004406c8861004e003432981f3164621942e282850fce0d442a6862d014a301c42d4025807202ec012801101b2218401388651d0a012c0f28850804b0044013868b0b8a1c240124011807202ec06c886110b2009403180d50021018e00680d910c2116c57280108073169401240278072009c4344039801a03644308653029a167c0f985e310c5009e06c806310c10036013885b001a0c646038844804f009c012c02510d1009e006865f01b221843e98319062e0c34422885110ae1b74346802710ba169405d80390ba6012c5f78865014e028447982010a5100e623c8317061a215c346802710ba13542d280bb0072217c4288319108a003406c886110b2116c5f280df072e1e444328c2d00cf175426b403990a2003406c88610d6a167c01c8e2310c6116c0448854804f0c3442b868d062e214418c884508f2003432f80d910c2009c42c845b01be1d943e2809b10be167c06b886300ce02ea04dc51509661eea013c493061a215c346831710a20c64422800d01b21f4c01c885f0136215433b814d004e1f5c71340df8ee235b461f83b4801b0c5400640d98b4601ba06ac5fb01aa217406f80d910bd037e2fd83e317ca18fc2fd80d510ba0da406ec6370d3a) (q (ReplayFast.packedGroup 6 0x14200fc5db0c021e443c78a471b5a06946e2401d862a0c6447340058b4a001200cc0b90009005e5d68004802b13b400240138d6a0012008c027000201d2007c3af132900362688004801700040028015004e003c00180110016003426c8bad0176004c06380870caa0c3400b89d10b2e0ebc4e94017800a005401380130022021c186800f1322002c00684d9175a02ec01c859f13a5004e0028027001e002c00684d9175a004400e85a30b3e004c0848003004e00d405d88eb075e000c01a89950cda373a009c005001e009c005800d0b3e168c26c8bad01761e2c34d8011003a05dc0f9801313b626544d1866d061a0d9452387e713c61f1424a4013800a0074013800f0016003426c8bad0176168c0bb81f30006004401a8b1f1342264c186811480170014008832f001e000c013801d002a04fc00980a50982002c0e081d709aa34fa005c005001e13540028015027e029400780030026130400586c70d3a28ba008c005001e000c01380151c4e135400580111c2a003405284c100270ba401d401181d60064713400f80260cbc0078013065e00447134013800a009c00e8015002600842d2802b09da005c2d1801f015a02bc0dd81ad008617dc5ea8d37132227444e983470071007e21f8e26802f0f0400f80170299007e0098015035a036c71481d8802f00140098e09004e168c01a8437002a1694276802b00421ba400e8bc31a3e057c6c380ad00860fc4084810d002e008c00f85c50ba600c46f1879c803f3824013803504de378c6f9801e804702b400b83f1008602bc21b802707ee0ffc664811d0062134a010c59f0009004e013801d0026003200ec0010d0a020200ac015064205d40008081002b009c00280150b46097433984eb1c12000426880350042140c007801c8043001400a84d10d6a02e40a78e26803f00c43ce401d85c6358c026401981fa36aa00ac005000213445cf8001000a134402d8013974201ac65481408023054c075400f9c4e1da404c86e900fd00262d1800580fa0014704806e800b001402b80c501ae00840658021001e195418c80090002009c024810b01c2325408a80110baa028c08d855d102629fc0d4809f1a8e02fa004c0210196035c004808b0caa1764010811705061f1465a801905120dc4191877f0c621b02004c08b0bb2001401080d70caa002408982830f22043c30040118cda0044009877e802319b43bf85d50bb23514045400580fa001403780110b42013a008c02700da195415e804901961c7400880e0800b009c0368655057a0124192806f002a17342d080e1013e0c34002801d0e3a032a00ec50b010a04240ce8161057500160748053003e00cc32a866d019a0dac3bf85d5199200140f987b104d9006600080e2802b00fc004c001003205d42d8800901b200542e3804b013e00945fa8a3d03e600f400e8cf700460c2c2f780e70146389c0838d42804b00640ba8c8d019d00660ba801507ba1cfc27c401580ae022c0048001002a176403b831900aa022200ac00100ae036404f808b0ca6387c6d6811f0cda00ba008c021001f1e3403e400580f2022a001c00f0b42000c2ce800e8007001400a84c91616000c0898005002a027c051854f0f12001423683690135003e00280111472169c008800f09920014000846d008a28cc03e401188da0004008800f099201140888015800a01f2008c0050b4e0014051800f01e213240018047000211b400c8381002a341c047809d0d46004432b8717004a07cc6b0805f0ab601bc3a9869e804b0b2401382b3014d004604e8029012202d407780c300b201cc14e80610da2020c2038be0801f001403784c90d221a5c002846d0d7a0e0c35f87a900020eb42d38cab0cf204b4094800f0a4500160028010801f02c4054800e800b09d4020869d0b5a0dd41b48693006e000c2d18675004a08442d282a908da293405e80010b3e02ac1de82370e56353c079800500a325fc170899280831a742d68693006e000c2d18675004a08442d282a908da293405e80010b3e02ac1d683bd046e12bc00d80bb1146143c70f8dad0d62385c2ed8994804b19d42658001004900de26580010cea38240088025804a0eb406e40298052024a017c027014d00a609080908043018c03e40138bb6028a004c68d00260324282872b061605ac0b681750012022c2e38095004200a4194806907ba00bc15782871bae025c2738d1701ee19ec028880501aa121406984768053171c39584f902b60102004c30b002605d4190816b02c21a3406480d9013e16a40008c8d066a13e42fa82910fe6002401b802900060c0c02e83c90bb21b94726857280bb03fc03d805c8053154412a82fd0bb200a407f805d80aa0332014c5d907920ac465c8d7b1ae2359c28d851900520a8c03240378616004c0ba816b000213e43f98335052216a434680c9191a17d4190816d02c21cac07c80370792283c03e80a30dba0d8a01bc217020900862e3872b0042325a009c30b007e004c072816d02c21ae405b807d01a2036404f80ed01ea0464063846501be01743c8808b00ce386a009c07d000200fc0b080a10166144c0458013184e1f143ab8c5712aa03ec1e485e50ade314c01b81028083010427340fb81f6000c08040b38e56174c28580850dba097c6968263088a11440ba873f01660a343f9407b8bb2) (ReplayFast.packedGroup 3 0x2002c00a807080030004002800b004200340018011004e02ec2ed80090046001c046889b0f921b34300800d068a0f7a003c00b0042003401380bb0006004400480230036001c281800f018225da003c00b00e2004c010800d004e02ec2ed8003000e002400d80190396005c2938540802f002c01380710026000c00c81cf003a10dc3ce400d804e00b2003cc8d02ea009c451800b03f6009c00580030022002400d8d628007000400b800d0016008400480270176000c00380270046003c4c0801f068a0eba007c02705c20c540074023804e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31239 : (runProg 6 (evenMask 217) (s31239,get4 s31239 0) p31239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h45 h46 h54 h63 h64 h75 h84 h85 h89 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31239 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4184 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z5205,Z895,Z895⟩,⟨Z1971,Z6128,Z1971,Z1971⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z291,Z4790,Z291,Z291⟩,⟨(R u7 Z1143 7),Z5367,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),Z6576,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u28 Z3081 28)⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨Z1455,Z5546,Z1455,Z1455⟩,⟨(R u126 Z2386 126),Z7055,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨Z663,(R Z5083 u84 84),Z663,Z663⟩,⟨(R u100 Z1752 100),Z5808,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2634 u52 52),Z7731,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4544,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,Z5262,Z940,Z940⟩,⟨(R u71 Z2007 71),Z6281,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z320 71),Z4849,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u32 Z1200 32),Z5387,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u75 Z2224 75),Z6661,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u126 Z3205 126)⟩,⟨⟨Z490,Z4964,Z490,Z490⟩,⟨Z1553,Z5713,Z1553,Z1553⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7295 u85 85),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3613⟩,⟨⟨Z705,(R Z5109 u84 84),Z705,Z705⟩,⟨(R u100 Z1796 100),Z5858,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u116 (R u100 Z2704 100) 116),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z981 28),Z5283,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2054,Z6372,Z2054,Z2054⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z340 7),Z4872,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1291 28),Z5415,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2255,Z6789,Z2255,Z2255⟩,Z3320⟩,⟨⟨(R u28 Z558 28),Z5024,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5750,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2501,Z7458,Z2501,Z2501⟩,Z3691⟩,⟨⟨(R u32 Z770 32),(R Z5154 u84 84),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5976,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u126 Z2800 126),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1087,Z5320,Z1087,Z1087⟩,⟨Z2083,(R Z6464 u85 85),Z2083,Z2083⟩,Z3018⟩,⟨⟨Z387,Z4899,Z387,Z387⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5476,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u100 Z2282 100),(R Z6889 u85 85),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3384⟩,⟨⟨Z599,(R Z5062 u84 84),Z599,Z599⟩,⟨(R u65 Z1701 65),Z5779,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7584,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z5181 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u109 109),Z6049,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u63 Z2839 63),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4256,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z5215,Z908,Z908⟩,⟨Z1976,Z6236,Z1976,Z1976⟩,Z2907⟩,⟨⟨Z295,Z4795,Z295,Z295⟩,⟨(R u7 Z1149 7),Z5371,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,Z6592,Z2183,Z2183⟩,(R Z3120 u92 92)⟩,⟨⟨Z478,Z4941,Z478,Z478⟩,⟨(R (R Z1497 u85 85) u94 94),Z5557,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u126 Z2393 126),(R Z7070 u85 85),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩,⟨⟨(R Z678 u46 46),(R Z5088 u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1756,Z5814,Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z7787,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5268,Z958,Z958⟩,⟨(R u71 Z2016 71),Z6300,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z325 71),Z4855,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5399,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u75 Z2230 75),Z6680,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u75 Z523 75),Z4973,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1590,Z5719,Z1590,Z1590⟩,⟨Z2454,(R Z7334 u85 85),Z2454,Z2454⟩,Z3632⟩,⟨⟨(R u7 Z725 7),(R Z5113 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u67 67),Z5878,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2719,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z993 u52 52),Z5295,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2059,Z6400,Z2059,Z2059⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z344 7),Z4884,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1313,Z5428,Z1313,Z1313⟩,⟨(R u100 Z2270 100),(R Z6806 u85 85),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3331⟩,⟨⟨Z564,Z5039,Z564,Z564⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5757,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2505,Z7465,Z2505,Z2505⟩,Z3710⟩,⟨⟨Z788,(R Z5160 u84 84),Z788,Z788⟩,⟨(R u45 Z1879 45),Z5996,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u126 Z2809 126),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4766 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5324,Z1114,Z1114⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6480 u85 85),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z422 65),(R Z4906 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5491,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u100 Z2286 100),Z6932,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3415⟩,⟨⟨Z620,(R Z5067 u84 84),Z620,Z620⟩,⟨Z1712,Z5784,Z1712,Z1712⟩,⟨Z2560,Z7629,Z2560,Z2560⟩,Z3761⟩,⟨⟨(R u1 Z830 1),(R Z5187 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1931,Z6060,Z1931,Z1931⟩,Z2854,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4308,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z912 u84 84),Z5220,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u7 Z1986 7),Z6252,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z304 7),Z4807,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5377,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,Z6620,Z2188,Z2188⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z482,Z4947,Z482,Z482⟩,⟨(R u62 Z1509 62),Z5575,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u45 Z2402 45),Z7087,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3531⟩,⟨⟨Z683,(R Z5095 u84 84),Z683,Z683⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨Z2658,Z7795,Z2658,Z2658⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4584,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5273,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2022 71),Z6320,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z332 71),Z4861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5404,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2242,Z6713,Z2242,Z2242⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u75 Z535 75),Z4977,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5734,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2472,Z7367,Z2472,Z2472⟩,Z3645⟩,⟨⟨(R u71 Z740 71),(R Z5143 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5926,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R (R Z2741 u54 54) u61 61),Z3868⟩⟩,⟨⟨⟨Z158,(R Z4751 u84 84),Z158,Z158⟩,⟨Z1047,Z5301,Z1047,Z1047⟩,⟨(R u100 Z2069 100),Z6420,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z364 71),Z4889,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5459,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2274,Z6817,Z2274,Z2274⟩,Z3351⟩,⟨⟨(R u75 Z574 75),Z5047,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u1 Z1668 1),Z5769,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R Z7508 u85 85),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩,⟨⟨Z799,(R Z5172 u84 84),Z799,Z799⟩,⟨Z1898,Z6012,Z1898,Z1898⟩,(R u126 Z2816 126),Z3976⟩⟩,⟨⟨⟨Z263,Z4777,Z263,Z263⟩,⟨(R (R Z1127 u85 85) u94 94),Z5331,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u121 Z2119 121),Z6508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z440,(R Z4919 u84 84),Z440,Z440⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5497,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u45 Z2308 45),Z6953,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3452⟩,⟨⟨(R Z647 u109 109),(R Z5071 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1735 u36 36),Z5798,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7677 u85 85),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3776⟩,⟨⟨(R (R Z859 u85 85) u89 89),Z5194,(R (R Z859 u85 85) u89 89),(R (R Z859 u85 85) u89 89)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6076,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2872 u127 127),(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4396,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z916 u84 84),Z5233,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1993 7),Z6268,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u7 Z314 7),Z4811,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z5383,Z1182,Z1182⟩,⟨(R Z2212 u11 11),Z6640,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u126 Z3200 126)⟩,⟨⟨Z486,Z4952,Z486,Z486⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5581,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u63 (R u45 Z2415 45) 63),Z7164,(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,Z3569⟩,⟨⟨(R Z701 u94 94),(R Z5099 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1790 u36 36),Z5847,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u116 (R u100 Z2695 100) 116),Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4660,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5279,Z973,Z973⟩,⟨Z2038,Z6340,Z2038,Z2038⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z336 7),Z4865,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),Z5409,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,Z6733,Z2248,Z2248⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z5016,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5743,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7440,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3668⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5150 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5956,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R Z2767 u85 85),Z3876⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4757 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1078,Z5307,Z1078,Z1078⟩,⟨(R u100 Z2073 100),Z6440,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z368 71),Z4894,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1359,Z5468,Z1359,Z1359⟩,⟨Z2278,Z6838,Z2278,Z2278⟩,Z3372⟩,⟨⟨(R u75 Z581 75),Z5054,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u65 Z1694 65),Z5774,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7535,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨(R Z808 u96 96),(R Z5176 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1919 u109 109),Z6032,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u63 Z2827 63),Z4024⟩⟩,⟨⟨⟨Z270,Z4781,Z270,Z270⟩,⟨(R u7 Z1135 7),Z5337,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6524,Z2136,Z2136⟩,(R u121 Z3058 121)⟩,⟨⟨Z459,Z4926,Z459,Z459⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5503,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),(R Z6978 u85 85),(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,Z3495⟩,⟨⟨Z652,(R Z5078 u84 84),Z652,Z652⟩,⟨Z1743,Z5803,Z1743,Z1743⟩,⟨Z2613,Z7702,Z2613,Z2613⟩,Z3783⟩,⟨⟨Z879,Z5201,Z879,Z879⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,(R Z2877 u127 127),(R Z4152 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4200,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z5206,Z897,Z897⟩,⟨Z1972,Z6133,Z1972,Z1972⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z292,Z4792,Z292,Z292⟩,⟨(R u7 Z1145 7),Z5368,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u46 46),Z6580,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z473,Z4934,Z473,Z473⟩,⟨Z1461,Z5547,Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R Z7056 u85 85),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3508⟩,⟨⟨(R Z675 u46 46),(R Z5084 u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u100 Z1753 100),Z5809,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2635 u52 52),Z7772,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3801⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4548,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z942,Z5264,Z942,Z942⟩,⟨(R u71 Z2010 71),Z6284,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2924⟩,⟨⟨(R u71 Z321 71),Z4850,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1202 32),Z5388,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u75 Z2225 75),Z6664,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u126 Z3207 126)⟩,⟨⟨Z491,Z4968,Z491,Z491⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5714,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7298,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3615⟩,⟨⟨(R u7 Z707 7),(R Z5110 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1797 100),Z5864,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u116 (R u100 Z2706 100) 116),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z5292,Z982,Z982⟩,⟨(R Z2055 u36 36),Z6380,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z341 7),Z4873,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1299 28),Z5424,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2258,Z6793,Z2258,Z2258⟩,Z3322⟩,⟨⟨(R u28 Z560 28),Z5026,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 Z1614 32),Z5754,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2502,Z7460,Z2502,Z2502⟩,Z3696⟩,⟨⟨Z771,(R Z5155 u84 84),Z771,Z771⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5980,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u126 Z2803 126),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4763 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5321,Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z6468 u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u1 Z392 1),Z4901,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1397 28),Z5477,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2283 100),Z6918,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3385⟩,⟨⟨(R u45 Z606 45),(R Z5063 u84 84),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u65 Z1703 65),Z5780,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z7587,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3758⟩,⟨⟨(R u1 Z817 1),(R Z5183 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,(R u63 Z2840 63),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4260,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z5216,Z909,Z909⟩,⟨Z1977,Z6240,Z1977,Z1977⟩,Z2908⟩,⟨⟨Z296,Z4796,Z296,Z296⟩,⟨(R u71 Z1161 71),Z5373,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z6600,Z2185,Z2185⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z479,Z4942,Z479,Z479⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z5568,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨(R u126 Z2394 126),Z7073,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩,⟨⟨Z679,(R Z5091 u84 84),Z679,Z679⟩,⟨Z1757,Z5838,Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z7788,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4576,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,Z5270,Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z6304 u85 85),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z326 71),Z4856,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1231 u84 84),Z5400,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2232,Z6688,Z2232,Z2232⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u75 Z525 75),Z4974,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1591,Z5721,Z1591,Z1591⟩,⟨Z2459,Z7344,Z2459,Z2459⟩,Z3633⟩,⟨⟨(R u71 Z733 71),(R Z5138 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1845 100),Z5890,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2735,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4742,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z5296,Z1032,Z1032⟩,⟨(R u100 Z2061 100),(R Z6404 u85 85),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z361 71),Z4885,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5429,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2271,Z6807,Z2271,Z2271⟩,Z3333⟩,⟨⟨(R u28 Z565 28),Z5040,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5758,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2506,Z7485,Z2506,Z2506⟩,Z3712⟩,⟨⟨Z791,(R Z5161 u84 84),Z791,Z791⟩,⟨(R u45 Z1885 45),Z6000,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u126 Z2812 126),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4768,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1123 u85 85) u94 94),Z5325,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z6484 u85 85),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4907 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5492,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2287,Z6933,Z2287,Z2287⟩,Z3443⟩,⟨⟨Z628,(R Z5068 u84 84),Z628,Z628⟩,⟨Z1729,Z5786,Z1729,Z1729⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7634 u85 85),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3762⟩,⟨⟨(R u65 Z840 65),(R Z5188 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z6065,Z1937,Z1937⟩,Z2855,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z5224,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),Z6257,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2913⟩,⟨⟨(R u7 Z306 7),Z4808,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5378,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,(R u126 Z3195 126)⟩,⟨⟨Z483,Z4948,Z483,Z483⟩,⟨(R u62 Z1510 62),Z5577,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 (R u45 Z2404 45) 63),Z7088,(R u63 (R u45 Z2404 45) 63),(R u63 (R u45 Z2404 45) 63)⟩,Z3534⟩,⟨⟨Z685,(R Z5096 u84 84),Z685,Z685⟩,⟨(R Z1787 u36 36),Z5843,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2665,Z7809,Z2665,Z2665⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5274,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),Z6324,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4862,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1239 57),Z5405,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z6715,Z2243,Z2243⟩,(R u126 Z3301 126)⟩,⟨⟨(R u75 Z538 75),Z5008,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5735,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7369,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5144 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u100 Z1851 100),Z5930,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2744 u54 54) u61 61),Z3873⟩⟩,⟨⟨⟨Z162,(R Z4752 u84 84),Z162,Z162⟩,⟨Z1049,Z5303,Z1049,Z1049⟩,⟨Z2070,Z6424,Z2070,Z2070⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z365 71),Z4890,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨Z2275,(R Z6818 u85 85),Z2275,Z2275⟩,Z3352⟩,⟨⟨(R u75 Z576 75),Z5049,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u1 Z1672 1),Z5770,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z7516,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨Z802,(R Z5173 u84 84),Z802,Z802⟩,⟨Z1900,Z6016,Z1900,Z1900⟩,(R u126 Z2818 126),(R Z3980 u84 84)⟩⟩,⟨⟨⟨Z267,Z4778,Z267,Z267⟩,⟨(R Z1128 u94 94),Z5333,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),Z6512,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z452,Z4921,Z452,Z452⟩,⟨(R u28 Z1409 28),Z5499,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u45 Z2310 45),Z6955,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3456⟩,⟨⟨(R Z649 u109 109),(R Z5073 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u100 Z1739 100),Z5799,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u116 Z2599 116),(R Z7679 u85 85),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3778⟩,⟨⟨Z864,Z5197,Z864,Z864⟩,⟨Z1951,Z6080,Z1951,Z1951⟩,(R Z2873 u127 127),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4405,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5258,Z917,Z917⟩,⟨(R u7 Z1995 7),Z6272,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2920⟩,⟨⟨(R u7 Z315 7),Z4821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u32 Z1193 32),Z5384,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u75 Z2219 75),Z6644,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u126 Z3201 126)⟩,⟨⟨Z487,Z4960,Z487,Z487⟩,⟨(R u62 Z1518 62),Z5582,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 (R u45 Z2417 45) 63),Z7169,(R u63 (R u45 Z2417 45) 63),(R u63 (R u45 Z2417 45) 63)⟩,Z3570⟩,⟨⟨(R Z702 u94 94),(R Z5100 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,Z5848,Z1791,Z1791⟩,(R u116 Z2697 116),Z3832⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z975 28),Z5280,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2044,Z6348,Z2044,Z2044⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z337 7),Z4866,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5410,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,Z6739,Z2249,Z2249⟩,Z3317⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z5017,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u32 Z1608 32),Z5744,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2485,Z7441,Z2485,Z2485⟩,Z3675⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5151 u84 84),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u100 Z1859 100),Z5960,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2769 u85 85),Z3877⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4758 u84 84),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1079,Z5308,Z1079,Z1079⟩,⟨(R u100 Z2074 100),Z6448,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z369 71),Z4895,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u75 Z1384 75),Z5469,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u100 Z2279 100),Z6852,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3375⟩,⟨⟨Z583,(R Z5057 u84 84),Z583,Z583⟩,⟨(R u65 Z1695 65),Z5775,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z7558,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨(R Z809 u96 96),(R Z5178 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1920,Z6040,Z1920,Z1920⟩,(R u63 Z2830 63),Z4028⟩⟩,⟨⟨⟨Z287,Z4782,Z287,Z287⟩,⟨(R u7 Z1137 7),Z5338,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6529,Z2151,Z2151⟩,(R u121 Z3059 121)⟩,⟨⟨Z461,Z4927,Z461,Z461⟩,⟨(R u28 Z1414 28),Z5504,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),Z6988,(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z653,(R Z5079 u84 84),Z653,Z653⟩,⟨(R u100 Z1749 100),Z5804,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2625,Z7722,Z2625,Z2625⟩,Z3784⟩,⟨⟨Z882,Z5202,Z882,Z882⟩,⟨Z1959,Z6108,Z1959,Z1959⟩,Z2878,(R Z4156 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z5208,Z899,Z899⟩,⟨Z1974,Z6160,Z1974,Z1974⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z293,Z4793,Z293,Z293⟩,⟨(R u7 Z1146 7),Z5369,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,Z6584,Z2166,Z2166⟩,Z3103⟩,⟨⟨Z476,Z4935,Z476,Z476⟩,⟨(R Z1470 u61 61),Z5549,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2390 126),Z7068,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3509⟩,⟨⟨(R Z676 u46 46),(R Z5085 u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1754 100),Z5811,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 Z2640 116),Z7778,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4556,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5265,Z943,Z943⟩,⟨(R u71 Z2012 71),Z6292,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2928⟩,⟨⟨(R u71 Z322 71),Z4852,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,Z5397,Z1205,Z1205⟩,⟨Z2226,Z6672,Z2226,Z2226⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z492,Z4969,Z492,Z492⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5715,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2452 u127 127),(R Z7308 u85 85),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3619⟩,⟨⟨(R u7 Z719 7),(R Z5111 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1799 100),Z5866,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u116 (R u100 Z2709 100) 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4733 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z984 28),Z5293,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u100 Z2057 100),Z6384,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z342 7),Z4874,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1300 28),Z5426,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2261,Z6795,Z2261,Z2261⟩,Z3326⟩,⟨⟨(R u28 Z562 28),Z5027,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5755,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2503,Z7463,Z2503,Z2503⟩,Z3707⟩,⟨⟨(R u32 Z774 32),(R Z5158 u84 84),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1866 100),(R Z5984 u85 85),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2806 126),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4764 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u54 54),Z5322,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z6472 u85 85),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4904 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u28 Z1398 28),Z5479,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2284,Z6919,Z2284,Z2284⟩,Z3388⟩,⟨⟨(R u45 Z609 45),(R Z5064 u84 84),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u65 Z1704 65),Z5781,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7601,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3759⟩,⟨⟨(R u1 Z823 1),(R Z5184 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z6056 u85 85),Z1925,Z1925⟩,Z2848,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4292,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z5217,Z910,Z910⟩,⟨(R u7 Z1981 7),Z6244,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u116 Z2909 116)⟩,⟨⟨Z297,Z4797,Z297,Z297⟩,⟨(R u71 Z1163 71),Z5375,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z6604,Z2186,Z2186⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z480,Z4945,Z480,Z480⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5570,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2396 u109 109),Z7077,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3524⟩,⟨⟨Z680,(R Z5092 u84 84),Z680,Z680⟩,⟨Z1758,Z5839,Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z7791,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4580,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5271,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),Z6308,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z330 71),Z4857,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1232 u96 96),Z5401,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u75 Z2233 75),Z6700,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u75 Z526 75),Z4975,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R Z1600 u96 96),Z5722,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2461,Z7364,Z2461,Z2461⟩,Z3642⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5139 u84 84),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5898,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2738,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4745,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5299,Z1044,Z1044⟩,⟨(R u100 Z2067 100),Z6408,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z362 71),Z4886,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5454,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2272,Z6812,Z2272,Z2272⟩,Z3335⟩,⟨⟨(R u28 Z566 28),Z5044,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨Z2507,Z7490,Z2507,Z2507⟩,Z3713⟩,⟨⟨Z795,(R Z5162 u84 84),Z795,Z795⟩,⟨(R u45 Z1888 45),Z6004,(R u45 Z1888 45),(R u45 Z1888 45)⟩,(R u126 Z2813 126),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4773,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1124 u85 85) u94 94),Z5329,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u121 Z2112 121),(R Z6492 u85 85),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4914 u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5494,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2288 100),(R Z6934 u85 85),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3445⟩,⟨⟨Z631,(R Z5069 u84 84),Z631,Z631⟩,⟨Z1732,Z5796,Z1732,Z1732⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7639 u85 85),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3763⟩,⟨⟨(R u65 Z847 65),(R Z5190 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6068,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2863,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4344,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z914 u84 84),Z5229,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u7 Z1990 7),Z6260,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2914⟩,⟨⟨(R u7 Z308 7),Z4809,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5379,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6632,Z2194,Z2194⟩,(R u126 Z3197 126)⟩,⟨⟨Z484,Z4949,Z484,Z484⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5578,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u63 Z2407 63),Z7090,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3545⟩,⟨⟨Z689,(R Z5097 u84 84),Z689,Z689⟩,⟨(R Z1788 u36 36),Z5844,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2693 116),Z7812,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4608,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,Z5275,Z971,Z971⟩,⟨Z2024,Z6328,Z2024,Z2024⟩,(R u57 Z2946 57)⟩,⟨⟨Z334,Z4863,Z334,Z334⟩,⟨(R u57 Z1242 57),Z5406,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z6716,Z2245,Z2245⟩,(R u126 Z3302 126)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5010,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5736,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7419,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u71 Z745 71),(R Z5146 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5942,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2746,Z3874⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4753 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1076,Z5304,Z1076,Z1076⟩,⟨Z2071,Z6428,Z2071,Z2071⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z366 71),Z4891,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1346 28),Z5466,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2276 100),Z6833,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3353⟩,⟨⟨(R u75 Z577 75),Z5051,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u1 Z1674 1),Z5771,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z7518,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R Z805 u96 96),(R Z5174 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1903,Z6020,Z1903,Z1903⟩,Z2825,Z4008⟩⟩,⟨⟨⟨Z268,Z4779,Z268,Z268⟩,⟨Z1129,Z5334,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6516,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z453,Z4922,Z453,Z453⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5500,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u45 Z2313 45),Z6956,(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3458⟩,⟨⟨(R Z650 u109 109),(R Z5074 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u100 Z1740 100),Z5800,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2602 116),Z7699,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3780⟩,⟨⟨Z875,Z5198,Z875,Z875⟩,⟨Z1952,Z6084,Z1952,Z1952⟩,(R Z2875 u127 127),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5259,Z926,Z926⟩,⟨(R u7 Z1996 7),Z6276,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u7 Z317 7),Z4822,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1195,Z5385,Z1195,Z1195⟩,⟨Z2220,Z6652,Z2220,Z2220⟩,(R u126 Z3202 126)⟩,⟨⟨Z488,Z4961,Z488,Z488⟩,⟨(R u62 Z1519 62),Z5710,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2432,Z7293,Z2432,Z2432⟩,Z3589⟩,⟨⟨(R Z703 u94 94),(R Z5105 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1793 100),Z5850,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 (R u100 Z2698 100) 116),Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,Z5281,Z976,Z976⟩,⟨(R Z2052 u36 36),(R Z6356 u85 85),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z338 7),Z4869,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,Z5412,Z1288,Z1288⟩,⟨Z2252,Z6764,Z2252,Z2252⟩,Z3318⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5018,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u32 Z1609 32),Z5745,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2487,Z7456,Z2487,Z2487⟩,Z3677⟩,⟨⟨(R u71 Z751 71),(R Z5152 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5968,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R Z2770 u85 85),Z3878⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4759 u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1081,Z5310,Z1081,Z1081⟩,⟨Z2076,(R Z6452 u85 85),Z2076,Z2076⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z370 71),Z4896,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u75 Z1386 75),Z5471,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2280,Z6887,Z2280,Z2280⟩,Z3378⟩,⟨⟨Z585,(R Z5058 u84 84),Z585,Z585⟩,⟨(R u65 Z1698 65),Z5776,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),(R Z7567 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3739⟩,⟨⟨(R Z810 u96 96),(R Z5179 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1921 u109 109),Z6044,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u63 Z2834 63),Z4036⟩⟩,⟨⟨⟨Z289,Z4784,Z289,Z289⟩,⟨(R u7 Z1139 7),Z5364,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u46 46),Z6532,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3060 121)⟩,⟨⟨Z469,Z4928,Z469,Z469⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7005,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3500⟩,⟨⟨Z654,(R Z5081 u84 84),Z654,Z654⟩,⟨(R u100 Z1750 100),Z5805,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2630,Z7727,Z2630,Z2630⟩,Z3786⟩,⟨⟨Z884,Z5203,Z884,Z884⟩,⟨Z1963,Z6112,Z1963,Z1963⟩,Z2888,(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z5211,Z907,Z907⟩,⟨Z1975,Z6168,Z1975,Z1975⟩,(R u116 Z2905 116)⟩,⟨⟨Z294,Z4794,Z294,Z294⟩,⟨(R u7 Z1148 7),Z5370,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6588,Z2177,Z2177⟩,(R u116 Z3114 116)⟩,⟨⟨Z477,Z4938,Z477,Z477⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5554,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨(R u126 Z2391 126),Z7069,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3517⟩,⟨⟨(R Z677 u46 46),(R Z5086 u84 84),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1755,Z5812,Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z7783,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z5266,Z954,Z954⟩,⟨(R u71 Z2013 71),Z6296,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z324 71),Z4853,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5398,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u75 Z2228 75),Z6676,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u75 Z522 75),Z4970,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u63 Z1566 63),Z5718,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7309,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R Z5112 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,Z5869,Z1805,Z1805⟩,(R u116 (R Z2714 u84 84) 116),Z3860⟩⟩,⟨⟨⟨Z87,Z4734,Z87,Z87⟩,⟨(R u28 Z987 28),Z5294,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2058,Z6392,Z2058,Z2058⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z343 7),Z4883,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1302 28),Z5427,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2269,Z6802,Z2269,Z2269⟩,Z3328⟩,⟨⟨(R u28 Z563 28),Z5037,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5756,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2504,Z7464,Z2504,Z2504⟩,Z3708⟩,⟨⟨(R u32 Z777 32),(R Z5159 u84 84),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,(R u126 Z2807 126),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4765 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u54 54),Z5323,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2093 57),(R Z6476 u85 85),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z418 65),(R Z4905 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5489,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u100 Z2285 100),(R Z6920 u85 85),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3390⟩,⟨⟨(R u45 Z615 45),(R Z5066 u84 84),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1706,Z5783,Z1706,Z1706⟩,⟨Z2556,Z7622,Z2556,Z2556⟩,Z3760⟩,⟨⟨(R u1 Z828 1),(R Z5185 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,Z6057,Z1928,Z1928⟩,Z2852,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4299,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z911 u84 84),Z5218,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6248 u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u116 Z2910 116)⟩,⟨⟨Z298,Z4802,Z298,Z298⟩,⟨(R u71 Z1165 71),Z5376,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z6612,Z2187,Z2187⟩,(R u62 Z3190 62)⟩,⟨⟨Z481,Z4946,Z481,Z481⟩,⟨(R u62 Z1507 62),Z5573,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2401,Z7079,Z2401,Z2401⟩,Z3525⟩,⟨⟨Z682,(R Z5093 u84 84),Z682,Z682⟩,⟨Z1763,Z5840,Z1763,Z1763⟩,⟨(R u116 Z2649 116),Z7793,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4581,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5272,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2021 71),Z6316,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z331 71),Z4859,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5403,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2236,Z6708,Z2236,Z2236⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u75 Z529 75),Z4976,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5723,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2463,Z7366,Z2463,Z2463⟩,Z3644⟩,⟨⟨(R u71 Z739 71),(R Z5142 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1848 100),Z5918,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2740 u54 54) u61 61),Z3866⟩⟩,⟨⟨⟨Z141,Z4749,Z141,Z141⟩,⟨Z1046,Z5300,Z1046,Z1046⟩,⟨(R u100 Z2068 100),Z6416,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨(R u71 Z363 71),Z4887,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1339 u89 89) u94 94),Z5458,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨(R u100 Z2273 100),Z6814,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3341⟩,⟨⟨(R u75 Z573 75),Z5045,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u1 Z1663 1),Z5768,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z7506 u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨Z797,(R Z5163 u84 84),Z797,Z797⟩,⟨Z1894,Z6008,Z1894,Z1894⟩,(R u126 Z2815 126),Z3918⟩⟩,⟨⟨⟨Z247,Z4774,Z247,Z247⟩,⟨(R (R Z1126 u85 85) u94 94),Z5330,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u121 Z2117 121),Z6500,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z431 65),(R Z4918 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5496,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2291,Z6935,Z2291,Z2291⟩,Z3451⟩,⟨⟨Z646,(R Z5070 u84 84),Z646,Z646⟩,⟨(R Z1734 u36 36),Z5797,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2585 u54 54),(R Z7656 u85 85),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3775⟩,⟨⟨(R u65 Z853 65),Z5193,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6072,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2864,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4364,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,Z5231,Z915,Z915⟩,⟨(R u7 Z1992 7),Z6264,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u7 Z311 7),Z4810,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1177 u85 85),Z5380,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2210,Z6636,Z2210,Z2210⟩,(R u126 Z3198 126)⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5579,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z7092,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,Z3566⟩,⟨⟨(R Z699 u94 94),(R Z5098 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1789 u36 36),Z5845,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2694 116),Z7850,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),Z5278,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2030,Z6332,Z2030,Z2030⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z335 7),Z4864,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),Z5408,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2246,Z6732,Z2246,Z2246⟩,(R u126 Z3304 126)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z5015,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R Z1605 u127 127),Z5741,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7435,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R u71 Z746 71),(R Z5148 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5950,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z2766,Z3875⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4754 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨Z2072,Z6432,Z2072,Z2072⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z367 71),Z4892,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1352,Z5467,Z1352,Z1352⟩,⟨(R u100 Z2277 100),Z6835,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3357⟩,⟨⟨(R u75 Z579 75),Z5052,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7519,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩,⟨⟨(R Z807 u96 96),(R Z5175 u84 84),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1918 u109 109),Z6028,(R Z1918 u109 109),(R Z1918 u109 109)⟩,Z2826,Z4012⟩⟩,⟨⟨⟨Z269,Z4780,Z269,Z269⟩,⟨(R u7 Z1132 7),Z5335,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u109 109),Z6521,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3048 121)⟩,⟨⟨Z456,Z4923,Z456,Z456⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5501,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),(R Z6976 u85 85),(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R Z651 u109 109),(R Z5077 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u100 Z1741 100),Z5802,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2611,Z7701,Z2611,Z2611⟩,Z3782⟩,⟨⟨Z877,Z5199,Z877,Z877⟩,⟨Z1954,Z6092,Z1954,Z1954⟩,(R Z2876 u127 127),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4416,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z5261,Z938,Z938⟩,⟨(R u7 Z1997 7),Z6280,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u71 Z318 71),Z4824,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u32 Z1197 32),Z5386,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u75 Z2222 75),Z6656,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R u126 Z3204 126)⟩,⟨⟨Z489,Z4963,Z489,Z489⟩,⟨(R u62 Z1520 62),Z5711,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7294,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3596⟩,⟨⟨(R Z704 u94 94),(R Z5108 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1794 100),Z5855,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u116 (R u100 Z2700 100) 116),Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),Z5282,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2053 u36 36),Z6368,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z339 7),Z4871,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1290 28),Z5413,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2254,Z6784,Z2254,Z2254⟩,Z3319⟩,⟨⟨Z546,Z5019,Z546,Z546⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5748,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2489,Z7457,Z2489,Z2489⟩,Z3689⟩,⟨⟨Z758,(R Z5153 u84 84),Z758,Z758⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5972,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R Z2771 u85 85),Z3879⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4761 u84 84),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1082,Z5313,Z1082,Z1082⟩,⟨Z2080,(R Z6460 u85 85),Z2080,Z2080⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z386,Z4898,Z386,Z386⟩,⟨(R (R Z1389 u89 89) u92 92),Z5474,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2281,Z6888,Z2281,Z2281⟩,Z3382⟩,⟨⟨(R Z598 u92 92),(R Z5059 u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1700 65),Z5777,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7582,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨Z811,(R Z5180 u84 84),Z811,Z811⟩,⟨(R Z1922 u109 109),Z6048,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u63 Z2836 63),(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z290,Z4788,Z290,Z290⟩,⟨(R u7 Z1141 7),Z5366,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),Z6572,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3071⟩,⟨⟨Z470,Z4931,Z470,Z470⟩,⟨Z1452,Z5540,Z1452,Z1452⟩,⟨(R (R u45 Z2321 45) u61 61),Z7054,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3501⟩,⟨⟨Z657,(R Z5082 u84 84),Z657,Z657⟩,⟨(R u100 Z1751 100),Z5807,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2632,Z7729,Z2632,Z2632⟩,Z3787⟩,⟨⟨Z885,Z5204,Z885,Z885⟩,⟨Z1966,Z6116,Z1966,Z1966⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4176 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31239 ok31239)
