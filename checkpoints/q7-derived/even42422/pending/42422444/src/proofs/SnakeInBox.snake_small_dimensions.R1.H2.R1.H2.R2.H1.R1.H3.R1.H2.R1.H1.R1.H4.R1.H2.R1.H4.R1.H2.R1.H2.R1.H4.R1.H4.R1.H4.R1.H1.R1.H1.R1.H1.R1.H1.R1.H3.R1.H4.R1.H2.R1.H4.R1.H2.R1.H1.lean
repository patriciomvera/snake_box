import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s37917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14227767307) (lf 1044953872214982698) (lf 90117)) (node (lf 15235080355) (lf 15435874376) (lf 15235080355) (lf 15235080355)) (node (lf 1663173) (lf 1130525563669954602) (lf 1663173) (lf 1663173)) (node (lf 2039929) (lf 7453340366678639755276) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 7822239228152575868956) (lf 1044953873959813188) (lf 1138699)) (node (lf 97318390292645) (lf 1053962166686400598) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120901705) (lf 5682227753418909384712) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 7969885233938512265236) (lf 3227927) (lf 3227927))) (node (node (lf 14295408787) (lf 125355869110316) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 134705744805900) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504007331) (lf 7969732104954111623176) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 882806692369694746) (lf 3490121) (lf 3490121))) (node (node (lf 10478164982626875817996) (lf 981901273039798324) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4765294659) (lf 1130511268944838682) (lf 4765294659) (lf 4765294659)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 127555698196516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335429) (lf 16644137080) (lf 7969885249331675054128) (lf 1335429)) (node (lf 125355869642914) (lf 128657491050586) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839167571) (lf 134703329247300) (lf 5839167571) (lf 5839167571)) (node (lf 208914994790492) (lf 8781623033578455236620) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 11611119757) (lf 864776895194464284) (lf 11611119757) (lf 11611119757)) (node (lf 3288719403) (lf 1103463281693196296) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675162) (lf 6124985639985762959368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 7969714098252183502870) (lf 3227943) (lf 3227943))) (node (node (lf 12282224791) (lf 8634031084182186917932) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 138001058529300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1099005867797004484) (lf 7453250292487068925960) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3490135) (lf 828752502127362080) (lf 3490135) (lf 3490135))) (node (node (lf 8117288054694580748428) (lf 12214517814) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734143692867) (lf 1103486373048336416) (lf 46734143692867) (lf 46734143692867)) (node (lf 1958065) (lf 6125012663782550487052) (lf 1958065) (lf 1958065)) (node (lf 85765396856843) (lf 8781623046772594769956) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 4630585349) (lf 125353386082390) (lf 972885284000301124) (lf 4630585349)) (node (lf 1035927981061849222) (lf 8486457142587358347328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400518164) (lf 1130522266477199422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3219847) (lf 7305631310497920057364) (lf 3219847) (lf 3219847))) (node (node (lf 1140957193) (lf 1035913683047989276) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1130511267736879112) (lf 16040452267) (lf 16040452267)) (node (lf 1810589) (lf 7231799291609604079624) (lf 1810589) (lf 1810589)) (node (lf 3375413) (lf 7969786155846221561878) (lf 3375413) (lf 3375413))) (node (node (lf 14563844233) (lf 864791188308672564) (lf 14563844233) (lf 14563844233)) (node (lf 4362592311) (lf 1103473178237517846) (lf 4362592311) (lf 4362592311)) (node (lf 135805324288167) (lf 127555697967112) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506533) (lf 882806692772347936) (lf 3506533) (lf 3506533))) (node (node (lf 10805829787) (lf 1035927976699035702) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 1130507971080994852) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023651) (lf 8781370831999322030092) (lf 2023651) (lf 2023651)) (node (lf 11543863340) (lf 1071957877524906022) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 13221798021) (lf 8412490002516081475612) (lf 1071978769453793374) (lf 13221798021)) (node (lf 129204361732267) (lf 1026937269984591944) (lf 129204361732267) (lf 129204361732267)) (node (lf 47834326425623) (lf 1103500669518282826) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 1026915279751774252) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1130485979237498892) (lf 3691421747) (lf 3691421747)) (node (lf 193520355475544) (lf 6493974564656153624584) (lf 193520355475544) (lf 193520355475544)) (node (lf 3440961) (lf 1044943975268007958) (lf 3440961) (lf 3440961))) (node (node (lf 10404368998033204142090) (lf 16643981364) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106115691421881) (lf 1103503964563554326) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030211084363) (lf 1044943974328483848) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359091) (lf 7969741127546529169444) (lf 3359091) (lf 3359091))) (node (node (lf 10805829789) (lf 9150566945342316298294) (lf 10805829789) (lf 10805829789)) (node (lf 1477229061188665412) (lf 1130511269750145062) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2007253) (lf 828755799320117260) (lf 2007253) (lf 2007253)) (node (lf 119856096297012) (lf 8191327237512327004198) (lf 119856096297012) (lf 119856096297012))))) (node (node (node (node (lf 155655) (lf 1138774) (lf 891813893100847152) (lf 155655)) (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (node (lf 1810629) (lf 138001058758704) (lf 1810629) (lf 1810629)) (node (lf 206716307144792) (lf 7305793435686459179020) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 614411) (lf 8486322014807327686684) (lf 8191327255104513048646) (lf 614411)) (node (lf 95119232770189) (lf 1117019159478976598) (lf 95119232770189) (lf 95119232770189)) (node (lf 52233044189259) (lf 6272523563778688778248) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162395) (lf 8781559987581718446100) (lf 3162395) (lf 3162395))) (node (node (lf 14295408773) (lf 7822284272944942678060) (lf 14295408773) (lf 14295408773)) (node (lf 11437512780695877238806) (lf 1130485979774369812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 828753600028393480) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 127555698114586) (lf 3260747) (lf 3260747))) (node (node (lf 103914654638235) (lf 119852807929908) (lf 103914654638235) (lf 103914654638235)) (node (lf 5570617411) (lf 1130525562596212762) (lf 5570617411) (lf 5570617411)) (node (lf 61030076833871) (lf 7305577262904345001996) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539325) (lf 1044939578160955428) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597575) (lf 1116998269764829248) (lf 1044953872617635888) (lf 1597575)) (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 138002266783818) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 6124994653782087483412) (lf 2007229) (lf 2007229))) (node (node (lf 647185) (lf 8412580074508629049372) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 1130488177992351752) (lf 3154468903) (lf 3154468903)) (node (lf 1810525) (lf 7453151213295266594824) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 828752501456273430) (lf 3457321) (lf 3457321))) (node (node (lf 12416376981) (lf 1035922479141011500) (lf 12416376981) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 1130512368053829652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 1044925284241145888) (lf 3490139) (lf 3490139))) (node (node (lf 8117414157133615890572) (lf 128655075131446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940565910645915652) (lf 1130514567882424352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 974931) (lf 7231817308207136849932) (lf 974931) (lf 974931)) (node (lf 85771235688476) (lf 828759099599880230) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 2483200005) (lf 1035947770391609434) (lf 909835988728627270) (lf 2483200005)) (node (lf 2617548809) (lf 1026926274868330560) (lf 2617548809) (lf 2617548809)) (node (lf 119311307415701) (lf 1130534361105285182) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 1044925283435839508) (lf 3285391) (lf 3285391))) (node (node (lf 3288473609) (lf 8634058096983858167836) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 1130514566271811592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 778327) (lf 8191029983444245594120) (lf 778327) (lf 778327)) (node (lf 3506485) (lf 999900282413105174) (lf 3506485) (lf 3506485))) (node (node (lf 14564139169) (lf 981884780365135924) (lf 14564139169) (lf 14564139169)) (node (lf 106115691372703) (lf 1130500273559961622) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266394278) (lf 7453340364479616499720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424615) (lf 127555698163744) (lf 3424615) (lf 3424615))) (node (node (lf 10671579287) (lf 8043735279319965663286) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 1103500666968145956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 7305649320498383061004) (lf 2056403) (lf 2056403)) (node (lf 1053936879865249836) (lf 1044939578295173158) (lf 1053936879865249836) (lf 1053936879865249836)))) (node (node (node (lf 188423) (lf 819740897712701468) (lf 1044942878440718398) (lf 188423)) (node (lf 1053937981860438154) (lf 1117018059967332424) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 103367511432038939215151126) (lf 1130534361910591562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 1044931880505704468) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 7084369473998944649260) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1130494775330652172) (lf 12282388627) (lf 12282388627)) (node (lf 193520221224992) (lf 7305631303900850290696) (lf 193520221224992) (lf 193520221224992)) (node (lf 3178821) (lf 828750302701420570) (lf 3178821) (lf 3178821))) (node (node (lf 711654513434574986) (lf 981890277923356724) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389089) (lf 1103512760656707606) (lf 106115691389089) (lf 106115691389089)) (node (lf 13355938164705535475786) (lf 8781559980984648679432) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619))) (node (node (lf 105563922088092) (lf 12885491776) (lf 105563922088092) (lf 105563922088092)) (node (lf 1477229061188648968) (lf 972868786829590566) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 8121147479) (lf 828759097855049740) (lf 8121147479) (lf 8121147479)) (node (lf 12214255627) (lf 8781650069469870669862) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 548875) (lf 15301959780) (lf 1071957878195994672) (lf 548875)) (node (lf 3557138469) (lf 136353669906516) (lf 3557138469) (lf 3557138469)) (node (lf 120959836651660) (lf 1130512369932877872) (lf 120959836651660) (lf 120959836651660)) (node (lf 136904835801273) (lf 8191246158425383026700) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1663115) (lf 10469572636) (lf 1044953874362466378) (lf 1663115)) (node (lf 103915728511117) (lf 9150621008329054142554) (lf 103915728511117) (lf 103915728511117)) (node (lf 12765570287955625001034) (lf 7453115184498247565320) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326235) (lf 1071984264596013076) (lf 3326235) (lf 3326235))) (node (node (lf 47832446984211) (lf 8486367059599694495788) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 1103472078591655956) (lf 105015777091735) (lf 105015777091735)) (node (lf 13134604257418382426148) (lf 7453232278088559411208) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391829) (lf 7305793443383040573466) (lf 3391829) (lf 3391829))) (node (node (lf 103914386186381) (lf 1026940568519524404) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1103472079396962336) (lf 14161584323) (lf 14161584323)) (node (lf 7449927727) (lf 1044916486805815308) (lf 7449927727) (lf 7449927727)) (node (lf 3441023) (lf 7969885242734605287460) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335443) (lf 126452897726536) (lf 891817192172601406) (lf 1335443)) (node (lf 6912598055) (lf 954868679756546112) (lf 6912598055) (lf 6912598055)) (node (lf 14698569875) (lf 138003608961118) (lf 14698569875) (lf 14698569875)) (node (lf 7449862207) (lf 7010456383720266088468) (lf 7449862207) (lf 7449862207))) (node (node (lf 647215) (lf 1035913683047874588) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1103473177297993736) (lf 7449468967) (lf 7449468967)) (node (lf 761941) (lf 8781316786604770230280) (lf 761941) (lf 761941)) (node (lf 3244331) (lf 828753600967917590) (lf 3244331) (lf 3244331))) (node (node (lf 14563942551) (lf 8486484153190006341676) (lf 14563942551) (lf 14563942551)) (node (lf 16711688377) (lf 1130525562193559572) (lf 16711688377) (lf 16711688377)) (node (lf 61029808136231) (lf 1044931879700398088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 7231871362397781671968) (lf 3440993) (lf 3440993))) (node (node (lf 4228128799) (lf 864791189785149494) (lf 4228128799) (lf 4228128799)) (node (lf 15369674949) (lf 138004279853088) (lf 15369674949) (lf 15369674949)) (node (lf 679987) (lf 8191048000041778364428) (lf 679987) (lf 679987)) (node (lf 85770967367708) (lf 1044931881713664038) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 10000343173) (lf 1117019160485757030) (lf 1071965575314260038) (lf 10000343173)) (node (lf 162730271342600) (lf 8412697187890150195264) (lf 162730271342600) (lf 162730271342600)) (node (lf 9002984002601856041108) (lf 134705745264708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 7231871355800711905300) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 8634112140179386712092) (lf 1812111379) (lf 1812111379)) (node (lf 3288702993) (lf 1103503963624030216) (lf 3288702993) (lf 3288702993)) (node (lf 14967062686) (lf 6051225685288554807304) (lf 14967062686) (lf 14967062686)) (node (lf 3424567) (lf 7969849206241004863510) (lf 3424567) (lf 3424567))) (node (node (lf 972878685320429716) (lf 12885426228) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105565935485086) (lf 1130507970141470742) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076870067985174806694) (lf 8781505937789120135176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 8191246169420499304480) (lf 3391851) (lf 3391851))) (node (node (lf 14966579351) (lf 9150539923744552026166) (lf 14966579351) (lf 14966579351)) (node (lf 126457193447558) (lf 1130534359360454692) (lf 126457193447558) (lf 126457193447558)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691)) (node (lf 425995) (lf 1044942876830105638) (lf 425995) (lf 425995)))) (node (node (node (lf 1237127) (lf 954848888547082268) (lf 8191327250706466537534) (lf 1237127)) (node (lf 26941055131685) (lf 1117009263874195540) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106603593) (lf 138004280311896) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 909828289731313684) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 8412535047308448284716) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703188) (lf 138001058463756) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6778806307) (lf 1044923083607244808) (lf 6778806307) (lf 6778806307)) (node (lf 3211591) (lf 7969714100451206758426) (lf 3211591) (lf 3211591))) (node (node (lf 981871590588432522) (lf 1116998268757737524) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557105825) (lf 1130493676758532122) (lf 106115557105825) (lf 106115557105825)) (node (lf 129207851638955) (lf 8781650052977196253192) (lf 129207851638955) (lf 129207851638955)) (node (lf 3449251) (lf 7969786163542802956324) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 125357211287616) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 1130534359494672422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974903) (lf 7969786150348663422988) (lf 974903) (lf 974903)) (node (lf 954863185621057590) (lf 972878685991010346) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15704342535) (lf 7453367408067613327408) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 15704342614) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989319) (lf 1130525564072607792) (lf 6375989319) (lf 6375989319)) (node (lf 1121530463204868280) (lf 1044946173620207628) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 9887652990688889487364) (lf 125354795368476) (lf 1071984269562069086) (lf 9887652990688889487364)) (node (lf 846773498580123788) (lf 137999850315814) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122610245066955) (lf 8781280757807751200776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 8191048005539336503318) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044239291965446) (lf 954857684774584364) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841239) (lf 1103475377126588436) (lf 105015642841239) (lf 105015642841239)) (node (lf 128108474425541) (lf 8781397851398063046664) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539285) (lf 8191327230915257237530) (lf 3539285) (lf 3539285))) (node (node (lf 103914654638221) (lf 1117018059967332404) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235342531) (lf 1130496975696117792) (lf 15235342531) (lf 15235342531)) (node (lf 16040911023) (lf 7453160222693544607756) (lf 16040911023) (lf 16040911023)) (node (lf 85771235328007) (lf 7969903257133114802212) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1089541) (lf 1035944471588290644) (lf 127556101013566) (lf 1089541)) (node (lf 100617059360931) (lf 1116998268757803072) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933972254741) (lf 1130511271360757822) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014103650366) (lf 6493974571253223391252) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1302663) (lf 8486457122796149047324) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 134702523547656) (lf 12819243183) (lf 12819243183)) (node (lf 1810651) (lf 6124994647185017716744) (lf 1810651) (lf 1810651)) (node (lf 3391789) (lf 8191102048734865047574) (lf 3391789) (lf 3391789))) (node (node (lf 10805747849) (lf 9150611975841031946284) (lf 10805747849) (lf 10805747849)) (node (lf 12684992669) (lf 1103469879702585366) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643239) (lf 891813890416492552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375461) (lf 7231916398394055458848) (lf 3375461) (lf 3375461))) (node (node (lf 6375596059) (lf 954863182198407222) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276495052932) (lf 1103478676735262756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007267) (lf 7010483400919983849484) (lf 2007267) (lf 2007267)) (node (lf 1026906486007955484) (lf 909828290939273254) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 11074117765) (lf 774704902646890524) (lf 999917876880851032) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 8634103152771341254720) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232775721031) (lf 1130525565549002822) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 8781397857995132813332) (lf 3178761) (lf 3178761))) (node (node (lf 3422773267) (lf 94562832252972) (lf 3422773267) (lf 3422773267)) (node (lf 12953460911) (lf 1103512759717183496) (lf 12953460911) (lf 12953460911)) (node (lf 6376104025) (lf 7969687068957837836296) (lf 6376104025) (lf 6376104025)) (node (lf 3309887) (lf 7969876227838769135638) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 14630469684) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1130512368188047382) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712016101) (lf 8191237149027105013768) (lf 16712016101) (lf 16712016101)) (node (lf 3285391) (lf 1044957170078826528) (lf 3285391) (lf 3285391))) (node (node (lf 4362346527) (lf 1053942375477067830) (lf 4362346527) (lf 4362346527)) (node (lf 48933166964805) (lf 134702523793446) (lf 48933166964805) (lf 48933166964805)) (node (lf 958549) (lf 7453232280287582666764) (lf 958549) (lf 958549)) (node (lf 116553870114827) (lf 1044943976341749798) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 4899020805) (lf 1035913683047710748) (lf 7969885260326791331908) (lf 4899020805)) (node (lf 11068262641749675245580) (lf 8486529211176512684116) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426882121) (lf 134706148212846) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227925) (lf 1044939577087213588) (lf 3227925) (lf 3227925))) (node (node (lf 10182836931262867980292) (lf 11543314476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307680279) (lf 1130512367516958732) (lf 34638307680279) (lf 34638307680279)) (node (lf 15369789635) (lf 6493992579054663139336) (lf 15369789635) (lf 15369789635)) (node (lf 3375433) (lf 8191102050933888303130) (lf 3375433) (lf 3375433))) (node (node (lf 15944730714125) (lf 125351037042740) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305052832) (lf 1130500273828397082) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1126029114627145898) (lf 5903624713299868942348) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3187075) (lf 891813892295540772) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 14227767368) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 1130511270018580522) (lf 14698504387) (lf 14698504387)) (node (lf 16712130791) (lf 909828289194442764) (lf 16712130791) (lf 16712130791)) (node (lf 12885426187) (lf 7969876238833885413418) (lf 12885426187) (lf 12885426187)))))) (node (node (node (node (node (lf 155653) (lf 14228217940) (lf 8781623050071129653290) (lf 155653)) (node (lf 12013887651) (lf 15704342600) (lf 12013887651) (lf 12013887651)) (node (lf 1810635) (lf 134705745051690) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583256) (lf 8191210129628363997196) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106507) (lf 819740899860201500) (lf 8781623064364780814404) (lf 106507)) (node (lf 103915728511147) (lf 1117012562409111638) (lf 103915728511147) (lf 103915728511147)) (node (lf 16711885013) (lf 5903588682303826657288) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 8191246162823429537812) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670547) (lf 126455380754476) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 138004279689228) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15772442819) (lf 1044925282630533128) (lf 15772442819) (lf 15772442819)) (node (lf 3162443) (lf 891813891624452122) (lf 3162443) (lf 3162443))) (node (node (lf 10478164980977407000588) (lf 1026937269984591924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 1130512368456482842) (lf 5033730115) (lf 5033730115)) (node (lf 1639370194860933164) (lf 828743704692031500) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3441021) (lf 1071957877390688292) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597573) (lf 954868683179196480) (lf 8191246178216592326704) (lf 1597573)) (node (lf 1026915284114751620) (lf 136354072559706) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 134703463465030) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 1044957168736649228) (lf 2056413) (lf 2056413))) (node (node (lf 774704907278172292) (lf 7822284264148849655836) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719399) (lf 1130484879457419272) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029609626) (lf 6493920521460625080328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 1044923084546768918) (lf 3260711) (lf 3260711))) (node (node (lf 819742003734659206) (lf 9150539918246993887276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 1103486372243030036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1099005867797004452) (lf 7969759126551875895304) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359067) (lf 7010501426313609642016) (lf 3359067) (lf 3359067))) (node (node (lf 8117414157133615939732) (lf 119858981978166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042054213) (lf 1130507970812559392) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908913) (lf 6272586616372495335436) (lf 1908913) (lf 1908913)) (node (lf 819740903148535836) (lf 1071984265669754916) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1409392645) (lf 126452897726550) (lf 999906881764573252) (lf 1409392645)) (node (lf 1035927981531652230) (lf 8634031095177303195712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307530437) (lf 1130525565012131902) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 7969714097152671875092) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 1053928081825906716) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1103490769484300296) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 8191147084731138834454) (lf 3391797) (lf 3391797))) (node (node (lf 14564139157) (lf 100060390408244) (lf 14564139157) (lf 14564139157)) (node (lf 4362592303) (lf 1130494776001740822) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 1071957875511640072) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539301) (lf 891813892027105312) (lf 3539301) (lf 3539301))) (node (node (lf 10805829783) (lf 1053942375476953142) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 1130511269615927332) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 6125057699778824273932) (lf 2023635) (lf 2023635)) (node (lf 981879282806915079) (lf 7305766428382346068006) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 7231862348606289805445) (lf 8486276978811053899804) (lf 130857454469230) (lf 7231862348606289805445)) (node (lf 129204227498147) (lf 1035944469373550664) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232641372183) (lf 1130525565817438282) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7231916391796985692180) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 1035922479140732972) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1130488178260787212) (lf 3557187619) (lf 3557187619)) (node (lf 1585318752055656480) (lf 828750301493461000) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3506497) (lf 1044953870872805398) (lf 3506497) (lf 3506497))) (node (node (lf 10404368998033136959498) (lf 105557948629044) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421873) (lf 1130525562327777302) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030211084331) (lf 8781541966586139164680) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391859) (lf 1044926384021225508) (lf 3391859) (lf 3391859))) (node (node (lf 106113677910173) (lf 8486529194683838267446) (lf 106113677910173) (lf 106113677910173)) (node (lf 1477220814650114056) (lf 1103490771497566246) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023543) (lf 7453250294686092181516) (lf 2023543) (lf 2023543)) (node (lf 126452897726516) (lf 1044953871946547238) (lf 126452897726516) (lf 126452897726516))))) (node (node (node (node (lf 548871) (lf 14630469643) (lf 972878686393663536) (lf 548871)) (node (lf 3557072931) (lf 125358553464916) (lf 3557072931) (lf 3557072931)) (node (lf 1613965) (lf 1130507971886301232) (lf 1613965) (lf 1613965)) (node (lf 136905775456473) (lf 7969876222341210996748) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1155211) (lf 8633895967397272535068) (lf 1044953874094030918) (lf 1155211)) (node (lf 103915460059277) (lf 8486529214475047567450) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133398212635) (lf 6493884492663606050824) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 8191327227616722354196) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670533) (lf 864785692227010604) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 1103466581033435156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 59930162520101) (lf 7010510420318724866056) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293515) (lf 1071957876719599642) (lf 3293515) (lf 3293515))) (node (node (lf 121506840682651) (lf 125351037157428) (lf 121506840682651) (lf 121506840682651)) (node (lf 6644359235) (lf 134705744920602) (lf 6644359235) (lf 6644359235)) (node (lf 7449960527) (lf 7453151215494289850380) (lf 7449960527) (lf 7449960527)) (node (lf 3359103) (lf 7969876235535350530084) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1204363) (lf 116557292929096) (lf 8781623053369664536624) (lf 1204363)) (node (lf 3154436131) (lf 128658296356966) (lf 3154436131) (lf 3154436131)) (node (lf 14295916739) (lf 134704671424600) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 1044917586854330388) (lf 1810621) (lf 1810621))) (node (node (lf 253963) (lf 8486367050803601473564) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1103469878763061256) (lf 4228243499) (lf 4228243499)) (node (lf 761947) (lf 7969660047360073564168) (lf 761947) (lf 761947)) (node (lf 3522857) (lf 7305649325995941199894) (lf 3522857) (lf 3522857))) (node (node (lf 14563860629) (lf 1053936877918928940) (lf 14563860629) (lf 14563860629)) (node (lf 12953526455) (lf 1130514567077117972) (lf 12953526455) (lf 12953526455)) (node (lf 61029808365639) (lf 7305703361494888349704) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 8781388857392947822624) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (node (lf 14295802051) (lf 1103500666699710496) (lf 14295802051) (lf 14295802051)) (node (lf 974899) (lf 7305604284502109274124) (lf 974899) (lf 974899)) (node (lf 954848888546885639) (lf 7231916401692590342182) (lf 954848888546885639) (lf 954848888546885639)))) (node (node (node (lf 4630683653) (lf 1053962168901124186) (lf 972886383511928902) (lf 4630683653)) (node (lf 3288653833) (lf 1035933474257289280) (lf 3288653833) (lf 3288653833)) (node (lf 121510330671253) (lf 1103490773510832196) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 6272640663966070390804) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 9150566931048665137180) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 972852294155173896) (lf 1450033) (lf 1450033)) (node (lf 6376087639) (lf 1044917586049024008) (lf 6376087639) (lf 6376087639)) (node (lf 3522869) (lf 127555698081814) (lf 3522869) (lf 3522869))) (node (node (lf 14564139145) (lf 1026920777309929524) (lf 14564139145) (lf 14564139145)) (node (lf 864796144030826654) (lf 134702523662358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8781695141208057757862) (lf 7969849198544423469064) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 1044939577892519968) (lf 3457383) (lf 3457383))) (node (node (lf 12819095707) (lf 8412670160794827784246) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1130525563267301412) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 7969732107153134878732) (lf 2056371) (lf 2056371)) (node (lf 1053936880133685292) (lf 7305793449980110340134) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 319495) (lf 10469408796) (lf 7969885257028256448574) (lf 319495)) (node (lf 1053936882281627786) (lf 981901273039814740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 103367511405016791359471638) (lf 1103503968992739416) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 8781442893991406600212) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 819749695013699628) (lf 12013756563) (lf 12013756563)) (node (lf 100067571941522) (lf 1130496974353940492) (lf 100067571941522) (lf 100067571941522)) (node (lf 1859683) (lf 7453205256490795139080) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 7010483408616565243930) (lf 3195205) (lf 3195205))) (node (node (lf 8043492070650799079562) (lf 1026926274868150324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 1130534358420930582) (lf 106115691323553) (lf 106115691323553)) (node (lf 13355929156955920744490) (lf 8191327221019652587528) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375481) (lf 828759099465662500) (lf 3375481) (lf 3375481))) (node (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1103500667102363686) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 7010555458514021908492) (lf 8121147447) (lf 8121147447)) (node (lf 12214951990) (lf 1071984265803972646) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 7969849220534656024624) (lf 286739)) (node (lf 6778363941) (lf 14630469718) (lf 6778363941) (lf 6778363941)) (node (lf 5302214727) (lf 1130514568956166192) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521933528) (lf 1044943974596919308) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1155085) (lf 116558702215196) (lf 1071984268219891786) (lf 1155085)) (node (lf 103915460010125) (lf 9150639022727563657306) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765570287955625000986) (lf 7969624018563054534664) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3375389) (lf 7010456384819777716246) (lf 3375389) (lf 3375389))) (node (node (lf 10256632915856606773254) (lf 9150449846254446313516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 1130493676355878932) (lf 101717107859607) (lf 101717107859607)) (node (lf 13134604253569890156580) (lf 7969741112153366380552) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424597) (lf 7969876230037792391194) (lf 3424597) (lf 3424597))) (node (node (lf 121506572230797) (lf 1035947767908483124) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 1130493677161185312) (lf 15235326147) (lf 15235326147)) (node (lf 13503516619794991923246) (lf 8781316788803793485836) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473791) (lf 8191246171619522560036) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597587) (lf 136348502523976) (lf 909831590682116158) (lf 1597587)) (node (lf 6912663591) (lf 105558888218688) (lf 6912663591) (lf 6912663591)) (node (lf 981901281160872082) (lf 16443572408) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 210014640652382) (lf 7231817312605183361044) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 81605370723245044590002182) (lf 954848888681562140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1130494775062216712) (lf 7449600047) (lf 7449600047)) (node (lf 761885) (lf 5682272789415183171592) (lf 761885) (lf 761885)) (node (lf 3260715) (lf 7231871356900223533078) (lf 3260715) (lf 3260715))) (node (node (lf 12416376969) (lf 8634058105779951190060) (lf 12416376969) (lf 12416376969)) (node (lf 136352328261814) (lf 134705744871444) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219142) (lf 8781442887394336833544) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 7305658338692754096160) (lf 3490145) (lf 3490145))) (node (node (lf 6375612447) (lf 8043645207327418089526) (lf 6375612447) (lf 6375612447)) (node (lf 14295801989) (lf 1130534359092019232) (lf 14295801989) (lf 14295801989)) (node (lf 13651122103079349665842) (lf 8781343810401557757964) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 981870489734168604) (lf 855785095410728998) (lf 981870489734168604) (lf 981870489734168604)))) (node (node (node (lf 11074084997) (lf 774704901304713244) (lf 972888582535184458) (lf 11074084997)) (node (lf 162730942431240) (lf 8486484164185122619456) (lf 162730942431240) (lf 162730942431240)) (node (lf 9003002017000365523092) (lf 1130534361507938372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 7305658332095684329492) (lf 3514795) (lf 3514795))) (node (node (lf 5570207763) (lf 819749693805723692) (lf 5570207763) (lf 5570207763)) (node (lf 4362477585) (lf 1130525561388253192) (lf 4362477585) (lf 4362477585)) (node (lf 14967062686) (lf 828747002958528520) (lf 14967062686) (lf 14967062686)) (node (lf 3522871) (lf 8191210135125922136086) (lf 3522871) (lf 3522871))) (node (node (lf 972878684649324680) (lf 589876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144030826654) (lf 1103489670912180246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257893) (lf 7305793433487435923464) (lf 15638257893) (lf 15638257893)) (node (lf 3441003) (lf 1044943975939096608) (lf 3441003) (lf 3441003))) (node (node (lf 14966841503) (lf 981884780365398070) (lf 14966841503) (lf 14966841503)) (node (lf 126457193447558) (lf 1130496976098770982) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224480056518695862450) (lf 7010510422517748121612) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1138740) (lf 8781532975879558823974) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1368199) (lf 85767678754844) (lf 1044953873557159998) (lf 1368199)) (node (lf 26941055131661) (lf 8412697198885266473044) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882133) (lf 1130534362850115672) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 999900282278887444) (lf 3326223) (lf 3326223))) (node (node (lf 29139004465171) (lf 8486322023603420708908) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716796102272647188) (lf 1130507969470382092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7181492323) (lf 8781370829800298774536) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 828752501724708890) (lf 3227975) (lf 3227975))) (node (node (lf 1286173) (lf 116553870278708) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 1103473178505953306) (lf 106115288670369) (lf 106115288670369)) (node (lf 1126030764498763978) (lf 1071984263790706696) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3473785) (lf 1044931881579446308) (lf 3473785) (lf 3473785))) (node (node (lf 3422871587) (lf 126456722931776) (lf 3422871587) (lf 3422871587)) (node (lf 12175328513094792527882) (lf 1130500274902138922) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798679) (lf 1044931879968833548) (lf 7986798679) (lf 7986798679)) (node (lf 100064618528822) (lf 999900283755282474) (lf 100064618528822) (lf 100064618528822))))) (node (node (node (node (lf 1106053) (lf 15704342539) (lf 7969876242132420296752) (lf 1106053)) (node (lf 125905692565667) (lf 16643981398) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 138004279984176) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 8781559983183671934988) (lf 2056427) (lf 2056427))) (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 138004682154094) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 6051252714582900473878) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279781031942) (lf 8043735273822407524396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 1130496974890811412) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108474425509) (lf 6494019600652427411464) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 8781650062872800903194) (lf 3359063) (lf 3359063))) (node (node (lf 103914386137229) (lf 105565330604086) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 1130500274231050272) (lf 15235375299) (lf 15235375299)) (node (lf 131407344877742) (lf 1044917586317459468) (lf 131407344877742) (lf 131407344877742)) (node (lf 85770966892555) (lf 1044946175230820388) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 872488965) (lf 1117009264881107028) (lf 1071961177267748926) (lf 872488965)) (node (lf 127005875298467) (lf 954868679890862144) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632900) (lf 1130512370872401982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3162371) (lf 828750302298767380) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 8634031075386093895708) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 138001058430984) (lf 16040468655) (lf 16040468655)) (node (lf 14832853149) (lf 6272568599774962565128) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 1044926383081701398) (lf 3522861) (lf 3522861))) (node (node (lf 12416458901) (lf 9150620983040286703660) (lf 12416458901) (lf 12416458901)) (node (lf 105565801250972) (lf 1130491477466808342) (lf 105565801250972) (lf 105565801250972)) (node (lf 131407277777095) (lf 909828288926007304) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391845) (lf 7305703374689027883040) (lf 3391845) (lf 3391845))) (node (node (lf 4228112407) (lf 100061330079798) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1130500274499485732) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 7231844329804901122060) (lf 2007251) (lf 2007251)) (node (lf 1035913685262712860) (lf 972878685722574886) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 13221601413) (lf 7822194192156302082076) (lf 127557845844056) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 9150620994035402981440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775720983) (lf 134705745281094) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 6494019607249497178132) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 954857684640104492) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 1130534357481406472) (lf 12953460909) (lf 12953460909)) (node (lf 6376103969) (lf 6051252706886319079432) (lf 6376103969) (lf 6376103969)) (node (lf 3350935) (lf 1044942875756363798) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 15301640244) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028272) (lf 1130514567211335702) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355080093924) (lf 1044942874816839688) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309935) (lf 828753601907441700) (lf 3309935) (lf 3309935))) (node (node (lf 4362346525) (lf 1116992771199778870) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 138001058676774) (lf 40136939708425) (lf 40136939708425)) (node (lf 958517) (lf 8191102043237306908684) (lf 958517) (lf 958517)) (node (lf 9060401204) (lf 7969903258232626429990) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 4899086345) (lf 100066027552796) (lf 1044943978355015748) (lf 4899086345)) (node (lf 11068532859376786292772) (lf 9150611997831264501844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5973385289) (lf 138004683096174) (lf 5973385289) (lf 5973385289)) (node (lf 3277077) (lf 7969876226739257507860) (lf 3277077) (lf 3277077))) (node (node (lf 10182981046450943836164) (lf 116559775957036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 1130514566540247052) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789603) (lf 828752500516749320) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 828755800259641370) (lf 3408201) (lf 3408201))) (node (node (lf 51129237069837) (lf 126450682888244) (lf 51129237069837) (lf 51129237069837)) (node (lf 869299194036617376) (lf 134702523695130) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9224444022773874507946) (lf 6051198665889813790732) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3219847) (lf 909828290805055524) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 704584) (lf 15235063971) (lf 15235063971)) (node (lf 15772246211) (lf 1130512369530224682) (lf 15772246211) (lf 15772246211)) (node (lf 16712130743) (lf 127555697999884) (lf 16712130743) (lf 16712130743)) (node (lf 589831) (lf 1044942877098541098) (lf 589831) (lf 589831)))))) (node (node (node (node (node (lf 286725) (lf 1106006) (lf 855785096081817648) (lf 286725)) (node (lf 15235113123) (lf 16643981384) (lf 15235113123) (lf 15235113123)) (node (lf 1663117) (lf 138004279935018) (lf 1663117) (lf 1663117)) (node (lf 206716307161204) (lf 1044939576550342668) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221195) (lf 8043600157037493141532) (lf 1071984267817238596) (lf 221195)) (node (lf 97318390292621) (lf 1035953265466703958) (lf 97318390292621) (lf 97318390292621)) (node (lf 16644776148) (lf 6051162634893771505672) (lf 16644776148) (lf 16644776148)) (node (lf 3293463) (lf 1044943975133790228) (lf 3293463) (lf 3293463))) (node (node (lf 10537312389) (lf 128654404042796) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 1130534357749841932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772442787) (lf 6272640657369000624136) (lf 15772442787) (lf 15772442787)) (node (lf 3195211) (lf 909828290133966874) (lf 3195211) (lf 3195211))) (node (node (lf 88521223397525) (lf 1035944469373550644) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 1130514567479771162) (lf 5570601027) (lf 5570601027)) (node (lf 1957999) (lf 7010429357724455305228) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 7305766427282834440228) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204359) (lf 105562176667712) (lf 1044943977012838448) (lf 1204359)) (node (lf 125355399856260) (lf 126459138850916) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704933395) (lf 138001998348358) (lf 5704933395) (lf 5704933395)) (node (lf 2056381) (lf 8781650055176219508748) (lf 2056381) (lf 2056381))) (node (node (lf 253969) (lf 864776896133988380) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 1103464381204840456) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 828743704423596040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 6125057705276382412822) (lf 3309863) (lf 3309863))) (node (node (lf 10805764245) (lf 981879282807259180) (lf 10805764245) (lf 10805764245)) (node (lf 9076626847213796245654) (lf 1130507970007253012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1099004218327990436) (lf 828759097586614280) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 7305649331493499338784) (lf 3391835) (lf 3391835))) (node (node (lf 8117414157133615939724) (lf 125356540198966) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953868501719538221060) (lf 1130511269347491872) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15973810352) (lf 828747003226963980) (lf 15973810352) (lf 15973810352)) (node (lf 10469212171) (lf 828755801064947750) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 2483134469) (lf 126450683002891) (lf 127556503666756) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 9150539929242110165056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311307530389) (lf 134705745215550) (lf 119311307530389) (lf 119311307530389)) (node (lf 3252619) (lf 1044923084412551188) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 8412697168098940895260) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1130512367248523272) (lf 16040452263) (lf 16040452263)) (node (lf 6376087639) (lf 7453160220494521352200) (lf 6376087639) (lf 6376087639)) (node (lf 3424565) (lf 1044931880639922198) (lf 3424565) (lf 3424565))) (node (node (lf 12416458889) (lf 954863182198259764) (lf 12416458889) (lf 12416458889)) (node (lf 11732417495893667069982) (lf 1130496975025029142) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407143297191) (lf 7231979435594699227144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 972878685319921696) (lf 3359079) (lf 3359079))) (node (node (lf 12819112095) (lf 1116992771199664182) (lf 12819112095) (lf 12819112095)) (node (lf 56630687883331) (lf 1130512369127571492) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023603) (lf 6493992581253686394892) (lf 2023603) (lf 2023603)) (node (lf 981879286095626284) (lf 7969849215037097885734) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1105927) (lf 8633850931400998748188) (lf 7305793463174249873470) (lf 1105927)) (node (lf 783720904639398026) (lf 1117009263874179144) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 65426780905495) (lf 134705745313866) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 7305703368091958116372) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 1116987273641361452) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 1130491476795719692) (lf 3557187603) (lf 3557187603)) (node (lf 193520355475488) (lf 7010483398720960593928) (lf 193520355475488) (lf 193520355475488)) (node (lf 3522881) (lf 1044957169407737878) (lf 3522881) (lf 3522881))) (node (node (lf 120407194837147) (lf 954868679756480564) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421857) (lf 134705744887830) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030076801099) (lf 7969903241739952013320) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473779) (lf 828755800930730020) (lf 3473779) (lf 3473779))) (node (node (lf 12953329823) (lf 8634103147273783115830) (lf 12953329823) (lf 12953329823)) (node (lf 12101460469257547055112) (lf 1130512369261789222) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 991351) (lf 7969759128750899150860) (lf 991351) (lf 991351)) (node (lf 126453166161972) (lf 8781623047872106397734) (lf 126453166161972) (lf 126453166161972))))) (node (node (node (node (lf 155659) (lf 14630871130) (lf 999900284157935664) (lf 155659)) (node (lf 6778298403) (lf 126458065109076) (lf 6778298403) (lf 6778298403)) (node (lf 1810573) (lf 1103489672657010736) (lf 1810573) (lf 1810573)) (node (lf 136905775456441) (lf 1044942875085275148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269899) (lf 9150404801462079504412) (lf 8781623065464292442182) (lf 1269899)) (node (lf 103915728511141) (lf 9150612001129799385178) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232909840411) (lf 828739306377019400) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 1044953870738587668) (lf 3244315) (lf 3244315))) (node (node (lf 954848892909928580) (lf 8043645201829859950636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 1130488178797658132) (lf 101717107957927) (lf 101717107957927)) (node (lf 59930162274341) (lf 7231871349203642138632) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342667) (lf 7453340374375221149722) (lf 3342667) (lf 3342667))) (node (node (lf 86322065875085) (lf 126450683002932) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 138004279803930) (lf 13356277955) (lf 13356277955)) (node (lf 7449960495) (lf 7969660049559096819724) (lf 7449960495) (lf 7449960495)) (node (lf 3383707) (lf 1044942876695887908) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 9060401224) (lf 8781650074967428808752) (lf 1335435)) (node (lf 3691307043) (lf 136354877866086) (lf 3691307043) (lf 3691307043)) (node (lf 14295916691) (lf 138003206307928) (lf 14295916691) (lf 14295916691)) (node (lf 137455329837244) (lf 6493947549655459119124) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 385035) (lf 9150449837458353291292) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1130491476527284232) (lf 7449468971) (lf 7449468971)) (node (lf 6241869909) (lf 8191020976244990836744) (lf 6241869909) (lf 6241869909)) (node (lf 3162411) (lf 1044925283570057238) (lf 3162411) (lf 3162411))) (node (node (lf 10805764233) (lf 1116987273641639980) (lf 10805764233) (lf 10805764233)) (node (lf 136902151184567) (lf 1103500665894404116) (lf 136902151184567) (lf 136902151184567)) (node (lf 56631493189671) (lf 7453277314084833198088) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375457) (lf 6494001599448057430048) (lf 3375457) (lf 3375457))) (node (node (lf 2214846491) (lf 864791188845625398) (lf 2214846491) (lf 2214846491)) (node (lf 15369543875) (lf 1130525562998865952) (lf 15369543875) (lf 15369543875)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091)) (node (lf 954848891969896476) (lf 7305703377987562766374) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 4630814725) (lf 1117012563415990362) (lf 999907981276201030) (lf 4630814725)) (node (lf 3288637449) (lf 1053947873035206720) (lf 3288637449) (lf 3288637449)) (node (lf 9003002018649834406084) (lf 1103500669115629636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 6494001592850987663380) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 4362477615) (lf 1103500665089097736) (lf 4362477615) (lf 4362477615)) (node (lf 6376087631) (lf 8781325793804024987656) (lf 6376087631) (lf 6376087631)) (node (lf 3359031) (lf 1071957876451164182) (lf 3359031) (lf 3359031))) (node (node (lf 828750302433935496) (lf 1035927976698888244) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105565935550638) (lf 138001058545686) (lf 105565935550638) (lf 105565935550638)) (node (lf 9076843046387410583718) (lf 8191210127429340741640) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539303) (lf 1044942876427452448) (lf 3539303) (lf 3539303))) (node (node (lf 14966579355) (lf 8486457137089800208438) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 134705745002532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 1044925282898968588) (lf 1859795) (lf 1859795)) (node (lf 1116987274648551468) (lf 7453367402570055188518) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 581639) (lf 864776894657495068) (lf 8191246185913173721150) (lf 581639)) (node (lf 1053937981793255562) (lf 1026937269984608340) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1777753) (lf 1130525566756962392) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 882806691967041556) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 7822239236948668891180) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 1130500272888872972) (lf 29140480991253) (lf 29140480991253)) (node (lf 6913040483) (lf 7969714090555602108424) (lf 6913040483) (lf 6913040483)) (node (lf 3260741) (lf 7231844337501482516506) (lf 3260741) (lf 3260741))) (node (node (lf 981871590655615114) (lf 1035933474257109044) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115557171377) (lf 1103469879971020826) (lf 106115557171377) (lf 106115557171377)) (node (lf 13355938164155175485482) (lf 1044953869933281288) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408249) (lf 7231916400593078714404) (lf 3408249) (lf 3408249))) (node (node (lf 2617548835) (lf 12885606464) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1130525563401519142) (lf 58829979639883) (lf 58829979639883)) (node (lf 974951) (lf 7231916387398939181068) (lf 974951) (lf 974951)) (node (lf 100064618414134) (lf 828759099868315690) (lf 100064618414134) (lf 100064618414134))))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 1044939578966261808) (lf 548883)) (node (lf 6778429477) (lf 15301640278) (lf 6778429477) (lf 6778429477)) (node (lf 6375989323) (lf 1103500667773452336) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521933496) (lf 8781541968785162420236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 80999653353768227677749252) (lf 10469687324) (lf 1044957173836922968) (lf 80999653353768227677749252)) (node (lf 846773498580123812) (lf 8634112179761805312100) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12765570287955624935450) (lf 8190984947447971807240) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3391773) (lf 7231817313704694988822) (lf 3391773) (lf 3391773))) (node (node (lf 10256777031044682629126) (lf 1035922479140896812) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 1103473178103300116) (lf 135802102669479) (lf 135802102669479)) (node (lf 107598678076771388835266596) (lf 8191102041038283653128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473749) (lf 7969885237237047148570) (lf 3473749) (lf 3473749))) (node (node (lf 88521223348365) (lf 1117012562409111604) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 1103473178908606496) (lf 13624729795) (lf 13624729795)) (node (lf 16040943847) (lf 7010438364923710062604) (lf 16040943847) (lf 16040943847)) (node (lf 3506559) (lf 1044943976207532068) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597603) (lf 116557292945492) (lf 972881985465417790) (lf 1597603)) (node (lf 30239724199971) (lf 1026926274868215872) (lf 30239724199971) (lf 30239724199971)) (node (lf 1744981) (lf 16846225592) (lf 1744981) (lf 1744981)) (node (lf 210014640652350) (lf 7305604288900155785236) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302667) (lf 8043735265026314502172) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1130496974085505032) (lf 11879702699) (lf 11879702699)) (node (lf 6241820701) (lf 5903633718300100444168) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 7305658333195195957270) (lf 3309867) (lf 3309867))) (node (node (lf 14563860617) (lf 9150566939844758159404) (lf 14563860617) (lf 14563860617)) (node (lf 12953559213) (lf 1130534358286712852) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219110) (lf 855785093397463048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 7969741125347505913888) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 8412580088802280210486) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 1130494776941264932) (lf 15369543813) (lf 15369543813)) (node (lf 2023669) (lf 6125039685380314759180) (lf 2023669) (lf 2023669)) (node (lf 981870486713761803) (lf 882806693175001126) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 13221568645) (lf 6715389547731715719196) (lf 999910180299456586) (lf 13221568645)) (node (lf 1400875) (lf 9150566950839874437184) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834291348) (lf 1130514570432561222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 11543150636) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 134705744773128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826974) (lf 7231817306008113594376) (lf 1826974) (lf 1826974)) (node (lf 3244351) (lf 7305793441184017317910) (lf 3244351) (lf 3244351))) (node (node (lf 972878685320429704) (lf 14227767348) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015575691422) (lf 1130511268676403222) (lf 105015575691422) (lf 105015575691422)) (node (lf 136904835916005) (lf 7453367386077380771848) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457387) (lf 8191327234213792120864) (lf 3457387) (lf 3457387))) (node (node (lf 8191210140627843104918) (lf 1026920777310191670) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15436669062) (lf 1130500274633703462) (lf 15436669062) (lf 15436669062)) (node (lf 991349) (lf 7231871351402665394188) (lf 991349) (lf 991349)) (node (lf 9060286516) (lf 7969885243834116915238) (lf 9060286516) (lf 9060286516)))) (node (node (node (lf 1630343) (lf 981870486713958428) (lf 1044957172092092478) (lf 1630343)) (node (lf 24741897609229) (lf 8486484175180238897236) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973401673) (lf 138004280361054) (lf 5973401673) (lf 5973401673)) (node (lf 3178773) (lf 127555698065428) (lf 3178773) (lf 3178773))) (node (node (lf 29139004465157) (lf 8633895976193365557292) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387172460461588500) (lf 1130511268005314572) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15504023779) (lf 6125057697579801018376) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 828753601236353050) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236565) (lf 5771952180) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305118384) (lf 1130494776270176282) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1126030764498763946) (lf 5534689831825006821388) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3506553) (lf 855785095276511268) (lf 3506553) (lf 3506553))) (node (node (lf 11208532131) (lf 128655746220096) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519692063694858) (lf 138001058709546) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7986798647) (lf 882806691430170636) (lf 7986798647) (lf 7986798647)) (node (lf 1035927978913873974) (lf 127555698245674) (lf 1035927978913873974) (lf 1035927978913873974))))) (node (node (node (node (lf 1138821) (lf 15704612970) (lf 1044942877501194288) (lf 1138821)) (node (lf 125905692565637) (lf 125358956118106) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 1130534360165761072) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 8191327223218675843084) (lf 2056411) (lf 2056411))) (node (node (lf 10537246853) (lf 128653330300956) (lf 10537246853) (lf 10537246853)) (node (lf 846773498580074636) (lf 1103458883646619656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410684874907) (lf 5682263782215928414216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 828750302432985110) (lf 3244321) (lf 3244321))) (node (node (lf 10671546515) (lf 8412670155297269645356) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 1130500273425743892) (lf 135802505322663) (lf 135802505322663)) (node (lf 125909316706469) (lf 828755799051681800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 6125057710773940551712) (lf 3408215) (lf 3408215))) (node (node (lf 121506572181645) (lf 12214403126) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 134702523744288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958121) (lf 8781325796003048243212) (lf 1958121) (lf 1958121)) (node (lf 9060401163) (lf 8191327236412815376420) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1409359877) (lf 119855827861590) (lf 891820490707484740) (lf 1409359877)) (node (lf 819750800901554310) (lf 8043735284817523802176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726248130400632852) (lf 1130514569895690302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3187075) (lf 7010483405318030360596) (lf 3187075) (lf 3187075))) (node (node (lf 1433759) (lf 981870486714236956) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1130507969201946632) (lf 11745452199) (lf 11745452199)) (node (lf 1810645) (lf 6493929528659879837704) (lf 1810645) (lf 1810645)) (node (lf 3178801) (lf 7231916392896497319958) (lf 3178801) (lf 3178801))) (node (node (lf 14563942549) (lf 9150638997438796218412) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 1103472078725873686) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 972878683709308936) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424613) (lf 7969786161343779700768) (lf 3424613) (lf 3424613))) (node (node (lf 6375596055) (lf 981884780365283382) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 134702523777060) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007219) (lf 7305631306099873546252) (lf 2007219) (lf 2007219)) (node (lf 1116978478555529244) (lf 999900283486847014) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 11074183301) (lf 774704903586414620) (lf 1071975470918910040) (lf 11074183301)) (node (lf 10994736874783114616842) (lf 9150639008433912496192) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48934106488855) (lf 138004280164422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 828755799856988180) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 94563771777068) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 1103463281961631756) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376071201) (lf 6125039683181291503624) (lf 6376071201) (lf 6376071201)) (node (lf 3375425) (lf 7969885235038023893014) (lf 3375425) (lf 3375425))) (node (node (lf 10404098780955983101962) (lf 15435874356) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926223028256) (lf 1103500666028621846) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925227) (lf 7969885227341442498568) (lf 1925227) (lf 1925227)) (node (lf 3342703) (lf 7231871364596804927524) (lf 3342703) (lf 3342703))) (node (node (lf 4362346513) (lf 8412697182392592056374) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964745) (lf 1130507971215212582) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040053) (lf 1044926382410612748) (lf 2040053) (lf 2040053)) (node (lf 119855827861556) (lf 1044946175365038118) (lf 119855827861556) (lf 119855827861556)))) (node (node (node (lf 9740205138888510980100) (lf 7084369465202851627036) (lf 1044946177378304068) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 1026940568519524438) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8120901717) (lf 5460866824533992112136) (lf 8120901717) (lf 8120901717)) (node (lf 3162391) (lf 1044942875622146068) (lf 3162391) (lf 3162391))) (node (node (lf 10182981059645083369476) (lf 11543429164) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 1103500665357533196) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772475619) (lf 7305649318299359805448) (lf 15772475619) (lf 15772475619)) (node (lf 3424585) (lf 7010528444612839030810) (lf 3424585) (lf 3424585))) (node (node (lf 18143888187405) (lf 136347495497780) (lf 18143888187405) (lf 18143888187405)) (node (lf 869298094524989600) (lf 138001058578458) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315742821) (lf 6124985642184786214924) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 972878685588357156) (lf 3375485) (lf 3375485))) (node (node (lf 11476983971) (lf 14630469704) (lf 11476983971) (lf 11476983971)) (node (lf 15772377291) (lf 1130514568553513002) (lf 15772377291) (lf 15772377291)) (node (lf 16577781943) (lf 1071957875780075532) (lf 16577781943) (lf 16577781943)) (node (lf 1105992) (lf 7969885246033140170794) (lf 1105992) (lf 1105992)))))) (node (node (node (node (node (lf 548869) (lf 704523) (lf 882806693846089776) (lf 548869)) (node (lf 8338730055520019054755) (lf 14227783764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713357) (lf 1130534359763107882) (lf 13624713357) (lf 13624713357)) (node (lf 1693419988264583256) (lf 8781505939988143390732) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 352267) (lf 8412535038512355262492) (lf 1044946177512521798) (lf 352267)) (node (lf 103915460059301) (lf 1117018059967332438) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 1044946174157078548) (lf 3326231) (lf 3326231))) (node (node (lf 14295474325) (lf 136350985551916) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 1103464382010146836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8634112179769926238370) (lf 6494001586253917896712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244363) (lf 999900282681540634) (lf 3244363) (lf 3244363))) (node (node (lf 88521223397517) (lf 1117009263874179124) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1103500666297057306) (lf 5033746499) (lf 5033746499)) (node (lf 7449960551) (lf 7231790286609372577804) (lf 7449960551) (lf 7449960551)) (node (lf 3506557) (lf 7969849213937586257956) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335431) (lf 1035933476472012864) (lf 8191327243009885143088) (lf 1335431)) (node (lf 125355869642884) (lf 128658162139236) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107619411) (lf 134703731900490) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 1071984264059142156) (lf 2007261) (lf 2007261))) (node (node (lf 385041) (lf 8043645193033766928412) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 1130485978969063432) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956382669815962) (lf 7305577260705321746440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408169) (lf 6493992586751244533782) (lf 3408169) (lf 3408169))) (node (node (lf 10134659209) (lf 1026915279752052780) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 1103489670777962516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1099005867796758692) (lf 7010555456314998652936) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440987) (lf 7969732118148251156512) (lf 3440987) (lf 3440987))) (node (node (lf 8117414155484147122316) (lf 126456051843126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940559313576148996) (lf 1130512368859136032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 974947) (lf 7010456379322219577356) (lf 974947) (lf 974947)) (node (lf 10470121500) (lf 8781415882289246978086) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 4630618117) (lf 136348502523990) (lf 1071964475802632260) (lf 4630618117)) (node (lf 3288653861) (lf 981890277923536960) (lf 3288653861) (lf 3288653861)) (node (lf 117112149942421) (lf 138004280098878) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 828752501322055700) (lf 3260675) (lf 3260675))) (node (node (lf 2214731785) (lf 8486484144393913319452) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 1103492968507588616) (lf 16040583343) (lf 16040583343)) (node (lf 778331) (lf 7969669054559328321544) (lf 778331) (lf 778331)) (node (lf 3473717) (lf 891813891356016662) (lf 3473717) (lf 3473717))) (node (node (lf 14563942537) (lf 100061329932340) (lf 14563942537) (lf 14563942537)) (node (lf 106115691372719) (lf 1103478675795738646) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266394310) (lf 7305766411889671651336) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408231) (lf 999900283084193824) (lf 3408231) (lf 3408231))) (node (node (lf 14966595743) (lf 954863182332723254) (lf 14966595743) (lf 14966595743)) (node (lf 98530627489893313900199942) (lf 1130514568150859812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056419) (lf 828752500785184780) (lf 2056419) (lf 2056419)) (node (lf 1035922481624170540) (lf 8191210143922015158310) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 73735) (lf 9150359765465805717532) (lf 7969876249829001691198) (lf 73735)) (node (lf 8633859947400709554314) (lf 136347495612488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151174) (lf 138004280197194) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 7453277320681902964756) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1130493675819008012) (lf 12282388643) (lf 12282388643)) (node (lf 193520355442720) (lf 7231844327605877866504) (lf 193520355442720) (lf 193520355442720)) (node (lf 3547567) (lf 6125039693076896153626) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 105558888153140) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 138004279771158) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 1044946173351772168) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506547) (lf 7305676355290286866468) (lf 3506547) (lf 3506547))) (node (node (lf 12953329821) (lf 8634112154473037873206) (lf 12953329821) (lf 12953329821)) (node (lf 1477229061188665352) (lf 1130514568285077542) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 8121147495) (lf 8191120057635816423436) (lf 8121147495) (lf 8121147495)) (node (lf 136348502523956) (lf 1044957170481479718) (lf 136348502523956) (lf 136348502523956))))) (node (node (node (node (lf 286731) (lf 15301640203) (lf 127555698294832) (lf 286731)) (node (lf 55528894275619) (lf 128657088397396) (lf 55528894275619) (lf 55528894275619)) (node (lf 14832672909) (lf 1130511270421233712) (lf 14832672909) (lf 14832672909)) (node (lf 136905775325369) (lf 7453376395475658784780) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1400971) (lf 105563585773596) (lf 1044957172628963398) (lf 1400971)) (node (lf 97318390243469) (lf 8634112174264247173210) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033349713947) (lf 7231754255613330292744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 1044957169273520148) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 8412580083304722071596) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1130491477332590612) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604257418382426180) (lf 7305658325498614562824) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375445) (lf 8191210137324945391642) (lf 3375445) (lf 3375445))) (node (node (lf 103914386186389) (lf 136347495612468) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 1130534358689366042) (lf 13624713411) (lf 13624713411)) (node (lf 7449927759) (lf 8191020978444014092300) (lf 7449927759) (lf 7449927759)) (node (lf 3408255) (lf 7453376408669798318116) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597579) (lf 125353386082376) (lf 882809992917844030) (lf 1597579)) (node (lf 3691372583) (lf 136355146301546) (lf 3691372583) (lf 3691372583)) (node (lf 14698569923) (lf 134705074077790) (lf 14698569923) (lf 14698569923)) (node (lf 7986733119) (lf 828747003763834900) (lf 7986733119) (lf 7986733119))) (node (node (lf 647199) (lf 954848888547246108) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1130493675550572552) (lf 4228243495) (lf 4228243495)) (node (lf 6241869853) (lf 1044916486537379848) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 6494001593950499291158) (lf 3195179) (lf 3195179))) (node (node (lf 12416458903) (lf 8412697176895033917484) (lf 12416458903) (lf 12416458903)) (node (lf 16711622839) (lf 1130522263658627092) (lf 16711622839) (lf 16711622839)) (node (lf 65428391780423) (lf 7969786148149640167432) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408225) (lf 828753601639006240) (lf 3408225) (lf 3408225))) (node (node (lf 2214846487) (lf 7822284278442500816950) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 134705744969760) (lf 125908377182403) (lf 125908377182403)) (node (lf 811059) (lf 7969687071156861091852) (lf 811059) (lf 811059)) (node (lf 954848888546885643) (lf 7969786164642314584102) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 9463472261) (lf 1035953267681312868) (lf 127556637884486) (lf 9463472261)) (node (lf 162730942447652) (lf 1116998268757917760) (lf 162730942447652) (lf 162730942447652)) (node (lf 9003002018649834406036) (lf 1130525565414785092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326211) (lf 828753600833699860) (lf 3326211) (lf 3326211))) (node (node (lf 1543675923) (lf 8634103132980131954716) (lf 1543675923) (lf 1543675923)) (node (lf 4362477613) (lf 1130522262853320712) (lf 4362477613) (lf 4362477613)) (node (lf 1827034) (lf 5903651732698609958920) (lf 1827034) (lf 1827034)) (node (lf 3408183) (lf 7305766419586253045782) (lf 3408183) (lf 3408183))) (node (node (lf 972865490509791368) (lf 1116992771199516724) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105565935550622) (lf 1103486372377247766) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870068535266164902) (lf 1044939576281907208) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 7969885240535582031904) (lf 3359083) (lf 3359083))) (node (node (lf 12819095703) (lf 8634031089679745056822) (lf 12819095703) (lf 12819095703)) (node (lf 13356253318) (lf 138004279885860) (lf 13356253318) (lf 13356253318)) (node (lf 1859763) (lf 6494001588452941152268) (lf 1859763) (lf 1859763)) (node (lf 100064618266676) (lf 7969876236634862157862) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 1122439) (lf 85766739230748) (lf 1044943977952362558) (lf 1122439)) (node (lf 1417261) (lf 1035944469373567060) (lf 1417261) (lf 1417261)) (node (lf 5973401685) (lf 134705745428568) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 891813891221798932) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 819749695953223724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703204) (lf 134702523580428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7181475939) (lf 8191075019440519381000) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 7305631313796454940698) (lf 3162439) (lf 3162439))) (node (node (lf 981870491076804746) (lf 1053947873035026484) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115557171361) (lf 1130491477735243802) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411765419) (lf 8781623031379431981064) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424633) (lf 7305703376888051138596) (lf 3424633) (lf 3424633))) (node (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 138004279902246) (lf 58829979607107) (lf 58829979607107)) (node (lf 974935) (lf 7305703363693911605260) (lf 974935) (lf 974935)) (node (lf 100064886849590) (lf 855785095679164458) (lf 100064886849590) (lf 100064886849590))))) (node (node (node (node (lf 548899) (lf 15436177510) (lf 7305793455477668479024) (lf 548899)) (node (lf 55528894341157) (lf 15435874390) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1130522265537675312) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521802424) (lf 8191264172823892541452) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9887580933094851559428) (lf 119857237147676) (lf 1071984269159415896) (lf 9887580933094851559428)) (node (lf 792728653582860428) (lf 137999716098084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12765561280206010400794) (lf 1044912088490803208) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3522845) (lf 7305604289999667413014) (lf 3522845) (lf 3522845))) (node (node (lf 10256777044238822162438) (lf 1116987273641525292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841255) (lf 1130494775867523092) (lf 105015642841255) (lf 105015642841255)) (node (lf 13134604257418382180388) (lf 1044926382142177288) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490133) (lf 8191246166121964421146) (lf 3490133) (lf 3490133))) (node (node (lf 103914654638229) (lf 1035953265466703924) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 1130494776672829472) (lf 14161600707) (lf 14161600707)) (node (lf 16040943791) (lf 7231799293808627335180) (lf 16040943791) (lf 16040943791)) (node (lf 3539327) (lf 8781541981979301953572) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7158066364012550996100) (lf 116554004594699) (lf 999903583229689918) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1035933474257174592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734814781461) (lf 138004682702958) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014640521278) (lf 7969687075554907602964) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433739) (lf 8412670146501176623132) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1130500272620437512) (lf 11879702695) (lf 11879702695)) (node (lf 14832853205) (lf 6051207670890045292552) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 7969741119849947774998) (lf 3326251) (lf 3326251))) (node (node (lf 14564139159) (lf 8486529189186280128556) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 1130488178931875862) (lf 12953559197) (lf 12953559197)) (node (lf 13208400238163494748198) (lf 882806691161735176) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539297) (lf 1044926383752790048) (lf 3539297) (lf 3539297))) (node (node (lf 4228112411) (lf 8486367065097252634678) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1130496975964553252) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 828750301761896460) (lf 2056437) (lf 2056437)) (node (lf 981870490002604060) (lf 891813892429758502) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 127556906319946) (lf 10000375941)) (node (lf 58827026571307) (lf 8486529200181396406336) (lf 58827026571307) (lf 58827026571307)) (node (lf 48934106587159) (lf 1103500669249847366) (lf 48934106587159) (lf 48934106587159)) (node (lf 3383707) (lf 1044926382947483668) (lf 3383707) (lf 3383707))) (node (node (lf 5570224147) (lf 864785690750517292) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 138004279656456) (lf 11879702701) (lf 11879702701)) (node (lf 14967062686) (lf 7453178234893030866952) (lf 14967062686) (lf 14967062686)) (node (lf 3277119) (lf 7453367393773962166294) (lf 3277119) (lf 3277119))) (node (node (lf 972878685320413320) (lf 704564) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581121) (lf 1103490770423824406) (lf 1581121) (lf 1581121)) (node (lf 16712016103) (lf 7969876220142187741192) (lf 16712016103) (lf 16712016103)) (node (lf 3195245) (lf 8781623044573571514400) (lf 3195245) (lf 3195245))) (node (node (lf 1318945) (lf 1035927976699150390) (lf 1318945) (lf 1318945)) (node (lf 126457193447558) (lf 101166210785318) (lf 126457193447558) (lf 126457193447558)) (node (lf 958565) (lf 7305658327697637818380) (lf 958565) (lf 958565)) (node (lf 116557292929076) (lf 8191246172719034187814) (lf 116557292929076) (lf 116557292929076)))) (node (node (node (lf 1122313) (lf 1026906483658752028) (lf 1071984267414585406) (lf 1122313)) (node (lf 26941055082509) (lf 9150566961834990714964) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120901719) (lf 1130534363252768862) (lf 8120901719) (lf 8120901719)) (node (lf 3195157) (lf 1071957876316946452) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 105564659515436) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1103490769752735756) (lf 1499191) (lf 1499191)) (node (lf 15772459235) (lf 6272631650169745866760) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 7231871359099246788634) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236557) (lf 119852807815220) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194305118368) (lf 1130496975293464602) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1126030764498567338) (lf 5682263784414951669772) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539321) (lf 882806693040783396) (lf 3539321) (lf 3539321))) (node (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1130507971483648042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 891813890684928012) (lf 7986667575) (lf 7986667575)) (node (lf 1116992772206690358) (lf 1071957877793341482) (lf 1116992772206690358) (lf 1116992772206690358))))) (node (node (node (node (lf 1204357) (lf 16643981323) (lf 8781532981377116962864) (lf 1204357)) (node (lf 94569074278532) (lf 126458467762266) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 138001461477438) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 1044953870201716748) (lf 893021) (lf 893021))) (node (node (lf 11610988677) (lf 136349911810076) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 1130480481410842632) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675210) (lf 5903624711100845686792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 7231844335302459260950) (lf 3277089) (lf 3277089))) (node (node (lf 12282159251) (lf 8486457131592242069548) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 134702523645972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 128108474179749) (lf 7010528434717234380808) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424599) (lf 6493992592248802672672) (lf 3424599) (lf 3424599))) (node (node (lf 6936696433977169445004) (lf 116560447045686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 138001058627616) (lf 1613893) (lf 1613893)) (node (lf 16040927409) (lf 5903651734897633214476) (lf 16040927409) (lf 16040927409)) (node (lf 136348502523915) (lf 1044953871812329508) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 2483101701) (lf 119852807929867) (lf 909834889216999492) (lf 2483101701)) (node (lf 1035923583015338118) (lf 8412670166292385923136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726246480931749908) (lf 1103500668712976446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195139) (lf 7231844334202947633172) (lf 3195139) (lf 3195139))) (node (node (lf 95668115947654) (lf 1026906483659030556) (lf 95668115947654) (lf 95668115947654)) (node (lf 12819226795) (lf 1103489669972656136) (lf 12819226795) (lf 12819226795)) (node (lf 14832803997) (lf 828744803935240200) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 7305703369191469744150) (lf 3309873) (lf 3309873))) (node (node (lf 12416360585) (lf 12214255668) (lf 12416360585) (lf 12416360585)) (node (lf 35738356211759) (lf 1130493676490096662) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805324288199) (lf 999900281473581064) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457381) (lf 1044931881311010848) (lf 3457381) (lf 3457381))) (node (node (lf 6375858207) (lf 1026920777310076982) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 138001058660388) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056439) (lf 7969714092754625363980) (lf 2056439) (lf 2056439)) (node (lf 11543085067) (lf 127555698212902) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 13221666949) (lf 8043555121041219354652) (lf 127558248497246) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 116554004594760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232641470487) (lf 1130534361642156102) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 1044928581970771988) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 981879282806980652) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1130484879725854732) (lf 1466419) (lf 1466419)) (node (lf 6241853473) (lf 6272613635771236352008) (lf 6241853473) (lf 6241853473)) (node (lf 3408193) (lf 8191246163922941165590) (lf 3408193) (lf 3408193))) (node (node (lf 85232590831888008332066826) (lf 15704342580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 1130522263792844822) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030211084387) (lf 8191246156226359771144) (lf 61030211084387) (lf 61030211084387)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023))) (node (node (lf 10625612834976808796176) (lf 8486484158687564480566) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166948361) (lf 1103489671985922086) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 8781397853597086302220) (lf 2007269) (lf 2007269)) (node (lf 119852807651339) (lf 8781559997477323096102) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 9195012228) (lf 819740898920677404) (lf 8191327254005001420868) (lf 9195012228)) (node (lf 11068532859376786243596) (lf 1035947767908483158) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426865737) (lf 5534653800828964536328) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 7453376399873705295892) (lf 3211543) (lf 3211543))) (node (node (lf 10537312403) (lf 119858310889516) (lf 10537312403) (lf 10537312403)) (node (lf 65425170161687) (lf 1130525561656688652) (lf 65425170161687) (lf 65425170161687)) (node (lf 15504007363) (lf 7453223270889304653832) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 7231916395095520575514) (lf 3457353) (lf 3457353))) (node (node (lf 10478164982626875818004) (lf 116554004594740) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 1130507970409906202) (lf 1597507) (lf 1597507)) (node (lf 7315742765) (lf 6272559594774731063308) (lf 7315742765) (lf 7315742765)) (node (lf 3391869) (lf 999900283352629284) (lf 3391869) (lf 3391869))) (node (node (lf 12013854883) (lf 15301640264) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173196812426) (lf 1103500667370799146) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136356019617974) (lf 7305766414088694906892) (lf 136356019617974) (lf 136356019617974)) (node (lf 589835) (lf 8191327239711350259754) (lf 589835) (lf 589835)))))))
set_option maxRecDepth 524288 in
private def p37917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d48b4515b960a02948ca91891766030c15c8083232e301c8c591690172074c0e781cb18ee2dac5c7817701aa01a48a6915b22ee02cc1548bf1047a0bdc089867f0c821a2c263815ea2d302948ca82b922d1462e05291950572462c8b4d16906a1462e58280a5232a46245d9803122de2e3c0bb9197180e189414d81f517e20aa403580350186456c041861d0c36074c0e783ff18ee2dac634914d01aa12348c551998ef61a2a8cbcb05014a46548c48bb30186456c15c808304de187430d828104da2f440188035008a45bc5c78177012a198431e8689232e0d440e981cf07fe31dc5b58c6901aa12340af5197814a45a48cac6250c36464e14c829d011e0afc8c75191853a463e0fb826ca31b1de4377518b82be02cc34587098ef619aa005c15f0d161a3c32086490cd61c24059800b07e146260e282b906d60d42052c0a5186d461e34787590e1145de06a806922ed46163128623011602340d287a6a307077c05991570d31460630e917f811a05b28a8d15102ee022c582517d8c4a0d348bdc35505720df28a9c5cb0b7e01c40398325229102968a99175014a30741b382dca2eb07141b48350814b459c60380a504e22f441398b0500b2022c8a98bb322e22b6c8ba8173014545d603380cb22b60a84043917503a6073c0e58c7716d62e3c8a6917981aa02cc8bbc66b0cda1904322868b0d02057c2628114a2eb0d54187917384962fc28b8c05901161894311821f014600c409f81a322df072c89e5153816e459c60380a5057230741388bd104e62c1402c80a305862fc405e8059043e00c489e9153049604fc56d51638d061d6435151538c4a188c0d1814504962b6a3e2c67d0ef21962328c77b0ced02968a98c3706ce3074052865104422f441238bf10f8a0c3c1aa5153814a1f141a840a5a2c602923e2c65105860ae45f88c1d048e08845e840a58c3a1f14052861b03a6073c0e581c518ee2dac5c780d522a631a48768c5f08c624928b6c369186d45ae3c68760a2d30d9c61b51678c364576047915ca2cb02441ff516383a6131c63b51618f1e1d463c08750a2bf0ae405f51598c3a45628aec2bf04d102968ad8bb3014a2e3c0da8b6b069e30da110c2210042089a1a7c31106d20d32052d15b176606ac05580a50ca20d3c30e808d02da05c40c28173030e007c01880cd166a2c1402180950cca191433c822317a2085407c515b835618740d681af171e2dac89bc08d22b119463289149226d45660728170a2af1de4334515589a631da8a9cb8f176645448a680850c4a188c30e848d10be057c0d2868f0c921c241f883830816314a8a8c17302ea05dc59a8b05229f015c051514d8c3a186c20c84152297317c8768c68a29302e405d8354a26f44dc16182b917e23074125914915b544de328834d06aa074c0e2913715b630dc1b38c1d049609345f89147927a2f4289bcc37176631dc0a584dd18e524f60fa823c8ca319442df85b7127a0cbc30a493d8ca244dc3088c36927701cc16181f5047d194663d914b0c3624f419e914d15b6154c49d84f30bda451c3a486510f2218d28a3d1470a6945363e69149a29201fa8a5d13708da0cf48a051498b8e16dc02980550a49451e12585a3183945062f28635215f42bc301513798f644dc30d8559228224f28a2c023006a087a8a0d13718e6245c2a9893b0bda13cc8a087910ca21d2429983dd07b22b6c629914380aa433a8a0c33d0c6944fe2f686350caf1e2c32b877d8efa188289ec61d227702340b85137867a44da89cc1d309ad44de54d90b18bca42c2497c30f186d0d3e30e892f098e447c63b434d869e02f41a651358c361b4e163859a8cab1954369513383fe08042e946538ca61dd2898c3370bc218b2897c5e50c6d44b63b6912b8f021b0a894c5f30786119a893c5fb224b17741978616a24717ec2ee832d0c2d441e2ee9106a24307ec01b511f83a6135288ec5f10c6d1b7636e86cd8f1a1b3288dc4bf0c59446625d862ca22f138488ac7110f021cba889c1db06b9444608381a28d8b1b141ae86510dc1443e3c5878d0d81438631090e10d894436267910b897218b2389c7710e251c8e3c68722a2131c8c3c6876aa20f155c309510588ce1c3c38dc78d0e3543fe87f85d2a2071dc4362510185b202fa87fc0310066141a861c5c70b72430a87ec3370c5943ee15f8264a1f30e9400c86e90ef218ea87bc4e121eb1dbc3b887308a43177c29050f38be20d0418250f18bb211c4210843a9c17382c13b901aa1df07dc1438264a1db02441ca83fea1d7074426850e9866a18b2873c6f521cb1d6434150e38c421cf4870c7710f0507ee0fc81fb0ba5437e03a83cea1bb024430d83fea1b7038c21950d9898e139286bc487219a434286ac0b903d118662ee8618a1a702f40f450d19592123456943d180ea0e341e850cf80de01fa866c1c709a5432e2e485bb21931304863c3390c5943162e485bb21870cdc860c4c10c5942fe24886210e4642f63c6877ca1770b0413450b983fa099285bc5d50c0a144485ac76d0e771e0439d50b38956124a858c6050c6a42be3b590ad8f1a1e2a855c0ed02d542a62ea84810c11429e2ea85eb0c0d4296215842d006d428e0fe82bd0489428625584c5213f109c2484a3388ee1204519509d88ee12044dd4a4f949e11d451c509b8466093a301c5d50c05) (ReplayFast.packedGroup 6 0x96c35ec0b30e121aba356c087054601ac35f82d50b161af412d87790d59487e062920101962b948b88b9295cf487c5738aea8c8b105c20d920e8c8301ac05282a7010e02cc33686450d4219ac32086af03e2096c2b3920f0a6208dc17b86bf06ae0d32914c61d0c362ff48768bfaa44f480c01d8096a44b044c5a252238192031454f51ff819247fc2b38ac8a443091c1258aaea43f09dc1398bb6a43b014c90dc247172518f60e78311069e0d341aa8357057e18f409992008c7b469c8dc863ca433092c55a465d8ed2197231ed1a70c7a04cc909c24b15512cbe0ba81de8c7b04cc0948137242618f434c8b2f04962ab2597c61d03be05d459784d309ba2cc2909c06b054e19a405984170836092c907c61d0c362b248768ac4a3070294153892f242e483c8e99213039e469c188834f16ea0d345cb8357035a04cc0948ab3162e019c0ba9182a42724bc8e9920f0c3a2d0c90c81af037a484c5cb51d38c360204042808716ea2f4c0e591d2a41f032c9078b96a43324bc5a18069014a485c15380b30cda1914340920500d2187408a84cf09922fb290bc61d0c36105c20d921597ce43b45f25213a19a2fb2908c0690166470408d520f819205145595205819a0354902520d8c3a118c905c4d717d948262988c5ca40f03240628405153d48168b78b74a407187430d90ed080a2be2900c0cb01922ab28ffd167019603245cc8145156947f60d781b516dd2b9e1388ae6a3f7172c2df81c522ea0c941aa51f997ce14c462a51f78ef6198a8fac61d0c362dd45c2853121da2e0a85ec5b30c4242f43b046578cae18da8b5c5b322d61ce28f9c059014547c63bd86aea3df06b40bb80b3012e47b633487790cc147ae045804f014547a63128623025a049c0d151e78c4a188c0278051034d479620b841b18a9478e32291e18cda02ca8efc7690de54776035806d17c9476e31285cb0b7e0c941be834ca3b30e1c23183cca3af187426b51d58c3602140438b7917e6474e89e82bf23a300c413651cf857e09b28e6d16d173545660d681af16f245645a451cb8c3a186c20b841b2393304c8768c10a35f159c1c3848d07ed469e0469158a2b743b462c492f925e46548b380a522b6469c5fa51ad819a03548b78b76a34f0294497915b0586189404391a7235e0df41a6835105ee0c6c0d581d3039646b28e3c0d5237d46be8d380a5125e456c8ca82c3038a46bc57851bd80a6433a8d7c07304e602fc30d80910f96159c61451a7814a24bc8ad8c08a34b024405f515ba32a459c16180730c4a188c30e861b061e45d41aa823d016a06ac0e981cb006a07ac0fa81a507fe456c8d28b9b16f22bb45dd8bf31832304c0bb848d04ea217a8d2c069237246948d391af04e209cc57351a7854e2ea457d8b8518c6032c0bb841d22f146963128623034a18745758bb716ee2e645fe8c0104ee05dc246885ea2b7073c05a9167234e2d12497c2c300e6456c0fa91a50586029431291bd0356074c0e781cb038a0df41a682f7125d47168e080b2a37f46fc05951c38ed21a02497c08b125e46e460491ad854e2d345cf8b7d00d203540658113235a470634087690cd946fe324866ea37b0b0c0458073017d1afe059867105aa193632686bea37746ec5c481bd166d46ee0da81b916c546e6042808716ed46de0fa91b580b2087a8adc2c3011601cc8ad80bea367161c4714195811606548a751878ef219f28add15b0c4a0b0c045892f052a01cc05281ab03a6073c0e581c5230e021c15691b3047a0c3c63991aaa3672eec59f8b7117262f2c065841d22f2022c0b981750146015c589517980d245e28abc0b322ae19628d8c463023546b65a68c3100d2107405951a9858601cc8d2c30f0479461e1618073047a0c3c5fa515b8c4a0b0c045892f052a0294311861d0c360084018803522de46b40d581d3038a028c1ff81a302e6456c0e791a4a2b700c48b781eb0c4a0b0c4978295010e0ab48d4806922b646c45bc8c191826035420e848d0ace0fd48c3815e8d1f1d6434751b1849a09c48d78c29027e2b228d7c2ad010e187430d84170ace24cc12d86af0c8219ac05980cb16de12345d6515b97762dc45c98bcb178e0354065915aa35b1894161808b125e0a541a88355061e0df40f380a2a35730241268abaa3531894161892f052a469c1aa830f06362d328d3c03122de00d430e861b03a6073c1ff8b49167e2cdc5ad8b6304e2159c2468932a34b46945a24bc397862abc1ed8bc4a34b2e645f98b7718022ff406582a7010a03548adc41d091a002a497c61b234d0296312861b014a456c045892f233a0b0c8d28295234f07f413651a5a33a467c61b51a38a520f328d0c35703bd467e1b3830f069946764978bd122b62fc41248adb22d301bc639c04f00fd19263248683022524be8ad80a505120a3c6038c1d010e0a8463981ab03a6073c0e581c518ee2dac5c78bb3229a01a406580b3125e45a45f8519b86ae0bdc1a6516984962b6c61b9177028a04fc5d98175166924be03982c303ea24bc11e4c73a2b602941478c1d22d22b6c639824b125e2fc28cbc1b5022545b60c3918098e731cc5d9916d069945a66398bb3028a30da639c61d22d22b6c61b814b18e613748aa5169a2b602948b482c317e20a3c8c5c24b183945a60eb915b014a0a3c312835506a20cac1be515ba2b6)) (q (ReplayFast.packedGroup 6 0xd0c194926b25060a6c90e8b1a899b176c392922f00ee49fc8ea876f0ee21b843b5878d0f161dcc3af86ff0eda1e0436185e5042a0844105824d04120cac03391a7011a0bdc2db861d0b96171c2df861b05e203c40a7846d2502031c921835b067a06c41a183291442206c5138525073e280c94184cd016619b43b4868124d62d140679224a4d7186c93544cd899a18cc20d83e0a507171c2db85230c36206c30e8a2104b61abc3bd866b0aa602cc51584cd0b1e18ca940c61b06be27d293fd1a70b9616fc0a6834f064549f603380c7035e077c08991c30d3949ee037805100fd49e603a838d079d49de5b89275851e0b72939c5a3171949c6045828f23e549be8c48b78a4db4944370526b83fa0af4136526996ea092c5bc52678c3a133a325c6b500321cac32552658c622daa930c2b70479497e30292538c421db43c0877ea46b1d7c354517589a62e22859c01f009e06a40b74c098c4a04e409f83768e4b48bc39291a70c3a186c5108a19099e45d2392c61b135217c440e861d1442302491f9243067a48d4929833112be28bc2ed90b3141e108c25692650c0e1db43c0872524be124a859c61d0c36288431185b70b92113c2368a190c0e109c265876d24ae42ca929c6250c3a2df49298376a46b186c604881d247e490c19e86250c3a4984517833116fa48d41bb52619812186c4d482f90baa498436586e70eee4752932c61b08e62862930c0f10c360bc44af46538ca61c5a8bed0f509c53026604861d0c36288426384cf1885302691781cb06aa0b0c15c926122fa2f6c6048247177d498630d895f069a176c30e861b14420cc49308a2ea45f187430d922f1441496e3128623017a070492d82dca4c70d9c1a65261a3aa1dac3c6878b225e497e2658a18a3ab1794302517da2fa2df40e2918922de45b4018801f232a087a8bed17d03962df28accb9b049646f455646bda3aa45645f991cb156e096c06386bca4bb023430e817102da18943118031003e037c10f925b851e06a292cd18317a9495e3c08724a4ab470c35852538382079c0b652518ee21dba927c671016549365bf91a716a1492e8c49194a45f133c9175249a34e2df2390c7210e6a1e52388c7810e21491e1ff8c3ca48b09b45fb523f8c3648fa921c61b13e949061b38b7ca47f0d044d4523d8bde132431b523b987a105c6245237811a186c91b523983960d5291bc26b04d200c405e913ca46b070406f8170a46709541b9916d15ce2bb413a8bbaa46307048b6522f898e2e228d3c1c9234d4876046861d2439487e046861d007600f45798b25243b037c0c6816ea4331e343c5912e8cef19dc3bd865a85a72ddc2b38b84844f0b2c169892f044e2f6c123824b177e46f455d42d3844e0b2c31285cb0b7e0b1c169835506a20df490c832517b6092c0968abaa1a343445545219858e089c30d859b0a7a30d290ac01d219d243630e90cc85a70b1c11391670596189430d81ab0396073c0e981c50b3646e41be91db0a8a0d3417b890d184a30c420c82cd05a62d345be846301aa4842486c61d121a242c2658c30a3630a841518bd2a35b01a46008bfb235a06f48d852138832105490a517589962d8a5afc1cf06220d52587c24d17690d3e06f916e844f0b2c1a79183058e45d431286230c362d7c31e81cb039e166c58781a3020a04fc1659183058e186c2cd8227049a2b5c29e8ab2844f0b1c30d859b24262ed45f78553044d484e163861b0c7a166c05c830f0a7a08f40fa8bcea3fb07d410f4b0f90ae02d4587914f23fa484c0bb8b970a7a2ec2909cb75240f14f45c651fd95d214f4581514f816a453a587c6230b6e172458680a323d6016c0a7845309092c365878b0d15be05d45714b0d82fa05dc5864b0f961e2dbc0bc8ae4869f0d3c5af91fca3ff032c57251fd8b0a0cf448391718baa42c25afc331065e0d32322c61b0b3518f61aa832b06a10d3e1a781450c7a0d3c32281ab227a00cc046861d234e1ab405291670c3619042b383ff16272ea40d78b5a8d5b186c4824645828a04cc324434f8c36241431e81ab069e1914324913d0062007c10f92208c9347f459b81ad1675191631e834f035618748d39213037206b426b8bac8c8306ac5cc81ad035e2ddc8d38b44869f18f40529167069e45d405b92190ace092c0d5861d0c362a9c56481b507fe2aa4019913c8c7b0294151806b22ce18f4356824b0c82051409d8aa7156a2a8c04381f1019e044c34187590d6648b412d920723fd19061258247014a459c90f8649156a19143204649848e487c35680a50c7a0a8c0359167027e2d7c5db8b3f1626021c0f880cf0c9248b25afd16716be021c041917115d52d7e123921f0d5a029431e82a300d6459c5af8b45235a044c34187590cde02cc20b841b24512d7e029814b0b6e188c2e4813f089e4874123921f0d5a029431e82a300d6189430e81f122e2089c10f81a9005a00c40b7922d0eb21a0c9178b6716be2c2428f8b5508722b840be885aa45f044c06a80cf161948b6035866f0d4602cc2c78236a43b091c90f824b0d5a029431e806b22ce1894311861d16762e64556921d1726021c09f8b0f019e044c33e9171043e1de457281a9005a00c4330804302de02540bc8b6ea43f480406591bd17251ab605282f7069a0da41ab9167048e092c116921f0d5a2ad48de8bb6a457) (q (ReplayFast.packedGroup 6 0x30f487683ff187600d41bf846323460912964d25505ee07040e581ab017a02e405a80670c3a186c11e8031006a05bc1ff8173175230f45fe80c7010e0aac05986690ef21a641a081dea58f495417b91a102b205b405e80b900ce4b1c2b38243180a14a42a191d917f524f605e80b912794b1e17b92c72341451e17b80bd0172451a963c0bd0172019c121852923b24aac62f854318f54aae2a28b3f18b94aa61268bcea5430f6c1e452658a5208fa8d0d1a7039a2d8c0e58b5116122d0c5b39265167f02f430d853d0b352c260e081cd0396469c0d580bd00ce186c58491a116762d445b180c7055e4aa495092ab016619b43b486a104922cfc9198b4503e208dc294859b24c94a868d391a104962d228d0c1c100ee468495092c5818e48045cd52a1a3422c248d381cb0b9616fc114832902b205b40e681ab017a019c125824918322eec950875925724b0a960c41d22994a4e2648118a343072c8d080bd038209249598b09234e072c2e585bf04520ca40ac816d039a06ac033929325421d6496192c1039a4ae463b859f18e94ac69588bb0a58718744d152c1839a18c495fc5a318e94af65d490ed174d4ae634181ab00ce131408c5293a5724a4a95dc63117a14a4e5e59293179d4ae69198c01180a167c95bc631180d4ad65cc923317254ace06385a317614ac62cf8bb2a54f06ac05a80670c3a044c0ef80cd254d2c260e58b0905fa4abe12592ad981646862d18c469613072c8d38b090496496a584d1a723422b8401d81cd16c64aa40e58b51055e070459d80c70356019c05e92ab016619a43bc86990cc202d430e8b0902de05cc0ef809506ae09bc16e4b09a34e070459d80df161205f404b51a1a34e07345b192a903962d4415781c11676031c0d58067017a4aac05986690ef21a6490e8249167e468493852ab810e020c5a2928b15c14aa630e861b082a10645ad90ed16b14a9e0b9816ea54b072c0e08ba3018e073462181ab00ce187430d92a5164a033c08a8463187643b461e8089082a02ca952c1cb03822e8c06381cd188606ac05a80670c3a487406f8af302de020c0b980b3082a10649138c3ca4b7302c17e8b48a34305cc0e091a703562cfc59d91a124b54a8e0d580bd0c4a0a6c5c991a105b94a8615481f1010e186c33786a3016608dc29485890b36453463b529f857248e294ec0d5036a021c17e929b82ba1b0c94cd1c30d194a5e91f89f48e13006405987090c7d1ad639586b49777186c5dd8bf3231f023c8c752958622498a919c1f724654a4e318859f17a14a461ff8c12a51f0884112928d83ee0a6237bc6db0ded4a1614f928b17a60ab4942528b8116186c1428268a513485c942c59f17e147b68f680b2a5070164144928183ee087a93fc66b016548c606380c1172e48c4574525d81a2033c5ba91a716854956047926aa49705cc0bb927115e148ce30d808f050209aa8fec17303bd475616d8298a35307d48d4515980ba47f2858c0670182025403e878b8cba1992361c0d502251af62558427098a124a356c1cb0d530ae41a8460781420a6a266c08704b105b62e585bf0e4a48bc8d384cd0652072c0b644cd8e4a133491786ad23aa1b0c03b927f0656181c354822925061dba354c24b17de2ec41878c4706b2490a303d22f0c0e2c6c3929233044a469c2e585bf02da02e405e81cb0652154c11f416da45e181c39280770d5a475493f86c30baa09bc8d3808d00ce1894311861d0b9616fc0b6913d24ba037c0d482890d520ca419e863d21620a7c1639259049645645f981f10d791aa635686070e4a48bc26691d50c4a023430e816d0c4644f406f81a90512033403b927f06561b0c3b792430ee61d7c354826f234e0bdc0338229061e093c06482cd0f162cec5cc8ba3010e06ec089925504b91e2e3b7876b0f1a1e2c2ea8359249a2fdc858912f035e044c043841d238947568d3808d0c4a172c2df81c1227a45b4012924b065249ac14c8a97856e02fa3b7c5d523a9181e356922f011a181c0e0913d22da00c49404607899a2a5c91791a70d5a023439280770c4a172c2df86c324fe17943b78329045249ac14d8295243a0b2c0a7846d0c0e4a0e3b9875f0d52093a3b7c625039618f415f82b905291ab6266922f0e4a01dc941928524fe0cac356830f039618f45da82b904962eea356d1a70b9616fc30d83290d5a1dbc5dd82cf13e94a1e89e80df03514a1691791a7099a4a0c91b808d0e4a18742e585bf038205b48b68bbf03ce4a1419486ad15ce1dbc5dd5285a3120c3c5dd824b17694a0e91787251636087c919d1a70b9616fc01881f522de0ca28d5c2cf06bd2c6e04686250c46187400f805d00b205bc0b881c103511dbe15b82dc899b46ac30d876f099a257a3b7d1ab0baa47543b787710dc20934104922f234e023439280770c36075c0e08b1b227a45b40189281246e4a0c108835f12de48cc1b98bf2a50748bc0468209038245b489e803125021ab28d5c209245e023430d86c3038244f48b680312356084448292818c4a186c14e829b244b0ad413651ab8c36257a58dc5cb0b7e0c8c8c491aa8d871c94917807724fe0cbc30d8a2e899b0854108820b049a0824392922f00ee49fc19585db00ce469c04686250b9616fc30d85e523aa13343b5876f05da1e343b889f5120a289c3c586e106be0d6c063833d0362) (ReplayFast.packedGroup 6 0x2f7415581c717da484c0f186a317aa0dcc5ed46a384ae2dd404281ab016a019c06486bf0cfb09bc139827115d247cc5da40018cfa1bbc00086a3162e0bdc9318bda962f1a8c33e86ef0002074c5f69213240a474c12b8b75018e06ac05e80670d8649f434181770eb22ba4337928b01662f4c15685a117e11a8e377867d0002075c0878bd523b6460c002c59d17dd00060e980c704ae06ac05a80670c3a186c00286a3162e1a7434f87690eb2190c340866f0002092c117822d16f2306404280d50166006420a837f2521000606381ab00ce0004001803b022a092c1178c190166118c20a920318252c5e0d580c703be001417b834d0c4a075c351837d03a6095c1258b79183205d426e8b1d0286305a351c00505ee074c9318c310d4609245df46a384ae2df404280c70356019c919924b17ea077c8bb82a90d3e02cc3ac84150832199c9138c28800b095c12586a316f22df41b380048d4706ac12580c700ce021406a86c324fa1a0c0b981770eb2001433786a304922c5c1b38af124e22efa918c2db06f119f61ab867d05ee0d343774bb7817a02d430d81eb03e24912377c25703ae043c93381d48cfb0d5c063810f04ae06ac05e80670dde00145ba80850d8619f434187790eb219843378bb7016649745da803f049a2fbc5ea82dd250a09bc9188ae8a4bb095c5ba808506ae031c05e82cd17aa49c416e8ae904de468601d9230976f02f430e85cb0b8e16fc30d921724262fc45f6859b03a60ca45ee92c306b248fc1f68bd517ce4a24876854c800b095c12580050b1349cc5bc40058356092c0638067010a1b0c34187590cde1a8c0028249162d001603381ab0d861a0c3ac867d0ef219842c48bb700092f3e294859a800b031c05e806704920b74137800523420ac4858859f180a48cc5e74005810a02f405a861b03d600141368aeb246305dc04a51a1810a06ac35180bd0c3608dc294859b245a42c6603923317a12ede03381ab0d861a0c3ac86b3010a02f40f882a905ba2c2613782588b13031c0d580bd00ce2c2404286c30d061d6433786a30d66092c1248b1725160b7493a826f176e2f3c0f882a90b3e096c05982370b122f4258bc1ab017a186c5dd81f1055202cc11b91cb0a52166c60e46ef86ae075c12b86250c4606943778b09010a189431181d704ae069403381ab16121b0c34087690d1a03540b9815c9613095c05e824b049249dc5bc46ef84ae05cc0d5806716ea021406a929a84af06ac05e80b50c3a172c2df861b234e072c0e681c1161246843778257065248c45ee8bed172e4aac9528bd3246e09b41378031006a05bc1ff817317ce022458b835925862f5495c928b0eb22ba43338094962f4aac91881df24fa1a7c92e8759162e199c90e809515d1095e05e861b24aa42c494991a304ad4a4e043808301122bac90fc40517f9095e92a81c1039606ac033825717ee2e640639293243e02ca949d25505660a9460385a117e5487e94990b084af4a8c37791a1039606ac03382570006487c08982ab2389095e95190b10dde46840e581ab017a02e405a80670c3a186c12b816f006200cc06683ff02261a0c3ac866f0dea02cc15582ad047e30f462485290a8a476461d52a3838201dc063920101824a8c5cd4257838201dc12b92c50396095c95390b10356019c94980b2a54f0aac1508c0a84af42c40e581ab00ce095c951929301660aac15685a118914a4e37791a10356019c33687690d024a4a951c15902da07040638ae5080a4b1c5d4425782e649540ac816d038206ac033809301824a9c137825704ea02cc33487790d324a8c0fa8b1b043d4a9e06090b10dde46840e581ab0172019c04a86650cc61da43bd86810cd60464059846305560ab461d8c490a8a0f52858d2550dde46840e081cd039606ac05e80b500ce18746218bad1802031c04382ab216202cc334866d0ef21da433086990d024a9c089835706b2033400180cf183205bc59882dd02e64874137809515fd42c692a81cd1802021c05a861d0c364b4c63190ed07fe3164019838f083605bc6278c7702e601041ed840515fe1684858827318314b4e05e861b0826105c62c8c7725a315142cd46ef8dde073417b8b0917da4954600815902da02f405c80b50c3a186c11e8c75006a2cfc1ff8c77259f159c63146ef961207040e581ab017a02d4033861d0c361bbc9188bdd172e484c95592a517a648dc136826f006200d40fb816f07fe2ed40b98be701124b3c3bd8663012a2ba4945824d17a94b3e335869b01660cfc0ef52a59612484c8d081cb17ba48c40ac816d035602f4033861b010e0aac059866d0ed21bcc9528be70ace2fc42cd852923b22f94964c53b17dd4aae01d803d15d2487458b52a59612484c8d080b500ce187430d90ed07fe2f941bf838f08c60f1c1ed8be0a427187430d92128ddf02f430d86ef2347107420c914d2556166a377d2552342072c8d186ef0de61bd43bc87690eb21984336868325922fdc95282ad18924b2e59f8c46a593468c37987690cda49540e081ab00ce4b2c5cc80c7259230140448b3f01664b361598c06a597468c37987690cda05640b681c10356019c03b8087055602cc063920117364b24963c56725612f0e05a806700ee187430d8bc721da0ffc5e2837f071e118c5e183c6a3474b1c9644245817a02e405a861d0c36)))) (q (q (ReplayFast.packedGroup 6 0x24f43368b9906f21da44fa86f30ace468236ac4170da924f60e38b03000224bc92a929b15ea451c12b91b90356019c059866f0eb21b5c318834505ee24f41268bcaa28f095c0009255237206ac0338bb3038e31dc8a680b30cde1d6436b8345049a451a57ac00124aa24bc94d8b0304ae46e40d580b500ce187430d8af5171e2ecc0e181c716d631dc06a914d016619ac336877b0ed21a2c3798163091a31a487683ff18be0dfc1c78463078e0f6c6294af580ce095c0008b03125e495494d8af5237206ac92292af0ace1b54059866d0ed21bcc8d0c6d5016a019c30e861b0c62161c8d081c7175243b41ff8ba706fe0e3c1e483db1749468605a80670c3a186c63190ed07fe31641bf838f23411b5630e861b0daa107495442ff85fe0be485e5245a3724914957cb99038e49763188c00a48b06ac30e861b0c62491492e86af0ef619ac05986d52553106c0e3915aa54b43b4631525d859e0972922c417016619ac3bd86af0e0a097c00b83f295eb49548dc81ab048b4a145d18b7f18922fdc62181c315ea2d4405980d50cd61dec382925d03562bd4059866d0ed21bcc30e861b187a091487682f71876118c9085227800249545fb8257237202d4033861d0c3600fc0f7801904b60dfc8d1c567248d2c0e12b800124aa46e40d580bd0172019c31291a3160624bc2d2929b244e09bc14a829903ea101411f823d0a860bdc8f280b30d7e19b41ac876916fe491495151e5a3ca317c2098c68a547310c0e88b50a44f09340009267017a02e49528bcaa36f19a40594b03a44e4a8c139826f00022cfc95491b716054ab62028c3ca547000459f92551809489e0008b3f24aa30140eb922703a60a840008b3f0c4a49549568299080a186c0eb8257237206ac033861d06f24a8c1ac86bf13de27d41f68c66a55b075c312822706f24a84951d2cb00014a861ac88f6a347000405e861b2346130c0eb8257000249548dc81ab017a02e403392a3125e16940ea929b049a4a841ac86bf04de4aec952c1f5047e154c11052a1a5422f02951c4c303ae489e0008b3f244d4a8660f831312794a6e95382a517ed489e0008257255230d449e8313061e0752000c001244e0012949c0c90b422e6a939cc1b0a763042913c001049616848e9c59d18352bd630e861b082a106461e8003a1da30ea000c001039e000c351c6a305620acc5ee46a397e20abc6244003a3a600040e186a3017a02d430d8af517e22ecc63b8003180e09b40fb824917a1000e12b8b8f010a06ac033914d016619ac3bd86af0d1607c412c826f22a205740b08003091a31a48f78bbb880a2c1257ad1d30d46187430d8af517da2eec20b841b22b7456c6314bbb977630040f88257171202140d580b500ce187430d80b30cd619b43bd87690d5e1bcc12f856718c643b41ff8c5906fe0e3c29891a1a542313a5ddc0bd016a186c13681f704922f2a57ac001039e468457a9227017a092c1248bbaa3eb12346094af5a342095c57a9268a34310748e98257035602d4033861d0c3646840b68b7524e646e45bb82d30166159c87683ff0cda47d45c1837f071e1da45c086f3254149ce12b923304922dc28d0c00103862bd48d08b9704924ad28d0c41d23a606ac033808501662bd433487790cc200040e78631010a02f405a861b17ee09a4945826f23422bca913c63117b92bd620e91d30356019c04280b30cda1da4379866b0ef61c1433487790cc200040e181cf016a187430d927321da0ffc1bf838f080a4a4c94d8af515f205dc913529b810a2f84574804102ee025a57ac08500ce14c41e4807907b647bc57a529380ce2e5c5d38ba5252314c49505273810a10743188c3d24bb12341fac56707e92f3e30e861b179d48b62b38a20a3a700040e186a304ae02f430e861b018e03240608b6f175a2ecc5cd8ae5251610145cc8bcf9752159c2468a208d6703242d08b488d470744000c0011686092c5a485898b462d9a000c5cb0b7e043c00086a30d6649cc19e83290b111b5630e861b082e106c95e458984ae092c2c4824904960bf415781ab017a019c30d808523a62e6c95992b503e20d1436a86d70ed21d64350922d046e2f3c5d951d385fa071c8e9925c934326844d152738d4649cc95752898ace2fda939c0bd021e000494291f30d4647ec939527785b6459a939c25716de02140d58067049609245cf8b9b256a49cc93146b38002043c12b80bd0d664a1493b8b7f23f62dba942c1c703a62e8a93bc0850d660d5c3518001021e06ac05e806723e6092c12492ad23f60d345cd92b524e70bdc95982a9256210748e347638f021d8c2d951f3988647ec5d646b386ae1a8c000810f04ae172c2df833d065247cc90286b324bb092c925d2bf18311ace04282fd055e06ac05e8067038e1b0c34187590d66092c1248b9b256a0b740f88b08a48b1a0436152059712071c5b751f385fa474e96189a189962682351c001021e095c05e861d0b9616fc30d8b75172e47ec0e3832917ba2fb43519177091a2f9c8768be508c6460e1a089a0a2ef0d0496146a380022e5c0e38bed242602f408791fb17ba095c5ba8085035602d4033861d0c361a8c5e9826d04d200d413783ff17ce12345df82db17aa032415286be977f18744f746a380022e5c0e38bed0c3a1a8c58bc9ef0ddf132c4f646a3817a043c0008b9723f6) (ReplayFast.packedGroup 6 0x31c949415b8002095c05e861d0c362c940ad8b8321da0fbc957415b964a091412b800124aa46e40d580bd00ce056c12e81c3038a071c59491af016619ac3bd868b0d5e1c148cd83ef0c3618748cd90ed178a468459f8b08a3432cfc5b5519b96b22cfe06a8162800f001c03e4b0996a22d6c00b924484bb499c000925504ba2cfc05e8b25165202941568245233e2fd212ecb3f0002091459291af02b6095c92a91b90356019c059825d233e02948d0919b0c3618748768257000249548dc81ab00ce02cc335877b0e0a056c584924518512c2605c8b08a3432c94612519b800249545fa425d8cd61dec38286af0d1646e40d581610356187430d8bc5229e097461d9179a1da0fd461e425d8c3a186c12e8a2121da454631892cea29f2ecc8a8826f02c6004c12c4bc5a4ba2fda339c6730165056e592824504ae000492a91b9035602f4033861d0c36056c0e281c717622ca45aa91af016619ac3bd868b0d5e1c1459f8b2b21da2cc457a8bc38c62318a5d3cb63091a2d6a598cc77091a452a595cc5f0c623162594cb2905560ab461d83ef18912ca692a8bf717f60fbc8a64b0986fe0f3a57cc7690c85056e933815a95eb005c57a425d82e62e9c0ba817716522be4938914f16122f120adcb25048a095c0009255237206ac0338b55235e2cc40ea91a1014a0ab405986690cda1de43b486990d02056c12e8b6323362eb212ec15b000249545928b5504ae2cc40ea91a1014a0ab412291af237206ac30e861b091a0974876917916b509765928257000249548dc81ab22f22d620adc257000249548dc8245164a46bc0d5806716aa2cc40ea91a1014a0ab4059866b0ef61abc30e861b02e6056c12e8c5882b705cc12b800124aa46e41228b25235e06ac0338b55166207548d080a5055a02cc33687690d021bcc335877b0d5e187430d848d02b643b45d48b5b02ea05dc5958afb24e2453c1378bc282b7056c0d58b5909964ac28d0c2450002095c0ea919f164a02f41f78c24966300041228b25235e49545aa8257237206ac033861d0c36073c5d882ab01662cc4335877b0d161abc59f815d0026097c8d08c5918ee43b496751a1964a46828d7c61d0c3616849608c5925a64a92598c173000249545928b55039e2ec41558257237206ac033861d0c3602cc335877b0d5e2cfc8d78c5918ee09765d690ed02ea05dc6318b3115fe159c8a7826f04b946be5d891a1891a18c48a5c61d0c36452a5d8c61d0c3630ec62190ed091a30f25aad229091a3002592c257000249548dc81ab00ce2cfc5d88b25171e2ddc95a82ad01652c968d08b3f0002495430e861b164a28845aa81d317ee312495c8b9f8ace30f25aac61d2576186c5928a21235e2cfc1dd824504ae171c2df81d5014a161c9598a1e964b499c95d91af17622cfc12b800124aa46e40d5806703aa029459280b3055a2e7c06a8b44964b2c9495d8b54964b4aec8d78bb1167e056c59281d3173e489a95dd1af23422cfc00092550c3a186c0eb81c516062fdc62492b916a2118c61e8567091a2a025cfc00124aa095c0d580b500ce187430d81d5014a0ab45a28c0108c612349588bfd0d060ffc3ac837f071e1bd41e383db17f12d5633687690d0219a43bc8699235e091400082570356019c0ea919f173e2d548cdc1df23361b0a5aad1af1762000405e80b9016a187430d8b63091a2d6c1ff9147071e2d528d7d1a117622cfc12b800124aa46e40d58067021e073c9518bf718920ab4059866b0ef61c1495c91af18794ae612b800124aa46e45d881ab00ce468459f8c4917ee0ab405980bd017202d430e861b07fe451c1c78c38a44f2c940e782450002467c5d8825724aa46e40d58067016619b43b48681169a4ac42318c30964b05cc8d08bb1167e091412b800124aa46e40d5806717ee31245d182ad02ea05dc0598b2515e619ac938914f0ef62f04137863f0d5e489a5e1c257000249548dc825904ba07bc5e88bcb0ace2f0a92ed25d180d4ad65d88b3f0002095c05e80b9016a187430d92af07fe451c1c78b80961307bc58452b180ce04528d0c00124aa2cfc95891a1180d4ac659f8257000249548dc8bb10356019c8a680b30cd61dec35792b504b209bc95852b5967e00041dd8245017a02e40f585c70b7e4acc11f52b1967e095c000925523722ec40d58067229a02cc33787590dae0eec12280bd0172171c2df92b12567168c2a352b184860b7417b835706894abe000925504ae4aa60b6926585a62e3a922c56707ed468600092550c62499c600514d85564b328a3c66d0ed21bcc1bf803500ce0f6c93283c898bb2e0402083db00f9306e17b823c97632cfc20d841924ce31da59fc5a104892c0e9428c43038a2eb249ed19f186109160008245127a302c4978b3f18352bd62b383f287df186c96840178556005400b816307de097a49ec245183609140008b3f183a18c49338c188dab18c460c424584ae000492a91b9035602f405a80670c3a186c122859b167e14a42a286d5054a24f40e181c715ea02cc33687690de6317463a8b6723b2118c63383cd06fe0ffa57acc5d083231d249ec24500022cfc5818bb08dab09140008b3f16062ec41228001167e071462342459606095c0009255237206ac033892f2536091457a800124aa24bc94d8b0304ae46e40d580670c4a186c8a386d50166)) (q (ReplayFast.packedGroup 6 0x47065798b2517ed46be05991c1022946b630e91a1a19a2e8a8c5c31b06a9437630e90dca1630bf4627c56713512a5e0398a9695cb171c2df861b15c92bd634586af0e0a2bd21f7c2c507dd31261ac89f49777092c9394af5836e021457a4ae58576166c2cf854c84bb163412e4ae1980e023c9358bf1049242c249ec2a5055e2f52361c2c11749163630e800109ad09768d7825d0b1a1b0c0038c4315ca24f2003cae1010a06dc0034ae181822b82003cc77055a186c30e90ed18b2106c03380b30cd21de43308007183210145aa8afe800f186c30e90ed189e31dc62c841b055a019c05986690ef2196433687690de62eec63b8c590836019c5f68531000e0f22361c25d0b1a3004048926b17da31243614c4f8c3618748768c5907b610046274c4980020ad45e5458da35e097463b8c630b1a03240608c1915fe2c9460085670c3601ec5014c3997da31dc2e385bf0c3631642a88be18a6228aa592c2b5251516368d7825d18c616346218b25127b2fb449e892e964b0974572c6c300020ae48d083508b1b46bc12e8c77082e021403381b7056602cc335877b0d161abc382858d24aa2bd4600458da35e097463b8417010a06dc03382b3016619ac3bd86af17da1634600856703e2097a2c6c25d17da46bc63b8417010a06dc03382b301661634361c24b1831163604786690ef2198412e80850c360ad4945826915fe09bc901425da35e0004361858d15ca09745f080c1164a0b0c5e54be18b1a46bc3618ae504ba2f1c15692c10372021403380b30cd21de43308be1125e302c5aa8b2497c31b0c5728bbb80020adc5e5425d8372021412e82b72452097415b863125820aac03380b30cd21de43308c1d17762d56139920295cb1b0c8d78ae518922d540608b25057248a25aad1af0d862b946248bc70122187430d83ff071e0dfc14f90ed258206e40428067016619b43b486f318720ae45aa8be10a622d7a61cd1af178e019c5d88bdd252230e2624c0910c3a186c1ff838f06fe0a7c87692c1037202140338c49016603043188bba989318c46244c538b462fba624c66d0ed21bcc960806718be314c1ed84cb078d2d7e92c8bda96ab2f941258c1095cb1b0c12ec61b0c3a0244000825c8b1b186c36191af258206e4042800115ca2f1c5af925516aa2fdc1618355244e0bdc18d8b4501aa118c908858d14312d7e5728b5f18920afc15a8bdd228f092c6054c4996be1b0c30e861b17f30244136803507fd2f1e0528c4896bf2b9430d861d0d8643b48d792c1037202140338c0717a62fdc1588bc7244e478c5af4bc795ca2fdc15c919a96bf1a04000835505ee46b45a28b5f17e92b963618091235e4b040dc808500ce189430e861b178e0a7c1ff803500460dfc1c7914724aa0adc5aa8bf917e601041ed80c915ca02cc049866905321de433086e901320e9c57385090445451e5e39147056a462a914c405181d462e8d7863123162fc28a3d1af256d2f1e3618091235e4b040dc808500ce187430d9227178e01cc92a8b55229a02cc2008bf9228e0ffa913c0910002186c0608b9f15c92f1e8d7833d0d461b0c96081b9010a019c05986690ef219843188bc6a40700ec04c4bc78122021430d8c0704d209b413781f717a2101401f809916091b0e24686c3178e30f416182b9243d2f1e24691af23e91b0e8d7848d18d22f1c5fe82ad258206e404280670d8602cc06380c91752304c8c4863118791b0e8d7848d03720004033866d0ed21a048fa8c3d06aa0d4417b92030d862f9a5e3c48d178d487e5f3824b18252f1e30d808f24d609b45f381f704922f1a901c24b18520d9c60951f58c6231a28dac24b17d946be263859d18e946861b38c308d870c6c3618ba697c3019c20c91e317c1303e06480c115d92f8603386f307920f6c5f0824b181d466e5f98bcf84962f4a5e5c61d0c36192a5d2c61b011e2e7e13680270d652bee57d8299167f09cc95046b3811e02fa325c09104bb0ffc01480be84af09c41134245858e02fa0adc08f058202fa053c08f0c360b0413680350c3a0ffa000c25702b60324060800116f22b8c20285a1255d00060ad80c10192000405e861d0c3609140e380a72406097432586b3167e318c9168c76967f097430e8b298992284a359c0bd0002056c06480a70c9609140e381c524aa2f12325c3ef0b42304212ec15b0182029c9018245038e07140648bb10c962cc45e18245091a056c0e380c92495029e12281c7038a070c0ad80c10002495430e861b0d66029c5e28b3f1442284c5c98567165209725c9cc7708c62daa59fc61d0c36310c5a88c4915e6118c2028b9f1501029e3598245038e07140ad80c101922c94594825d091a029c60c4b29977618c4570c40515fd09765e18c68814f000492a815b018209140e38ae503862b8406a86b3014e095c8dc80bd070e123463b8aff0ace09745e5927103c649d2592cc4315e612349564ae1974e10145704ae598022bac246921e8d6709140e381c302b6032430e86b315ca168460c8b0988c6284a572c15b019209140e380c10c9716845768c19080a47d2122c15b018e03045728405175209141c1840b174909160ad80c701822b942028ba9000249545cc82451766159c0648b9b014e095c8dc8bcf175a074459d80d504ba2e4c0fa828f23690976033803f03de192c12f424582b6) (q (ReplayFast.packedGroup 6 0xb4c3518ae1234e1874046800102e2033460783bb23ca092c54d48458b7e0eec2e38551011231a45ad8c6323f2118c4224a9b9826496c5a48a9b01124842570c003171e000c2c68ae09093000c0008849166a01cc16283ef17062eee04680be966b0b4c4248b1d011a000430e8171004a00cc59a8be525920f5a59ac2d310922c7404680010c3a05c4012803304960b4c6088bbb07ad2c7600192689093000430e8b35011a05c40128849058a02fa424cb3522a20b4c607884905822c7490f515b84962f9a8a8c0030002453e30e914b89ae0972607c001018e03248e68c0e963b0e1c2098089127a1874046800102e203348d38067016619ac336877b0ed218fc340919b163a2d565a1920d02292c7630e808d000205c406f80cd00ce07c400c803d04962c72424c61d011a00044244b35800616745c6468ba54e4a6c5f942d3800605b4000861d0c3616841698b7f178e02340b8803323460b4c34582b517ed0b4e2d08001166a495415b884b05a52cd600180010c3a186c59a8b55012243b461ac3ff170600cc0b84b55966a168435180010c3a2d5442584d7056a000c12e8ba5180e05ee318817a980f1874046800102e203348d3800302da019c04484170ace2f4c5a282fd02261a0c3ac866f0166031c0608b9922da2baa5d2c00304ba1874046800102e203348d38067180e31dc61a808725821a0c3ac866f174a02ca5aac00300022e0c85e80750d652cd6000861d09ae168400180010c3a186c5aa809107fe00cc89e8b3496ab16841dd86a3000605b400091e516aa212c15a925d010e454430e808d000205c406691a7000609745b58b9317e20bf49088ba5818e03045d2484b8c3a212a85ec00325512f2e5a2927d17310b4e001816d00022e3c5e582d298b30bf48df4c3580ce2dac5df8bf0984b06ec5b58b5b179f159c5a24bbf85fa044a5d2cbb322da2c1253fc4c914fd2e26603853117a52d560018b35971e2b863188b88951f0abc5e9484b811a21260b88025017d1c168c686588d17000c000861d0c362dfc5fb808d23a205c212ec1bb037e2d8c8d38b8881b32f745e3861d0b8e16fc30d8551187614c45474005825e0ca2001c00304ba187403d89fc8007000c002868b01b2029449780070496485a345c00500060974312861d0c36036496080070d1628842c58c77219a0de45d986c386b227ba345c00501b24b042c68c4281b3212c00091d70d1646d406c468b800a036412592128cfb09cc47f452da2ee2efa0bdc61d0c36456a009cc07011e49ac8b94007a3963072002c00301b2001c002892f15c100160038001058e0d542ce8005061e30d2002c6c30009001e06c800304ba021400080670c3a186c36a867d24aa4a6c059866b0ef61a2c3578705174a2f3c003817b25361b54042861d101a058c0b0801301a205cc12c826f04e609c459a86311091001e5e78ba50daa021403380d9000619f492a929b016619ac3bd87050cd21de4330825d000e2f1c2968c3d080a2d545794007979e2e9436a808500ce0364001867d24aa4a6c059866b0ef61c14357868b04ba000430e880d02c6058400980d102e60964137827304e22cd43188006966b2cd45828bd100ba028a5e7c67d174a000492a8bc58c3a135c5e24ba58cfa212e162884a8cfb03645d2867d0d862fc42c6863117d91b0e12580d88cfb1b5406c80030d864a9c33e4ba584962f72361c0d90d862f3a36ac1b7035a46b406d467d84ba0214033861d016619ac3bd868b0d5e092c406816302c2004c0b9867d04b10366001825d0002187430d86d5184a307406c8b2b174a48b45f94ba5857e2e9206cc92f17aa036460e46d5800630942c686d4984b000c8e94b5f85fa268a595c61d0c364722570c24b16bd1b0e00086c28dab302c36a8c1c953730642318b48950346c41548bd48007000c15b884b80e60974000861d101a02fa424c61d09ae18be30e861b18b2300463b90ed245a318a003c4d704ba021463b8c01000e318c296c38724890fd62648a80832b118c08a417b987645e45e340db836e06e46214017a3ae318a001c003057200041a8836722a6097430e861b002e2f2c2d080bf17ce0294047884b0ace2f4a00bc00304ba168405282b900020d441b391530c3a186c00b8c2521da30a405f808f1096159c5fa401780060ae4000835106ce454c12e861d0b8e16fc1dd8ae5014a15442988849017d000e12e861d0c36005c0bd85a12476036c001417b802e000430e817b09ae310a0bdc01704ba021400080670c3a186c0dc85a10d462f1c059866b0ef61c1406d8c3b00ea43b461e817b017e0ad41fa417b8c3a186c04792891095036e5e38bdd01b318742e385bf077614c42a88a1e802f000430e801709ae187430d85a1258231dc20d8417254a2caa00bc58d0b42489c0db808500ce168435180b304ba187430d80d9077643b400b80db22a2288206dc0750002036a00bc1b7010a019c059866b0ef61c14357868b04ba2b8400b914a81b31a8c12e861d0b8e16fc2a88b2b01b214c450f40db8c621acc60040d98cd61dec357868b036e0974042861d0c3631dc54d8ae103e228840b0816304b2287c317914f01a2036c06c826f0afe14b485e8b3502f606545824017802e0fc2925c6f124531dec38246b3856a1aca1fac3f517ed489e5f6863117e1478e5e98b2515d1) (ReplayFast.packedGroup 6 0x4c57285c70aa2172c447801315ca16fc2e3855123ba021405e80b50b96186c589832913a6071c58e817b04aa48cc134826d04de07ac40c858917ca2d0c5cb91e3176a0e1c06a8177008a030c00c81950129162617e85889033314c4d385a3241105ee2df85c70aa205ec2d1881917dd2c762d18c7a93a7172c2df8b130652004c57281d50b46274c54781e50a592c4e2df801315ca18942e581c303a21634099832106ee000c296488f97ce31a48fc8b130652223c5ad4b1383a22f0a0bdc61b189e05ea1e9c00107a62ad2587c02715f3008403f40138026186c04782b5173d274e2df85c70aa22fbc30e8af913be274c9048b9318bd2be62468c772412269a2c6c00115b60ffe3188ad2832b2be433240dba3da0262009c01301b6453c5bf40dba3ae036a009c0010c3a004c2d086ad032a0ffc2c68abd187a2f1c2b38c1f028a135c424c001157a0eec03a861d0c362ec403f8051009e479c58688c88b1b1874424858c82371cac342811a9093172c2df83290c3a186c4248b0f14422cd42b382fd17e12c3e424861d09ae2a3a57aca8f0c5e14b43188373186d2a3e2468ba705fa2fb2424c61d0c36268c4d4848d0ace45521ffc1950b4216fc2e3861b0aa221242df85a10b8e15442e5801306520ffc5f38b5b18d247e4447c2fd134d0ffe0ca85a107fd211643d8341111d206630d82fd16b22dac59a8be087a7000430d8ab3154e42c456d417b8b8e16fc5fd85511712269a0b6c5cb0b7e0ca4000861d15662a9c55e90d116bd004e0ca85a107a604b40ca85a10d5a21148eb83bb07a6004c30e861b02f630f45d18bb1178e159c8f4816d119205dc579417ba3ae0eec35691b9151e05ec8eb861d0c36105c2b388191442123457a8bad0ef619ac05980c302da2bfa547d1d7077618745d98b3123d205b444b8a8182ee2c12422c5bf0b8e154430d8845109330f45ee8c3b178e14c42b38a2a908b18741ff858d98d218c42c643ff8c3a135c1ff85670c6230e21ffcc770b460ffa356d265245d19ee0998c2887ff18c463d43d38002187430d8ac915b6159c51091d721a10b4e0998c30832b16845e2416d809e01c403f401380260aac1548bdc80272a3c5fb40079852000e2468c308003004c003800300022112009c0070d5a000e000861d0c36000c04881948007001c000861d0c360b4c04681710062473c30e82d3011a00040b8801f0062469c0098007000605b41ff80a515360f4c8b69195044e087c57346418eb219ea1e9c3d3000605b4320856716250ffe0038001234e1874163835106aa47ec1ab82f709ae1874046800102e203348c08173234e0f4c1ff927d037a2eb21ffcb3b03662d8a1e9c3d31092000400383ff07a70f4c04880010c3a186c0cac19505a51bce0f3837c87a7001c1e98001058601cc5dd86f29093000400388458586212a379c00707a61ab600083ff85860d54187800316f90f4e00385cb0b7e0f4c1ff91a7181e162e356929f06ce0c921ffc0c9018e001c001926f16dd0f4e00380010c3a172c2df861b07a60a7c1a8835506ae0bdc1ff808d234e46040b891fb064a05cc01880cd06ce09b45408bca87ff001c000829f06a2000c5ba82a324822de21e9c3d3000e000c0b683ff0b1602921ffc61d05a602340008171004a091400343d3800605b4009800705a60f4c15f82c7153602948cd856722b50f4e30e808d000205c40668031230205cc8d3800700ce186c1a8835523f609b41ab82f71796021c05986690cda1de43b486990d02077c0898b3a85a72c74009c007000600042e585bf05720d441aa836724920c92003c0030002187430d800716fe02340b88033248e000c003924d16fe1874046800102e20334012803105a6303c0b6808900262f7492a8bf70d16159c5e382c507fe0f4c0de81af2342310a1e9c06707a602ca1ffc41307de30ea1e9c0670cda1da43408c1b0225004e1699147000f0b4c00180010c3a001c00992550d160f4c8a5861b0c3a43b40488003000230d430d861d012200041ff819500060004033861d16f22cdc8dc8b8f0192106c059866d0ed21bcc86e837f071e2e041ed83c708c645d21ffc00300ce469c5bc91b9171e032420d80b30cd21de432c90dd071e31721e9c073058a4692009c2d30026001a0cac17100660ffa009c00300024374019913d24d1001e424800724aa42f430e808d000205c4019819500260f4c62a458d89ae318a1e9c073079d004e424800724aa42f430e808d000205c40198195000605b492a80730026159c1e78bfa802701cc62f8c7b0a860f4a003c003000218748a582d3032a001c8ad8b2a800f212435182d3163a163412a8845000e105c0094845a46e09bc044861d011a00040b880cd230205cc60791a700ce02cc334866d0ef21da43308681108a092c955809515d20a24587484580ce2d245df8bd48b1b301c2c68ba4832b2124169800302da211492a90bd234e303c612861d00024534269819495c30d640ef4195a17a1874046800102e203348d383bb23ca000c0b6806715c20224059866d0ed21a0459a81950ace2e4c08a419580ce06546004b35979e2daa570c06717fa2d6c631808708c646ba54dcc1317e6159c60e4845a2a2187400084d710921a8c1698ae1011a469c607861d000205c406683bb23ca019c42280b30cda1da43408b551092))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c010925505fe022c0398625058a0f3c0fa82950146078c05f43cf80020fbc56282c500e6187411e8313121a2a9c8688b0915a50bfe0008ab70c4a187414c90cd0cf909660008adb121a05b20cac005002e000492a8ab5028a2fd200bc00524aa01cc00086250c3605ec0ca8abd187a302c5fb8017178e159c03f805100a6013c8f3829515ce2c3443241958c4a05ec1bc800524aa01cc000819504b22b22169c07300fd097e0fa822483d7047c0774195800a05ec3128379032a01cc03f8623009e01542084195a4aa000455b85890b3a2b5a0bdc0050b4203640398195056e168c0bd419580fe008c1e7417b80e6171c2df854715f208fa06cc0010b462b5a009c08f21750016009800516ea2de40008aa9048e46f45b84005800a07ac06c411b8002051455e40d9800a004c61e8085174606b400b923b183e302c5d180cb17ba01ac15180b30cd61dec3578bc700022af4037811b00fe2fdc00e80d882370a8c0008abd0c4a188c0f8856704b609bc1398af3032a47aa06cc06f0c4a186c8de807f0042013c14e826a802f167462340058c3a005c8668017000a00040bd40058236005c0098001000a2a0456940058b9616fc24680d9000a14b20b6c00107fd046e009862506ea046c00b81450b19005e08d80130c4a172c2df8379002e05b45f38c1317520d648fa8c6303a20ca412f8b5a82db005c05e80b50c4a004c1bc811b0c360b4c0e886a104d209b433d828902da2e5c90d8b9a82db09bc2e585bf065214b4245848f127a06dc042816d06b2032c92183ed0d4a15942b086c315322d0c17f899a8d8701ac35f46a597e2091c5e846a18b9616fc194862506f224f430d86a10d4a2e5c5cc8bb321622cea352c52d036e02141ac80cb24860fb459a8069016619bc3ac86d70d4a159c12f8bd28d4b06dc5f882fd06891a8630d8a9b252d005e08d888f23ea005a33dc08f0c4a186c8c882688ce3022c05f45898002186c56d8ab5155a159c624417b95c62b2208dc0130c36046c04782c104da07dc013802102da01fc0009221156505b60138021000201fc55b411b836e004c2e585bf0c3605ec05e859b0a5205b45f38bfd0b12070c0e3832916b6046c631458980022b2405c862506f209665d48c7313a505b630d817b017a166c2e585bf04b2070c0e3832902da051c88381e50a5a12345478c6d213a26aa12cc17b0172004c31285cb0b7e0de416981d106520964639800115662adc5568aa706b2097e17e899a84b3189400983790b9616fc0bd861b017a166c16981d1065214b4294893d036e02143118299034a1674602858904b22e5c59f8ae884b301ac0f88259046e0bf45b3425983e201ac35286a10e561da433886b104be09641f6827323fe02ca2c4c5cb0b7e0ca45ea8b9b24b6162457642d38c4a004c1bc867b05a62fb424686c282f7004c000817b15921bbc571c14518511bbe60986250c3a0de45d4835909ae18744f786ef18c5274e5fe8c130c4a2bea0bdc013111e274c0bd861d219a1234540c145186128ae312814506e9274e30e90cd002600040b690d1025e036233ec0010c3a434433e8a9e911f004c312861d06f2223c5ea8b9706b227bc246920a911f187426b82d2909319bc05942d380d618940098379127a06dc042861b0cf62124361848d175a0d6406589f507da02cc33787590dae0d141698a8e8d8718941bc85cb0b7e1b0a424c5cb0b7e306424686c381b214b409983288cf7000430e8ab7155a4344361417b828a036631285cb0b7e0c841ba852c8027186c00980b5017a06ac06c8b7f170a2dd4044806b055e16843568b8f24662c94134841716e22b8c137804501b6030c318920481b3004c05e80b50002186c0bd8abd01b2223c5fb40d982f6168491d8bc70d46004c5ee8bb7187a000455e80d9035602e42b388490cf64a14639806b00022af40428af3018602cc335877b0d5e01fc12d805304ea2f02424c1c303a2212233dc1d503d7000455e8145183d05ee2e585bf0b4205ec5f381eb06522d6c17e867a911f2c3c136467b98d2171c2df861b1352161c4d3862f8b4615220f5c17b000219ec564417b8b421a8c00980bd016a186c0bd81c703d648cc592826d161e02140008ab315b62ab45578a9f00d6105c02283d3818647ba0f5c01302f6071c2e585bf03d60ca42d080b907a631cc317481980d64a72317c5cb0b7e0ca41e986250c46186c0d288190c5e159c91f889d13ea3024586462f97e22ecc582862f16d520665e98aeb168a2e64317c2fd0b1305dc43d417b8b9616fc0f583290b4203641dd8013017a02d430d81d502f609b4587858c82f7497457a817a83d7168406c83bb002602f405a861b038607442c691e90b120084027826d03d5162605c807e83d7187492e81eb0c5e18c444b8a81176507ae30d848d16622eb457f856702ee22720bdc61d0c3626a44d185671661046e17e80d5055e01ac30e81f1134608dc265811b0d49036604280130356477457291e50d4605ec61e8bdd178e30ec5db83870a6203645a880d503d6159c5fb91c124662f0402280190c7e1dec33586f1016647640618b0283d716fc5ee8ae5178e30ec29885c70aa2186c5154195827e068a06ccbdd15ca2f1c61d85310b7e171c2a886250c46187408781c325462e8c24680d90ace2fdc8e08b2502ee0694463417b8b7e) (ReplayFast.packedGroup 6 0x1de438146e58dce1b92365c6e70d951aee37386ba8d571b9c35546978dce1a5a399c7350e651ca639a87288e2f1cd438b47018e6a1c02395c75f0ea91c963af874a8dff1d7c37f470d8ebe1cfa327c78d0c9d1bbe3c6874e8dd71e343a246db8db61d7236cc72b0eb51a7e3ac869e8b071dec2c1463f8ef618fa36bc77b0dd518863c486208d871e1c31046af8efe1882356c7850c411a963c186208b671d9c2d946a18eca16ca327c7610b65160e3ab85828033193c00c46478c8e0062321c643003118fe31f80188c7718ec00c4345836e0aac1a2468b81aa01a48cb4259835a0962344c07324c11a0e04790fa8d03023c87745238bbe148a11ec073047915d630d8574848301cc120423f80e608fa121c073048509b6047826c84cb023c1324267811e099a134c08f04d119f604790b884d7023c13546138bba184a227c5e1089d128630e84a08af3186c2bc44a38c3a128a252c61d0949127e30e849e824701c409140a38116028a293c5df0a4d14962ef852488ab178422a44518bc21142226c5e10899114e2f084528aef186c2bb457b8c3615ea2b9c61b0ae518562ee86148c2f177430b466f811a42aa0b5c08d02d505a6046816882df02340b744a78c3a129a1eac07507a9000e1f580028b13023c2c4466d8002483a335c5f9220d19a61ca90de8cc701cc851464980022b6a322c00115a5172e0008ace8b6f0004564458d80022b122c5c001158114b60008ab689af000455a448b80022aca1fac001155d0fbe0008aac87db000455343d780022a8a1e7c001153d0e760008aa885ff000455e42d580022b5a169c4f907390976137821e84b30214068817502b906862818036833f0cd414a4171834218ac0cf412786b20b5206cc07507ad02ce0e384d480ff1cac36c40078c560dd2001c0050b9616fc00191a70b15000e0028007069a49dc0038003000a498c03f8564800702cc91780050572001c1aa81d3039e498c8c4833d0c4a188c30e861b034a000c46483f501b1000e002835503a6000a03fc04f229201fa059c007000a498c0598bf481b347cc0bb8afe802f13244924007800a0ae42e585bf000e0c940e7835124ee001c00b80050b7e172c1929153000a073c15c8670802f00142df85cb000e0c940e791d7002e18943118005231206940b885bf0b96001c192861d04b203640938bac81b3189431181a50c3a0364093c48d0f6e049c58640d981b22bfa12cc0050b7e172c0038325039e454c8af41958db61c320b8c0070ac903660bb9184800f00148c482b901120d9c94a83510c9202d40e9800702e2001415c836706a202e406c8c73000a0ae41b382dd0c4a46f414d4171a4662c948b3858904de0084867800115522ab48688aaf153e03540228177018602540af866102371de434440b38ace16848ce4007800a0ae41b3835103a64a5430e861b166e2e9c0598007144102ce0008005252a2a9c15c836706a202d45878588800f168459a400585fe30a400282ff183d001600291a705fe09640e081590b9616fc1918725000e495430e808d02e20094018823d058a0f3a003c00502b2172c2df91a705fe0c8c39280070c4a0dd429683ed04b20b4c30e808d038205c4066916d011216dc08d8195127a43340a3825d0c2e2d3408986830eb219bc05983ef018a2bc21f7cc19182e116c84e89da85ff001c002800104b205145648abd05a702240e09181030a05cc8b691a70002187455b8aa724462a7c55182a500d206ec02182d3012a198c3bd866b016610548668ad285a700041378273246e2ad212cc2ff04b2001400082d31579096617f8073000a0fbc0008ac904b201fa1f7c2ff000a001c312837924aa1a2c1698089234e000455b9201154e2ab403481bb06b20fbc55180cf091607345698415016619b43b486810226045417b84c50a59122e00091a7154e01a4044861d230205cc0ef869f0eb219bc059841509ae2b4a1f7c001156a2adc312921d153e0a6413988f685ff001400083ef000a000424582ff1591122e0028007234e172c2df83290c4a0de417f852d02b21c941f68089127a469c08d808d000218745598ab724022a9c55682fd03760d6405986690cda1de43b486990d020ffc55180df23fa05ba1ffc0cf0225001e00382b7000a0ffc0e0884a87ff001c00283ff183e000455e807317460adc0a58c410916137462143ff800e0ffc00282d384b20b4a1ffc007056e01cc00280010b422b6c1ff848b811a073405f4007800a023430e8007038205c4018848b0b13186c912448b800a001c8d385cb0b7e0ca430e808d038205c400f81590e4a122c8678564832b06545a6456580022aea245c14500022b2455a85670b422b6a003c005000e00041f7c2ff15790f3e5fa8567186d001e00291a70b9616fc194800705ff433c12cc051011a1894311861d2165065617e8bda82f7085485b411b80d201ac5a1400782b21c940008ab315922ab403582af011206c42d08adb082e159c55a923724662c941378aaf153e030c02280da800b001492a80070d5a0b149038644802f16843564007800e307c003811b002d001e00b819502f6051409685cb0b7e0c8c296890d000d05ee00b819502f628aa0cac19502f6005c00292550002189430e8ab704b20bfc1f789ef059e23fc55d829503ea0f3a1f7c00121ad0bfe002862506ea)) (q (ReplayFast.packedGroup 6 0x22c0478298a2b714448aac70d0d8d453e8a787c11c630cd4718515185c20bc28a7c33110421fac8a78337229a454c3b691511005454e045808d097e041c0d35151a296175425886aea29f452c2ea87a70966494c8a6d0a708ee20228a5c091011e15fc2c0881d149e20428a4c6d9249d451e2ef862ca27f13bc2885107884610f2868c091011a12dc86850fb887a43be17890d78d961c62868c429094942f600e802d043d42ee05a802b02453c3e356870d0a1d3bae14d8e3d803a00b41124e318116023c8ea4db99c623c3c71e81791b7138c67188eeaa1471b2c85150b98c0619543bb478b807601f43c58748a167079c1bb50b181ee1f4a5dacbb5087542ae315837ca1471ddc3024e319c6205f46d34f0f82ea05dc6c24dbf82f236fa74cc2bd03fa08fa749c2b718f538662bf8587227d080e10182050ba531ee0fa823e98ef01ac0f6863a98e70dcc16e4c69882e0e1c29883cc98c714c41e54c5f81aa306262ec089082a1c0a62ac2af037e4782629c0c50196320a627c1cb02d131262f68634988f0ad414081f704c9310e90c876a988342d4302430b89de145200cc19500310c0e18185ab061530f615182a71cb130ee24683f09873159c1f94c3785720b7261ac7330d8530c67d78fe50192105c60c478d80961e32612c08f057e02fa60fc2c3047919de1ef84390cee01f260ec0cf01aa35da33bc67701f5306e075913a983301a48d74c17836a057494c81149827018428f8224982317f42e94c0f854207bc138825a981707240728122981306bc8e28118980f12c4270872f0e621c44928843d0b52180a602d1030dc12ff626080a103512fee15c835497ef42b43194bf583ae138a5f9c4ed0a212fc6210846f08792fbe375873897db132491e8be789c62f96399879497c317ec2ac861497bb037c0b44bd5899213825bcd25716f12f4e214844c97a30b043404bcf872a03625e5c44d0b9218b25e3c61d0c592f162ee90c69787171c3164bc18c2617042914bbf8e322ede17086cb05dd2ed638b86c29767131c25584e2976312dc214844e967715f459d4bad8852114a5d4c61b0c592e9e2ce8572973712e42f284f707fa127c5cd8572974b10a45d1c3b108a52e7e264847709c52e6e2c284c30c650c1e1708341060d1cae356872b0ad52e663b68608972f0ec42924b93898612825b7c47316de10f25c4c4f70ae52e0625c83fd093d2dfe3888b7d89922de639784e096e313ec01b4495898e12525b7c7170eea180a5b5c2bf06a12d9e1cf850e96c7042c2294b5f89f613e401b4181896606025adc47d087a03c40d48b5983ae13a25aac429093d2d4616b80be964b12b45924b4da4da0d725a4c107089d060e07b8182968b050c0d14b4389ee148a59fc1f704cd2cee044808716552cde109827c966b494c3014181810a020c0ed8180966349443014b2b89de15aa592c423092d2c7615f92389627007c10f4b0d835a0354246800a961312e425246a18a6a1c943504b0580ba08920dccb05036a06e2582cb051d2606f47874b05837606dc0df8e98837306e40db8ed29607071c05f4aff808601a40618af907fe2bee8c3866095f305f404a4af58bbe0892579c4fd0ae52bc602083db07921c1403e4aed95da40841ef901695db0f6c1ee901a95d3386c2988e0e95cf0724072816895cb06ec17e811295c7037c0e0818502d12b6e0b4917f01da127a563cac70c59068628281a095af121c26845078a0e174a569c399072e174a567d16302250dc61b8862c95930ae4562c1c5017d2b063478667012d2af62d18e1895770db43164ab786960bdc1ff4ab589ee1482559c4ab0d492abe15d82dc955b198404b4aa980e2073c05f4aa7836e0572551c2910c592a7e15c8a9b83a602fa54cc1d304892a3e1c083c69503073c0388244949f13dc2bc4a2b8cf219924e9c65101f51d8632e867923861d8403e493d897a113a492c0350449243633a869901f2077c464c2ef22561b7c1ad488f822a4394323484b852618b23e2c2f706651ede2ee862c8f1b10e407d4789804e087a3c3c4bd0c591e1632786c08f07016414987818332028a3bfc51f07711dee33a877981f61dc621a84848ed31034316476781aa06b4332866723861a7c08981df05ee0d5c1a54765871a0ee23b0c0fb08e204523afc6210dca0d721c9c3930722174a3aec7c50d151d6e0e281e88eb31b3436047578cb647dc04b475589820c9e0cc862c863f0c7c2e283268017022400540db8106036a3a7ca33149d0ffe0d783fe8e9706bc95847498106480a3a2c00121a11cfe02e821e80fb019c03e45138bae144a28ac5d70a290576042815c8133020c04c425b810e096a0afc08502bd058e0428162879301b41e44095810602521f9c08907e50f1e03683c6879b01b41e643cb80da0f2a0b0c08502c108de0358236822b01a408a411780d2045a08cc0690231044e034811287e302241f840978106025a179c5db05e50bc62ed82f085eb176c17a44418bb2110221fc5d9087d10f62ec843c85df176c17743f781120fda302c5d50c0918262ea86088877176421d45178bae145a287c5d70a1d14462eb85108e7b1dc43a4471f8ee21c7a37ec7710df91b463b886d08e6b1dc439e46af8f021aba35cc7810d711a563c086948c871da432146798ed219e2381c779236d18ee3bc863a8dcf) (q (ReplayFast.packedGroup 6 0x35f40648c3d082600ec3e4826f06720cd406d816903d206d40d78ee68f9301cc72c8e550176009c13285771c9609cc2b387c89cb7396c1258e6a9cb7396c1258e669cb714c4158841b0176009c1c391ad0aba159c133824b1cb5397605d807500e6009c7f88e6f1c9e0f6c7368e75080216747388e7708260e1c1588531235a15742b3826d1cb93fc6920813d017601d40398027248a491c7dd904b07b61674820905d0802106c158853120a60e1c8d6855d0ace09b47f8524783b24872922d05b07ba413a920c07100de05540ec8075090a11249209243a08a0f6c827524180e6168c91983db247f3ed491dc24b200d1dfe014801b0efd20ae1e0882aa473066c051523380ea01cc7db91d10b46413a917c51f23994816041803b012e199433091c30e0608bc0894eef82fa48126ded22f1dde05e46de522f82fa05d46d5522d8b6216ac23352278972484a912c4bd1745488e2f28632a4430ff42b9521f85220b7290ec48108ea211a90dc1d9090948662218484a42f0e1c1f84c5f836a317a909c0b9004a44ea249c42308761c3c39182590925483e05c806f0c3a48362698644a4171db4904d12b05dd32769038c9f18fa05dc64e5207a40e320c0bc8ccea40f05f40ba8c80a40b025c515ca2b01f5480e0378071197e06d40d78cd319c6062486a51ff85620a8c6a1859f1a4947f639d871ca3f71c4439784b109c547e6020807d074e1b5c32d51858b0246128fac421225147ce19a82db06f947be2558656a3db155c41351e98bf60cb430a51e5884210ea464c2e1119142662ac83b89fcf11747524af187022bc27e3c21519e93d7e03a807300de343c75ccf5f049a3eb2416c46f08f620b20ecc82303b1213e12382491a5d20c68aa82ee8fe701d40378d6f0a6235723f6c33d0651077619b881283b307640ee80731fc21fcc427824b212a168c81341dd83b21fcc427883100ea01cc0388fc71d723b7c1ee832f0fda19ac0ee4fd78dae0e927e3c7f308ba0764427807300ea3f5c125908f0b46408a427c07500e201bc6b58cc908ba357a3f9c831017602e44278fc706620cbc1a987f50fe53f1e0ec8831109e3f1c19687f3046619ac4214fc780e220c405d80b9104a3f1c19783530fe60d047694fc7904a20c44278bf7865e1fcc3ed824b04920bf417d88c8909f02ec05c807306620cbc41283530fe60d047e3483180de208c69f81d9104601c403a9059209a3b241ee845d1059209e42182330fe5208e05c84d49027187488547f580e201bc66482fd1a991f567f3908f0a6242620ecc1d90c2202e403984d51f7a07643ea80b909aa184403a859d209a14c483047d583b2184405c848309aa00a400d85570ab220c441c884f07720e8c82141d988da02ec05c807500e6120c40983310c1e0cbc0a1814906a61f543fa81d90a9e16142f8882283b3209c0ec482380de18cc3ca873309c212c441187d7068247923fac07500e61fc43f987f5096217bc2a784e10b0a2fdc39647d58a52076411987f10faa1fca409c0b909aa47a4241846d0c2a178c2fc91ed0ffa0f0c40951ed817213540398843106a12c4270872d215a18cc2988fe6a3d301d482651e585c217c488e878f0f2244ac36882ef060a09246a751e3868244748ecc35b23af1b943cb51d5848e34c288bc33901420a725fec33917f920be88b843a905701cc0378d091f5209347ad43c1849609247b541dd846620c20ecc07300de0764418883910861fd425884210bee138439787310e221c7c21d846707b6345a0ecc07500e601c4415882d0f3a20d43f988250fb612c42fa82e11e6e3aec7ec8e5709c207740ec80cf07821cc460c86d1067e0c12415c82f10561f5625887d509c120be03a807307863f623eac4210e5e1cc489587110e3e10ec894839f0fda1f5417082ef04120854293882e904f20e43fa88270fc612c417084e10e5e1cc439b912b0e3e1b94177824706b6210c21085f705fa11a28e9c4f50a99474603a806f1a72473e1259008a39b006c0138224a397108489491c989c21c6c39642078b9a174410351c5897606a28e0c38107b20f1a2bdc4fd0af546e62a18c7aa36f3cfc1258f36a3170b0c8c551b581a205e40af51b1854e03148f051afa26608f28d6c3f30b261b64385514980d206f492742d180da14c4044856703e20b4412d86b70db6164a168c2d12292164a8d3c3b700ba14928d1c18f17b946868aa82f0a33b16bc179519b8746465e277850ea1f716a42d590faa32307146124bd189ee293c5e88572a31b0ff4208517789ee09842ba51758956131c248516d8672028414c514f8b02084c167827ea0a30d041ae5047a08e350c1ed9050a29b34247da83db1f6d452e3a186ab049d20767d28fb90ace3f02404c0f105e51fae40488210baa1fac3e0914b229a494c25884ab1006205e868880c9023175424084b3166920263e087eb229e00740169177101218542ab88170ab22044111821304663d6a404c0b70bf245d48b684cf1012205c264881d0b36161c830516d8122023c8b64de184ee37828c2c2130a2d4606048808d0976128a8bcc5f90c2945de05b802d047945d605a8091011a170c26a84a6986b30d427145b38b6645ce38b843aa26312fc898516d8b8215e271dc5950b492e663578b989c5f38ec71781771b05458e045801d011e00b4112829aa2bf) (ReplayFast.packedGroup 6 0x1f243ee47f381762aec55182dc8fbb0e2c20c807300e2395c7158401081606f47438d91070e1f746348e910b42092c73447dd818202240398e570176019401386f123be48a48fb91e107e61d24154855d04de099c72f438b80de10640388c9b0716100420581bd195231f4657806f00e63284032859d0b4632c46518c6923be46c2380c1970a56130c3bf80750286100473f87dd0812110c24f8483073e11b43f9884d0c121c041f047f380ea12349098e348fbb050c24280750c223a123bfd2330fe62afc0378d410efe168c3ee8cfa957f14ac20c840b00e601c455f8ecb1f7e37ec0de846301823944125900e9ca301cc7df80711d96100482b80650b42418c1588e2918d12afe3f9877f0b4620aa3f9c06f032e01cc2248ca51c9e39d42d1824b1cc1065e0cb87f3157e102403a806f195732ac69c83df207932ae1ee83d91a6d2afe3f9819700ea01bc69e904b08120f6c820485187863f5241dc5e90c051fce0cb807100de102425e84c10fe6214441d814f06624352428c07500de32ac74083db1cf51fce42881968603076c2744197957e14ac0cb87f306012b2e302912d05e11fce03a80730fe639445654e8d86c20d2a728ce8d0fe600041ed8e710f923f6c1258073004e39447e74fdb80ea01cc0138e5115d93a363f980732052092c7f14acba042210e1258fd48fe701d41ee84750fe61374742813b1ea51fce03a80731cd61374729813b1e650c060cb8abf00e60c043cecfbb0496402a180c07500e60f748e88fb6832f14ac03a807300de3a3418085651a72342469e8ab908b23504038806f0c5a05542408197108e435489191ec86033a3455f852b00e601bc180813b0f3a11647ed8e6b09ba33723cec07500de414a180c07500e201bc6978d5d198e10640de84631ada1e740378acb00e6344c0388cc700ea3574032859d027635bc3f98ced1086032c3358301108d3cd603a806f0b1a18b2746c52b00ea01cc038806f194e329464d8ca11956118c6578e6b8902211c19791ec957f01bc55f8e6b0b4632ba735cabf1cd60f742d18e8c9cd701d42d18e84957f14ac55f8f3500ea01cc03880271cd6168c2d0854b1fe20f747f18ee3212e118c29888429fe301d40398f9504923f6279ac07500de3cd409d85a30b423fc46ae905389ba33a27f8c07300ea152c038806f1fb6331c68987f308c6210a7edc06f09ba33c279ac06f0b463502744d07b07be422a55fc0751d12396455f85a31dce315c1ef8c4a9dcf0f6c1ee90809d1339343164e778b02085c17a91550a2d39c672c8c4c9cd70a3439f4e678b462bb2732c2cb04963d7a731cc430edd356e6b083d91ab5397600d9238957f01d40378acd15860f6455f4e5b8dfe0fa272cc029003639562f085df0771095e12b84d69c9b01cc037802921ba000e00185b69c9712b48834e398b560bc2656c76d225645421c5c083011231f42038ca8860314c415891e123be0f3400a838b0712484418082fb1047180c3dec64f0ed514ae037852b0f7a208c6564c3d80e201bc64d81af00e6328403a8ca700ca168c2ce8ca3196230f4065841b0a6238a41e68011002a3062714c6f523be43948f0800d02291ef6923852b00ea01bc3de8d39028635723dec1d9243a1ef2618c6c7246a09423dec1d90a561ef4039806f1862342467d8d410b3a350c2988e390aa64732618c52b00de050c4118d6a8faf13bc2be85108f7b14ac0ec87bd243a01bc3eb8d3d027a338a3ebc143027633b23dec52b00e601bc3eb87bd0b422fa2603c4f50a451ef603785a51a82483c0ec814300de1ef44288ad50c592146012801b097a130408647bd86da02ec16e885106721ef25f4d1d51a2d214603784811ad91f5e29585a30fae050c3eec07300de34241238d248faf14ac2d181d90fae1f7441dc48108f620ea3eec07300de344c1238d2e8faf076408384bd0fae1f741cf87bd090218241f487018e021dd23dec7bd03b620a23eec0b900de113421484d11ad60f646ac47d7897a483c2f0862d020e167405d80b90052006c01383352346028c13287d7089a10442e684290aea45923ebc1d9017201bc2008447161248742698d6a8f0b02141e9452b9c5214ac0a18e5c8a57392c71480271c9a0f742958c070c121db43ba912b0e66138425484ab0f0a082461882f50fba2f4c3eb478580e614ba295ce4d07ba0f6c7258e291cba076403980270f0a21442958be91ca314bc618c51f16092fa62ce90828f0b01cc0138553160a14be2978249049a168c7d7452f9ec2092c2d18f708a57106c2c281d90f3e0f741ed8073078614c4295852f1f9e168c2008faf1fb60a9c3f380731f5e03240388eb717d2019409d8f35035e302461882e101ae1e141784e4d83b24874725807500e63f542d1824b2041392e7148e5d1c96076490e80750286422a725c3dd1cba38a40a18823212938e64288c070c1220e43ba81070e661eec25984e09c5338a44118e8e8a9f44ac17a454b8a9e17042a54e299c5201cc03a8e531c5b168c1258e649c53483c1ed87c9164f00a400d85e10bbe0ee459347c98b3a1f240398e510b46092c73147c98b46100420584090c5a1f247168d8b1d12020c20d8e289c5b02242098e299cb602e4032802506720cd40b481e9049638e46c08e6b1c5a00ec15883d28f9302e4039807100ca00947268e291caa)))) (q (q (ReplayFast.packedGroup 6 0x4334243862d03120ce466c8265036a46d4691868d0d1e07c48e18647077a04523b0c1970086033c1c584630742209433f91f70ca2025c07d80c509621b8e1af84e90e661b8a193c06f159a172c193436b8b9618b2115c22b06d61d8434386f7071601bc69b83811a8201c465f80731a1202e403a859d208e106c29883cd08c6135469f4761871601bc03a836b045635043cd859d208e106c2d18d2500e634248ff8071197e065c0678ae51a6a34dc0258ab90aca02e403287c5191a020c3b080c5080618b41b2920303d21c0c0b98aac8f8b1034316819906ca43523b0c38b00de08ac69d84130112065c1b58d3700960e046a08071197e033c0398d091572159403280930f8a104431591ff0b461d846928cd3018a06d493f436b832e01bc038822b197e033c0398d09157215941c58065081632340218401081234ec2098387046a338c3e2867f06d606d46698c9b0c591f16041807300de342405d8065004e48a48fb863f194e0fcc0f68d1d0aba33ec133826f050202640628d2486d708ac0378065032e01cc6848071197e2ae42058c8d0716100469d8413070e08d467180cf022a11742318d3d1a7e0764866848508522c2464d8812846b010c04180cf035e328406186650cc2470c3218703046a044a115c075045603041b59243081637ea1b5c22b019203041c583db0b46401c2058de884570e2c1ed807500e61f2411585a3245e20aa115ce590456100482b422b8716065c0398fbf0496403c1248f8100e23b2c067803d00de1594032808908260e1c115867f15ca40e41b58f4907fe06bc55b822f23c10dae05d80b906d607a43dc90c705b908ae0388ecb00e63efc05d80650c7e329c116822b1fea46fc14081af03760b747a4836b20711ece83090550ace3fca1d0c1bd08c604521c5d23307420e2c03a87b30f8a2f8c812807500e63eb4124922f1edd2f8e3e283a1071601d40398be318e7092c7ec4be38f6648bc7284b5784ee02523e2c3a10f8a0e2a421c3a308e241e23e2c7b300ea01cc0a48aed108601d403983df04963f2a3d9c7c50b461eca57bc28d0f1120162e685748f8b0dcc3dc807500de163405c862d03d20ce405d8c728f7302e426081e88f6701d462d43a180ea0e843d98f3b00ea168c7a947b387160e8403a807304963cca3d6c0bb01720d2a3cdc19701e201c4037814c8ecf02e4012819102d10e8605d80b900ea01c41d081af03623b1c767876706c20d423b3c3a1035e01c403a81ad1d2e01c403a8b5700de16343b0d2270c590e861c58197018e00f405c8075004a1f143b087b30f723cd425e84c1097210240b58dbd0f361eb43b383a115ee1994650880495ef00f403a807100ca092c55b8ee10b463afa55bd1c3019e0ffc11686428ecf02ec05c807500e2382476a8f111942033c3b3866520ca470c57247b981e201d403885df0c4e39645ab8c4b15ee06a4067817d1dde0e8c3dc47b380ea102c2068f350bc2177462583df090a315a3b0c38b00ea01bc2c6819700e62f8c3b087691bad1d86038807500e63ad40678be3018e00f4037858d02fa32847778665086a470c3b0874b1faa12140ec84c50c5a204c26087b28f8b0e2c0cb80c7007a02ec05c807500e601c40328e5319d2397c2d187c51d6a375c7d6817d1942077c332835706b2470c55b8fc28f8b168c03a80712466092c1248e511bde3afc72e91cd04de0cd42ac87c515fd397e03a80731cbe3f62730d0d721e1397e1c580752466092c1248e5d204a0a347ca4e5d8c5618a403a806f0b1a1e246b18f6e9ca70e2c315862900ea01bc2c680bb24661e7c7288abb243d394673280751ca133a61c58197018e00f434d91f700ea01bc2c686290c5633a457c826f2466358c3c48e651ca33d7c716c2491edd1e2600d87889ac702ec55d82dc99d301d40398dd7100b092c6f785a31c250e2e1c588049963091c6954ca182fa3282654c2890145329e04381f10c7d328e0218ca18186025a64fc04302f203ea64dc0b9004a1f9e0c481688f3f006c013884b043d1be602183e781863bba1c5c19700de01d40388cc3019e01cc6878d391586163403284751aba052467481af071618442ce85a307ce12146b18d2b0df61be437f84bd0562032c895871b0ee618b4304879f19360bdc8df87e7083a091c91682ee993701cc03a806f1a1e01c466180bb01721fdc17e8e8d1a8d30f6290877f8b9a114a295c3b110990e2e03a806f1ac1065e03a806f0a56065c3bf838b194230f40378143195d30f6038806f0292050c64d8c9f08c630f21c5c77f071614ac03a807300e201bc03285651572329469c8d09197e34dc20c8d41037a118c1c0859d0b4647fc8238d250a620f3437b8ca3191a1034202862d1a763974168828b1a39328e04182a3018a19ca650c143194d2c9e1518b26907b130c05c807100de00a4012861d07da437489e84630e8a20f2593c2a91a351dfe0cb807500e61dfc5938fb70286394a634c4c108a52c9e3bf8197246601d40a18e2d1d092afe13b8098909b13d429047dd85460f4a3bfc3db071601d4039877f0f93490c7da85a324751dfe0cb838b07b6050c0008b270f9239f21c5c77f032e050c1c5470180e201bc0d981bd19690f5e372835a871701bc1eb87011cb20e7c29580710716118c64d87c91c550e2e03783d70a561c0472c839f0716) (q (ReplayFast.packedGroup 6 0x33ca3cdc06f1a621674699463f8b3a346231ec06f1a9e16746a844d1817201bc012835903be05cc0be817502d21014640434b819e01cc03780651a1a339c6948d45054606bc06583590ec2077c0be879a84cf0e2c193822d0ef20a441158149032e033c039806f00ca099c1a58413070e0a946868ce71a52351415181af01963162152c0cf00e601bc032804b054a33746708ce5054606ec57282fd237e19fc629863f194e07b466f928319b50a9602580cf00e601bc03281af054a349c6838ae505fa0abc33f91bf0c7e329c06181ed1a36322c9418cf8854b06bc06780f1017201cc0378065019618f468b8d0b0c220d6415287cd0ec2118c0ef8d1502fa12142688c87081a2eb231ec0cb035e033c05c8065054646fc3e6846309aa1fd21a5c07300de01946758d111a5a35240d780cb05460bf46b391bf083616746b4426787160c9c1168779052208ac0a48197019e02ec039806f00ca009c1338ceb1a22355469681af0702012c06582a30e9647dc31f8ca703da348467f826504de0a2457c8c9084cf08ac31e838b064e08b43bc82910292065c06780bb017201bc0328413070e1ec4314862b06c21f3c3b387db00960d2c17b879f04ce19fc1ff868b199d099e039806f00ca48a431f83f30aba099c3f181f103de33d23f1c07300de34140f68cf684cf02ec013828b04cd1f6e20980cf017201cc0378d0d19ce34a466a81af01960a8c0ba800b161a121c2688d588f9f18ac20847cd835e032c60c47bb843e14923d8c38b045618f4193822d0292065c03787bb0822130425c84bd2426481c3e681d908c61ec23e6c485064d1eee206862d0f7317842ee84848c7b02ec05c863d00091de6037802901121de486e85b68ef31ee43bc808900de10342028ac68f731de4044808300de2a741e78c910ef7100c3164779810a020c04380bb017201bc01280270ef232046448265067205a23bcc085011201bc3b3840519ad1d2e33f874b24fd1dc606787030ef51d8634e869923861c0c3a5c3bf02290a46116832704560e2c14881968ca3439c1e64291829201d4039806f0b462b542d0854b1ae60a4431588132426130420692070f7614c468b429180de168c56a85a100e601d42a5814904ba3934078862d0522120c0ec87cd08c61ee46b18bfd01ee1ec2148ce4d00de2b5455d8d6300de09bc148833305ee2bfc64b425d80de168c678422d845a0e2c1ed832704560524039825d1e6e3cc49178f1d0b460934796425d845a0e2c1ed83270456052412e86510b463d32328c0010292396420485a304923ca4316828d1ac509761168327045609740a4824b1e7e09249178f1e84bb08b41c583db064e08ac0a4824b1e7108b61c583db032e00f40678065018e06bc1168409081a100c328824b0ec237b480c817d08264812116c0c707160f6c0cb803d000208ac05d802704ba092c116840b080a1d2c2d185a118a241f4842862d08260e1c29882b1235a0a442ae856704ce3fea3a5c405081606bc0cb80cf0716019480e8c0d20321674316808908260e1c80f876705623bfc8df927f0e0605d417e82fb0c7e07b4486422d80ca092c1ed874b0ec237b411682491ed91d860d780c7019e168c2d08e0d210a05f420d92048e97092c01e80011cb21d2c33f91f7194209243b085a30c5a358c1468dcc8ec337cc9178dc48e973964032824b0002033c1ff874b15ca0bdc1de83bf046a18b43b887611bd51dc62d18abb0f5a381212ec38b07b6065c193822b035e031c01e846d019e01cc12e865108021dc46ee8fdd092732847778413070e199433091c302361b9c1d083f10956124a3b8c401035e031c01e80cf00e618442ce85a30fc61de46e787711ddd1de603987db018e00f43e787788fc7106c2098fde8fb7020c0448dd88f9f02ec03980290036009c15382a11bbe3e9c777843504da2e241dc4779818e00f4039806524fe47dc650922f049a370a328c07300ca3f446ea859d0b46020c6508fd31f56198420d82a70e0509760d780c7007a0004067807300ca102c2028fd117be3f34308859d0fe618b404484131fa63eac3b382a71dee49fc0ba8650845b05f404180c7007a019400d8027045a19fc8fb825d012908b60d780c7007a033c1ff874b045e08b41de83bf0e11194632887788f9b20d41e188388f731f6c1e187e28f4710cc2e9436f82fa05d46d74327832e0c9c1c583db007a0f74067822b01e202e4039807100de00a400d87a306de118c1d0867f108e053c328833103d220940b980fb17ee10d47f190991f9d0dbe1c587a3064e0f740cb822b01e201c403781d9029e075c27387370dca0dbc0ec83dd07b639c4000862d00e61ee4204836906563f3c83382fd0fed0dbe0eb80b906de20a40f4833923561f323d1c197064e0e2c01e83dd019e03c4038806f0c12053c3ba81d70e66139c27483a1096212cc4e9867e864f065c193838b08ba08ac07887a28f931b843e2d2510edd1e8e039806f0036009c4168835090212f44238455065e19ac1d887db044a209c7e388408f3710146474327832e03c4038806f064e053a3b0c3610f590c9e0378acd00e6344c2e5822b032e0c9c1b4836f1a9618b417e832b03ce12f43f887a301ee1f3a193c06f071602e40cb81e90f720c9c6498083008605cc0eb8acd00e6344c2e580cf0176019401387611ad6) (ReplayFast.packedGroup 6 0x13d4631484d8aaa213263fc61119c52ade1048ab698c717e42a34c598d820bba62ac4c7099229aa52fc4770902297a629c54f0ed92fde21191750bca2fda60bc0f7182d313e2629088982f076c8a88c0506bd30361af926d0c092d5e2108b568e471c8c3964c09804608925fbd1090c092fc62da862c96a710845a94be388fa11025efc3c30a652e3e2ac8522970b13cc2c3856c970713242714b77874643c25bad0df0aa102be23780f703b602bc3cf40bb817600da5b7c46d0c2d2d5e07b8b538bd22dba5a6ccad214d2c3638c86cb22a12be60ed8af7969a429a563c3b5157f08742924abb8baa17644c34ab785960a72556c6af14d31db43b74a6780d230224e9c47b08fa29a2486c0f70882435c17a417f83b605fa429d0cf029d211e867814c908311ec2378974907b07f415e826c907311ec23e846f14cd20d60e081e88e57175c2be872a905b10f4415c5b105e11cae277872a90530ccc615482788f611f44be4825882e46b2168c2a105a10d2e065834a8fef01ac62a43d38bd20f4a122c08b04891fd60688c9e808b011455f47f39dce3a223f8c57d23351f8e25c918c8fbb106c63147db81aa305a3e7c04315f112562558494899b0aac26644d1895643620ffc1ff09a108ae0e6822a83b307340ec47bd80863282185c57d06151ec60e7918a8f5b0d0488e479f89622fc23bcc1c703d10ffe03483fe8e9303043a440a7810a186c30e8089170a43b45c1808716ee49545ba80a7171e171c2df87788f3718740b780330c3645fc8b281cb000902e605c806f00ea163430e883d24191e2615f86808cfb0af433e47798a62154440a4771842e09f23b3d2510c091d860fa823c8e97170c3094701842616045f9463f856e090a31ec031003e0892268c30d0481124e1b981e888d707d412043ed8ba20c921f3c05d02190f4e239842108d50dbe1b78dbf1de109160378244844707dc111438b885212821b0c1cd17b90c9e2e98393054b140401b40298bca00a2148c53b01b1099e076849d227508d675c824b1c5908ae24d84d2832f140c1fd857280cb0194429821510c10196108821310ed006e3de8604801701cc038838b0456006c005806507ba3adc77185a304963b02032c07100de01cc6638cb9199611d4735400b80e201bc00d822b0716002c0328197029232d20cbc3db052201c40a484091d3d0196005807100de006c1f6838b032e08d401e83db04ce0a94316807100e6019425c92130812100c7598edb1b2e3a5476b85a30106104c3ee8ebc854b1034148c3db04ce0a9211ac197003601c4037823518fe010c04180731972002c1c580bb00ca009c65086610dce0a4420484b9080633049098cc5070232cc20983f319960f4c2ae85a304da2c9a148c06f00e22a94148425d898206a211ac01b001601bc0388aa507da1da2005c01b04560e2c0cb80b900e601c40378149064e0e7c1ed804b197232d466585a30b3a32f466680cb0546106c11a8767080a32cc66280d102ea06b4005848d090e134c664423580de01c40398cb90b4632f41518cb5019608d4315806518fe10440be83d304ba32cc380921309363322193c22b029201c4037801b0716065c05d807300ca009c1938cb9196a08d4660840b080231fc662804308260e1c65086610dce0fc41f984870aba484c65983d3055209b465d434b82fa2d5a193c32700e201cc1a58ebb0492092c7568af71d890d2e03880730b4648bc1a58249049a3aba1a5c07300e23a941258ea6864f01c40398eb31db6168c1258ebc854b01c4037829187da18b2133c0711cb22d4a12ec06f00e201cc65c80650b4632f4151927f23ee2d5c04a8cb704de1e2211ac0bb00e201bc0138087010632ec63f828b04c908b625e8452816312b4211843a815f1c4439784e8805342bc319401b864e065c115838b045a02bc11a81490522099c00d8029077210d4067807300de010c05883e719b902c604980b900de01940588ceb08260d2c12e8ce118a60a940de84d519dd0d2e15182b119c21684679429185220e7c0a4806f00ca0ec41a585a306c202c4678436180e601bc68b434b808611b4067807300de0d2c66e8d110186124a1a5c09300de01940588ce119d6314c1518413054a06f490d42a580ca02c402180930106033c0378025237e1d2c17e91f719ca025c0b98c4f240d02c60218083019e06bc06180b119410a460a48267819e02e4039806f00ca102c6488c83190e02242098387035e099c64580cb05461f343a584632452325456b83f084cf01bc20585a3192d08d620080ae816319948fb91c30e96045405883bd0469076624d816a815f08b4193822b0292065c067838b00e601bc03282910ef2099c057834b035e10140ec8d0d1a52323c15180cb02fa328c8fb874a83b310140d780cf00de01941c0804b09a2130c0ec82a5016202a420d874b23ee328464b859d19310a9620281af019e01cc03780650c7a321c6458a9d0546032c15291bf06c20bdc3d6463d835e01cc037806502fa030c11a87711a2e341c153863e89a3012c1c0807300de01942688463077e325411a8d1489a306bc067807300de045433f91f71942321c6458c95054610643e6434b815e01bc55582a506c202ec05c8350854b00a486e877a815f033c037806506960e0415280b1015e02a420d87610c7a1e6c2688cf10b3a))) (q (ReplayFast.packedGroup 6 0x92c7df4841908225fc23a8972a44f109c265912893432684319521f8352069c0f0913a8f8b130c3e2521d8666486e090814e9343326c4d046398c7231242638a90a427482c81a52118ba20c82829c4c713f9291682989d09473407451c847b1489407623e901c9e8b40d480583591e89483e7d483c11a4948361758392a4170d044d55207898e2952902c6d10f21480e2fd920281c3038407185d2a4070ba419051ff898210428fdc32906420484097812923db44ec0b851d98976127a8eac5df23a943ee87d8c9aa3ab0ce4860c61b2181474611990f2a39b27bc5fb89eaa38f10c425047c58f8a488a8dac2171e6915ae12a856a951317b4544456b87d615aa8d8cf691f32159c7d043d7859e0f5a1a9c2b906a5382e7058f8aa35b40ac71082771f4143d62f787210c653cce87a827e9d0f108c74344ff9e661442152c4ff054944961d584528e431c8423446bda24a1af272cc4ef0afa39628cdcd110a212cc691e8b310f2120c623b847d12310c2e418830aa2131cd488182f505de03c42d7910908a545ce2be9172a31b1b9c330513fa27e1822411c5eb1045462e2c0857d124145ce301913fa16a44fa8b0c5f90aae185289ec09d04b944960ac81a297cf2f9c31b50b3866242ca6aac5f91aa9443e26087b6a2130e7c28a4e9589623a5200bc4c7002d441e3d690fba21e348287bc1070906113a86cc21521b143d635d8742a1df12c42558980a1c711ec1d180b0a1b334848aa913ea1ab085c863c831227d42be1198534a14f2b4c06c4ce98bae33a284cc52100c2087a5bcc4ab16f21242842c47b16fe43c283ec3c31ef12d160a48b44a0f70b3c8f150798d5e1e3c3195061858a08f282ad0f70c0530462ef84f51821414e23d89c4a03f0b842f5830492fb0b3c1ad4827904e25f423d8986904f209c6eb501d890228c2532d169029920e641c8a5f14c92f8e2588be2a033437c2a54a7189564062532ca7108ea29923ddc035004613e43dd497588ee25d280cc6bd098a2de27fdc4c9098e26227fac1c503453fc6046808b034d3f7e8b284109fb7120c19886189fa713145bc90a09f9b01a48e34e6b820e39aa7e3c46d08a9329e20f85b1194d33de2f4847919ed3f0e16f82ee9f5b170c22186129f57476431a4fa784220bba7b6c4cb244512262448e5c9ebf437c2a64f3f99360d048ec4f3b899211dc0144ca7994e114a79cc1fb043d3cde1088d2099e711bc6794f358ede42dc3b685af24113cce2d588309e63015c0514f1181e211b477fcc530c113bde083845482ff12cc0bf4bb78b022eda662c4c719893bc61a0923c9ddf17ec24191249dc70adc2d24edba206467276bc9e1068229525dbc217176d14062fe85010ba53b5625584b311953ae62e685c31d713b1e25584b310e93b1625588a69d7b12f475dc10708a53ae611d8550966b175459a4c0d83b6303275bd0b50c053ad63a98568973317545cc4e5189ea154c2904af78cd2152a26fc57d1ca113661a08af709be13641ae91d722392bde1a090a715ee1dac26d90ad22390c9e2fe83269d67076c8284ea5896e10a474fc06100ba114a64fcc9f22e92ede2ed8bb69d2f161c2b4916118913a56255891a9d2312ac25988b49d0315fc7404e8da1ee1822464c34111913a262be8c41232d35661658d589d0f109c5384e818ad2458472e4e7f8b021aba3a0c741232d39f61d187f10e8345cc3a04e7b88422a0a66accd50c0539c687191969cd7079c0d44e6588f60e8c21d4e5f80c20ee272ec5870bda18ca411c2e11045396610990b69ca7079c0d14e518afe243a726c5b50b72151a71cc39b22c938b687784409c1b37543614e0980421a226f7c4c90c6537b617085f50c9d37ae11983c31f592f7e279858717bd2dc62938523076a2dc26efc4b30d5d375e23b897e9bab1ccc5ea4dc58992195a6dfcb0d0f3d369e1978be09b2f13d42a98d69880214825dac5d9176935262fd8d489ac711f46b14ce599ca429a6b3c5e5042e0b8490586029ac712c4416476783b61d9a6acc1d706bd35562ab8d49865e185268ac0f7096a3452699c47313a934b623e8cf69a4f085c690c2e105dd34761048d06873700d4011839a8ad313cc2c38568976f2edc310439b87360e3c3dd4d1b88fa03dc4164d1988ee22ca3afc1db0ebd345623e882da1f620b23b3c3410ecd344685a86089a0f13d42a985229a0b08545f9482b905610fa631c55718c533de2ed8b3499e713248fd879e99df15f43574ceb86822722674c4ef0afa339e871851099cb0b849054cdf9b4e36cc3188db099af12f4200844d085610a48b24cd58eda495c8504ccf98a6180a666cbe509c1332e2718cc9a1ea180a662c4c914f92d8e25e83b316c52cc62f28b3099830cd43db4cbf8baa175c4cc4833801620ca57bc34115ed32ee019916497f302f45fc4cb5857e072c1a84cb388fa2d6c3044cad83ce0de2653c0f105e1328e17082f29943075c1ae4b2b8afa2caa543c46f150d327e2d882ee993717c41a086349933078405f4c95873645925adc4c10eda1dd4388873316b5006e27985e70035324e8b5851299230b045fc4c8f840a07dc2914c8b867a0cd416d832b06e91f163e2879099130724072816a905b180c3b6912b0e2220b2643d20b0c111d9e36291508ea717943b3875299071abc352876d220638e43024c818aaa) (q (ReplayFast.packedGroup 6 0x2fdc26081990f06104428f859d22ce44423c1cba317ee154c92284c30b3a154c5e78ba3202a2fdc284890b0a3e49148de87830c6212146b790332056423406483db070247e2485cba317ee154c1f586090eea121475a896f121635a46ea4eb5a48a1e0c3188fa092df08444b78eb512d9459e47b821112a1444624292431f41095e296800504ae0fd26b4c4b112112fde27b8bf71ad23aea5fbcbf7212f16745c44bf79746066484b859d07fa0fac30487770dca13dc2ba84010a4a4a0402e817103ae47348d58bf689d312c42745097a12e167484cc3fd09ee15d4200852516261a0405e913aa12f186c82ec4c1228d411e3bb86e50eda44ac8d588d51a42239a81dc0b705b940ce83f8631210540562d18ba3155e30dc6509014864f0c9c199848520b5405626a8485202940b60b391c6a00718b494381a49fff13542514fef856a0aec2ba4ed789ee341c2ca8c470ae93b3615a82649d7713dc29192631ca701842904cad8aa638ea650c0bd05b9089e8b3822704e6135a5d1c3370332177c5d184c10c5a328416d9195195932860f38ca09c3307dc1354ca1866e06940d482d10e7d07e62e781f921312f2e0e5913a962700c45894ba3866e06642ef84c10c5a171c29281e7069f02e40d281a9011a0b4406f834f00be00143ddc38f006d172e067811486d30b6c14e41998332177c19b85cb097e18b48b485650f760da488885c9097e06345d147bb8bbe0cdc25f862d080a00122e5c1990f7613042e54bc385b60a541bc8a83857e09b22e5c33722d2177c31685c70aca0fd42928407000a0d9c1b4852d1506172c0d142578c36457412b4a83880e001430d82d1014209ac12b48198ace096a3ddc199066e45a42ef87bb033a18b42b285cb828620e42e547bb8332130402c83370bbe18b43dd80a1043d1eee19b8e5305a300d4018916f0593437400241998592102c0cc87bb05a2174475e47bb897e177c5e1852485a3028402c82c90816087c01881f514ba0b4425f9169030e063489d845308aa072c0e485c30f760532168c5df08160b2452e8e51097e06648b482d1227220642ef8a23098e191431648198ede1ddc372833d1cc612fc08381a319422c5a168c2d100b2087c52e81f5250612fc0b984cf1796041c5a2879d034604c440c42d180b2087c52e84bf006a0b440fa928315052f2e25f8bca95071dbc3bb86e5097e05cc2678a83020e2d140d181d702623b3440c863106ba2c5a541c4bf1ded297625f892388523aea168c92321ba18b20ccc2c9097e102c728819b03320ce422984550b8617342e88429085610b4292852125060b443d9c59d0ae91e7626384c915050b4606c846d0b3a1e74168833d1512288c26386370f2a1ccc190c4ab09c10b4602c821f03ea4a0c26791690f7605341908123017a06ac93a916505a23b5c90584c70f662972168d00520763ecc7f79037206240cc20e82d08f3b386419e92470f3938662368059043e07d406c91690f760c8484b8b171c32491a3ddc7bb06653fa624092728d8b1b141774e81832618b255dc5db15752a262f78a889c3318c482390529ae30c843ddc137065118e6161823e859320e431c80a10816177c3dd8059043e13ec29084050976187431682c90322447c2514a5b817a135252ac4c911f928e680186311ffd18e626087bb00b24a24050840b1ca2177c10f84fb0a4218e451c8d7107d60b2419e879d8f06244c52a897114ba296c25585db1c311e0e92191708593168c2ce81f5004e4a0c8b4808b000a18b4164819b0f0602fc242921d0f3935c68e68e808c7313042ce85a3080a417402c821f03ea45a489c833d248e35c49078fe9247218e27f4c3d70f2d35c691c902d1fd2092c6b852478ede1ddc372917112fa498282ec5a30b3a016410f81f5004e4a0c8b4808b0592001405f862d03361e0c2429246860f17c418347bb8982177c20585250b8e027405084fb0f7645a4045862d03361e04242905d24ba00da944c0a10816177c27b85250a4213049444bf791fe2fdc47d528980b2186c8b4808b043e4a0c01385750b2e167c31680bf03361e0c0fa8485243a20e43ce520789ee2e242bc81f724c91eee050840b0f753ad62bf8eb49d03244c9038a5d1d02296a942d027059e3fca93ecf5520e20d648134e8786663a1a82ec071029d3a1e81a90590c62417273dce871cf51d666908759060d484e1a6833324253d5e7ab902b06b245c293bc16509411e763ce8d3ca4e726e423e89c4a4df170c7af4f0b8bfa3c2c2e9526da41627da935c4c91435490601e807ca12f490492243c1a12e33ec1e08f5aa4d3084413cc2cf04f1297e23e8a5ea4cf2ed43fec57f145d002e00587fca4cb15e42cb8264a4c713dc2bc92810a453fce93080289e170b9c7f949239e1618b248bc91708f6248a930c9030b0e241292ec157066648d608f814e8037175400d520f898e24d284bd235241d405684b90730c6242527f9c2e9006d3c1e80a8d4f04963f2240ccff31f7a3b247838819206d44d6162823e9e1744d40024ecd9e163fdc7e0903b10323b3292dc4d524b302f42cd525589864762929c167094949360e78350a49304c48c8831ea48f48740ab52458052490e4fa858713e549063b78e630ed60d0485689a91cba269a91cca2f0b0e28b291ac24d048e3422919c16503c2068a917cd41201e) (ReplayFast.packedGroup 6 0x4a662f0861d096e18b2911c4c724451c8621085ef247a13242378720a52f18ac14c51d79202441610a88d48fe31fc423f8eb69dd347942109104873713f41cd4db7a3ae3ba46db40e381be038c25052118b2a2bca8ebc17d1b6d42c62e19210a1270b0413650879f02403c1238fbea0a312f422a4fdda3ae4142776c5d9096a1aba6ddcfdd210e14c48494da99b5205e40ba8dba9b5336a40be8eec9c6b38d46c44803a162200a721d0df0046433a71bcd8d1c6e05dc72152959c6605dc71f4e359c8205dc71a4db79b6e05d46d2529387b210e44574ee982f23ba24ccc21104262662948d291129608444785291842a084c469528b84963772944c03f00f94a1e68183dd1f294a1606a8114a4fb07ec582526781aa057a931c337034949861018264a25b11e42f48603225a3e9a0fec1fd0a7a08fa742ce8f08c63a1292ec401093d491e29c85d2873b1e6c1ce5245807601f2921c3eb093d48c60e681689b47021c0428da2a43b466434d520d806a00cc90642bd83fa0af411e521380d201ac184520f87fa2c2279ac2c5048513fe79a85a709fd482e07b84b51059194e329883a9047176c41151fb8476087a598c477166118ce2f385870c65405630e9014a3f3186c3db51cd83ca0d241bd51c78e4a1e4a8dfc335246100a603080289def3bdc30447598be21d628d6c531209d2eee0e08bbaa32f07040b45189870601343235181a26609020ffc1ff01b2429c01a8315048145be0de845b0b95459e20c91c0953701bc54d511188260e1c1e350f781a206b40af509984d2099410285728cef00f433b509786ca18b2846c38107b210e41d24afb8f7a2bec1ff508589ee15d21c5c4b70715411e86b879ea0671844751502d87d615ca5a4c4bf169140a607b9150a0331084233501589761eda800c33702d13fce258847d19953fb625a84409fd3326c90290f29fa7082477f4f699a1214c469c4f6597de14da7abc2db0b493bde3b68eb58e2247923bfc77f0a490d2e021834a9d2302848ff4e87897e43da73fc4b11d2132462b78c909cf715f48cb424583a60912022c0c500891f3e06187ce9c5312ec8164bd3896e2f4a65fc5db197d387e03491be9c3b01a47144de5835e172a62fc08518bd37862eb8e7e9b2f13845f2863696070aec5814d6d83b612cc2714c439886182266bc4c72239323e2ba867d0aa12fde045809108212e8e046809109492c5e3f98d6c951312c48424a5589f20ebc29040bb816e02ea522d189000915362f28a8883f317f42a641999fd22912013c027067206640fc83b114aa1eec8de8565067212fc8a34abb885210b489d4a55897e041c0d4814908a928e627d821b0a4525be647826c8b3316542cc826c8f0707140b8436b9f66092469a41f9804e06640fc85df237a130419c848510720daa0fcc4c10672177c3dd81f9076a433c3c180310c5a18741a789238aca04ec90f4833868224fa3ddc29b053a149416b84fb09ee09b23c4cf9f1ada09247f1478385360a7416b826c804f009c23684c103321e2441987830762104422a844d0122335c08585cd214a2e5c29081f70f651e262368a5f07623bda3c1c839004d089e2968227079d1df62558fd2864f0ebc2158452804f009c19383d7876239421cdc5950ae90c9e01384c103320c9c1d884110736248c7ef4327804e13045d181990bbe186c27b832707622e5c29084110fc62c4c316859d213215d474c92810d021e245b1810b017a170c2e8845502e2134c8fd814913ee1e749059036864f13dc30d8027174613040cc85df0c121dd439983b1172e148420887e304122c4c316859d213215d474c92810f122d8c08585c30ba205c48fd81d7208e2c5c27341f98c36451a013c027064e2e8c2ef87830efa394468384f5073e0ed41d681f9043e07d448383d713ee18749378501090a484a3bec027064e13040cc89070f7610441f5877c8f770e7c50883d70efa0fac2589267083e2c248ec816509a91e0e0138327098206642a9878308220fac483877d957628442588a2f0afe1df4377856914591e0e0138327073e241c3dd87828ffb12c450847bb842225823c1cabb142212c493385b10f060bbc4b047838d961ff431043d7942212c4933842314450c9e01383271d760ff45118485099e131c84a4327804e425c1f583fd142239ec511926b16f108e61ed91f8840f3fb46f08f64805302443dd402780522e8c2ef82071ca2341c27a83ad076a2c4c0fc821f004e00b40fa8d97203216148a0833d000a49bc193420797ee00a480a8199040e2fdc52a4207890a40a470f827704e63e7c70c9000805318243ba873317ee154c10384c3005213842588a0d0b0e283a103c783174618243bb86e517ee154c0059015098206642ef83d70c3a4604816896f0822476425183ad076a147c2ce862d090a05940c480371bca02fc7ab8239040e457493e92610c6225f24b7c7830c121ddc3728bf70aa640540cc84010b3a29544b78e19090a25f451c92850c6240ac1398e209bcb0d34743496f8c121ddc372852509f61214135896f235a18c41ad8d699ad209c413b8de49ad3372c1398f6894ab29547f9496f9f3a387413b902692170d0447343d78f0618243bb86e50aa62fdc80a859d121612141eb81d723550f5e7ab83d7067a18c493e43d78c120f5c3bb490b802e3fca3c1cba30aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1774199803f061e124c08a8249172900fe249875d167a0a1409b82cb007e2d1c59e8285026e2d9401fcb3d050a050c01f85a3166500fe063811505b6177459e833305ee00fc5b083fe850b2c0414284cd0b46300a266cb0100ee177416d8b3d0926045419987db160e053c2f0802500ae063417b826f03de1ac406384cc8d632e8459c86b116d913362ee82db167a045419987db160e13342d18c44899b04540f78b0100ee177416d8b3d0926053c2f0802500ae063419982f704de13345ae8b870d632d4434544cd822a07bc01f826f130e1334358865d00fa2b243b249878362045416d85dd167a0ccc17b803f130e2d8408c4b0782520c4c59147db89260b6c2ee8b3d066601dc078814f243601c408e4493967a177416d812f029204ec19982f716020a1408a826f169e2cb458c8b07130e07bc2498173030e1f6c5854b2384922c52249c4930356071408c8b2316a319fc8f884cc969f2cf42ee82db025e052419982f716020a1408a826f25622ffc5ae81ef019e4b8c089867f23e2028424981c5099a30fa59ec5a318652c460d7811896034bb45804115a5da0454580cb110b462c02588c26f0f15015e02b810c822b0a3c165811494f7017c086411d8bbe18a45a886b301163baa012c5df059618f4012811597722f32012c033003e177c2f083b914f6009408e813b162204542d18c509623031c3aec5a3175d045616d85dd004a0ccc17b811d01be037453d81150eb92b261658b468ebb0b6c2ee802506660bdc08e814301be037453d8b8725da2d743ae9288822b0f7c9448659230e168c5b2868b17150096012802b16a2047406e8b4b01be2dec2ef863d177a29ec012802b0062189c2dd82d71622074c5648c2f09422e740638b4f18422cf408a865903da461c5ec868b05ee1a225a7c033003e395208aca7b004a00ac16b8031023a03742ef863d177a037c5bd8b1115922e740638b4b010a00fc03380cd00662cf432c865f230e18ec08a83a1070605dc6118c2715de0364876828507352cf69769288822b06d4872868f022a13140af4b118b6a16f4191823d04922f6208eca7b00ee177c31e80cd0b7a17742dd82db25de06ac08e80ef0382053419982f7169e2c4459e8b91007a044c0638b61a1ca168c32f876500f92d3e97785bd0b76047407781cb05b6177453d80770382053419982f7039a03342d185a10eca2d3c32c9289018e2eba5a7c1ab230e044c5b48b4f0c622d82977c02500562d42976c5a30ec94b8e0dd8249187e0c3c5f548298bba20a253dc01f219e4b8a4c3c5dd0bc229ec2378477130d29ee2ef85dd0bc211bc23b8a7aa5d7072c07752e38b462b528c4c5dd06662ae23b2d18918a21d948a185dd0bc2121497152e99d323a4c14d52e395aa316c1ee8c6e8ecb46242dc862905ae31443b292e30b42100401080610ae609b414d518985b609bc974806707be31bc97382f7186604dc0a1814916ca2ccc5d780cf07fe2bfc8728b01050a0a3c6018bcd080a021c0f7918918c94ba62dc85b50b7a18a416d8ad525ce16848de91691c86151c14d8c5b1d320f64637814b026a0c92973c5dd066630ca972c14b18654b8e02d87648dc712cc37152e19832387400a83c6a5173e047df82491a81443631f82bd073537ce6f9928b192d0db630d85dd06da44328dbd1b719e14b5e0a58be886db4b5c30a92e106da16942ca832f253d4b8696b86130c2a052c970836d8b420db426783fd09aa15dc1418ca0a5c32fa426784d5039a0ff490785cd0af20a1c75d82209cd339a4657824b1cad4b7e0758168a5bb0d044ce52db884e119a7f7cfef25b3165c2d252d78b86133c96ac4d5039a483a969c32f063d057606a866102360572968c021006a0ee23e5c601004d13465f284d08f8f023c2be85810f960e6c3e352cf8992119a71bc42108e610f21b7c36f1c6d4b3625e83b117ed3f767ee87ac9fff02d4048808d1ffd20be2588bf7073e20ba71ac08b00560074046810d027606922bdc091011e15ea3afc4b30ebd2036246880c8f1703043c54dbd9b7a38d2965cea905fa3d6a964c3310c294b1e048808f0af1436605a84d4816f02dc335859a986330c41794c5398a61dba819c4bd07621dfa750c57d21b13a7675090331d394b1625984b111254b0e019842f25832c24918849ea57f12cc4514eb79d6e39ea95ec61f1f614aee25584b3112d3b162598ec4a5730eac1fc8410949f023c0488a4e957f0edc55f42f189f6086c5cb40f385ca03cc17852ad8bbe4ab295bc2c70ae94ad639d9209a41216bc28952b38936433208bc0cf022d2d1e2d18b4683e707b40f982ee9773168c5dc52b18bba178441c52af9fae196a53dc21514f5428e2f590a31a412496030892507714ab61478220a557144c954c5af05dd45ae0be80648e0b1c14888450fa2d6143a953d1f70f794a960dd85caa54713b47874e718afa39c2543c5dd0bc2209c2ef8917042e29865438a7a93a7274c53047658bbe17843b252a1a4520fc2846c04b211942be2fa90aea53f3cd431f85a4a237178419c911a86c32c241b0849e862f174c2a8913305860c5c11e529d85860c3c8d74fb1842a13fa7b9c4bd076211325f4cf7317d2340a7b9cfb1049609247b94fb19ec609347d84cc380ce330a14ac625052a095a661c06900da330a94dc2471a2d46d62f285812369) (ReplayFast.packedGroup 6 0x170c1f64c238b82173c2e390a69843042c08182a4983b0b0c12146e383b61b8a602c4c91b2d2ffe368830497cb13245b64bdd97ca35b2194cae706512ee62ac91e8975f155c198917897430f0c5cac4c91dd120ee8be883a97230b6c94783688ec317e464091d3180e0b143b04b8b89661a925bdc33725312dce2588dd496db076c7ee4aad8baa2ab25b4c4ed215d2d9636c859296c308cc7ec490b866a242a5a8c0f71fd92d3e7fb8dfd04e640425a5c4b907f20eb4208453589e6161c29a4b47a1260a5a5a0c4bd08992ce6043922a966712cc42c432386460c9416188188dbb1b741824b238bd62c662ea925e962b1a9c1284b0f842a1ab2585c73d215d1ab62ed86ad0c421c3436592a90a212c1e2588d2c9603074426a4af1a2020c5256fc1a10af12b7621483fd06c2114a56cc4f70eca1f6c3f1805919512b5e29e8f3495a305a40b781cd093d01ce20b80729593024c1398206921b00c401a8b7107710f1e25a890c81531bc432d83c7015201f233bc0d10ced07a620a8c3a816b02d40f44ac5866a4a620e0c0df038205aa391c4e30e4612420cbc03504ca09ac1608196952f085454b82f4958717647064ac188fa2cd255cc5050ec92ac65588ab919c209247964ab9849a091c66e4ab19e3e336c1258f1c82bf011c06181771582057a555cf330a212a9639d912b233a1442550cfeb1f4609246b94a9d8b2e02fa54bd1550a2516a62558b7909c216a46644a678b861744191490b85b60dd2414c38710491e0e8708f368ecb0ff42bc475d897e02741d984108ca30b1c56243c9a4e2130487e9274862b0cdc1bc42a383961e0a039c383187101be1998611029d005629483d480232a74008875d1af900463288073153a00540378c7d00ce004456f8add234a362c04482a31b12104c1c3824d1b221d946bd8d831b2631ec8d4876106260c3418a82a70a5214e46c28d750ba606ec8f091df07920f741ed8d8d1b0e184490c42a380e6004405f802f0546364240cd133047d1f765e780d9073215ca3edc4f70a490a461c682908d6306cc62e4651858620a46c2416395ae058a1e5c2410a82491a1b9c2e71d7214020ffc0c700f907f6156881880df1f6c6c8801100de360490a8a97154235f2037d143237a390c6c4806f0022361c1c083d903fe362c04880bf1b0607f43ee8d79019635ec0998d75035e11741b9841b1b260b141238d7c86e738741e341ff9c8636246c383d903fa1f746bc80cb0112104c6c181331aea06bc22e92e0802336440088d7d03fe31f48de8d7b048e2aaa0ffc0111afa36441258aaa8233080c1364015819603246bc87dd18f9004600a8d750d62004200ac119002a004208cc0bd047a00848678010802b00546c8853d0a86364c6c4841b05ee1f746bc86511b0a299c0658aaa802b02f4587823e802302f463e8d91002231ec55840119b2214f46c980111aea073c0e88aa51b0900466c8853d1b26150c6c4841b18fa04640088d8f03a6071c00a41199b2202f411e81f51af6360c08c85570665046663e8d83049a36041b98367002b07fc6bc40119b12118c6c9852903560bdc08c86870dee0f2c1e6807b0022005470f82b3055a242c6c243cb88c60f2a0ffcd9118fa02f40ff82f70ec22ac66bd824d1557168c6c041ff9b2231f40638d8515be2b745558d7b049a36046c1859f1b26299c6c4854303fd299e0d582b30836299c2318d8f039a35dc60e80851c3d299e70e8a67010e00446bf83cd0a523a62555cd9118fa031c05e81f5237231ec6c485290a7a364c20d8af11826361a552c6311b1d2a6e0e781229217242c6bf43a78dae0e9a328c2c30fba35e40d792152286433c54d8d870042363c1c0823f08c614a4328811890530b146c980bd0c6220a2550d1bd1af6091c54ecd810b463642151c54301b10a8656990de83fb0a7c15082a3054e35fc6be81fd1b25261e70490ce92170af41878d82905313546c747dd828a360a3aec24704961d746bd47db9b1a052c6c147658b3a36423aed1bd18f91ac60998d828d1725f46028fa68b7b113c5a48bdc899b36dc717431193e20a161a089a4823b27cc1a089a6822b242c47b4075818e077a038c4bb24ed00960128071022a2aac08e814900e904760128ab9022b01c408a814502964ac45d5411580e22e749588147185501c616d807105ee168c97340718f7201c40128075a5622b32038c0710b7216d431485a30b42390c2a3916925d101c60128071156201d49588bea80eb052c5ec407180ea045403882db004a4624090811c822b01d409a8133256230aa03ac26f022a01d4142831102962d2c57f814102962c7a188c14b15dd0a1603a811505b609bc95885b50b7a20a4188813f064901d603a8115004a16d42de82db04de46245528ac3153a0c940d78aff1542050c566845d02321a1c37b85a30b421d943ee8ad880eb045401286270b6a16f431485dd0bc20b6c137828506660ca42668aa5153a2bfc5508e3502862b3403a8a9f09ba2b42266c5b50b72168c2d085490927433c01180d886232bf45ae8aff16590a1601285b50b7a0b6c137832523122bbc5a58aff24f62c7a08ac5a3004a45a456a403f819e387a012c5a3050a031c59e82db0bba0ccc01f8311061e0bdc5808115004a1d949448659230e09242f08b4107fe1a2c58a8b73031a015a142cb3d05b6)) (q (ReplayFast.packedGroup 6 0x39ae19b8e6a94cf299c40c52f5824a0c7a979c15124f605521b0c429096e0d825c8c33517214bc62598064a5df000c11352ed8bc242947854eb59d6a1e3a974c39f23c94b8e25e92e1089e11341d58d7aa5c312f421590a51af60ecc22a52c389aa073425252bf83b622428cfc4bf0b9a30842274e8f9d1e0b248cf85649acf17942558d66a56f074c05f483b895620ea5abc4b516ad03be0b380ee9b032cc4524443d884203dc6c0843c9aa713046a9529b82f628124ddc61b223505ee0bd929b133a26ec91592b6a573131c73152b78c121dd4399876b215a1db44ff92491bc223e456289fd2553335c5d9833d2533075c8df5289866a2ea20bdd29b02f626ea7f9c5c90f0d05ee19b84bf0bc22ea44ff8a0309de15f42f2817a9acf131c82a49bb94be4a6c4dd85eb13fe3fcc6b3833d2531359e8df8d669fe727e40eb8ff324e713244fd49bba53626fc4dc92730c1212c43b69289067a378447591bf03ae17944dc8ff3099226ea94dd23325332cc44fd528f814213040d25289966226ea8f7c4c723dd2bde15e8af6a4674b744f44af3a4662bca942c20304d549de2eb8f0e82f705ec4a95275866a1e1a937c4b3163120ee23b883aa4bf0cec3164fc7873e03c47e346718ce20a5a925d0a5089d49262598890a48f424c14c52458412356289fcd2122a208240788d58a1ff0e7c65388229acf267447c8d6712a535665fe8d59222d426e89f895e8c0f0ce43034f2d8b9a17447964ff583963fd2355c2130e020b3c3a186ab2135002e00590fea1c3002c870442f801610ba7fbc00b1fed30ee0058c3a9af7002c6bd4c2180163082613c00b184d2b7e0058ade921b002c48642a580160a92578c00b15e12a760058a9ca34b002c8d24029801600a2328c00b0ca13c2e0058f0a96bf002c5af415b8016056a5ddc00b17752c0e0058b029933002c64c4ca9801632a25b8c00b16e1464600591908d67002c3594c2580163092338c00b0ce12a660058a98953f002c54f51018016440205fc00b017d00de0058036a14b002c852483b898a20ea919c6690aa13a167428e2a95b72b6c2514d53801602846a94ded866e443a62cc21509da0b846f68c58990f14346434c8f89fa323a8fcc4c123f12e9625b8ba48343002c0d0522b88ee27ea90dc3ab1681486600580a1222e0b5c2608d5397fa2eec0d34d0d9a1a14c46a9521787020e9290ac20919c947c67ce8d6b04923f828f4c0f71b7d2eb625b8bac9d5f092475750f7a36e05f46f94ed3a1ee3b4a8e6c477107539561708e54a2fb13b454b465388c63b02239c4730ca612d48be519da33a3de28e2c5f90c2d46e67bc8f5b233b14c47c15189a44217345c0517d88e64792689c24d1a253b4687b8ed0a2cf3dac3088f70987b0ec425e8c3ca2ab12fc22a513789f607d4291512588fa236a7accdfb02fa3d22772c62906f93a3e49782c89c473b947ac8e2315fe3a3a890c92f000909c61388dc6980f301c1dc4b5196a203dc6c04dad810602246d64fcd810a3f321d3c3a70cfd43fe8528452a047117422d9022a1ef43dc231845b20d543de836845d20e1438630e85d3085f10c42178036a1b701a40368ebea1af111c86d4be187ce29ec2924b6f8bf60cbc5b78be11aaa22aa5f0c32f114a3bbc45188a10be60f0c5f088a921ae0e8c27687150e1a1bfc392851307ca092429b50d79146362c4508b771149096e0f882a904b5435628282630ae9431e331857481df10c407750a789da08542894ff78a0614146bd47878bc21e1a751c1b3037a3a8a7f6c2bf256d3f767ee81709fd7439c61c4fdda38a192a767cce124964442555c581059e084c55545c588b2116c76745498b8a173c2a44fa381423f7a799c3fd15e53cb615085509e3b3dcc2e68b9683d70ba40f546378bda131c31b46dd8dba0d72775d0d71c9539c62eb8e709d7307348bf4e6585160a4c29284070af139562f58aca990717546414e359efa402c1238fba9c5f13cc8574b4788162d1a70ec08b052d382616383508f931f241ae4def847e3a6415b82969b230cd43548d909bab00cc011810c9b6f17945654da394ce0b0c1f64d97927e21ec07b899e9b2712cc44f4d9196d60a5a6c7d0ad18910c8e2e783229b1b4b7c87f8168990308546404d8b89624afa6c4c0c501b5361e43b81db12d52f765ee87ac9b0b257c44e8d8381ee283a2b8c0cf0df10abe2b885d285570abc1558fa49b03435c1794b9382b22e4a6bfc0e7153535f621384cb08cd35ee0808109006d14d62f6853496e711c45b94d79896239926bbc5ef1bdd35d625b92b89ae70fe49614d2d849a4a6a03ac1af00e931f62e68c7c830712d40c14ce18826485a611c5b91845337630d8cc0999312f48924227a32a089a63ac0c12489067e16d819e98cf11648b34b8d82ea43da5aac32b2399070625b8b54830b06140e0480d8106368a325c1c9226d02e630d81c50c3a0b1c325859d01721944633808d171a43344068c749953052492445b38bb216ca640c57d218d1d062be874096eb17e45ba40af896a02ba63ec42f24dd0d3e312834e98bb15fc86a47718b021dc21b4c33506d1140625d923285cf0b9c2804c45871a0e5c2294c3f844208940fb9296932b17542ed8994987701748904c39836a4a12619c1e506f530be03481bb249d309e0e58c24967f0b042b78b3e87db) (q (ReplayFast.packedGroup 6 0x233c51888bb08fa12c42f586050eda1c448518209104528c617085eb0fe211b4565930d19c9233e0f989091462257c467860115f24a6a467c5eb0c0a1db48959323119d28c64af8a590bd618143b68975a2564c8a411c823118510fe2d6843e921307cc2f589090c0a1db43bb912b0dca44fc4af44e988fa13a2411c421104647924b3d03307620bc44b2c21d001524260f98a4d067207cc2f584770c0602844848a4308422d6a484c477020e35f490a895e9047208c1cf84eb0a4922be8b48d088f5f18143b687510e7613662778e8926821f5a17dc4f30b0e42ba0f9c1f305f612044ba42fb83e61364851820908da3c7452f41f392ca242426c85eb05f618143ba87330eda1c4430081f326161214199905b0aa622bc3d7846b1f76259c119887903b613a24b3c233130922be1cf83d1209622bc8f28956915f25fc4b983c313091ebe7be8553185a177c29285cd0b8246047dd85a3048e402a0f9c5eb0c0a1dac366876d22561a5430082e12146454490982090092341c242833303e60e7c1e8904b115e1ebc1199324915f17ac80f8fbb067a18fc12190d31e891ebe2f586050eda1c443d7920b23ca08cc46047af8bd618143ba8733086f0c041c2c8b311720f0c45741f3985a45442ef85090a4a10dc82085cd09d61704411918101a60e147dd83a903e61ba431d81810f5d25963e584d892c712c446d44378a4a410427584371045242648484d905f61804013896312ae17ac30287750e661db434a89651ada13144ac4965876212f42148bad01e205fe6b68b9302fd258e2f586050ed642b4778887292131364452c5eb0c0a1db4895915101e24d3485148a38962255226cc2fb09b2228650a85eb0c0a1dac436d0ad1de1136617d84d910d921be259886e90db15f45914811873e2eb23f8d2cd05e24b847b9432189de143a17dc32114661fc44088d8b0bd6180c3b5871b0ee61c943b6871105f6259c4b18965121243c217dc5eb0c061dac38d87730e4a1db48958d210412341c17d9029146228ec9a58a4085f7228445288a305f622aa408c7f10bd628cc30187730e4a20444b38963076239449a5896c902317ac519860326921db23f8c5eb1466180c3b68811147e258c4b587f112c920462f5881110da25ac2598ac0902317ac51984bd1966187c87f88a9102228d2659c5eb146612f487f8a490992415251fcd8b147e17546774a3f947e34544544ac18afa2c62484c39f05f639444b643218f960c8226fc33912110c862f58321203a180c3b6933d09bd24260508cb289bf17ac301876d2256242451f896b1582348426f82091af924262f586030eda1d44895857d1d6e2b04484533d8e2203c45a689650f3e259a190ca33267a17ac30187750e66041c1d89033175a0824672896912ce1314190533d820e4cf46c0c3111b014cf625f85eb0afa43fc7448b35073e12ac99e5353843614929a7cf3712094c8e10a8d209717182492885d517162e649a79322a6a313bc8cd93411cf54d3e277857d042a466a9a5c4f326954d361049032a69708cc1e18536a69344ac690930d22a1040e085810316bd4d1e1259004a68b0094316533189662e6246bc2150426235a693c5d511e21abc9919331236a2e2a484ca3f1212349c4b2534387b6350275bc57d1d6d45ce4a289cb236a23b217dc4210bd60bea75bd17309de3adc9a0c209073e15aa17dc4f300360f0c29b82fb07a52e2e5c58868a67f15fc6ef533d975a25a2986c20901e240ca90cc0d9072e11326bec339243124362f78d7c805b00b448650d78722435a6b9c4b91ae50d3e311834e9b5b13e49864d7f810a36b218cc3191afd33262158cc8a3cf4cf48f345898c4a0a742c4829aa67b007c3cd86250c4618740278051243d32ce2588cb296b712c45ad533b8bae1a92391c4ab0e452b062588ac082bb06dc0ae4bc3866a2f0a3b0c5550ec12b261658ac8921b00844864add89722b72843d2d7210d16f655d85bc922f20c448b5339a36a239a2b5c6070ad63a4287fc6090eda44ac39d84ef21fe39ea68cc47d1a314ba638892e89e5b170c7965337a0de353c1ed9068a66b12ac25988c4a66712c44e5533189662152997c4b109562822996c1d317f54c860aa932115354cae23e8477138d4ca60788bac9baf11f46eb532788fa2512992c4b1096622e271bc0f71c6d4c8e25988869a6734cc4e54d1b9396252c68d8886a643055c06e8154a63f34844d24a7f898e29fa98ec47d13094c6e23e89cca59f450c29350fd8bbe43f247ac4b109662202478d2cf11e215f447a52cf8afe16044f250b988424b3a716c4b501ee38b21b0c3611761407e85c901ea633102c229814316812be61a0848115f14c5e36086cd21e54c564d7888125fa271a0bdc60102f54c4e0f280bea62304f40a18376a61f0ec4293530d875a14828e9c05900ba06a264ccc9903510e3627a91d3071a3d7a985c4b1096621c21dbc3af076d4c261d88520a48715a42619242876f13d41db92ec96a32d4421d4b479472149c5a18b46a60f2d7c2904ee3847e44d47714b51884610845a88988a60b0cac1a48121063d2d462d8842308422d4445e4e09839638225b8c527075a2dc2981c1c5017d4c068de8152a5ff3d5c328890aa5fb13246b64347868e02fa97dca55076230f429084fb1af54be619a8409228d4bde542879f14f1) (ReplayFast.packedGroup 6 0x1dbc3b6873b0a1201943eb895f236a2192764d2231d9245d284ec4b3213943fe25584b310bd4276255888496cf39fc35748e791ce0cd45b3861b0f0e1dbc3b6912b213a4c8c30090ff0332359a87fc9c91a2a221284ec33516ce186c3c389591bae359a5b3c8130b7616e43e248e78ede1db42eb850911ce1abc5b392f109fd2d9e3b7876d0e763b1c98584290f8a2d9c56e48e78b0242744739105214542762c0909d11a5245e300891b122e359a87bc4290f8b48845c085850f89427688290a311a91f260ed87c8a05b132445e4d8f8746360a5f9cbf31b1e1ce280fc3eb22e93f1e119899699072e644678fc71905407607b82f50a1a20aa787c4fd1e15233e2ea88cf0b4e3c3a805c8dd0e0226327f8c0bd057e339a6a9c0f7190519c68c886709a4f13b46934a33876228ca63fc3391aa52be62f08c7e8a07140c57c4fcd8856486a6c6c79b1b19143e2eb850e99333fc464c4e6589ee399221ec4b5087931662ed8c58836b06d47e64c058bde30120afc1ad02bd0f2695683c89fff0f6c6264fef842a1f5c5074c15959a30541268bc8947f19a451f4fd3a28604fc22a4aa59fa6145c5f9931d0ede1db48da8aa50872247a7e9c213042a44927d1c601104e46d448b431583ce0c527b2c2010ae93d16046809109453c76010824086030ce41804ec98b0a40b275bcd7b175931a611a8cb119f91bce19b832b0de5040e2e6810318d10c8e2e685c7064516f621484b70b79042e25f801f0216487a735c4bf1cd52f860708be08b7b16f457b4e939efa34f4126900a9d134b7c57b4e41869a40d48258e3f94c248cc1e1811c9c6718ac14e415382ae054c0e181229b533a641e04d8b8b3a10045c44d8388fe02c21b5c36b1ee9356e2d28d339fde0b72687c59d0fe532c611a8cb11a1d2bce27e8af28a0f07ec2834019870e006467045eb8bd62e62693c5f504663d9438045eb8bd62c6268dc2d7057e2e962068298916b2e9445984271169344e1098b56974b108c21088bc83e72e940f94b6187862d82677c14902962b2a676c4c11f451e8e2f785ed150900466d4929500210e4e1c987a296cf13ac5b34ce7953a15d2667c02f07722fda5d1d2c70b9a2e8a2f5c5e70bd64c6a659c4b113d532ae2eb92a2991f130c2c2918898ff12f45d44b93979e036401a8b929647323c63f8b2295a740c45698384991f41946a283dd20cd31fe1ef83d91a8d30b621784a097ff187488c41978a06065c57c4b938a062d4a5c5c5f10c6a2ffc3c84a61a30627b24e9c9d3090229825adc9eb0682267a5abc5d719cd2d4e93285729647352c1ed906a962f35cc25c8fff006d2c3e97a837a95f30fec2bc4723884e1c8a57bc4d509412b4e1d1902e856f0adc8d74a818b4a0b1c54092eb017d1fce3f98b16959743dc7344ac19b7a32741ed8da900222b040bb8e32958338fc1ed8e40951300cc1dc4a4d87462a22521c59524222bdc1cd4a3f8b2a323a51dc4fb0a4928d686f8b16921324248f9493b92763a4c1ba4a3396824b348524a31897a10423d7ccab0f5d26c61cd90850ab526be2ba857701220682427c9af109e34041258f70935f3ebc6898f6092cb017c1dc49099c624bfa47ac3db1fb114fe1ea853f21bd23a67ad8dd104ea3e9243ec3df07ba40f241dd0371d920bf47de482da6420dda408caed04963f3c1ed8fd48a7f14fc56947f38fe6356a3d7c7af208115562aa91788f5f34f41ed904a89d3175c1d184210a1d0c9e6788c7f19d90c0630e84bb228d07ce81992cd076212f41938fdf00b2002c17880a28233445c30382b5023105fe30f85691cba0fac92a401b803607cc4d4401b83e6427400d81f302fe0c043e588f4860307cc1d8830107a6082425984ab10d222149948efe87a74b348198b97020204245af43018762041c5d684ab134505fe0f9909d02fe006c0f986090eda494469384ab060212c48b94301820e269439d93391cf620444a4417f803607cc84e861f17160c040bf86090eee1b943b6912b0c3e041c2f28d590f5e082498f894a860318243b687510e76187c47a9351266505fe304876d0ea21cec30f89b5096613bc8cd8e7b268221f200dc17f060207cc9958b99003615fc0f988e680374cac30487750e6620b43e5801b128a21a4176c1db09d1006e3e5801b138e3454441401b8f964cac30487750e661dac38d876d0e22180441d8b5716a610848f280f1073e3944199888900360bb4242887f1efa0f0c980810f07a520ee9959314905b25044d789b11a2a108426f887c860305fc0f983011a664c9c3bfc57d161d0c060bf81f30baa18243b6877722561abc372857d11e226d44a58d1b1396137c41685b101e24914177417f83e642740f986090eea1ccc4848b990afe18040bf88e9004e0c0442a417f83e618243ba87330eda1a5496683b1097a0bc43f88a3114661dfc0788101021205fc5af89471fa62e5a3bfc9650efd05fe2f492cd097a03c40808109088a2d7c5cb8209199e21a40ed817f10762522519c1f3133528c61d884bd020e3a441938bad22c924260f9890908ee2ab42be89d4921307cc5cc857d11e226d44ea86090eea1ccc48492fd110d24260508107067209740eb8b829047219407b892083e707cc411895f0bd618143b6912b269d233e30292512675208e2f581f312be0b8456588cf1462360c0f9890912be)))) (q (q (ReplayFast.packedGroup 6 0x12735c4ed0a6d39563b6876b24ae42b4764453b8a760f5265ed0271973408c76184591d7d32c665e8e551cd6091c658845d197139ae67e845d196d395611a824d04963f9a6facfd5048e3e4265ecdf508ba3a9c7578cbc8b8b17147694d239a463ff41ed8ff89c970d3400283eb05fe38fc3364e41857a18fc14b4a89803e2a223a5c74b08a138de85284509beb32c47b74c8d9bee32341ed8df49c3b019c0368d389c27107420d904c9bc33edc20c8fbc9bbf15bc2cd42a980d60aa2354cb6b0d520a626eec5a322d92ce626488be855307c41548b3886df00441b783d91b793466315829308210ebe22683af1af5344e263902c99af28e401b821d16e113ee27d9352957f173455f90a4999f187425c8cc097672ecc88a8e4a97bf13245ef4ccb896a38da647c3fd1d75320e2c3857f20f131e625c83fd25810e362fe8e510aa6341c1c6806123f52f7e2f78e5d238e2f7a632c4290c3a17847528f389883308c1e88520982b2dcc3ca4c038982400a5fdc5d11d112fc62ec85db13052fae21390be979b0e7c3f141e38b02078a5e1c215042623625dac339202916b65da85ad24ed2e8610a88e292c7084c10a8962970f085410988de94cf17ec2ee8a67063d2d761d18aa4968b0fec7484af18b022bc259ec33703ce2d12595ceb51aed2bc610b8b56957710842f985b2954b11ec2f68ba0947f13248944917896e245a4d0cb8124421d9490781cd02b5245e2148af681df047c07747e189561f823f5c3fd0fc62d4c01080a283c7085c2eb81e28d1328fc908462f8c363c3a085c09b021516d600e8cce80c7027c08483b300c515ee25e850307560fec14484108a0333a44af4315811e38720bdc1c102f60ce426080710036186c3008509062a4b9c316431581420ce4260859d0b46156c86a857b222e2cac31e8225020a487a0bdc17b00e20d3430085090666088481c8f81042604520bdc5090c020704038801b0c3616742ad89b124220af4200817b0bc23cb475e417b8b3a01c400d85090c02156c27e92210a1205ec3b7876d0e220c546f08bc2880f098c303426184c245b21b3c14902862ff218ace95236a43ba0f1c6a51db62d5a0b0c33704ba498c07f8bca80eb45ec1bb40718382079c03a807103820cdc3c390c5000a041c7358407045901d60e08337098201c408381a31fea39ac55d840b08a501c60e081e7038201c405084c124c60b6c8df8b1d22d901c60e08075218601c203ac1e7038101c603a833d00e216148b84071838216d403a833709823fd40388b450a1208847d190cf02c2307c01a8e8f0c5a078c1b38b3c83c70df40a18c1482c30cdc26081610c5e0df40a1884e80eb070419b81e30b6a02f41348071062a01d42d081c10982058428482210c5e1a2401a82c922ca18b42d18c79180631945e6856702cb08544af41618b7e2fc203ac1c1066e0ddc0d5835702e6121c0ee850102ca297c094813f26222e1c5ae8bab159a058490e80748b6b070419b84c103c601c45a2850904421fac578915d17f60d5416382c3219e3e8c0bd89a1154a16d42a883bb0bca1dbc3b687730e761bfc1f083a3122e3fbc72c895e954b18b4801840505292686110860103ba12145f54071838243140f183370c02142455289a103ba3104772837717f6447c0384c4183ba0cdc1108c83062a18fc6208501027e4c445f54aa5954a11f48c54c8386ce1b4c2ad85a498831fac57849a18bca180c3b6873b13421f5c4af91b51209268610a89a121de17aa552c5e518822a925a2c1052279078e0e090c3258e0cdc6418ccb1fe20d540f18b45191e0df25a2cccb0382430c9638ff106aa072c19b84c11fea2ea43008509027e2d147d1822117d631bc2ce867d1361332e0e090c319060c54647c5a1080a15ca641c1c121864b1c2608c831fe20d540f181cb24c5320e0e090c3258e130419b8ba9062a443464181e32201320e284822103820cdc12e8377027e4c447d18beb97922fac1248acc98133ffc62b4bc391f6363c47f4b67806a30224d0c58111a9266e2c08d1291cf45046478c42914f0e7c28947c99bba14c470946b5a0de14c47e4425b8d6a096a0e0c8e703822f0c45388e70bca1dbc3b58775215a1ccc4cd89a116ce12cc3e481db0c6213925b3c8451cc62cc426388bc93371dbc3b685e511ce175c7628b671336395485182e101e2142c3b1841f127a11b46b389ee97871794302876b215a25445e188330f91229e0e08c8311ce179430287770dca229c6659113166222f468c8d669907255c23b8c8299972d6c68a8844914f1dbc3b6912b11ce229c66584c71a2a21147314ccb96b64ae2641c5e511ce18144a8876b215a26843ba873317861f243188d6c978721144348cd710e90706473801b07fa2f0c21492d503812f0e473801b0c020ff49088d731072121406c83331c8128f61e184791219229e51e89b32052229a21ec2e108792d9e25e8c82965712e41fe88130b7616e424f8b092442073454e48e78ede1db439d91050fae08242be8ddf066a239c3a885d7033e0da412a8b2b07d610345b387870b9200148c8931923e52d9e3b7876d16ce0cd42f2861d0c5a16ec24f92c1098600c45e181d7258a297c665510591ce257c3b7876d22564c8c4d44ddf91ce44143b7876d0bae4464482857d1bbd44663b7876d0bae16046ef510591ce) (q (ReplayFast.packedGroup 6 0xe947db837f21bd0fbe2d08fa8869f16747e042a9a4f23eda148c1af04ff04d4758423b87be0f747da8fbf05223eda022c78b008a09bc1398f5b167e3e920d3d13720c103be077848b0476228c1708cb3069e1a2a077c3ef265e069c0778d48834f4b1401382a90ffa08ec8da88a281df4b14077802704fe069c203427f81de4b1401383fd2422156a0d3c23b0ffa179472c82a881df155c2ac80ef0476122c65988a308620aa42768701034e2aaa07fc2cf0422187c3b687770d7244ac07f827e89174cbc9628337047609bc245851717fe0884077832b177903be11d826f12c612c4077448b891601c4962932f0c3a0cdc82e82a88a2f4b14997861d095243f2274d14b0e01135e30e8dec891712a49628337265e18743db87fc886312c450644078962283a1f7c4b1133d0e768c98374855312c4505429b805e437211dc2a90ffa0a6c1ce92c501420ce425483ef0476082488b8025178e187c203423b8c3e13fc11d90ee87df187c20392c5067212a430e83ef0c3e13fc6eb423b8c1242d411d44079f6243ba1f7c209268a445a11dc61f0a2e2f3411d439d89620e721e7c42f24a600da1dac61120410eb60b38431241d0e7696280df14150d3e1a08cb28553177496284a905520d3c5e2861d265d0d3e9628bff1d29027604e83b508210aa69628339053712c447d42818952187c921863284b72b6427b876504c62e6c1da842e83c3187c27441a78e861b2c07fcfa705ea0b9437291ab09621be205cce49195e092472b40a588e247d200cc06d01120062001c5c7158e000c29185210816433c200800525de46a42b240038c46187430d80df04de029441e800304360a0428f82891506424c20886a307d643b48de866d23ba162c1ce852d079e192420d80470daa3622001c61b014a20f431285c70a4a450c205829d0802000a052c5c70c4a029414d840b0a49029631280ff0a3e187406f826f24e2069c20291bd219a00142c5839d09ae16dc32280b9125e0e0c0f480a509161c2c2b3825a834f037c1379271080a46f4002839d09ae14b41f785b70b3a06b40658649125e159c20b82a9091503fe2d1829881bf177c19c80a101fe2ff494780df034e432460185c7069e0b4405e852104da37720d3c1a709ee2b1c527890f080e00da0d3c3ad168903fe8ea80270ab2248c0d380ff19ad069e26083390bbe02448af8a450c5903fe491802703c22ecc05084c1067203fc0d381670d5233b420080050f6d248e05084c10672177c01983ad09f22d2c29291bd124618b25d9cbb317e315640134bcb81420da25d9cbb305b645b25d9d1d512de0b047ab4b7f86722ea2593c2e106092aa62148c788e53187425c91468d870cd457c443f8e2e10fa35ec4c509561b0c61a872903ae1af24dfc1d717650d261a483469273223407b89d091cb32c442745c58b8a3b4235fc4c9199a35da328cb7f23c9134e01d80c109a515461c184d383d20b568c68096858f3b843088edc858b175c5f8429588860ee2113c487099d07f67c1901104ee37f20f8d1d3043d05b60b68999042a23920b6c999127100be0118033005e00d430d861d0002433c0b6848b00d6089c00285b700060d345418bcb011214b41ab84d7164e0a540f88b67228a09bc0fe82c71532194455486452376480420a86be83fb09bc26b86490b4a07f428f86b70b1601ce0ca8072844f122c312861d0b8e16fc30d83eb21da19b420282d50b46167411386490aa20bfc298811d0c620de4866864482db187460f823d05fe02f4162864909a605b21d3c9bf0fde0e9c639d2fb137121362f88305240a44723b0c84d24f21d82631c71122563bb4603c4b520392fce2c3857d17e514ae2fe84f51b5a14ac29083b51ebe47ec6034c478cd2318a2a3c5fd09ea39442a992790a8d25e62eb85db12f12fde67c8f6f07ba3dc2579c4830cd52b2e17d895e94570f0c3f0490f843a086c01b48d7988e1692467d1b7159639a46f9804314561f3a3f0d02518e635823e3ccb920411d768de91430a49181e0368089082647821b9c8d712d6084448742a5a0263f141258d4a84af155c521410b83b6243a077c91d0422260a047c10b01de17f4047423b89fe426a0fcc50d210103be038801a811f042c2f0808f0c3a10a45bd90d116c6006c077875d1e1503be04790d102162dec00d842916c6173c1528c2101dd023e294808f0b9a13ac0fc919f184208b41cf810b08da344473d81650a2507e625f8bf722a60e7c19c87c7047649da047c4bf0a1214a40fc82570eba1f840478bf7073e38f430383728fc32d8c2f08f0b02f51d761d58ebc84af2d8c86782d50b3a168c12b84011d79095e002912125de0284110825683f310ac2e885c9021612fc2f085090a520a848b2875d03f242945fb839f088e38f46be83738f8e233c11dcfb10fc107e62f0817b06e608ec2ce81f88217042c0bd462f8bfa1a22085c4fd258e1654908839b24420fec085867d15e617845b1862e821713f430d90d50672042c9764af38b862bca669cd3b1a7e12346694a91952208cc4f047f381b21fca132c265004e0882132c2210ab207dc1328c4725b238622bdc47719a90ffe2a98a42878b086c25e857b1af6259a1d3c4210bda12c4264846f1aee2cac87a878f0f221e54388871f0e661e7c23384e300960ffc1e283a68b3f167c9454e89869a) (ReplayFast.packedGroup 6 0x5d40518ef504de073405f82bb024e3ea2049c1b1008a3ee404487030d32024a0cdc1b101ba393c0be809389a60fba020c0731f6606c40228fb90112037472782b300823ed41228dd10086030c049819b0447019c148409380823ed40af8fbb0126088c6844093848a374406e8e4f018601047da80731f660acc2c281b1008a3ee404492791f6e01b493f91f7237a024c3e74291a2ae07fa122c041033b102c7da404180e63ecc15981b102be3eec0228fb9011203747278439008234240ce80090df20dc20e9c0451f720e0c06e8e4f00960e9437486ed0dce19041f880fb090e05cc0ba8c891de906760228fb90112057c7dd80731f6606c415980411a12037472791691ba2030c953927e8083019c1ef80c722ae0102039c15f1f7601147dc80dd1c9e06747da804b08720e0c0398d0907be4abc020407381ba393c0af8fbb033a3ed421c8fbd00e63f041228a991ba2023437c80d11de901ce06e8e4f033a3ed40258fbd03a630947d281d7055a01cc54f808d01163bd40b884cd1ba21e643c24073808a3ee47d285671f6a3ea48de8f5b181e01cc35b419d8336057c7dd819d04470f74154419d81ba393c2058dd102fa16da0afc19d1f7a01147dc815f1f6e104c036808901ba393c111914d05223efc2d1859d1f523f0406582a724fe47dc3de8371a2d23742111cfbd008a3ee40af8fb7070e104c23680dd1c9e10242058dd1018605f43de86650cc219e48e186e707e6088c09a8eb10aa237942308633105e1fd2111c04517b22f6c7df85a30b3a18b41e0881d00c2147c1438222833b3ef406e8e4f033a0dc4684803d018e01f432d91f7081614b21b8d143033b067419fc0c3018e22bc6e8419d808a3ee40af8fb708260e1c7da819d0d3619fc32d80dd1c9e012c036808900fa3424148927f053e04d475880cf02260dc404580bf256e07347d98ef5067e2cba1b8c0dd1c9e3ed402580451f72057c7db8413070e067432d807d1a1204d47588dd1082205f42a884c10f5218ca0ced229008a3ee411383f082bf03740af418fa586133a0afd0df07aa133c25c8c4522c21212022c669080a37440c78f2f01ba393c0be84011f6a012c022815f1a1245340aa40138ade004a0c7c18f080201140a3819d0cd245320cec0dd008a1004727819d1dea05e40a38d091f6a012c0aa419d8106011406e8e4f02623ac406792b31f7a06f45dd829f0cd23edc6f08463183203040ce42598742118c34386f7151d01160c780451e5e0dc47de825904563bd212cc0451e5e096433c858a808b3eec06e8e4f0c92342406080451dea05e433b8516808b19241f5804525663ef2324c6690a2e3edc7dd812d1d62117406e8e4f07020f6432491c11f7e106c1a7466d825a3ac2324c43900863f5c3784645a2de439c633437189ba3eea022cd0901823ee47dd8d0901ba393c01e8bd917b6101420184011ba23ed41ef807d02aa196c0b9817d02f247dc7978ef5106a0dc484b8fa91f6601143188fc08127024c4748f5b04ee3ea415a826f080242622dbc5b7033518ce03480dd1c9e010c04b878502ba0a7c95b8fb28b6f0374727804302a9154606e8e4f02fa010c75880cf0aa216dc33c80fb0f7a198423786e714e233847218fb68b6f037472786650f79154606e8e4f04ff3794953867e82bf0fac20084050aa23ed46e8866523ee020c06191c302be3bd433485b682bf0374727846d01a2057c3be8c3904fd16de11585b68b97379475845b79f6e01b406e8e4f1f7a37840d9843124fe172c14f8eb1039246922c5c0dd1c9e05d40688fbb0f1a145a2a8c0dd1c9e1014296c7bd1ba1096606e8e4f0d1a096228bc4011f69134e0658ae088b7033c1d0443188b2118c13f8fba833b051c6844041808207fa0bbc1770aa1066e8a18d08830b3f041538fa882ab31d40608756821b0f2494540dd821a037409e8f2e81bb061408681411a12031c06e8fb5008205546ea812b1d6206bc86f8fb7229a01f44fd865908c6046c3738fbd09aa133c0e684871dea499c67081771f72063e2028dd0830b06140868bdb02823424063818f033606743db418f81ba3ed408681411a1201040b981851ba2025c332865d18ea3efc8a68557179e47fa0c2c10d02aa121209cc2e1262e4542086c10d1f7a3eec06e8fb5027213747974139827204946848eb107be116c4fd40dd80be49e47db80dd1f76063c7de84590309063e06e810d89aa02cc0e892f281bb03740aa84310909037693c8fb708023ee41c3840b1ba210240aa81411a12037402f8bd917b6145c7de862d021a05cc0c784d31de9145e0aa89650722100426784d5039a2c22218c5591f7d03760aa8a8901ba3ac493c8fb700be2f645ed84311f76121428b80e10a32185228bc60b1f7d10c622e818593f60f740c24407881637420c2d0cf1a11055620381551f6e49e45ec8bdb1682170c2e882a082ab101c7e68fbb02aa3ed45e9843082ab061479784071f76055426e8b011f79122e1ee848a82ab0614203914302a906162038fbb030a102c2008dd11f7204e40928d091d620f7422e848b8e0a31d20c2cfbb1f6a2f4c8668185024a3ef477a8eb108b63fac633440788923ed40a08d09086a04f47978407229a3efc86f83d50aa6168c5b383c08863437c7db83d913f6117422c8eb121d63ef2203c0c7008201f432d86d7242e))) (q (ReplayFast.packedGroup 6 0x13244e0929f07aa0e9c4e1836d09a61f521d3c587074d134e2c283a6891f26b44e280270666179400d887f1686290c2358009181a092c8de8d4089171fbc24589c5004e21fc68a8c7289170cc47ed861513f626e407785c108de2df4974852088b30b6c1b4819f22d236a2218c9fb080f11dc1fbc4c91d1907260e48b4287df120c3f843cd974a451a03ec3351eae28e4001807d228e2ad416d8335081a491a1d6c0ef0d490ea6908859509fa311a1d2c5dd21910e6627e85571ab50e5e3808bef05f50dc62148bad0fc62b740c6920e869f2f4c7888bac868b36b466b433f84120f4a18ec4bd12cd0be669286111a610aee3e48e26855b3d4c7a683db19e10aae8de92ce8553161c17d91c719350a4640187a684b3394c29142458afe2ab211dc9cd130a3cdc48f42239272253a106c28d0006451a105c11d14c228ac91941ff81b20f441cc852483d340447c1824d1a85074e6a783dd20dd07469a38d348393235c84241c39dae32b20d0c3b10ab506762f68c82833709248ce41959cba471c29a41879eea18c47bf418582da3e020afc31d1031056e2378ac2824f1274337411b982a3bc208bc4231ca9043621483ad21ee2d8c0d040fd81463f7a060c233001102ce65086b28153433c00f80511536054204dc09b053102566a1824b2021024e7b48d4280ff4a7c7b1407d80064be2039c5db0f05012e16783411f55012610988dc808b1ab42804041a4da40e2019c049235a418a004c0091e5e010402280328083010486f839707aa012c7da80491a1203741ef8fbf1f7608b40af40458082437c01180dd1c9e012468480091e5e2f645ed8045248231d40648dd11f5210343aa8aa3014501160228fb9082a012c7da83830cb21b9c26383f0809749e4020404980123cbc0a3914300123cbc3368fbb1f6a46f47ad80dd1c9e033c0348439008a3ee41c1804b011201241d480730c8e190410a80fc80e701147dc838301ba393c21c804b009208341d4404981ba393c0678069087201147dc83830096022437486ed0c76190410580fc808301240048f2f008201147dc8fb7070e0374727812d1a1204c401e8fbb09160f746e880a908161b5c8468fb480930024797804103863edc0248fbb08b213547de404980123cbc09880419f6e00247978eb10082012422e81471f7501260208eb11f6e01247de80091e5e037472781471f76191409340499f6e01147dc838708263ac403e83cd009219fc91483f309e6157467084870d0a01fc8fb91990a52002479781c70126056c7d2809500e61b4c7d980b31d723bd2059c3570b0a01147dc8bd7091e0d142fa82f90d41025606e8e4f019e05cc04a8ef5154e44e47d9409582e6002479780dd1c9e02340c38b031ba23ea402180c5012d024e7db80451f720e1c2098eb100fa0f34024867f24520fcc2c38fc080e700243bc8f2e809301147dc8fb71d620e1c209804101ba393c067806d0112045c1d08c39254a0bdc7de8ef51f6646f47ad804900e60fcc383864303de2c747d24073811a2a64022807280fb037472780cf008a3ee41c384130de21bd491490e507e6045c1d08c39254a0bdc7de8ef51f66023454c8073963a2072020c07d0082342475880451f723edc2098fbf01ba393c06780091e5e01147dc808917b22f6c20584090c5a01cc6e880c11832317c0dd8ef51f66062484b883480fb3ac47db80091e5e118c019404181ba393c75880cf008a3ee47db841300123cbc7da914d04b200ce0598fbc8013046c04a8009008a3ee406e8e4f021a00cc6e880c30f7a199433084c523861ac46f2806701263ac2019c11b012a010400481b3008a3ee406e8e4f00663edc19f860700fa470c0c2914c806700cc0ca407d812a037472780411f6a012c00481b3008a3ee419f860723be197403e410d832a01147dc80411f6a0e0c06e8e4f001210540ce8dd100663edc950819a80fb01f4888810d1a1100ce0228bd917b600ca0cec3830f7a46341f84033a1be0e5c019840d0c5a0644568419b812a01147dc8009082a06cc044806d067e49fa0cac0451f7201047da8383001203747278ef5091a2e34348819503d1061609a84310b95057e2ab848482373eec26e8008821b10c400440959f7e01ce2d1859d030901060eb80dd0082450c0a64041a286010477a8073090e192a039c00924f23edc264914300823bd403980451f720e1c8a18d091f7e031c0338009082a06cc044860724fe477c91483cd07ee161c1a740738392023403940419a12031c06e8e4f007a019c02080451f72002420a81b301122f6c2468b8d0d1e046c33388490d320a7c0ef8357059a3ea42d182dd021a09bc04a8dd0812704d46844073853e02fa020c0dd1c9e05f42034009808a3ee400484131f6e105c0398fc0801301047e0815f1f76002411d8d090126049e8a18fb4812701047e0815f1f7600241ec8fb700e714ec7df400980823f040398fb30362057c7dd8fbd008a3ee404480dd1c9e0024684803d018e07fc111865f05561a7c0ad819b039a374477a81750cee0672004c0411f8201cc7d9815f1f7a075c06e81270012024c155815b03a20542004c15f1f7603747278069001201b47588fb724f23ed421c81d2824f032c1f740939f7a01047e080731f6606c40228fb901120374727924f0e06193434c819b1ba2022c027809302e6) (q (ReplayFast.packedGroup 6 0x14f489a439788ee1824264876b0e363cec62182b3121a15449138377877a20920bfc5e50c0a1dac856876d0ea2160458c91b5072e0ddc255808f0fa625644ae810d085205fc4af4397a23246d4435437781de160430091b5104e2e621bad28d05390d9674f822484f7402481883591e85066e0cd809284ab13b44cd41e3963e2c84316419588aa015492540078662001a0c3c21123ad055e25e8ff3089d016e1dc805b0539054e1d1857a82a30544024898a82a3085432d4053853a014c61f41259fca40ac12581451add03768f390ce81530dd4060400781ba186400385590152262c2769123128e08cc4fd86170b8216fc8e2815304422374024900b072e160469387390e86257c37586bb215e16142ba82550cc609ec7b082cb07b20f048a18f5c815318642ac800701ba185c2e085bf0b86471489180a902a60884092815109da061c23a81570466234c43492910b0212cc5ab418790de266c46c41579ec20f544288bc282a3252c4ff8233078611d41ea8fd4824b0dd4315822915ae198c12082430aea00c405e895f2002065457b8ffa800f185c2df912302a618642ac822102a227fc06e9123000e4a44108815708ea249a003c6190ab205444ff812501ba001c8e29123030e0b84119815718620f7c7bb418793fe061c4ea41518c2e170c09283770c32156406e80070b7e471489181530442078c10a815111d623bc0c3c3c308ea0f547c8415182a223e20a9c335121647cc66081c51a360d520a8c21505c208cc0a88c3107aa21f2092c6170b7e448c30c91430ab200ac0a980a914f6112c0c389ff01ba17043db83650b4616741bd8c33024a13542de8cc5080215cc23489d517be2792234c83b04520654513436586ca4c820c3c0dd09da0e7c0038a96821f0cdc85940dd8c32156430b85c301ba0ddc0878007238a448c0c3826f044217042e181e3150a278c264821100e63dfc2bf84cf13422a521bbc4a9089a03ba0c3d1c52246269c0878469042a001c2a7878f19461b2438b85e30f3e03748e2923d1aee0cf44858221123e0ddc0c345e3a38a285a234c10f01ba001c8e28a85099211a482c84cf17a62c3497b4469950a11d44ff437797a6133a06ec10f0c32471406e855904420ddc49b8929122a085423a8f7c86ef043c06e86190ab208848e28007073e084473b89ff1efa11d454241fd87ba3de206ec3350c2e16fc8e291230bba0dd48a181fd06ee11a466790c9099e29fc53d863d01b911a61bb81fd2286448c544815286ef156430c41fd8c2e16fc93a40dd81ba3dfc1248d3e821f47144ae4007800e185c8e2810f06ee26143f281fd0c3216fc2ac897b132e0e8c0548879096a43c438a870d230a238c19a91f312161edc68d930286ef043c0548007238a283407b889a83fb001c07891c503fa19dc53741fda38a001c4c680f701522302087c61701e219ba003c61701e2170c49e800702e6043c33691c50c32448c0608ad70cc6307423582410c7e0dd4010803106f60cd43c089af1b0a161c0fe88fa800f043c30b80f10b86471430c912301520ddc56b8663183a090431f8375004200c41bd8007066a1e044d7844f10b622ec2c38b4e86ef03043364375983a18fc1ba4157a38a448c119800908d6090431f8021219e3a4a087c4350cda185c30c85c10b86471489180ef021e055c1198559108227ec4c583a306ee06544af846915ae431a234cfe11342133a1bbc98b09863fec655857d1702257a0abc0f7021e27ec23d866d0c32055c0548559117d055e8e2912302a308cc10a800908d63df2054d1230151043e087866d084218640a8855918b227fa0a8c43501de0542054c33703ce42cc054882c82a311c426491ca821f10d407784c908de1084336861701e2178c2e091c5224619fc2c2858712be043c3908469067a1c7c39884e303ae05440ab837718160cdc19a886b23d61332087c10f02a2075c5f382fd1f763a642ba467f899235dc87a8795021e1ccc5fa81508cdb03c430b85c3127a19b233bc6170cdf170c49e466d8c2e16fc8918ded1b2d199e4a580f7110d197e6638d6b08c6357232ec401174d0b262ad85951361042601782c881fb12f47e681f3076204245e980fc8cb7084449344ff8c3e13fa19fc481245505de0f980f1067e0bd2023c04702ed196672d87148c9b0b84883834123c6091c4264649878218445f4464788ea3832320c7d712bd18ee6d68b66805700c401592e3151118ce2768af08c0f15640e4425b81be096a2fac82b01e235f410492aa8b9713b4991821522b513a6167821309d116de19685648b172d9c06c457b81ee10fe10a82f5152e10fc364456f87fa063c5c045678e76085490444d989ee4c2212ecbbf23c9068e26081a304ba302c53243218bae0c821ccc5bb09b105562ca8398809717c4025403b8076055204dc33901350276260809c834f2b5c0d3429587220a522a8c5e90af514ee2358e4086471704191452d971e009a18ed2c719cd0b46966831c841b4b3497d41f18f36189431182d103e22c6c10682248a2f00ac54044f3828633ba190c57d064113662e48f2c89a7052c7e943238b720c8a247c57d09b1122e68a89f8874f27fc1d38559004e271443f876f1a2a1db43b589b92256495c85683d30412146c28f82ef05ea0d3c2d880f1137a3b240f943a793fe122c247876113f6) (ReplayFast.packedGroup 6 0x1447c090451cea025c82f8e43209e106405186650d3a029c82d8135028e3b2c7518f491eb2033c23180c306961f3c0ef8c19201e09bc1ab829f05b9029e32284dd1d9604b47a44097a19e008c05391bd22d2450c867801f0046014405580971cea41147c080ad20b6051c0b884c1039a44ec24d8410815b11b421c83d922aa25cc10a852713fd02ae73a90451bf605cc7ac8179028e04b40e38f0920b63b2c0b581d9090e415c86f904f07b211747674097a19e008c04b80a7a1be413a04bd0cf00a239d48a190450072007c00e802122d237ec1c080a71e92030c04b8f09039a05ac0ec848720ae104c16a83f0812f00348b48dfb219e008400e9143208a014473a80a71e92030c1c091bd1f0200e406880ab20b604d47658afb012e0bdc330815d18ee40e460f8008815710e437c40a7828e416c97192928147477c8e18c6720b604d422d8eca8113348411182f4810f411c17a40858182276a041d2c10b9a15e2040ce991eca0902009c401179e1eba006c00d0eda02b2006c0ad0fa2004c35c818b0106021c00687bf0ee2203c27b8155172d0036009818b001a0824040880f07621f6a040c013042a0036006843524ae44ac39d818b010a022417a82ef01e216bc2d885ab014e203c28990b7073e187c1b884971015004e400876b215a004c0408181015608243e8818b07fa44ac39d82ef0146203c2d788a71d210606055818b0112020c1fe87d10146028455e91168103004c044808524ae2c9434a808301be02043ef81830f690206006818b0102096a009c19103021efc10486b90026020c043827883031efc35c80130106021c0c092690fb106060c584f70a5a06020c5c18b001a206c3a98b3a8317206c0068753001a062c40a81930b4e16bc302876d2256203c683820905de1f420c9c18b102a0224043856d0b0a203c006801306ae151c00d418b8112021c5c24013802602b600685e50c0a0032009c7f90eda02b4009818b158a064640786b90106021c3df8581166d062e40788010ea22cec40d818103ba16ec2dc87c5001906063e880a38d2a021404180a280271db43a880ab101e2cec009881a8157495c042808901562002009c61b22622be400686b90106021c19a87bf0ee216040098aac8167362c5a140ad8bbe1db492b8695010a022404187d101661f448958695001a180404280830f7e055410882f501e240cc01380ac82ab1efc92b912b0d7202140448083010e082413e82ef0c3e15fc2d8881b092e481c1fe880a816712544058ac503ba02b6051880081572c9440540a785a22002051c1830f49004e3ef84af0f41003600680130f4a207c0c086930d2e42b439b880709923bc46b687e908de3bbc400401381461fe2007c46f16f9003640f80a30026003419780850112020c6148df9001e3c12009c00d010a02240418e89069a1fe43f483411e1a003c700400d801a02b4261801308d21efa009c00d0ff21efc00680ab0cfa02b411580a700261b7c059897c802717ec00985dd010a022404186b924ae12544058499250a453c303880e81670cf458092d281571fe4056822b010a021c055834d0fd20d0477e40ab810a021c05540ad810e02cc13380ad0106379c0c98c0102a902ce056800d0bba020c91b867d002632d4059826908ee02f40b3849d250a17ec2fc8123179e20540c584d7032218c46e985311bfd06467038e151b3a118c530418b801a11dc25d923702ab06443db40b381660034009867d010610140aa8815179e135a059c0ad0166101465a800d002619f491b808304ca055440a818b0fba00340aa88150c0e020c8878189040a14c43188dfe840b370c6e78db51ba60d641b9418b802619f476685a3006a036415d40b3815a020c0068013080a02cc6e084dd1c42389c3088dfc8167003491b818b03121eda056c00d015a004c00680ad0cfa0214059826b006a08145ba8815179e08dc133c4c9100d08de78d8ef90a623c5a059c085010602cc2028db0816702b4006867d016616940428083046e10146cf826709ba36ba133c085010618446d24237814e00342ee8085010605543aa8815179e36846d985311b5502b6202880c81570cbc77d400f8bba0644740400d8142099c6bf80830112021c6f1800d184e3802006c08904ce020c050800d1c3615443188e16801b0284041808904ce35fc7048e01176a192c6cc85511c2e201c2318e0f07aa020c044800f001a02ac05685290a8a376417e8acf046d099e05082670106021c57583a484cf15445da80a10106324413385fb0bf20d3440a8bcf0cc6178c26b864b0aa9099e5da8c910bba16f45b585e31836099c23b861b055d178e2a880a1010a020c66f45bd976a2fe419c91f88aab155440380830c6238542318d9c8aab020c7018dff1b2a118c263883e8aa32ed4267438b897606941c581c7122d135e6ed8e250a62384223bcbf9197644ea234c7f920f61fa2051c0a3103e202c0038483066211a4393871f0e26200440387ff084613146bc80a5101e155440a4469810a022459290a1106d028e40f846901460db45c085c32591028e66785dd03ba155c40a8b9307fa11dc2ce92210146173400f8c7888ef022404180871bc619f42ce8ae91bb111a626b8089010e1e943e8881b0966176c395880f177215643f485f106621d844038909102a132464187be8897))))) (q (q (q (ReplayFast.packedGroup 6 0x16743bd8b88809b0134060851b0d021eca060c0c90ab20134060876f01be1dd4399851f0436087419f80c7097235cc0db8b17237a03bc2428b590bca48d407184c320a9031e0648553067e0134104876f0eda44ac06f876b215a495c28f80c701de2ab408f82ef05ea03442d88d85098e488c2b08490823f1dbc3b590ad12be3fec72e895c818f133c10d82090a124b341688abf1ee646f41ea80f11dfe04f46bd81431ff60dfc69f8f47208641340638238819315642a98a2d140a28bc5ef8a1a8183156403e804d0aa611ac19980090182006c5168233135503062a980c112ba01f42a982fd0099030603e804d043a086c060855901be0324527855308d60ccc0048233078a21ec4cf920b127d0326236847d090228cc4fc40c181be013428f8ad900fa154c2358559066600241048a2d1522022c06480c105c226aa064c04d149e0f12060c0c1111a06640ec89d0811708cc4a7404d811628ec02683d30ab2154c2d19143052e049441c8e99109d022e02680df0ab201f4092808b0fb614943dd85cd09f218ac7ef85a3052e09b405e90d315ee468c0b48ae7003e214a045c5a30a3201343ae855907a620e409285531bde213a026c5530816149461183d308160a240ff840d080a027c045852516be03342e69169000615642ef85a30ed20a2c0928839031e127c14c8d23023e01340648aec809b330c6808d571aca331c6b5865f03de01341c181bd00190326064824d1f210a6641c90531ad6409c1268f9c8513000c2ef87db081e399431641ff80fa0d348b485590aa6006c93681ff081604945918a04824b0f4c242408988ea301203ec07d0b3a022416d83350bbe000c3bd876917120cac1ce4089853202247ab82c105b60cd471885df168e0a2433d862d081202fc7288ab524b10226001859d074e46f414c821d04120e9427d85531d322fc42ac831305b60cd471885df0a1218b425483ad121646fc0a4813b080638dc5c4838103ae022426383af054a18c409243af890211ec53b408989ca1cbc398872d2256494485690a9145a3974044895e875b177c19a862d0b3a0eb42018b88875b0a6415f918f074f0e9419a85df06d214942e38768874b147c2058368874345a41b4430f8582377a14cc33505b60a642ef830e87030d2c1c08827214628121c0c95319ca28121a5c3a712850c4e19a8728861f000c3b4430d92be238c2bf8601155a12cc013887885fb269c4f98a170412348443686c085f30d0417086e50d9619541ad8d21048e43ca148ceef01de0bca0e6c2cb0522082417c89eb12da292c0e689b7087a22aa17cc20905960a4417c82fd1192210217ec47513ad0be610482cb05f21b8c44442f991921b8c43c42f3842e062a16ed07509ba3d2a15dc7d70e6a15f42eb83ac84bb09744db897d11e5097607785f704ba25b415d8b2684bb0d6c4be8d2d11c6097448f42d5a2561c448f2823a85a70b8434542bb84660b8451b8a4b122229047308fa685232704458897b14c6305c51b4073933a254c03988f884cb0b742d241b7a1a23ada0dacfd111ea345a0b1c42b05a5039e432920b124102d605a80df071902d668e838d1a0e086c27a8ac701ce02d43b7876d2256297c2ef85fd0e22180417782f50b620b7c14890e11cfe154c7288485099e0e7c84a843b18a9039e1c680b50ede1db489584f5172e082496685df0bfa086c55f80e70c463f0c2e940e789ea2e5c10d87cb041202d43b7876d22562afc073879b067e154c7288a5518e211240f5890e81cf13d42ef85fd076e174c2e882df1012114a05ac3d70aa602d4300848510720cac82d40b58c02121441c855320b61804242883901de13d42fe876f0eea1ccc29182590a5618ec63880df04363d7c0738313237a0c340a78c1103ae02d42178ffb09c503b647c816301da241a0b1c3a30a1208848eb832f1aaa3ddc47e890307a241f2076c47f074610d40778ef711f903ae47c8a0501d327fc8da895281cf177c5f040e58c9a1d6422f8c5881933b9c2d183bb01920f7440840c980ee0eec06480e9164503261ed83dd1dce0eec018833d0896420c20d82b30192039c0728ed88193032473340e980ee00c460f830f0f5d039e1dd80e707763b9c2d1881081cf03a407383db189a3b9c000807700620f2c18987ae81cb01dc77383db164601b40db826521ca039415d81b505fa3f3c03b8ee707b62c8c03681b704ca439407282bb04b6466406680310742044c83f82f7047a02f40b140e5836e313400080cd006203b407280eb1db2044c57282f707963f3a0dbc1b703763c4c0728ed885773c5478983db19b10036006888e807f003401f42af801a43e213ec00d185d09e6006870884ef00343e64275801a4522139c00d1c3d09ae00687f684d3003460c4267801a19ca132c00d1091096e006927e846f00343814223801a190a102d0452686413a05dc0bb047d077e55f83af089d076607b8eeb05e5073623d8a40838f17742ac8615121207742e185c1171e148458984b90327100496041918906001a0c5c5810d59014e8b4805283070ed48124181848e40220b5ca3912de424c16b85a482bb246c42f80f71b6d05564ee80c1151504b669089a281a3225c50480f718a502b61198975042a2c52055c2f91a5d029e13982771ecd028e1038ac904ea3daa04bc00d22d237ec86791bd2286) (ReplayFast.packedGroup 6 0xd347c440d786ae3dfc3bc92bf1e41034e07480030c7a034c10480e9000627fc4bc85ed021203ac3158339050e27ec4a988910ff6035c265842702d644ac07980f482d71cbc95f84e481eb13b439d925718c6153c3b190a7092203d41718383055d035e4fe83fd0105034e074861b02121774864889115f227e40ed89fb19e603dc4a9400d842a17b462c823305c20d0400687591192039436e85910b1e035c13b400d86820b842f684ed0bae312487d878f0f221e5c10c820f22561d8c368873d0dca14cc8a880d3060e0d741c48461035e0032084c10313fe042446c80eb04a90426074800301d627fc31988f88207000c07440eb92a603ac30f80e9000627fc47c8d050e7242b4377924901d212a430f85dd178a2dfc30e8a0313fa12242b440eb81d6254c074800313fe0a444ce40eb81d203ac00189fe81d7187c2e5895281d303ac4ff816b020603a406f886e81d303ac4ff8027140a03a407589ff02d603bc08181f3259a0bc4078833f157e3bfc0848f72820703a407589ff02d603bc502876f0eda4944895817d02062ccc0f980f104220bd2081c0ef0c3e175455992cd0762040c5cb8209069e27f20bec16b01de03ac4ff886f09560ec452e897682d710c4502410984120492075ca050ede1dd439980eb13f60cfc5ea40eb8a1203ac50280e90ede1db44fd85e902124af44af41098ea21cec247924881d304240b580e902fa2244502876f0eea1ccc4f481db173e27ea0beca0513fe4af443740e981d205f425480ef0bc24a220beca0501d227ec59884c9067a4a648e640e9940a042407488f882d7042407581058982009619c80a116fe047c012911706ea32640828af4823f0b5c13041098212254c1378a0502d62c4c013817d1552047a0beca050ede1db48958fa70b6213dc72a89fc82d7009c27b8a05172e047e2458890821323e40138a0500fa27ec4f48891257e132425991cc814b20c4905886310ba029442c40f98296025a051c207014609c46f440e384420612063c95f0afe02e64af830d1c5e234a05bc57f1f4e257a04ec47f2415016e72f805a80e722742bf8856807f18742ef833b221500ee26886368007369c01f855900760db4001876109aa02f492c8264807f0cc401d81c7099d00ee01d800700e604c45dc855918163f6c00183310c2a17045c78b130a4216fc6f68a7b007e0b641e481c7099a344c82f4073807615647ed8003066218542e08b8f162614842df8ded14f642f401f82ab05b24c4c0a6403b8ab235242ac8003007e1d8494f83d5155e00ec530811d09921f5201dc03f000615643b080b7155e099415a809d090603bc23683d519420d4c08482ab253e40ec2ef90750172414c885833b02e638a45b88073260e016401d4073881600ee702803b140601cc68f85631aa102e6077933720ee0e7c35a8a1705aa1b3c36f825c816f00fc00184f70ab234ca04ec03f000632842ac8bc11626048c30985c10a421d841ea929f06a62abc0218e3f24660ec45ad847b2115010e2e28a170d6a41da01fc5590b4a35243b081a7007e0cc430a85c10a42450c917403f8ab235242d281a707aa010c200803e80870d3429391bd04163c1a01fc0030ab216946a4834d007e04248a3833b07aa069c04e90cf041615646a4834d0b4a069c783403f8ab213042048521081a149c2e085590b4a35241a681a7237a010a001c5df000600fc2e390c8807f00fc00184f7016e013464a816b0b8e16945a3851d1a320f3201fc04d0006170430986150286352427b807d023e13e427a80d907de052c05b8a391dc616841a6803f154202e483a87d5023902e61a68ffb01821ad405c884501ee2d6a01fc04d1a9201f400185c109ee184c30a8149023e16841a683ef028604dc05b8c9509f213d406c814b08da28e4771850904de14740e6828f0faa36ec8298415007e06d205bc0030b8e177c88583010006013451c84f51dc6170430a861309ee173c2e6807d0c56031c7a2849f0802052c20283450a4e038c1468517008718543098da709e621147834003809a28e4291852104b2000c3158339051a0664021808d016e10bc92e40b78b4a148c200917f17a2369c05e87610b35010e0cc804d0a46000c14685a50b0a14848a1927905260ce4315862500fa0e7c12c8a3904de074c2008bd103b2369c0d38043016e077c0be40438b4a148c10481a726121d8423685df01de48bc27987e11be6183c0a48143070a174c8db8e6916a20b7c17580430f9e1c6406686650d9619e417780f883b3450c2d2839f0a4608242ef85c30ba23eb486b86130c2a0e4c0778da708da052406681a7119e13cc8db8df31cd22d443e780430e321994365867901f2348443d41d39e8a30b20ccc003009a0db4063417d81de0d348a19279073e05f453089fb03a641ca001c04d0a42102400187b682fb0d347838b5b08de2caa020c07d0666006c026834d0081047e06385df1026133a063c04d0c56031c29185270b9a0326200818e818f013414685a5018e13d492d40c7809a18ac2908401031e013486c821d147210bc267403f846608c41a58e231d4603240638e051cf23d2c061803e81933a741638e2b1b360f0c0be8882818f388c0638caf192e2bfc67840c79d4601ec135803f238639147428b108183132450b404d8182031c026859722ed031e06080030bbe)) (q (ReplayFast.packedGroup 6 0x1c408480df02aa0b840b58071142905ae029912d1201055603889a482a7014c096c4811ace005a06fc053021204b406f8153158a005a0a9c4811acd037e074848100e20cd40a989cb01be18243ba87330ed642b49544153890201c430487751a2a2dcc45f412d81422cf45c8410980e2256a06fc813002d034e0748108814b447c0e584a0802f037c001812d002e294400b812d014a054c4f540a581a6005c09689b301be02942418e8712d219ac20f8c5914a5054e0968017148e2934029412d81be000c00380a5066e034c0f38331216647cc8b08c1d044205545c381a31bda05041fa40d3814a037c06981039bda037606e85b681a7005c0698a5312d2014c06f832f02a6294410a8a47099e13240be40d39aaa037a00bc95901be04b400b816b030a034c2c0857d0f8624cc1d48102830b05ac00b812d170e057426d910682d7037c00b834105ee0d5c05284c102d5034e2ed80d282d72f141a680dd05fd005e09680df13463bbc077821505e6133c197850902d6088400b8f7e82d703a405280df098204b44d18eef01de1dfc5bf8a2082bb0b841a086c482a7000c06f412d82ba037e5118153014a23fc09680df143904b605288ff025a288c3b7876d0ea21cec2f2848e825b04b447f8a2302a70294013817f143904b6052812d13762882096c12d143a03bc511876f0eda1c44895873b0bca02944ac8a090bea2c1c23e84df0b62321a096c0df0149042619b90c08207003449840f3846604e2068c3a300a5029607980d11292029443a8be513110346068800301e626447638eef1aaa26044c9898916ba014a079c0a501a2000c08188c501e627746628b6c81e7000c0ed8eef14e603cc07b8cf2820703440818eef1aaa03bc029810914120e8c2bd8aa5118d042653581531179040e06885db014a042436386c10d9644ac38690ad0dbe04b4310909d01de1eb421a81031a2504b6084912b0dbe1b0436690ad014a15f44d182e1068217c43d68c9b060e43cc1ae835b242610740de82b1019601ac00685928213085409641038bb61d7c7598ceb090619ac68289de814b02944f740d1814a27bc51188972576076c029848121521dd43998b83142502a6026820c814b2ca405280a90206288c6458e62814b02940818a2301a223fc0818a23236a2872068c8df02fe2642052c0a90206288c3b7876b0e3602d4084816b01a2084448d8017014905ae0818a230ede1dd44c4816b130104260818a2300a612040848ec71ff63a32084c3b1097a040c5118481015202d43b7876b0e361db48958a1f194e28fc509410381520cb40c880530212064402980a9065a057428484cf22c2040c5358c5514ea08540bec3c31efe162c826410381520644029815d01de0cb41d1857b020505760018a1c80272d5427b832b00a60dec3ae8a9d063a2e2433e8ca9002502a60ae8959015205f40c288cb13c22a3453b82e100a60ebc1d18e2c830b05f40ae89590382231468a8a7282fb05740be81c1143905f60ae895901522784546817d066a2a344ca8ed5030a2be45494185a646440c2be86a482fb02a449a89e11daa2eda0aec0a91446256403e815d114a268a0aec053090205f417090a3042205720bec885241627220b5cb7300a502a60298191066202a4084c989130203bc001916113222d744c940a9800602a40848a7d13ba47a446241098322000c53940a9832203bc19881091392458453a863312360cd40544109832203bc1988053000e11b41d18103042a0f1a081c8bd154a458446340f3800629f2035c6db0db2099c13a806b060503a60be810908da05ac314810301d245a40be829d01e6042608191bd020603a431385df0c5245a4867829d00a206640a5814502122f2457e8185175506660748629053a040c31385df18562ef40f18aef028e2e740c2c1a922d50426081814b021105f68de8102821304fc5964103a562040c3dc8acc8207042408186270b7619a40c741098212014c3dc81848213040c31385bb0191040e31385df0bba17842dd810300a604243dc817d030a0e7c200840b093e20e462b8c6115fa10641c38cc50f3a05fc3b787490eda198439d86e71cf60fca0c2cc0907be0f74625417d8f72042402986270bbe17842dd927921be0e5424f92b1189a33141d18c5482d74ac45e441098bba17843dc883918d5040e2ee85e10f7220e456640f58cce272a079c05309022a1a075c1bf01b503a62d080e900a6177c2ee80eb0ab62b548a190cf18a2008c06c8c5b07b24b9463740eb8b4603a47268e4315a903a62f085dd00a603cc93c85a301d203aa079c0530bba17842d18c5b07ba03ae2428c6e81d30f7c62840e58282051c8b484cc81af0a6c744405381ae03a400189ff0bae014c335846d13f6120c0778e0c81af014c08180e913fe15f41d48a0280a7014c50040d385f21882029c05301d6254c074800313fe1dfc50140a98a5202a2029c05301a627f40748ccf0211034e4a980e900060424029861b19820b6c4ff85dd219212f44fc80e9000e11b40848335084631644ce8891065a03dc4df837c80a7014c06989e880a7035c30d81090a5227a40748003000e330419a82db033e014c74c864881af035c4a989fb01d2000c4ff821501ca03a4893899c81af03a400189ff0c3604242ee8953042a4324939835701d2035c197861125ba) (q (ReplayFast.packedGroup 6 0x79c06a81e70c46187419b80cd06f1035614781f1034903360508160818b11c402940a7830a089204cc337025901b6255876d0ed6495c35790ad214215846bb406780da0e7c2b386a700ce450c10a80cd0132029c06240cd835e03347544099842a1424029839f228633ec93c8f7907ba3df404c840b1b8e01ec03c8e1d00da019c06a8ea904fe39dc72380db08922594209838f1ef5035610a914319f649e47bc83dd1efa01ec70e812b1c8e1ef43308237083603162ce8f8281330854029914319f649e47bc83dd1efa01ec03c8e1d00da0efc1de80991d5204ac72380c5019b06cc0d881ad1efe3dd4779808d18160c6c54f83c0818b096c8fb87bd0816371a04cd14324f2387410a8f79073e06bc231846508c2096c7bf922923ee031406682e5019e03541908e771c8e3bcc1f98099089229ec0c6822b1bf103162eb827304f20b842788c9280db49e4029839f0ace1cbc37d86a700ce08548a183f50a1205e40f0806d08da04f42ce86110262120c1f083e91c8e3e0c7548a8900f6106c067840902fa029c062846309cd03161348c5f03561f9c77940a7854e0ac4127406d842a014c8a1806724f205e40f0839f0ace1bec284806d03fa142410a805300ce0e7c2b386fb02f2450c93c81e100da00ac353812f065e183405385a32286014c93c8bf7000e0fd41cf84090802102c0be81a318d223941ee89ed059a0312053c06702f20cbc10a8053228649e40f0812f0a120e7c2b386fb00da00ac35383f5053e10240538401081605f406283dd0b4631a2062c25307c632dc67f8c8508ba104c0628c5f19a206248cb40a7853e450c93c8cc300a608a456b82bd05860944127807900f60f747cb8eab1f0a06ec200840b1f1e372420b80a701b501b6003914307ea0e7c02983e107d23df4036807900f604bc197860d0382076405e90d30812100420587b7178a06242d1852f1f32372c33e834d09aa06e48b384131ad2036a0ecd1430b46213c0d1c243034608f41c8802115e60ee20e0c29f0b46459c42782a7048614f47d0417983b2085479080532286336c93c8f2507ba3c9c09b8e9b00ce14242d18f1f0b3a3cac153841b0ab62ac42a0807b0a520fd4242844302f2070416f821b1e45076603385090b3a168c2ad852924f2014c1cf85670eda1dbc37d86a7042a450c1fa820b07c20fa403d8219029204c42428f831ed60f04754844308360a9c2a0853902f2076416f8f75043732045b2827c8433156c2ce85a30a5249e48a1805317ee14bc7d08539054e086420092211f3220f41c391b110490866866879d1f39082e93c914300a6082c1ee8f79027611b441c8bb1219a1e747c9420b88da094467d8229027620e41cc893c83c3336c7908f250c220f747934067842a3e041058f9f00ce05247944067842a014c1058f9f2286340c03c80671f0249e47ca80530802102c7cd8dcd070e050c09b8e491d5a1ef4067827f15f6199437c822308ca0b8427881e08417450c029821524f24a1a0bcc5390a8205e20fec1fd19f5081e821903f091a3c020f0c3a308e210840f085b281d303a429f415f81d2057a101c0e90a0d07fe07482b6823303a408c41fb81d230ea0f7c0e91b19078e07482a083bf03a43b441dd81d23c2a0ecc0e9062d074e074927c839b03a490641c781d249820e0c0e9253906fe07490c8837b03a48c040e181d203820dac0e905cd06a607490e8834f03a489941a381d246ba0cfc0e90405064e074884a830b03a40fd417d81d218b20bcc0e90ba505ae72e889a82ab1dbc3b590ad244504b60748ba881fb03a492f40e79daa3b1c95e9334818f0cac1a48b0e816f1fc407e404181be18040298155090203bc013816b008218243b98725016e13d4073895f173215fc06340e7890218243b987250eda44ac0778179173204b44458f3701cd04b62bf8184817312e400b40b782d6037c3008041004e014c05b8d070aa639445898061043e07d409684b918fa064a05bc0df0c0205ac0208155004e014c24085d50bca180c3b687730e4a02dc292820902fa257c186819f267e46cc05c419f804e0bec434417d8902179430187730e4a05f4073818502f3482c0bc417d89021794301876d225603bc2ea8f3705ea05f42f580f70afe222a05bc05301be0554240816b0c02009c1cf86010082179430187730e4a1db4388912b01de17ac0bc8be3087616c405b80c701ee039c0c2c86305f62152063c6010082257c8d980c682f31dcc392876d2256175411d817d02f22b2a0bec9cf11024cfc47641798ee61c943b6912b04662d3479b8535104505ae06f860109ee05ac03e804d0a420ffc199834d07a240e471f904e82d7037c0b58601004e2b640a9416b81be362c06f8ab508023aea0aac0df02fa05ac2a9815509ee2e5c8a280d90a3e08242f28601004e014c56c91bd002e17fc0c29051045a11b420f86030eda44ac92b8199250628c41f581791a2616a20bcc017095e124424b8ffb02b20bd45608179029232320ccc59d210906160748b13228a13dc527861b234e30ec94084451a1e42120bec0df02aa05ac2a98601004e0ec40f98f31146238e41e985ff18c905ae07480df14aa18040aa8027261e42f458984d902d617342e385c1187607ca0b5d30901bd055606f86010082013426c40df82f6037c6c088a11349042607481dc81bf) (ReplayFast.packedGroup 6 0x6c016804d00823cec4ab40418b0a0722016c041001601b4024898b0ede1dac38d87730e4a00fc4cb85e70442006c30080530ab611e41e19227005a005c27585cf0b82308c473853721160cf41148d70805b014c23c9227002e0ff43f590f7005a2d4a039cd830876005c20f89a080db006c03680b30fb501b600d920707fa054a024c049042201cc036800b0c0203bc4e98eff07ee023e45f80f714d901260248073803601b401f800b0c02014c2ad80df00e624dc430819701b2249c23c83c3209e422c195814902163d4a039c06d04421dbc3b6912b0c0200fc2ad800b04220bd40788cc900a603645128f9507862852036c06d0422006c3b7876d22560bbc2d884f71caa005c6478d8b0fd501b600d84f70ede1db4895925700922e5c25e83b1240e2b64653812f07d6005c87f849080931dbc3ba80530092216c5b9885c8093027447d403f803616547998152803701b402080b500da1f2c024803f003601b403e80170ede1db4895804900da07cc1e980f104120bd40aa895f0b0e0c32024c04900da006c03e876f0eda03bc3e580530baa01cc3574049803601b403e876f0eea03bc4af824511b6014c5b988dc803701b43b7808f018e006c06680a912aa21ac0248950819b257c2bf88d4803701b404780c7019a0134106806d018e006c3b7876b215a036c44e80b502d6132444a40db811e187c3b787750e6634544f581db173e281a066c053019a01ce039809d11f615fc50740cd8ede1db48958176818f1f2c036408f955a1dbc92885d501de2acc01f801680e31fcc029403f80da01c402084291ee648941d890d10c023af40929159041a168c063803e80e301041d882f1016a0f540db83f902c501b6038806d00162262036c06d067e002c047933080db002c51380cd00da005c30e833f01b60cd425c817c81b71dbc3ba87330016285400584c91ada27c2036c76f001617540368a14819b002c44c807181be014c038800b019a082426080db01de12ac00b8a150c3a10a45138bdf06ca06d451240db80161dbc3ba87330eda44ac4ad82f501e22ff40eb80d5973e2852066c071001635f4078895b1ac6041c505409f819a06fa038c00b0baa01c4077876f0eda023c357407180e22dec0a940718ede002c038808f944e15fc48040718eda17543578063801624044ad800b01fe27c2030cbad002d0156066911a80931dd439982ec8017015495e80630092002c50c404980a60154024857d19ed012602a876f0eda01843b7876d0e22014c5bb8049001601540788a0f175a0e7c2b3404980aa085402440638afa2ab2024c76f0eda0154005833f002e014c39d87d709fe04f450c400b8092142402a800b0c7a1dbc3b682090a9e03c495a839f00c62d9c02986010902054c55491bd0212121451a4063823e31fa00cc0d90cd24842005c0550ede1db402486010032036c03883150a1212f492b912b011e098c971809f07d60ff41fd8401002e039c6bd8ca70016125c248806302b2344c0a580e4813f0c54284808f04c64b8c908855b1d32421a047c315097a014c281829707360b2406c809f22d210142058adf040a10b498c4071809212f430d817d0b420a0c2bb8575012210042e68ff7045900660478049003204140384083867205f2038c05305961dbc3bb86e50eda1c44024850900e2005c6c789eb06be076c06a40718c3612e41fe810d1746045c00f8083050605f200cc05300aa1dbc3b580490c02175488b8315090203bc0848e3b00e2121c6b983fd021a045c06c85e5090a007c01c8b351f3e422c8488c79041e142c00c841f05ca193a038c053090201540b080711f023e7c74c92d682c3085402a410980aa1dbc3b6925722561424300855b24220fac1fe8017042a327a047c61b00920cd40ef836880e3005c3b7876b215a1db492b912b24460bbc2c285b1203e15da030c2150a9d0156084808f0092142430087d300e212e41fe810d2422045c00f809f01061f8c2ad8e9900c201541d986011bae12143c44117897210bc2b74071811e005c3b7876b0e3601c427e8e55084e255a038c07100a504361318ab882130124082808e81b726ec024408f8ede1db439d895f1cf60e7c32082090ea215f402484ef0ad60cfc998886a80e3005c4ae8a3d12ad01260bf810d120a036c10a808f00e218bc047807101a6042446d8117002e014c06d876f0ed61c6c5d08a3d0091045e30083fd06e22aa487b8361085248440d0803105d21704236920f1dc6239c57387ec8213023c28480d301b601943b7876d1dda143423988dc81b72354047810d0ede1db42a780f10ace0e7c06d810911f643dc0b08052821303dc08b88570212005a06dc08f0ede1db4388912b0b9a430c116885701b623ea086c5e5021a005c3b7857d24a21754559410d811e1dbc3b6873b0fae15f4284810924de0192076c49f002d023e047876f02fe23dc42b81db09661dd43998b9f11f9023e076817f02f2023c53485d501de1aba047c17f011e03b43b7876b215a494453485d502f20434559801682f315f4482410d88521d442ea86af120a0a0448140ed82fe15740bd80530f8203b447d810d02c3005c1cb88fc827b1dac38d90ad0eda495c7b684cb027a0acc897413d884e24348948377213d04be263801681b7301c25a8d5281ab014c44990e3113103365e58623066e)))) (q (q (ReplayFast.packedGroup 6 0x2dbc03640898006009a028c4b102b5013e0e2867080870b0c0af403989622caa019c5db071a0494084854d20f100768a18045003a046424980330b3a168c86791bd0042014402190512286011400e8119092600cc2ce85a3237a433c0108043048200e48b48053000601dc0278089012e38d40998145014a459c86d8f3d20423ebc6f88ec103da4a4406183bf077a08bc0d7811104f1029600380a5015a0b3c70583a314ad02b649b8ba107463e2a052c9eb059e247a04bc47500a5022600383c3012e37d423889eb059e022204bc3c31bd64a447b7408991da247405688da809f450c022801d0232124c019859d0b4646f486780210086000c00390cf00420904029804f142e27b423d8a6d12321aac4e3404fa37a124c50b81511f223e842988f6080870904029800300ee11b43088147026a120c0048043142e46e41198247138e27541d190068087002402191b907860602021c0ef0006010c4f18a790112046c19e837b14ad010e0778043123e273410992cb0111010e5bb83a30cb100ce08c9143006616140278a170086184c30c85c3027e11440778096808711b424180ef0085013e07c8119008a00cc79a85a1092600748a180030c2618642e1813f08a2013c02980a5237a40947ec82471f29029630c813f237a02941198fe307b23f42052d291138e39247c684391f3d01961e18052809f00cc08c80451e6a124c00e800300a646f41e18b6125223e52019c045023202940198619027e450c30985c308a2013c249801d0006014c096806501c904b661b85a48067124c0a590cf1e3a00ca08cc66b02964582072d07320de0f6483440a5942e025c25480ef0906134c30c409780a6013c00e80452286000c86791bd00a2025c0a5874b058a029423a864703f23e7a052c00314ae278c1a0813c809f03e400340438d7e285a00ec01d008624240a580068087007402291430006433c8de91690042007c011805121be013c2d080f90e96261c2a5834d0c3201940a2813320e641a473c843920de152c0218bfd00a648c41b78384809f169471982970b320c3c208401d808a450c00180770aae168c86791bd0926014c8b480a1004200740288e33052e37bc2c48bc5009e065403280a501de0222052c34d142e029423d89c714da02b44bf40a59f0e404c1238fc480cb014c5308e3f16b6210c188404fa19e007c01086110906124c8a1800900ca03949188169017a013a032c34d00a621145698118809f051c09a834d22d2450c136804f234a05a456d80e51a26211481b404f83aa1f8c0b740458bf635242ab859d0b46433c02291bd22d20084777832f014238cc14b829d1bde162430b8bc508da04d419192d307da36445418cb5014a15cc0728017116a344c1f58b78808b01440278003044217ec2ab859d0b46124c777832f01de185c2368135028e011405e829f09aa04b4032831f1d32028c8eb4065826a0c8c6d180bd09aa051c0298051009e007c0108221067a18e47f682bf064a028c16f806523da47641f58155011224aa0aac155126e2f7c49341558afa3a5c5d0412da2ce3de47238ea91e423dfc20c80cf08c609da032c16901ca04b4032886517e62182022c32f0bf6185c09a8323028e11b47778053009e007c0108221047e4b4c19283ed23b6071c2ba80a302aa0d4437990ab02d22fec0728017116a216c432804510c10556028804f03960a8c0728856827b278c49b8a5705a6265a096c863119a21e462e88d08233221c11988cc813f3d0c3088f4e80fb0ab40294071830a0d9202dc2e1013901162568e7c800b027c050833500fa016c08c800506d22d9c0968403008a48442ad8070808b028403e800506d2082402a80ef001600fc2be8044825b04b40be861d1fbd001619a8405081a05f430e879b000a005c89c874480b7015419a82db00fa016c011840b1721046602a8484814346f41d0405585b60cd456280550142005c89c87870f36465420291690e89028648591bf066a04ec0a4815680530284054833922c6015425f803f001615f465f813d005204620a9c167002d046608580e702a6031a014c053014212fc19c803f0afa039c23a81550f1e35dc08485fd02b2005c30e84291aea0e2c0da811916c63af40b38029079d056625f81070d7905562be873b0d5e12ac00b84291d7a0e7c73d41538bde48f48f787910f2e005c372842906b62adc884413d80aa036a005c00b1451022e005808a825f002c4cc40e38016038a042c00b01090496005926a823f002c5164117801605b2086c00b1b25042e005926c8213002c91c40ff8016276a073c00b1435037e005898e81b7002c4fb40d58016219a066c00b12e1031e0058960816b002c48940b38016241a04ec00b135502660058a1080e7002c410406d801622b2031c00b113d0126005892c80832dec00b403f801628ba016c1cf06a9006e2148016801700b400581050035002e0168601004e002c00d802d098202643b78063080e2852016c041005a0134020802d00fa014c00d804109b200fc3b787750e661db4388848101de13dc55a83d1073e1804039848513d610dc84540418092010400d86c300590106005804111321dbc3b687110016282c0058ccb142901260058601009222a4524874f09660fda024c76f001622643ba8733001612cc0ed80d480830104005895a8083) (q (ReplayFast.packedGroup 6 0x1c236807300fe0244044801d073e0f445448f7914f6391c0458065119a0f1c53c401d800a01fc03a801d013902260c3802e80ff01d403980ef005a088431e892516ce02841f380d902ce01fc045406780ea00bc03982150112019c1108925066a028416d8d37127648fa033c02f042a02240338f768113001403a800701a202240528147028245a409a8f211c8e371c2b88ea8814b0e7c04ec3d5010d024603a84588113088471e91f30142242c0f28565011206a2046c0d1087d022e0178073011d022605280be8047007400240118822004408c812701f207ba00fc01f004605a406c8011802236f40aa8c9c810f3de47bb815519f502162f685ef142d00b60028337098237b406e810f03ce2cf4016837c80c317bc043402f800a02140818005010a0cdc0f3833106fa2cf408784c11bda00b600282b9066200bc867802d00c20532042c085175e0012042c005010a01cc04480031305022600280850006262c43b89970f46019400284b5000e11b426491c92031021e264816e810b001403980ef0662458404280d1000e11b4043808919ba33044af80ad08461d02044c0d101120234264808a811b1604028408b800a001c23688e30bde05ba044ca1704aa2372043c0050662021406880b9044e10242639042810b0014039897f10e212cc1989161130a01fc12a88da80ff0014003846d23e6242c0eb833d17d901d68b0800480c300141b187b7265a018405690dd0e8901ce0c88004805300a410340638486090405e8031024501860e58ae300e9014e53085f3012e14a471f84ed01de2d6c068842108761c5438686ff0e4a144c02982491cd50156318900c8093012402a8d47027a41aa02ac13302aa352a024d0671a8a04fc83240479a6a40d409f813d20620f44817403f8aae001201ecd351eea0934802402999a605540bd4027800a1844236810919a6081c0aa8027209241346fb80471e05009e671800502aa03a404f40258cd6001200cc0030009002e10a88a8800b001400580a9004d001600580050032009c06685db016a27b41eb8089004a047c08684cb033a00a2019c08d0121006600c80258016009c06180ad000a022407e4019803200942bf8029807e002c01380050112186c25e80fc804b009c02485ef0996002c1eb8089023e03540ab80970e621c7c02d4019800a002c00c80e7018e17bc21384cb0bb641e485f86570b0a0fac0858b890065006608680890017031c002800b004e12f4012812500c6036c073812d012e055c2f7872f0e621cdc89586fd0e3e1b94233922d06be329c177839f049a014a005c0c70016009c0308027001600a40cb801900aa009411384c7209a00f45a485c30d12156c847403d82e6009c21a81071d06052c0a481371abe3d4476f803d035e033c07d8675230e19340894029801626ec013400b804e00fc014800b0afa13bc01285d7004e039c059812f024a025c039801b1d7a0e7c185851523fa48b2039cab30e3e243202ac00501b5009603f8055004e12fc012802880ab002c03f80c7000a02cc2c0821701b61ab401380e700ca047c0398125220e027425580ad00363af45b181b50756015401b8c2102a607aa03fc027000a043406d80e700ca047c03f803f242204b4030812507d6025c391407f818e1dfc00540558036205c0ee40419a7a41040aa904a800b021c002802707ae002c2c08cbf008200fc90880d307d603e408680e7098e2faa020c02700aa00141eb8117001633a4013810d09560102030c4bd003603e40c780f90115004e061817e800b001403080130e7e07dc03f805d217a2c4c5af802701124c240428199016d02160138061217a004c8de8b13228a03648ac811f02861114095808500ca16340fd80df0bfd02160958143010a037e9828347063d018603f83d3004d004e013807f002640ca02dc06525b5004e07f802700fe038c28f8061098e146c5f8810d023e481c1f5922520a2107c23684910e4e440c38f80df0f6601fc85e81f71d9a1a0c00980b300b63e9a06fc16b01bd03fe013807f01c62fc40f940e380fe30f4013408b8036057a03fc07f004e01540058581016501fe071802700aa047c00584ed022e14443a186cb0442156c08f83d500fe3e5404580651a4203fa071c02700aa0cac2ad80e282db03442d640998bb210842f7864e804f009c04c805101cd01360728024804f009c00585810166009c005857d007e0014082816c804f009c026816d818e039c04c806301ee1e7c38880db0e5e055a026c04d007e15fc043c0050165013604c804d004e039c063816d010e0844059404d809a070c6208839090a047c845806501cd05fe5688110825b076c03140b1825a02c20bdd04d1e061234824416782ce39b20bcc2e10be21b720bbd02f02aa40c20b7c0651dd105b603180f701310246048811082d701944864167994a05547374163829a1ec41e04161881605c20afc0c301d9056e00d80c3089d056611a813f109d055e26480971ad9005e05c80f9002d014e1f2805282ab0f6c029413f87ba014a03cc07900a501ee03d8052827b0f7c029413387b2014a096c47b00a5046e24384328233121c8bf40178946005a088c4a5002d0426253801681f30ff400b40e58976005a061c4b7002d02b630e8016808f030c02340438086307201cc46f007102963158d1a80db) (ReplayFast.packedGroup 6 0x1c039859d0b46002420492d10b6a102c00883c103d23a6411f86391c26028c14f803d002e01ec03c801d1b8e03ac7bf401d849a015200bc6311a7d004600680050aca296c00e4009801a0014003809d02ae168c1ea85650012004400b8d3f14b6436400ecb01256e04b200bc007000a00340ab859d0b4607a41ea800d008202741e08e990aca01cc31884c70992016c05c81510586020c14b804f02c6022402b401182aa093480440099a6e09348034005800a0032003c019001200340208b67237a01cc49280d9000e04ac0b3813100fa004402c8121003a007c44c40118082003407e91bd0aca088403980ef08da029c12f90b1067a432c08f8c05011d0026104804100e603bc00680fd0a1224941108b670c7a03648de856502ae16742d18007024204ac09880090236005c112825f21aa02e486581930022008200bc059001217340208509001a2d9c8de8073124a03640038131025604840ab85a30b3a088410480ef002e42c400e80e31fda007c010cce90086234200bc041026204ac006812102ae14242d1807301fa005a004c0410a1200345b380fd237a01cc49280d9000e04c4095812102ae168c2b28221014e016400480178f623a6404d9297002200840364009801a14245b3804101fa46f42b2815700e6249406c85a3014e01640038131160204ac090846d00120074573801f00da008418c8203004e005c1f5802901a248ec69b40298efa22ca010c27b027a03441c2401d80b2088419c8fdc800f00345b380fd1c7a46f40ab85a30aca18f4110801d029a00840c280a700520c7c8c8809b000d00a611f8e9901360492010c00d1b4631ec1f6401d801a0c8c07e81fb00ba0fb2006c075001a01040318135025e04ac03983d500320024010802900c203940418221003a0f02014c04108da32940b38e750492092c05985a30245008603a800d0082018c6058131025604d403983d50032089c010817100c2131c7394021880a102c014400d80ea003426080230aca020c010401d8b3e0072010c0e1003208840118565008200bc1148241253e0084018803501fe02d406c829500b6021c08b8115023213a4089402f8032088401183c10b464a2a006c04100e6003200ec0e1008d003600c80ef00ea0254049801d01ce022c00180a90f56003445c401d803a36fc05080f3142d0076020846d010a029406884410e1e1c64856871b0dca00740178872803b01042368ef10992007406f40a590ee03745f2898a812703bc0528093128e21a406981db19e5024e046809301db275405780ce812b01d4078809500c1031e0688b9480c30024077804108da031c05280f501a203a40768061128d03b606880f70ace220c38e80650bde42e2074c94d01ee2222063c233142e132406380df17ca21e2063c64d01d102561218241024a00844234093917e36fc443405b82ee34d2020c14b0081011e004836b0336045a021c009012a024c29891ce8083008c020802507aa04cc06385c3081210040c780ed0086132c69f813f2099010e012810d00820f540998409018e170c2b28169089e03c4205839f01fa0064021846b0442020c02d4043814215941e08e99008614ec0518047068223ba0b4c0c701fa009400c892525a209041e04041804a01020a5c5a30219010606385c300460f5402084090802063c82c84c701d904f6817900706b23d02099c1331a7204f481e4133826604fc69b40e981ce03dc07440ab82d205ac0558155029505ae099813d1a5505a66949017027e406a0afc0031171044628f81d280a704440688118800f001c3ad4045800e014a005c00700150016022800482af352400240d7800e035a0a9c0071c7d02ae05580048297060c0024147800e3a220a0c3a9000904de12b800480df001c037412f800e392a096ca670009049e0038a60824b001c8694123a2ce0012036c00700d9047e0038d86823b001c4224119800e0c4208bc0070239045600381148227001c1b94111800e2d6a087ce870009043630c800482170cbc0024109800e0cea083c6130009040e306800481ff182c00240fd8bf6001207dc5f9000903e60038a5881d3001c45540e7800e27aa071c00706a10386003834c81bf001c4b640dd800e25aa06dc00713e903560038a5681a7001c4a040cf800e26d2066c6110009031e30b80048187001c4a840bf800e27c205dc00713e502de7e3894a816b069c05d405d800a07d402e846b017617ec07040b38a3e2492054c003116d029600188808143001c4f6409f81a239c2048c00710662542045c00310e10226002800705d200c42fd823f064a4934901405b800a17e40028007069a183400481d1108a0c4408e917d00b501f6002846d00fa184404f832702aa3d0203fcf9f1a0604fc7ca407389060012033c4bd07a2486202dc00515e6001c4a88957012e13242f784b303b6055c5ee8be70e5e1cc4396833d0686495c38f90ad1aee016c2c3895c80b7161425e895f00b6006c07c81110aee15cc74c85cf0b820ca449f405b8bde427c02d8829121900be00389ed1d66251a001ca070006001c4f581db01de025c5ad8bec8007001c0028a07012e27ac0018d55099235b4397873122561c7c04b8a0b12aa08541778a0d00ca48b2016c9cf0efe2512003c0050662001a00ec0652031001e0028003000a019c03a802d005e))) (q (ReplayFast.packedGroup 6 0x1e00080148007002400880130bb6000c0548017003e221c007804b000e003200bc01f0012000c054801101ee004c3b380ed0021000e0098003001203bc000815f0022007c046802301d1000e0048141002203bc00b877f0005005e00981410022002406880ef0af61dfc00f80231115004e05f80130022050406d8ea1000b007c00240138176000600c80010026007c4d240018002004c00882e104663fa401e40138012005c07380130012007c4cf4017803e00042f6801109da14a406885670e8e1e3c29981530c69004600d80110032265c012801f001e005a00dc0190035004e00082330025006e06185290022000400f894b016e004e1a08012802f0044061894b0096029401788e08027326c5c587910b5e2c2a008c01f00120044284800f0186004c00b8c9b0f1e1e443cb873b0e221cf43728b69130a034473d895f0012261406180b11d66013443c40178a12003c004894501a200244a28039128d0046284800f0026257400480ef0186095446e88d300223bc2009c013004a11b40a08017001203bc4af857d02da236a00bc00900360824012801701de05044af857d0bae030c3578e710dbe03446ac808a8037002407781410a01004e004814112be084c15d4011a38e2da2006c5f10c9a0b8487d8d2111921d640ae81b3083a0a9c3609103019601a4005825b0d4a160c2af864f01321094134400b81de002600f8011001600240eb80e100e60084006815b00ce00c401d8a168023002c093800902a6025c039800d00ce056c1138c4e801701cc005810701f6019c25e85c3089a03840648011024e054c01a401185ba41ca005c4bd01c2004c00580110142006c014814f181642ec0b0840b004a010c6dc8a1711860aa4441401b802612f4200814702fa00740e684470762043c084802b0816017c00e81110b460a5c18a819f006d002e009801d097a049c04b800b015a006c019815b039a49ec0888d7b034e032426491f08017004c8a18127012e131411380131eaa002c745814f18163c640ba81610239002e093809718da0074013927b088e35ac08891f11f3a06f40ff824d0a86002a009c01d097a038422684550b92174400d927b044e004c0938097098a35ac83f815503c64222009c1e3009100460708011003a12f4009844d08aa17242e881e30059004e93c8011097a038401480310036056c08781010802004a018c22709963534838813f20d900b693d80488047085401190fa801f003c2f88585005a009409b80d708da01cc16280ef007e01041a0803112be15f46e2809f12fd010607780a101ce0344328403f805a009403980ef058a11b406b8137001e17c42c2803f01ba03e405080e705c2132421084e10e5e1d8c2af8e0c807f00942368341006230144c54031868200fc07d82e10b4a0b2c1ad86e10da243cc114854b0a92078a016c00f000200b44cb80d501821932016c0010176003c000895d00470d0400082e12646085432686c102ba232420e86cd03660a9c065806b1902164a007c001001e00564f18137004a033c4a5807301ae27544e58051015e23c40df8886801f00044d38005804a04dc039800512be251c0078944800b009403981370009003e2be8050800b03bc10a802d19d203444ec8567001d000600c85870062007c4d480410a52007c0118015000200742c28081000a12f40be8045044201c414388048087004497185050cb90016020801f0046005429480770022011c49280430496168c00240478b0a14a400f804100460054040804580ee00442d18158808701dc23580e10092014c7e5813f1f9d008e29483d500460064022801f0062161c0218045003e00c42948585009e033c94890d5048203841428046809f011400f8031042a4a44294858521aa09040708091008d011602285870062010400f91bd13520064110852908d600442c290d5160a304c07080491a1a41440294045803e00c42c380230a52011467e86630482090c0328201017a0c744ec4003800622ea023cd470a62342a022ccf50a6233f2020c01f0081010e0b289e48083010c070852907aa0064020929f0d6a0114142404381c2161429483d5003201040188073097a041c2e185bf089a113c93d840b008605f429d85a5051a1ad403f8285042a0242021c221252201fa020c041006200642f680a100ca039c062801f019e03bc06340418a520f54050806500e600d604b908a806300d401880c2806b00c401a801912b500d62768233006217b44ab80650a6e1c943c98ef0806300c40208233006901060188c590086004401882e1083e010407384bd089e1134078839f2342429a021c233006200d401882e10bda010c07380a101a213b406284211576187c2874043806213b417085db0bda14a405080650a6e1d1c3a687630caa0c2422b83d500e6422a020c421014100c617082f70a521614119803d0682474409c81790d9e1b4407881d722561b84690835b0596093407085a5004600c40318d0a807b006405f403585c20d042f6830512ea1b3a002c0ab000900c60378004805f0d9c002402989a60012013c129000900860a28004803f042c002401d8206001200bc143000900460668004801b04ec002400b8f8e32f465c8652801300140a48024800f0014005810b042a221c59c864c800b01d400c8005001a01041ea8e1d02ae) (q (ReplayFast.packedGroup 1 0x4c00280230021000600f80110026003c000800705c2000e79f90fb048e3fa2000c01f0006004400982150046002c0088001031633a4479810513cd) (ReplayFast.packedGroup 0 0xc8001003e004400382e10026003c00140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37917 : (runProg 6 (evenMask 217) (s37917,get4 s37917 0) p37917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h48 h52 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4383 u29 29) u93 93),(R Z7683 u52 52),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6484,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3071,Z7003,Z3071,Z3071⟩⟩,⟨⟨Z194,Z4956,(R Z7813 u52 52),Z194⟩,⟨Z1103,(R Z5792 u107 107),Z1103,Z1103⟩,⟨(R u48 Z2259 48),Z6715,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3425,Z7154,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5229 u29 29) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1361,(R Z6094 u52 52),Z1361,Z1361⟩,⟨(R u121 Z2548 121),Z6802,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,(R Z7354 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R Z676 u30 30),(R Z5374 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1663 1),Z6264,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2790 62),Z6890,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3875,(R (R Z7529 u28 28) u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4416 u29 29) u93 93),Z7714,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5562 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z6538 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7033,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4979 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1132 7),Z5958,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2344,Z6735,Z2344,Z2344⟩,⟨Z3501,Z7198,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z525 76),Z5273,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1389,(R Z6132 u28 28),Z1389,Z1389⟩,⟨(R Z2607 u118 118),Z6823,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3722,(R Z7401 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z700,(R (R (R Z5422 u29 29) u93 93) u107 107),Z700,Z700⟩,⟨Z1714,Z6314,Z1714,Z1714⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6919,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4059 u90 90),Z7563,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4598 u107 107),(R Z7744 u28 28),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z5612,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2162,Z6588,Z2162,Z2162⟩,⟨Z3320,Z7075,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z335 7),(R Z5024 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z6000,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6756,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3563,Z7244,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z587 76),(R Z5314 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 Z1560 63),Z6182,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2648,(R (R Z6846 u28 28) u52 52),Z2648,Z2648⟩,⟨Z3782,(R Z7445 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z733 71),(R Z5449 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,Z6368,Z1771,Z1771⟩,⟨(R u121 Z2955 121),Z6945,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4200 u29 29) u93 93),(R Z7596 u28 28),(R (R Z4200 u29 29) u93 93),(R (R Z4200 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4931,(R Z7767 u28 28),(R u65 Z71 65)⟩,⟨Z1053,(R Z5666 u100 100),Z1053,Z1053⟩,⟨Z2204,Z6658,Z2204,Z2204⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R Z5202 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z6036,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6782,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3616,(R Z7276 u52 52),Z3616,Z3616⟩⟩,⟨⟨(R Z623 u29 29),(R (R (R Z5338 u29 29) u90 90) u93 93),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1633,Z6222,Z1633,Z1633⟩,⟨Z2722,(R Z6867 u52 52),Z2722,Z2722⟩,⟨Z3833,Z7497,Z3833,Z3833⟩⟩,⟨⟨(R u76 Z785 76),Z5486,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6420,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4284 u90 90),Z7627,(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4388 u29 29) u93 93) u107 107),(R Z7690 u28 28),(R u1 Z9 1)⟩,⟨Z864,(R (R Z5543 u29 29) u93 93),Z864,Z864⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6496 u28 28),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7009,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4961,Z7827,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5809 u107 107),Z1108,Z1108⟩,⟨Z2297,Z6719,Z2297,Z2297⟩,⟨Z3441,Z7162,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z481 76),Z5237,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1365 u28 28),Z6104,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2560,(R Z6808 u28 28),Z2560,Z2560⟩,⟨Z3666,(R (R Z7360 u28 28) u52 52),Z3666,Z3666⟩⟩,⟨⟨Z681,(R (R Z5382 u90 90) u107 107),Z681,Z681⟩,⟨(R u1 Z1674 1),Z6284,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2837,Z6894,Z2837,Z2837⟩,⟨Z3879,(R Z7537 u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4462,(R Z7728 u52 52),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5575 u29 29) u93 93),Z917,Z917⟩,⟨(R u121 Z2115 121),(R Z6548 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z7040,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4985,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5968,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2348,Z6742,Z2348,Z2348⟩,⟨Z3512,(R Z7205 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z575 76),(R Z5280 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1393,Z6144,Z1393,Z1393⟩,⟨Z2613,Z6831,Z2613,Z2613⟩,⟨Z3739,(R Z7409 u52 52),Z3739,Z3739⟩⟩,⟨⟨Z704,(R (R Z5427 u29 29) u93 93),Z704,Z704⟩,⟨(R Z1737 u38 38),Z6328,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2940 57),Z6924,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4076 u100 100),(R Z7578 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4632,(R Z7748 u28 28),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R Z5619 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2177,Z6600,Z2177,Z2177⟩,⟨Z3324,(R Z7093 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z340 7),Z5032,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,Z6008,Z1177,Z1177⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6761,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3569,(R Z7254 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z591 76),(R Z5319 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1585,Z6192,Z1585,Z1585⟩,⟨Z2661,Z6850,Z2661,Z2661⟩,⟨Z3787,(R (R Z7451 u28 28) u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z742 71),Z5465,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z6386,Z1788,Z1788⟩,⟨(R u121 Z2959 121),Z6952,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4238,(R Z7603 u52 52),Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4937 u90 90),(R Z7774 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u93 93),(R Z5696 u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2212,Z6672,Z2212,Z2212⟩,⟨Z3382,(R Z7126 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),Z5209,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z6052,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6786,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3632,(R Z7297 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z646 u93 93),(R Z5344 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1638,Z6230,Z1638,Z1638⟩,⟨(R Z2740 u61 61),Z6873,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3854,Z7508,Z3854,Z3854⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R (R Z5509 u29 29) u93 93) u100 100),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6433,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z3021 57),(R Z6982 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4315 u29 29) u93 93),Z7631,(R (R Z4315 u29 29) u93 93),(R (R Z4315 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4400 u29 29) u93 93),(R Z7696 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z875 20),(R (R Z5549 u29 29) u93 93),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6508,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3117,Z7019,Z3117,Z3117⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4967 u29 29) u93 93) u100 100),(R Z7838 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,Z5830,Z1116,Z1116⟩,⟨(R Z2316 u61 61),Z6725,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3449,(R Z7172 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z509,Z5242,Z509,Z509⟩,⟨Z1373,Z6114,Z1373,Z1373⟩,⟨(R Z2582 u52 52),Z6812,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3708,Z7370,Z3708,Z3708⟩⟩,⟨⟨Z686,(R Z5391 u90 90),Z686,Z686⟩,⟨(R u65 Z1694 65),Z6294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2843 63),(R Z6899 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3883,Z7548,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4494 u100 100),(R Z7734 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z924 20),(R Z5588 u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u121 Z2128 121),(R Z6560 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3231 63),Z7059,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4997 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5978,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6747,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3521,(R Z7217 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z579 76),Z5287,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1439 76),Z6160,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2632,(R Z6837 u52 52),Z2632,Z2632⟩,⟨Z3760,Z7415,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z713 7),(R Z5434 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1755 102),(R Z6344 u52 52),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2947 57),Z6929,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4086 u107 107),(R Z7586 u52 52),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4702,(R Z7753 u28 28),(R u65 Z63 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5626,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2186,(R Z6622 u52 52),Z2186,Z2186⟩,⟨Z3333,Z7099,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),Z5047,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1194 20),Z6018,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6765,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3575,Z7261,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6200,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2665,Z6855,Z2665,Z2665⟩,⟨Z3803,Z7471,Z3803,Z3803⟩⟩,⟨⟨(R u71 Z749 71),Z5471,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6400,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4259 u29 29) u90 90) u93 93),(R Z7610 u52 52),(R (R (R Z4259 u29 29) u90 90) u93 93),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4942 u90 90),Z7791,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5759 u107 107),Z1077,Z1077⟩,⟨Z2244,(R Z6696 u52 52),Z2244,Z2244⟩,⟨Z3388,(R Z7131 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z440,Z5216,Z440,Z440⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6064 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2516 57),(R Z6791 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3644,Z7303,Z3644,Z3644⟩⟩,⟨⟨(R Z651 u93 93),(R Z5350 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1646,Z6240,Z1646,Z1646⟩,⟨Z2764,Z6882,Z2764,Z2764⟩,⟨Z3861,Z7518,Z3861,Z3861⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5515 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u38 38),Z6448,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6988,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨Z4330,(R Z7648 u28 28),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4405 u29 29) u93 93),Z7706,(R u1 Z18 1)⟩,⟨Z884,(R (R (R Z5555 u29 29) u93 93) u107 107),Z884,Z884⟩,⟨(R u7 Z1995 7),Z6524,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3123 u128 128),(R Z7025 u52 52),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4973 u29 29) u93 93),(R Z7852 u52 52),(R Z270 u38 38)⟩,⟨(R Z1126 u118 118),Z5902,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2332,Z6730,Z2332,Z2332⟩,⟨Z3469,Z7185,Z3469,Z3469⟩⟩,⟨⟨(R Z518 u12 12),(R Z5268 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1379,Z6122,Z1379,Z1379⟩,⟨Z2589,Z6817,Z2589,Z2589⟩,⟨Z3715,Z7392,Z3715,Z3715⟩⟩,⟨⟨Z692,(R Z5406 u90 90),Z692,Z692⟩,⟨(R u65 Z1701 65),Z6304,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2858 120),Z6911,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3898,Z7553,Z3898,Z3898⟩⟩⟩,⟨⟨⟨Z35,Z4570,(R (R Z7739 u28 28) u52 52),Z35⟩,⟨Z954,(R Z5596 u100 100),Z954,Z954⟩,⟨Z2151,Z6572,Z2151,Z2151⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7071,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z5016,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5990 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6751,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3528,Z7224,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z583 76),Z5301,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1546 126),Z6174,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2643,(R Z6841 u28 28),Z2643,Z2643⟩,⟨Z3775,Z7436,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z720 7),(R Z5444 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u100 100),Z6358,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2951 121),Z6937,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4098,(R Z7591 u28 28),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4925 u100 100),(R Z7763 u28 28),(R u65 Z67 65)⟩,⟨(R Z1044 u29 29),Z5639,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2194,Z6644,Z2194,Z2194⟩,⟨Z3351,Z7106,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5196 u90 90) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1217 120),Z6026,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 Z2455 48),Z6775,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3611,Z7268,Z3611,Z3611⟩⟩,⟨⟨Z599,(R (R (R Z5332 u29 29) u90 90) u93 93),Z599,Z599⟩,⟨Z1614,Z6208,Z1614,Z1614⟩,⟨(R u120 Z2703 120),Z6860,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3823,(R Z7486 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u48 Z768 48),(R Z5477 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1820,(R Z6410 u28 28),Z1820,Z1820⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6965,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4275 u90 90),(R Z7616 u52 52),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4947 u90 90),Z7799,(R u20 Z157 20)⟩,⟨(R Z1097 u30 30),Z5774,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2250,(R Z6710 u52 52),Z2250,Z2250⟩,⟨Z3415,(R Z7143 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5223 u29 29) u93 93) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1353,Z6076,Z1353,Z1353⟩,⟨(R u121 Z2541 121),Z6795,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3652,Z7329,Z3652,Z3652⟩⟩,⟨⟨Z657,(R (R Z5357 u90 90) u100 100),Z657,Z657⟩,⟨(R Z1656 u128 128),Z6252,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2770 u118 118),Z6886,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3866,(R Z7524 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5522 u29 29) u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1902 102),Z6464,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z3046 121),(R Z6995 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4371 u29 29) u93 93),Z7663,(R (R Z4371 u29 29) u93 93),(R (R Z4371 u29 29) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4384 u29 29) u93 93),Z7684,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5528 u29 29) u93 93) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6486 u52 52),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7006,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4957 u107 107),Z7814,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R Z5794 u107 107),Z1104,Z1104⟩,⟨(R u76 Z2284 76),Z6716,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3427,Z7155,Z3427,Z3427⟩⟩,⟨⟨Z473,(R (R Z5230 u29 29) u93 93),Z473,Z473⟩,⟨(R Z1362 u28 28),(R Z6096 u52 52),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2550 121),(R Z6804 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3661,(R Z7355 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z677 u30 30),(R Z5376 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),Z6268,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6891 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3876,(R Z7530 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4430,Z7715,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z5564 u29 29) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2089 57),(R Z6542 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z7034 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z294 u72 72),Z4981,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u7 Z1135 7),Z5960,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2345,Z6737,Z2345,Z2345⟩,⟨Z3503,(R Z7200 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z545 u107 107),Z5275,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1390,Z6134,Z1390,Z1390⟩,⟨(R Z2608 u118 118),Z6825,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3733,Z7402,Z3733,Z3733⟩⟩,⟨⟨Z701,(R (R Z5423 u29 29) u93 93),Z701,Z701⟩,⟨Z1726,Z6316,Z1726,Z1726⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6920,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z4062,(R Z7566 u52 52),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4602 u107 107),(R Z7745 u28 28),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),Z5613,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2164,Z6592,Z2164,Z2164⟩,⟨Z3321,Z7078,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R Z5025 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z6002,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,Z6757,Z2401,Z2401⟩,⟨Z3564,Z7245,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5315 u90 90) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 Z1562 63),Z6184,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2649,(R Z6847 u28 28),Z2649,Z2649⟩,⟨Z3783,(R Z7446 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z736 71),(R Z5450 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,Z6372,Z1773,Z1773⟩,⟨(R u121 Z2956 121),Z6946,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4221,Z7598,Z4221,Z4221⟩⟩⟩,⟨⟨⟨Z87,Z4932,(R (R Z7768 u28 28) u52 52),Z87⟩,⟨Z1056,(R Z5667 u100 100),Z1056,Z1056⟩,⟨Z2207,Z6664,Z2207,Z2207⟩,⟨Z3373,Z7120,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R Z5203 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z6040,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6783 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3618,(R Z7288 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5340 u90 90) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1634,Z6224,Z1634,Z1634⟩,⟨Z2723,Z6868,Z2723,Z2723⟩,⟨Z3835,(R Z7499 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z787,Z5494,Z787,Z787⟩,⟨(R (R Z1841 u40 40) u52 52),Z6422,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z3018,Z6976,Z3018,Z3018⟩,⟨(R Z4294 u90 90),(R Z7628 u52 52),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4391 u29 29) u93 93),(R Z7693 u28 28),(R u1 Z11 1)⟩,⟨(R u20 Z866 20),(R (R Z5545 u29 29) u93 93),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6500,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3105,Z7012,Z3105,Z3105⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4962,(R Z7828 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,Z5823,Z1110,Z1110⟩,⟨Z2304,Z6720,Z2304,Z2304⟩,⟨Z3443,Z7167,Z3443,Z3443⟩⟩,⟨⟨Z484,(R Z5238 u107 107),Z484,Z484⟩,⟨(R Z1366 u28 28),Z6106,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2567,Z6809,Z2567,Z2567⟩,⟨Z3668,(R Z7361 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z682,(R (R Z5384 u90 90) u107 107),Z682,Z682⟩,⟨(R u1 Z1675 1),(R Z6286 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2839 63),Z6895,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3880,Z7542,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4474 u100 100),Z7729,(R u65 Z28 65)⟩,⟨(R u20 Z918 20),(R (R Z5577 u29 29) u93 93),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u121 Z2117 121),(R Z6554 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z7051 u52 52),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4986,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5970,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6744,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3515,Z7208,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z576 76),(R Z5281 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1426 76),Z6148,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2625,Z6832,Z2625,Z2625⟩,⟨Z3756,Z7410,Z3756,Z3756⟩⟩,⟨⟨Z705,(R (R Z5429 u29 29) u93 93),Z705,Z705⟩,⟨(R u102 Z1743 102),Z6334,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2941 57),Z6925,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4081,Z7580,Z4081,Z4081⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4636,(R Z7750 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z976 20),(R Z5620 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2180,Z6602,Z2180,Z2180⟩,⟨Z3325,Z7095,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z342 7),Z5034,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z6013,Z1182,Z1182⟩,⟨(R u63 Z2413 63),(R Z6762 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3570,(R (R Z7255 u28 28) u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z592 76),(R Z5321 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1600 u93 93),(R Z6194 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2662,Z6852,Z2662,Z2662⟩,⟨Z3789,(R Z7459 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z745 71),Z5467,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,Z6392,Z1790,Z1790⟩,⟨(R u121 Z2960 121),Z6955,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4240,Z7605,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4938 u29 29) u90 90) u93 93),Z7778,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5753 u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2213,Z6690,Z2213,Z2213⟩,⟨Z3384,Z7127,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R Z5210 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6056,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2507,Z6787,Z2507,Z2507⟩,⟨Z3633,Z7298,Z3633,Z3633⟩⟩,⟨⟨Z647,(R Z5346 u90 90),Z647,Z647⟩,⟨Z1640,Z6232,Z1640,Z1640⟩,⟨(R Z2744 u61 61),Z6878,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3858,(R Z7512 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z811,(R (R Z5511 u29 29) u93 93),Z811,Z811⟩,⟨Z1871,Z6434,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z6983,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4316 u29 29) u93 93),(R Z7632 u52 52),(R (R Z4316 u29 29) u93 93),(R (R Z4316 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4402 u29 29) u93 93),Z7701,(R u1 Z15 1)⟩,⟨(R u20 Z877 20),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1990 7),Z6512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u128 128),(R Z7020 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z247,(R (R Z4969 u29 29) u93 93),(R Z7842 u52 52),Z247⟩,⟨Z1119,Z5833,Z1119,Z1119⟩,⟨(R Z2318 u61 61),Z6727,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3451,Z7179,Z3451,Z3451⟩⟩,⟨⟨(R Z514 u12 12),Z5245,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,Z6116,Z1375,Z1375⟩,⟨(R Z2584 u52 52),Z6814,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3710,Z7373,Z3710,Z3710⟩⟩,⟨⟨Z687,(R Z5392 u90 90),Z687,Z687⟩,⟨(R u65 Z1695 65),Z6296,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2848 u56 56),Z6900,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3884,Z7549,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4506 u100 100),(R Z7735 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z926 20),(R (R Z5589 u100 100) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2131 u107 107),(R (R Z6562 u28 28) u52 52),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7060,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5012 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z5980,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6748,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3522,Z7219,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z580 76),Z5288,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6162 u52 52),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2634 u52 52),Z6838,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,Z7416,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z714 7),Z5435,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1756 102),Z6348,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6931,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4090,(R Z7588 u28 28),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4921 u90 90),(R Z7755 u28 28),(R u65 Z64 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5627,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2187,Z6628,Z2187,Z2187⟩,⟨Z3337,Z7100,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z396 1),(R Z5193 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u20 Z1199 20),Z6020,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6769 u28 28),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3579,Z7262,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R (R Z5328 u29 29) u90 90) u93 93) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1604 u127 127),Z6202,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u120 Z2693 120),Z6856,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3805,(R Z7472 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z751 71),(R Z5473 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6404,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2964 121),Z6962,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4260 u29 29) u90 90) u93 93),Z7611,(R (R (R Z4260 u29 29) u90 90) u93 93),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4943 u90 90) u107 107),(R Z7792 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5762,Z1079,Z1079⟩,⟨Z2245,Z6700,Z2245,Z2245⟩,⟨Z3390,(R Z7134 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z446,Z5217,Z446,Z446⟩,⟨(R Z1312 u28 28),Z6068,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2518 57),Z6792,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7310 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z652,(R (R Z5353 u90 90) u100 100),Z652,Z652⟩,⟨Z1649,Z6242,Z1649,Z1649⟩,⟨(R Z2766 u118 118),(R Z6883 u52 52),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3862,(R Z7520 u52 52),Z3862,Z3862⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5516 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1894 u38 38),Z6452,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3032 57),(R Z6990 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4334 u107 107),(R Z7649 u28 28),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4407 u29 29) u93 93),Z7708,(R u65 Z19 65)⟩,⟨Z897,(R (R (R Z5557 u29 29) u93 93) u107 107),Z897,Z897⟩,⟨(R u7 Z1996 7),(R Z6528 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7026,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z290,(R (R Z4974 u29 29) u93 93),Z290,Z290⟩,⟨(R Z1127 u118 118),Z5950,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,⟨Z3470,Z7188,Z3470,Z3470⟩⟩,⟨⟨Z519,Z5269,Z519,Z519⟩,⟨Z1384,Z6124,Z1384,Z1384⟩,⟨Z2590,Z6818,Z2590,Z2590⟩,⟨Z3716,Z7396,Z3716,Z3716⟩⟩,⟨⟨Z695,(R (R Z5418 u29 29) u93 93),Z695,Z695⟩,⟨(R u65 Z1704 65),Z6308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6915 u52 52),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3899,(R Z7555 u52 52),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4582,(R Z7740 u28 28),(R u1 Z36 1)⟩,⟨Z958,(R Z5608 u107 107),Z958,Z958⟩,⟨Z2157,Z6576,Z2157,Z2157⟩,⟨Z3317,(R Z7072 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),Z5017,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5992 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2384 126),Z6752,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,(R Z7225 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z584 76),Z5305,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6176,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2645,(R Z6842 u28 28),Z2645,Z2645⟩,⟨Z3776,Z7437,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5445 u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z6360,Z1765,Z1765⟩,⟨(R u121 Z2952 121),Z6938,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4102,(R Z7593 u28 28),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4927,(R (R Z7764 u28 28) u52 52),(R u65 Z68 65)⟩,⟨Z1046,Z5645,Z1046,Z1046⟩,⟨Z2196,(R Z6646 u52 52),Z2196,Z2196⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z405 1),(R Z5198 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 Z1223 120),Z6028,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2458 48),Z6779,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3613,(R Z7270 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z606,(R (R (R Z5334 u29 29) u90 90) u93 93),Z606,Z606⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6212,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6861 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3824,(R Z7491 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u48 Z774 48),(R Z5479 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1822,(R Z6412 u28 28),Z1822,Z1822⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6968,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4278 u90 90) u107 107),Z7619,(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4952 u29 29) u93 93),(R Z7801 u52 52),(R u20 Z160 20)⟩,⟨(R Z1098 u30 30),Z5777,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u48 Z2253 48),(R Z6712 u52 52),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3417,Z7148,Z3417,Z3417⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5225 u29 29) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1355,Z6080,Z1355,Z1355⟩,⟨(R u121 Z2542 121),(R Z6796 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,(R Z7333 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z661,(R (R Z5358 u90 90) u100 100),Z661,Z661⟩,⟨(R Z1657 u128 128),(R Z6254 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2771,Z6887,Z2771,Z2771⟩,⟨Z3868,(R Z7525 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1903 102),Z6468,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z3048 121),(R (R Z6999 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4373 u29 29) u93 93) u100 100),(R Z7665 u52 52),(R (R (R Z4373 u29 29) u93 93) u100 100),(R (R (R Z4373 u29 29) u93 93) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4386 u29 29) u93 93) u107 107),(R Z7688 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6488 u52 52),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7007 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4958,(R Z7817 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5802 u107 107),Z1105,Z1105⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6717,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3428,(R Z7156 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5231 u29 29) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),Z6100,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2551 121),Z6806,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3663,(R Z7356 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z679,(R Z5377 u90 90),Z679,Z679⟩,⟨(R u1 Z1668 1),Z6272,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2825,Z6892,Z2825,Z2825⟩,⟨Z3877,Z7532,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4434 u107 107),(R Z7716 u52 52),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5572 u29 29) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),(R Z6544 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3199 126),Z7035,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4982 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z5962,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,(R Z6738 u28 28),Z2346,Z2346⟩,⟨Z3505,Z7202,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z573 76),(R Z5277 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1391,Z6136,Z1391,Z1391⟩,⟨(R Z2611 u118 118),(R Z6829 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3735,Z7404,Z3735,Z3735⟩⟩,⟨⟨Z702,(R (R Z5425 u29 29) u93 93),Z702,Z702⟩,⟨(R Z1734 u38 38),Z6320,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6922 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R (R Z4067 u29 29) u93 93),(R Z7568 u28 28),(R (R Z4067 u29 29) u93 93),(R (R Z4067 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4603 u107 107),(R (R Z7746 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z969,Z5615,Z969,Z969⟩,⟨Z2166,(R Z6594 u52 52),Z2166,Z2166⟩,⟨Z3322,(R Z7080 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),Z5030,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z6004,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2402 48),Z6758,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3566,(R Z7246 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z589 76),(R Z5317 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1574 u29 29),Z6188,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2658,Z6848,Z2658,Z2658⟩,⟨Z3784,(R Z7449 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z739 71),(R Z5452 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1779,Z6376,Z1779,Z1779⟩,⟨(R u121 Z2957 121),Z6948,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4224,Z7601,Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z88,Z4933,Z7769,Z88⟩,⟨(R Z1070 u93 93),(R Z5670 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2209,(R Z6666 u52 52),Z2209,Z2209⟩,⟨Z3375,Z7121,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R Z5206 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z6044,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),Z6784,(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3619,(R Z7290 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z629,(R Z5342 u90 90),Z629,Z629⟩,⟨Z1635,(R Z6226 u52 52),Z1635,Z1635⟩,⟨Z2731,Z6870,Z2731,Z2731⟩,⟨Z3839,(R Z7502 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R u76 Z790 76),Z5495,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1842 u52 52),Z6424,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6978,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4296 u90 90),Z7629,(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4392 u29 29) u93 93),(R Z7694 u28 28),(R u1 Z12 1)⟩,⟨(R u20 Z868 20),(R (R Z5546 u29 29) u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6502,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3106,(R Z7014 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4964,Z7829,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,Z5826,Z1113,Z1113⟩,⟨Z2310,(R Z6721 u28 28),Z2310,Z2310⟩,⟨Z3445,(R Z7168 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z491 u90 90),Z5239,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1369,Z6108,Z1369,Z1369⟩,⟨Z2579,Z6810,Z2579,Z2579⟩,⟨Z3670,Z7364,Z3670,Z3670⟩⟩,⟨⟨Z683,(R (R Z5385 u90 90) u107 107),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z6288 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2840 63),Z6897,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3881,(R Z7544 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4478 u100 100) u107 107),Z7731,(R u65 Z29 65)⟩,⟨(R u20 Z919 20),(R (R Z5579 u29 29) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u121 Z2119 121),(R Z6556 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7057,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4989,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5972,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2354 62),Z6745,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3517,(R Z7213 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z577 76),(R Z5283 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1427,Z6154,Z1427,Z1427⟩,⟨Z2629,Z6833,Z2629,Z2629⟩,⟨Z3758,Z7412,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z707 7),(R Z5431 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1744 102),Z6340,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4082,Z7581,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4642,(R Z7751 u28 28),(R u1 Z45 1)⟩,⟨(R u20 Z982 20),(R Z5621 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2183,Z6614,Z2183,Z2183⟩,⟨Z3326,Z7096,Z3326,Z3326⟩⟩,⟨⟨Z387,Z5042,Z387,Z387⟩,⟨(R u20 Z1187 20),Z6014,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u63 Z2415 63),Z6763,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3572,(R Z7256 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z593 76),(R Z5322 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6196 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2663,Z6853,Z2663,Z2663⟩,⟨Z3792,(R Z7466 u52 52),Z3792,Z3792⟩⟩,⟨⟨(R u71 Z746 71),Z5468,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R Z6394 u52 52),Z1791,Z1791⟩,⟨(R u121 Z2961 121),(R Z6957 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4246,Z7606,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4939 u90 90),Z7779,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5755 u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2242,Z6692,Z2242,Z2242⟩,⟨Z3385,(R Z7129 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),Z5212,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,Z6060,Z1296,Z1296⟩,⟨(R u57 Z2509 57),Z6789,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3637,Z7299,Z3637,Z3637⟩⟩,⟨⟨(R Z649 u93 93),(R Z5347 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1643,Z6234,Z1643,Z1643⟩,⟨(R Z2745 u61 61),(R Z6879 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3859,Z7514,Z3859,Z3859⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z6440,Z1885,Z1885⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6984,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4322 u100 100),(R Z7633 u28 28),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4403 u29 29) u93 93),(R Z7703 u52 52),(R u1 Z16 1)⟩,⟨(R u20 Z879 20),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1992 7),Z6518,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u128 128),Z7021,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z268,(R (R (R Z4970 u29 29) u93 93) u107 107),(R Z7849 u52 52),Z268⟩,⟨(R Z1124 u118 118),Z5853,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2319 u61 61),Z6728,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3452,Z7180,Z3452,Z3452⟩⟩,⟨⟨(R Z515 u12 12),(R Z5253 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1376,Z6118,Z1376,Z1376⟩,⟨Z2585,Z6815,Z2585,Z2585⟩,⟨Z3712,Z7379,Z3712,Z3712⟩⟩,⟨⟨Z689,(R Z5395 u90 90),Z689,Z689⟩,⟨(R u65 Z1698 65),Z6298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2852 120),Z6908,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3885,(R Z7550 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4554 u107 107),(R Z7737 u28 28),(R u65 Z33 65)⟩,⟨Z928,(R Z5592 u100 100),Z928,Z928⟩,⟨Z2136,(R (R Z6564 u28 28) u52 52),Z2136,Z2136⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7061,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z5013,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2367 62),Z6749,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3524,Z7220,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z581 76),Z5290,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1541 126),Z6168,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2635 u52 52),(R Z6839 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z7419,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z716 7),Z5437,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1757 102),Z6352,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2949 121),Z6933,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4091,(R Z7589 u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4922,(R Z7756 u28 28),(R u65 Z65 65)⟩,⟨Z1023,Z5630,Z1023,Z1023⟩,⟨Z2188,Z6632,Z2188,Z2188⟩,⟨Z3339,Z7101,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u56 56),(R Z6022 u52 52),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6771,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3609,Z7265,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6204,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2694,Z6857,Z2694,Z2694⟩,⟨Z3806,Z7483,Z3806,Z3806⟩⟩,⟨⟨Z754,(R Z5475 u107 107),Z754,Z754⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6408,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6963,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4266 u90 90) u100 100),Z7614,(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4944 u90 90),(R Z7794 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5763,Z1082,Z1082⟩,⟨(R u48 Z2247 48),(R Z6704 u52 52),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3412,(R (R Z7135 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z457,Z5218,Z457,Z457⟩,⟨(R (R Z1314 u28 28) u30 30),Z6072,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),Z6793,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7322 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z653,(R (R (R Z5354 u90 90) u100 100) u107 107),Z653,Z653⟩,⟨(R Z1654 u128 128),Z6244,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2767 u118 118),Z6884,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3863,(R Z7522 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5517 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1895 u38 38),(R Z6456 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3033 57),(R Z6993 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4350,(R (R Z7650 u28 28) u52 52),Z4350,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4408 u29 29) u93 93),(R Z7710 u52 52),(R u65 Z20 65)⟩,⟨Z909,(R (R Z5560 u29 29) u93 93),Z909,Z909⟩,⟨(R u7 Z1997 7),Z6532,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7031,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4975 u29 29) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1128 u118 118),Z5954,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2339,Z6732,Z2339,Z2339⟩,⟨Z3471,(R Z7192 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z520 76),Z5271,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1385,Z6128,Z1385,Z1385⟩,⟨Z2596,(R Z6819 u28 28),Z2596,Z2596⟩,⟨Z3718,Z7398,Z3718,Z3718⟩⟩,⟨⟨Z696,(R (R (R Z5419 u29 29) u93 93) u100 100),Z696,Z696⟩,⟨Z1706,(R Z6310 u28 28),Z1706,Z1706⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6916,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨(R Z3939 u107 107),Z7561,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4590 u107 107),(R Z7741 u28 28),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z5609,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2159,Z6580,Z2159,Z2159⟩,⟨Z3318,Z7073,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z330 71),(R Z5021 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5996,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6753,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3545,Z7240,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z585 76),Z5308,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨Z2646,(R Z6844 u28 28),Z2646,Z2646⟩,⟨Z3778,Z7440,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z723 7),(R Z5446 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R Z6362 u28 28),Z1767,Z1767⟩,⟨(R u121 Z2953 121),Z6939,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4114,(R Z7594 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4928 u107 107),(R Z7765 u28 28),(R u65 Z69 65)⟩,⟨(R Z1047 u29 29),Z5648,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2198,(R Z6648 u52 52),Z2198,Z2198⟩,⟨Z3353,(R Z7108 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5199 u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6030,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u48 Z2461 48),Z6780,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3614,Z7274,Z3614,Z3614⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5335 u29 29) u90 90) u93 93),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6218,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2719,Z6865,Z2719,Z2719⟩,⟨Z3825,Z7493,Z3825,Z3825⟩⟩,⟨⟨(R u48 Z778 48),Z5482,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1827,Z6416,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6969 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4282 u90 90),(R Z7621 u52 52),(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4953,(R Z7806 u52 52),(R Z163 u12 12)⟩,⟨(R Z1101 u30 30),(R Z5790 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 Z2254 48),Z6713,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3422,(R Z7150 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5226 u29 29) u93 93) u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1358,Z6086,Z1358,Z1358⟩,⟨(R u121 Z2544 121),Z6799,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3654,Z7334,Z3654,Z3654⟩⟩,⟨⟨Z663,(R (R Z5361 u90 90) u100 100),Z663,Z663⟩,⟨(R Z1658 u128 128),(R Z6256 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 Z2777 62),Z6888,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,(R Z7527 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5524 u29 29) u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1905 102),Z6472,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z3059 121),(R Z7000 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4374 u29 29) u93 93) u100 100),Z7669,(R (R (R Z4374 u29 29) u93 93) u100 100),(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4387 u29 29) u93 93) u107 107),(R Z7689 u28 28),(R u1 Z7 1)⟩,⟨Z859,(R (R (R Z5542 u29 29) u93 93) u107 107),Z859,Z859⟩,⟨(R u102 Z1957 102),Z6492,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7008,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4960,(R Z7821 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R Z5805 u107 107),Z1107,Z1107⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3430,(R Z7161 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5233 u29 29) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1364 u28 28),Z6102,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2556,Z6807,Z2556,Z2556⟩,⟨Z3665,(R Z7359 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z680,(R Z5380 u90 90),Z680,Z680⟩,⟨(R u1 Z1672 1),Z6278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2836 63),Z6893,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3878,Z7535,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4450,Z7727,(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5573 u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z6546 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z7036 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4983,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5964,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2347,Z6741,Z2347,Z2347⟩,⟨Z3509,Z7204,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z574 76),(R Z5279 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1392,Z6138,Z1392,Z1392⟩,⟨(R Z2612 u118 118),Z6830,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3737,Z7407,Z3737,Z3737⟩⟩,⟨⟨Z703,(R (R Z5426 u29 29) u93 93),Z703,Z703⟩,⟨(R Z1735 u38 38),Z6324,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2939 57),Z6923,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4068 u29 29) u93 93),Z7577,(R (R Z4068 u29 29) u93 93),(R (R Z4068 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4614 u107 107),(R Z7747 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z971 20),(R Z5617 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2171,(R Z6596 u52 52),Z2171,Z2171⟩,⟨Z3323,(R Z7085 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z339 7),Z5031,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z6006,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6760,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3568,(R Z7250 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5318 u90 90) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1584,Z6190,Z1584,Z1584⟩,⟨Z2660,Z6849,Z2660,Z2660⟩,⟨Z3786,(R Z7450 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z740 71),(R Z5464 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1787,Z6380,Z1787,Z1787⟩,⟨(R u121 Z2958 121),(R Z6949 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4236,Z7602,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4935,Z7772,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,(R (R Z5678 u100 100) u107 107),Z1072,Z1072⟩,⟨Z2210,(R Z6668 u52 52),Z2210,Z2210⟩,⟨Z3376,Z7122,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5208 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z6048,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6785,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3620,Z7294,Z3620,Z3620⟩⟩,⟨⟨Z632,(R (R Z5343 u90 90) u107 107),Z632,Z632⟩,⟨Z1637,(R Z6228 u52 52),Z1637,Z1637⟩,⟨Z2735,(R Z6872 u52 52),Z2735,Z2735⟩,⟨Z3840,Z7505,Z3840,Z3840⟩⟩,⟨⟨(R u76 Z796 76),Z5499,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6428,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z3020 57),Z6979,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4306 u90 90),(R Z7630 u52 52),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4399 u29 29) u93 93),(R (R Z7695 u28 28) u52 52),(R u1 Z13 1)⟩,⟨Z873,(R (R Z5547 u29 29) u93 93),Z873,Z873⟩,⟨(R u102 Z1968 102),Z6504,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3107,Z7016,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4966 u29 29) u93 93),(R Z7830 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5828,Z1114,Z1114⟩,⟨Z2313,Z6723,Z2313,Z2313⟩,⟨Z3446,(R Z7170 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z493,Z5241,Z493,Z493⟩,⟨Z1372,Z6112,Z1372,Z1372⟩,⟨(R Z2581 u52 52),Z6811,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3707,Z7367,Z3707,Z3707⟩⟩,⟨⟨Z684,(R (R Z5388 u90 90) u107 107),Z684,Z684⟩,⟨(R u65 Z1692 65),Z6292,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2842 63),Z6898,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3882,Z7546,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4490 u100 100),(R Z7733 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),(R (R Z5582 u29 29) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u121 Z2126 121),(R Z6558 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3230 63),(R Z7058 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4992 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5976,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2358 62),(R Z6746 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3519,Z7216,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z578 76),Z5286,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1430 76),Z6156,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2630,Z6835,Z2630,Z2630⟩,⟨Z3759,(R Z7413 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z710 7),Z5433,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z6342 u52 52),Z1746,Z1746⟩,⟨(R u57 Z2946 57),Z6928,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4083,Z7584,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4674,(R (R Z7752 u28 28) u52 52),(R u65 Z62 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5623 u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2185,Z6620,Z2185,Z2185⟩,⟨Z3327,(R Z7097 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z389 1),Z5043,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1193 20),Z6016,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6764,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3574,Z7258,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z594 76),(R Z5325 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6198,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2664,(R Z6854 u52 52),Z2664,Z2664⟩,⟨Z3801,Z7470,Z3801,Z3801⟩⟩,⟨⟨(R u71 Z748 71),Z5469,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z6396 u52 52),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2962 121),Z6960,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4254 u90 90),Z7608,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4940 u90 90) u100 100),(R Z7780 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5756 u107 107),Z1076,Z1076⟩,⟨(R u48 Z2243 48),(R Z6694 u52 52),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3386,(R Z7130 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z436,(R Z5213 u107 107),Z436,Z436⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6062 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),Z6790,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7300,Z3642,Z3642⟩⟩,⟨⟨(R Z650 u93 93),(R Z5348 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1644,Z6236,Z1644,Z1644⟩,⟨Z2761,Z6880,Z2761,Z2761⟩,⟨Z3860,Z7515,Z3860,Z3860⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5513 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R Z6444 u52 52),Z1888,Z1888⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6985,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4324 u100 100),(R Z7643 u28 28),(R Z4324 u100 100),(R Z4324 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4404 u29 29) u93 93),Z7705,(R u1 Z17 1)⟩,⟨Z882,(R (R (R Z5554 u29 29) u93 93) u107 107),Z882,Z882⟩,⟨(R u7 Z1993 7),Z6520,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u128 128),Z7024,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4971 u29 29) u93 93),(R Z7851 u52 52),(R Z269 u38 38)⟩,⟨(R Z1125 u118 118),Z5898,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2320 u61 61),(R Z6729 u52 52),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3458,Z7181,Z3458,Z3458⟩⟩,⟨⟨(R Z517 u12 12),(R Z5256 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1378,Z6120,Z1378,Z1378⟩,⟨(R Z2586 u52 52),(R Z6816 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3713,Z7380,Z3713,Z3713⟩⟩,⟨⟨Z690,(R Z5403 u90 90),Z690,Z690⟩,⟨(R u65 Z1700 65),Z6300,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2855 120),Z6909,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3886,Z7551,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4555 u107 107),(R Z7738 u28 28),(R u65 Z34 65)⟩,⟨Z943,(R Z5593 u100 100),Z943,Z943⟩,⟨Z2145,(R Z6568 u28 28),Z2145,Z2145⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7064,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z5015,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5988,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2380 126),Z6750,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,Z7223,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z582 76),Z5298,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),Z6172,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2637 u52 52),(R Z6840 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3764,(R Z7421 u52 52),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z719 7),Z5438,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z6356,Z1758,Z1758⟩,⟨(R u121 Z2950 121),(R Z6936 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4092,(R Z7590 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4923 u29 29) u93 93),(R (R Z7757 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z1027,Z5638,Z1027,Z1027⟩,⟨Z2193,Z6638,Z2193,Z2193⟩,⟨Z3341,(R Z7105 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z402 1),(R Z5195 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1212 120),(R Z6024 u52 52),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6773,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3610,Z7266,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R (R Z5331 u29 29) u90 90) u93 93) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1606,Z6206,Z1606,Z1606⟩,⟨(R u120 Z2697 120),Z6859,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3811,Z7485,Z3811,Z3811⟩⟩,⟨⟨Z758,(R Z5476 u107 107),Z758,Z758⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6409 u28 28),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6964,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4274 u90 90),Z7615,(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z4946 u90 90),(R Z7796 u52 52),Z141⟩,⟨Z1088,Z5766,Z1088,Z1088⟩,⟨(R u48 Z2248 48),Z6708,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3413,(R Z7136 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z459,(R (R Z5222 u29 29) u93 93),Z459,Z459⟩,⟨Z1341,Z6074,Z1341,Z1341⟩,⟨(R u121 Z2538 121),Z6794,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,Z7324,Z3651,Z3651⟩⟩,⟨⟨Z654,(R (R Z5355 u90 90) u100 100),Z654,Z654⟩,⟨(R Z1655 u128 128),Z6248,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2769 u118 118),Z6885,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3864,(R Z7523 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5519 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z6460,Z1897,Z1897⟩,⟨(R u57 Z3034 57),(R Z6994 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4362,(R Z7651 u28 28),Z4362,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4415 u29 29) u93 93),Z7711,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5561 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,(R Z6536 u28 28),Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z7032 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4977 u29 29) u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,Z5956,Z1129,Z1129⟩,⟨Z2342,Z6733,Z2342,Z2342⟩,⟨Z3472,Z7194,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z522 76),Z5272,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1388,(R Z6130 u28 28),Z1388,Z1388⟩,⟨Z2602,Z6820,Z2602,Z2602⟩,⟨Z3719,Z7400,Z3719,Z3719⟩⟩,⟨⟨Z699,(R (R Z5421 u29 29) u93 93),Z699,Z699⟩,⟨Z1712,(R Z6312 u28 28),Z1712,Z1712⟩,⟨(R u120 Z2911 120),Z6917,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3967,(R Z7562 u52 52),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4591 u107 107),(R Z7742 u28 28),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z5611,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2161,Z6586,Z2161,Z2161⟩,⟨Z3319,Z7074,Z3319,Z3319⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5023 u107 107),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u71 Z1169 71),Z5998,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2393 126),(R Z6754 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7241,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1558,Z6180,Z1558,Z1558⟩,⟨Z2647,(R Z6845 u28 28),Z2647,Z2647⟩,⟨Z3780,(R Z7442 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z725 7),(R Z5448 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R Z6364 u28 28),Z1770,Z1770⟩,⟨(R u121 Z2954 121),Z6942,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4199 u29 29) u93 93),(R (R Z7595 u28 28) u52 52),(R (R Z4199 u29 29) u93 93),(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4929,(R (R Z7766 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R Z1049 u29 29),(R (R Z5663 u100 100) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2202,Z6652,Z2202,Z2202⟩,⟨Z3355,(R Z7116 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R Z5200 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z6032,Z1235,Z1235⟩,⟨(R u48 Z2467 48),Z6781,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3615,Z7275,Z3615,Z3615⟩⟩,⟨⟨Z621,(R (R (R Z5336 u29 29) u90 90) u93 93),Z621,Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6220,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2720,Z6866,Z2720,Z2720⟩,⟨Z3830,Z7494,Z3830,Z3830⟩⟩,⟨⟨(R Z779 u12 12),Z5483,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1833,Z6418,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6970,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4283 u90 90),Z7622,(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4954 u100 100),Z7812,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1102 u30 30),(R Z5791 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2256,Z6714,Z2256,Z2256⟩,⟨Z3424,Z7152,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5227 u29 29) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1360,Z6092,Z1360,Z1360⟩,⟨(R u121 Z2547 121),Z6800,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z7345,Z3656,Z3656⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5373 u90 90) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1659,Z6260,Z1659,Z1659⟩,⟨(R u62 Z2781 62),Z6889,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3874,(R Z7528 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5526 u29 29) u93 93) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u103 103),Z6478,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7002,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R (R (R Z4375 u29 29) u93 93) u100 100),Z7682,(R (R (R Z4375 u29 29) u93 93) u100 100),(R (R (R Z4375 u29 29) u93 93) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37917 ok37917)
