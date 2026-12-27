import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s18899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6443040826) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 1071957877524906022) (lf 783720904639398026) (lf 783720904639398026)) (lf 121510666272924) (lf 3539325)) (node (node (lf 112710479126669) (lf 8559919828922833928200) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 7315726417) (lf 85766739132444)) (node (node (lf 10256632915856606773254) (lf 7010456379322219577356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 141300197630113) (lf 3178765) (lf 112155286781992)) (node (node (lf 10671579287) (lf 891813891356016662) (lf 10671579287) (lf 10671579287)) (lf 14027448523) (lf 3547567) (lf 100063611633716))) (node (node (node (lf 1335443) (lf 105558754000960) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 936857586492899398) (lf 103915460059301) (lf 103915460059301)) (lf 1900708) (lf 85769960259595)) (node (node (lf 1302667) (lf 6051207670890045292552) (lf 1302667) (lf 1302667)) (lf 11437512780695877238806) (lf 2023603) (lf 85769960456220)) (node (node (lf 1515681) (lf 7674701295563557027852) (lf 1515681) (lf 1515681)) (lf 1679493) (lf 3326231) (lf 8053751848)) (node (node (lf 12953329823) (lf 7305703371390492999706) (lf 12953329823) (lf 12953329823)) (lf 6510223433) (lf 3178833) (lf 112155286896692))) (node (node (node (lf 11074183301) (lf 8053751880) (lf 11074183301) (lf 11074183301)) (lf 4228243499) (lf 8121032807) (lf 119852807651339)) (node (node (lf 3288473609) (lf 7305631303900850290696) (lf 3288473609) (lf 3288473609)) (lf 12953559197) (lf 1693419988264583272) (lf 864776895194464284)) (node (node (lf 18143888236565) (lf 7674566191972782178324) (lf 18143888236565) (lf 18143888236565)) (lf 99739700883462732043010058) (lf 3227941) (lf 94563637608492)) (node (node (lf 29140078370853) (lf 7305703374689027883040) (lf 29140078370853) (lf 29140078370853)) (lf 14698569923) (lf 3277151) (lf 126450683084852))) (node (node (node (lf 9740205152083120300038) (lf 1035947769116541018) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288719401) (lf 892973) (lf 105562176651328)) (node (node (lf 1204243) (lf 891813890416492552) (lf 1204243) (lf 1204243)) (lf 105565935485086) (lf 3227907) (lf 1035913683048071196)) (node (node (lf 8117414155484147122316) (lf 7674737328758622568468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14832738507) (lf 3359031) (lf 981879282807242796)) (node (node (lf 1035923583015338118) (lf 7674638258362913259556) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1558297154224275530) (lf 3252619) (lf 100063611781174)))) (node (node (node (node (lf 548875) (lf 112156629106746) (lf 548875) (lf 548875)) (node (lf 59926672416811) (lf 8560226090190170095654) (lf 59926672416811) (lf 59926672416811)) (lf 6510338079) (lf 3441023)) (node (node (lf 7526974222789667537028) (lf 6051198663690790535176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 100067571941522) (lf 1657385143260479568) (lf 7527046286976412385308)) (node (node (lf 10256632915856606773254) (lf 7010483400919983849484) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 9445602263833815416992) (lf 3326221) (lf 8053538856)) (node (node (lf 14966841503) (lf 7674701301061115166742) (lf 14966841503) (lf 14966841503)) (lf 13893198023) (lf 3260743) (lf 5637619764))) (node (node (node (lf 872488965) (lf 918839885153534016) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 999913478834339920) (lf 97318390243469) (lf 97318390243469)) (lf 108203214782563847118798886) (lf 9060286504)) (node (node (lf 1433735) (lf 828744803935240200) (lf 1433735) (lf 1433735)) (lf 7010591510958326464662) (lf 958549) (lf 7527091322972686172188)) (node (node (lf 50031738724379) (lf 7305586274501646270484) (lf 50031738724379) (lf 50031738724379)) (lf 12027628456416746422278) (lf 3277083) (lf 94562832252972)) (node (node (lf 12953329809) (lf 7453376403172240179226) (lf 12953329809) (lf 12953329809)) (lf 14027440332) (lf 3342673) (lf 8053653556))) (node (node (node (lf 73735) (lf 126451891093576) (lf 73735) (lf 73735)) (lf 7449600047) (lf 66527500754985) (lf 126453166161972)) (node (node (lf 5436219409) (lf 8560009900915381501960) (lf 5436219409) (lf 5436219409)) (lf 35738356244527) (lf 2105565) (lf 864776896805077020)) (node (node (lf 1279039888305635348) (lf 7305658332095684329492) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 120410282221763) (lf 3457321) (lf 94566053527596)) (node (node (lf 11611185285) (lf 936849888300892192) (lf 11611185285) (lf 11611185285)) (lf 186924762046484) (lf 3408225) (lf 100060390441014))) (node (node (node (lf 221195) (lf 855771897982861344) (lf 221195) (lf 221195)) (lf 3288702993) (lf 909391) (lf 6443040775)) (node (node (lf 10403094675) (lf 7674737322161552801800) (lf 10403094675) (lf 10403094675)) (lf 175926223028272) (lf 3350935) (lf 94564442800168)) (node (node (lf 4228128799) (lf 828747003898052630) (lf 4228128799) (lf 4228128799)) (lf 14832738445) (lf 3391803) (lf 981879283209945132)) (node (node (lf 26940786663433) (lf 8191291207615796346916) (lf 26940786663433) (lf 26940786663433)) (lf 122610379350219) (lf 3449251) (lf 981884780365381686)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6443139130) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 891813893100847152) (lf 59926672416805) (lf 59926672416805)) (lf 14967070879) (lf 9060286475)) (node (node (lf 385041) (lf 7010429355525432049672) (lf 385041) (lf 385041)) (lf 11363716796102272647188) (lf 1657384043480219696) (lf 819740897712701468)) (node (node (lf 1237141) (lf 828753600296828940) (lf 1237141) (lf 1237141)) (lf 6644359235) (lf 3260687) (lf 5637734440)) (node (node (lf 53330676293663) (lf 8191291199919214952470) (lf 53330676293663) (lf 53330676293663)) (lf 16040714439) (lf 3490121) (lf 8053538868))) (node (node (node (lf 2483134469) (lf 105561170018368) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 8191291228506517274698) (lf 846771849111306380) (lf 846771849111306380)) (lf 135805324288199) (lf 8053391371)) (node (node (lf 1695919) (lf 8559964864919107715080) (lf 1695919) (lf 1695919)) (lf 9076653868811560468630) (lf 8121147495) (lf 819740902141902876)) (node (node (lf 120407060603027) (lf 828747003763834900) (lf 120407060603027) (lf 120407060603027)) (lf 1035941177349128326) (lf 3490077) (lf 94564442865708)) (node (node (lf 2886000675) (lf 7305649331493499338784) (lf 2886000675) (lf 2886000675)) (lf 14027423888) (lf 3539285) (lf 1035940071326974004))) (node (node (node (lf 1122439) (lf 112158239883340) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 66527500509225) (lf 100064886849590)) (node (node (lf 14026940557) (lf 7010510420318724866056) (lf 14026940557) (lf 14026940557)) (lf 4228341815) (lf 7449862207) (lf 85769960620060)) (node (node (lf 88521223397517) (lf 8781442893991406600212) (lf 88521223397517) (lf 88521223397517)) (lf 14698504387) (lf 3391789) (lf 864785694508711980)) (node (node (lf 56628540153895) (lf 8560181050895361425440) (lf 56628540153895) (lf 56628540153895)) (lf 2023647) (lf 3539297) (lf 1035927976698921014))) (node (node (node (lf 1269899) (lf 5682227753418909384712) (lf 1269899) (lf 1269899)) (lf 106114751766673) (lf 16040911023) (lf 112158239719435)) (node (node (lf 12013756563) (lf 6051198665889813790732) (lf 12013756563) (lf 12013756563)) (lf 106115691421873) (lf 3547567) (lf 119852807651368)) (node (node (lf 6375596059) (lf 7305649325995941199894) (lf 6375596059) (lf 6375596059)) (lf 6376005711) (lf 3277119) (lf 100059450884148)) (node (node (lf 57727649128457) (lf 7305703377987562766374) (lf 57727649128457) (lf 57727649128457)) (lf 999920078253867210) (lf 3187075) (lf 981884780768084022)))) (node (node (node (node (lf 1597573) (lf 119854821228602) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786243596) (lf 8560181059691454447664) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 193520556818464) (lf 85770967253020)) (node (node (lf 1187975) (lf 8559955857719852957704) (lf 1187975) (lf 1187975)) (lf 34638307581975) (lf 811059) (lf 85767544537116)) (node (node (lf 1319061) (lf 8781442889593360089100) (lf 1319061) (lf 1319061)) (lf 13624729795) (lf 3211543) (lf 112156629106728)) (node (node (lf 10625612834976808796176) (lf 7010483408616565243930) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5436465225) (lf 3342667) (lf 981890277923356724))) (node (node (node (lf 1122437) (lf 1035933475465379904) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 1108016365787996326) (lf 94567060471852)) (node (node (lf 2214731789) (lf 6051252706886319079432) (lf 2214731789) (lf 2214731789)) (lf 1414164371814629418) (lf 7986798647) (lf 85767544586268)) (node (node (lf 981871590655615114) (lf 6051252713483388846100) (lf 981871590655615114) (lf 981871590655615114)) (lf 57729796874249) (lf 3244321) (lf 819749695819005996)) (node (node (lf 11476983971) (lf 7305658338692754096160) (lf 11476983971) (lf 11476983971)) (lf 5704933395) (lf 3490139) (lf 126450682986548))) (node (node (node (lf 40134926016521) (lf 126450683084884) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 1949866) (lf 5637619723)) (node (node (lf 11879587985) (lf 7305676339897124077576) (lf 11879587985) (lf 11879587985)) (lf 106115691372703) (lf 210014103650366) (lf 85768350105628)) (node (node (lf 6936696433977169445004) (lf 1044936278552674324) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1495254455284244554) (lf 3424565) (lf 918828887621337132)) (node (node (lf 88859811120685952352403462) (lf 7305658340891777351716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966907031) (lf 3408241) (lf 864791192066850870))) (node (node (node (lf 80999653353768227677749252) (lf 6493884492663606050824) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 105564995960976) (lf 7449976881) (lf 126452897726560)) (node (node (lf 46732801187861) (lf 7674512144379207122956) (lf 46732801187861) (lf 46732801187861)) (lf 106115557171377) (lf 3227913) (lf 100060390408232)) (node (node (lf 10805829787) (lf 7674593214670058078230) (lf 10805829787) (lf 10805829787)) (lf 7449731147) (lf 3440961) (lf 100061195714612)) (node (node (lf 1400875) (lf 909828290939273254) (lf 1400875) (lf 1400875)) (lf 999919527894007962) (lf 3416479) (lf 105558753935418))))) (node (node (node (node (node (lf 286725) (lf 8053653562) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 7674737338654227218470) (lf 1417261) (lf 1417261)) (lf 1826911) (lf 3359103)) (node (node (lf 112711552868493) (lf 5534689829625983565832) (lf 112711552868493) (lf 112711552868493)) (lf 3959873587) (lf 7315726385) (lf 85768349745180)) (node (node (lf 1252017190627065862) (lf 7305604284502109274124) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 7121298999747529801888) (lf 3195149) (lf 5637619752)) (node (node (lf 12819095707) (lf 936849887629803542) (lf 12819095707) (lf 12819095707)) (lf 14027448519) (lf 3162439) (lf 105557411708980))) (node (node (node (lf 1597587) (lf 105559559307328) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1044943977549987910) (lf 95119232770189) (lf 95119232770189)) (lf 1892455) (lf 85771236081692)) (node (node (lf 1433739) (lf 6124994647185017716744) (lf 1433739) (lf 1433739)) (lf 105015777091763) (lf 1728691) (lf 819740897981153308)) (node (node (lf 1515657) (lf 7674737324360576057356) (lf 1515657) (lf 1515657)) (lf 13691797636) (lf 3162395) (lf 119854821228584)) (node (node (lf 10805813393) (lf 891813891624452122) (lf 10805813393) (lf 10805813393)) (lf 53331750363153) (lf 3211601) (lf 5637734452))) (node (node (node (lf 1220741) (lf 119853210615880) (lf 1220741) (lf 1220741)) (lf 7449468971) (lf 7047274569) (lf 119856096297012)) (node (node (lf 5435957257) (lf 7453205256490795139080) (lf 5435957257) (lf 5435957257)) (lf 12684992669) (lf 1693419988264583272) (lf 7527136358968959959068)) (node (node (lf 18143888236557) (lf 7305649324896429572116) (lf 18143888236557) (lf 18143888236557)) (lf 12175202411205714526218) (lf 3162407) (lf 981879282807029804)) (node (node (lf 88253503491431971867082756) (lf 7674638256163890004000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14698569875) (lf 3318163) (lf 8053850164))) (node (node (node (lf 79174032212100) (lf 126451891093600) (lf 79174032212100) (lf 79174032212100)) (lf 4362477615) (lf 7315497005) (lf 105562445086784)) (node (node (lf 1543675923) (lf 909828288926007304) (lf 1543675923) (lf 1543675923)) (lf 105015575691422) (lf 3252619) (lf 85769960816668)) (node (node (lf 8117414157133615890572) (lf 8560181044298291658772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 13758980237) (lf 3424567) (lf 94564443127852)) (node (node (lf 1035927981531652230) (lf 891813892295540772) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1558297154224275482) (lf 3375481) (lf 918834385179476022)))) (node (node (node (node (lf 286739) (lf 1035940071326974010) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 8781587019075087368230) (lf 24741897609229) (lf 24741897609229)) (lf 6376087631) (lf 3506559)) (node (node (lf 7527046280383705464964) (lf 6124985639985762959368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 29140480991253) (lf 1657385143260479536) (lf 774704903452196892)) (node (node (lf 12282224791) (lf 7305631306099873546252) (lf 12282224791) (lf 12282224791)) (lf 1597507) (lf 3162383) (lf 105557948629032)) (node (node (lf 8191210140627843104918) (lf 7674737329858134196246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14966972619) (lf 3342663) (lf 119852807700532))) (node (node (node (lf 1409359877) (lf 981890277923520576) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123812) (lf 1044949475108126800) (lf 846773498580123812) (lf 846773498580123812)) (lf 135805726957799) (lf 112159246352424)) (node (node (lf 1695879) (lf 7305586267904576503816) (lf 1695879) (lf 1695879)) (lf 9076653869361651925142) (lf 958517) (lf 819740899725983772)) (node (node (lf 85231410240267290920763402) (lf 7674521155976508391444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12027736546106338197510) (lf 3375389) (lf 918828887084269612)) (node (node (lf 1335331) (lf 7674737332057157451802) (lf 1335331) (lf 1335331)) (lf 114912791199888) (lf 3391829) (lf 112155823800372))) (node (node (node (lf 188423) (lf 112156629172300) (lf 188423) (lf 188423)) (lf 11879702699) (lf 8121032777) (lf 8053489675)) (node (node (lf 9731940489) (lf 828752500516749320) (lf 9731940489) (lf 9731940489)) (lf 4362592315) (lf 2105533) (lf 864776898415689756)) (node (node (lf 1279038238836817932) (lf 7674593213570546450452) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 13758980291) (lf 3162411) (lf 864785691287486508)) (node (node (lf 94569074278532) (lf 1044936279357980704) (lf 94569074278532) (lf 94569074278532)) (lf 1827027) (lf 3440993) (lf 918834384642457654))) (node (node (node (lf 352267) (lf 101166210785318) (lf 352267) (lf 352267)) (lf 4362477609) (lf 909359) (lf 9060483144)) (node (node (lf 12013707411) (lf 7674755336560062316552) (lf 12013707411) (lf 12013707411)) (lf 175926223028256) (lf 3416479) (lf 4832264232)) (node (node (lf 6375612447) (lf 7305604289999667413014) (lf 6375612447) (lf 6375612447)) (lf 990906280989769868) (lf 3440955) (lf 981879284820557868)) (node (node (lf 57727649128487) (lf 8781587017975575740452) (lf 57727649128487) (lf 57727649128487)) (lf 121510733439179) (lf 3473785) (lf 100062001266742)))) (node (node (node (node (lf 1106053) (lf 126450682986554) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 936849889374634032) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 122610177917086) (lf 112159246352395)) (node (node (lf 385055) (lf 7305577260705321746440) (lf 385055) (lf 385055)) (lf 1387172460461588500) (lf 974931) (lf 85765799706652)) (node (node (lf 1319063) (lf 7674593209172499939340) (lf 1319063) (lf 1319063)) (lf 1630403) (lf 3293455) (lf 126450682888232)) (node (node (lf 53328528777233) (lf 8560226081394077073430) (lf 53328528777233) (lf 53328528777233)) (lf 16040845519) (lf 3162443) (lf 105557948629044))) (node (node (node (lf 2483200005) (lf 981890278326222912) (lf 2483200005) (lf 2483200005)) (lf 846773498580074636) (lf 128108608413863) (lf 94561490010123)) (node (node (lf 7600842271574581133446) (lf 5903651732698609958920) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12953526455) (lf 8121147447) (lf 864776894657544220)) (node (node (lf 120407194820755) (lf 7010456383720266088468) (lf 120407194820755) (lf 120407194820755)) (lf 57729796874311) (lf 3522845) (lf 94566053478444)) (node (node (lf 11208532131) (lf 7674584212968361459744) (lf 11208532131) (lf 11208532131)) (lf 1728595) (lf 3359067) (lf 112158239719476))) (node (node (node (lf 1237127) (lf 1035940072535146572) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 1908966) (lf 100064618610742)) (node (node (lf 10805715081) (lf 7305658325498614562824) (lf 10805715081) (lf 10805715081)) (lf 4228309039) (lf 210014640652382) (lf 918820091528314908)) (node (node (lf 86322065875085) (lf 891813891221798932) (lf 86322065875085) (lf 86322065875085)) (lf 8043708269824413548682) (lf 3457325) (lf 94563637723180)) (node (node (lf 56628540203047) (lf 7674755349754201849888) (lf 56628540203047) (lf 56628540203047)) (lf 1826967) (lf 3359079) (lf 100063611666486))) (node (node (node (lf 1400971) (lf 5903588682303826657288) (lf 1400971) (lf 1400971)) (lf 864788446912544912) (lf 131407076245678) (lf 9060483156)) (node (node (lf 14161240211) (lf 6124985642184786214924) (lf 14161240211) (lf 14161240211)) (lf 106115691389105) (lf 3383707) (lf 6442876968)) (node (node (lf 4228112407) (lf 7674584207470803320854) (lf 4228112407) (lf 4228112407)) (lf 7449747535) (lf 3350935) (lf 864791188308672564)) (node (node (lf 10920940892388331929636) (lf 7674638259462424887334) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 999920078253867162) (lf 3219847) (lf 981884782378696758)))) (node (node (node (node (lf 1204359) (lf 8053850170) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 8560226095687728234544) (lf 97318390292645) (lf 97318390292645)) (lf 1585320401457250336) (lf 981870486713761799)) (node (node (lf 1302673) (lf 8781316786604770230280) (lf 1302673) (lf 1302673)) (lf 65424633159703) (lf 679987) (lf 981870486713958428)) (node (node (lf 1220745) (lf 891813890684928012) (lf 1220745) (lf 1220745)) (lf 14161600707) (lf 3227927) (lf 112158239719464)) (node (node (lf 10625756950164884652048) (lf 7305631313796454940698) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 53331750395977) (lf 3391821) (lf 105559559241780))) (node (node (node (lf 10000375941) (lf 112155823800392) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 1108013067185733798) (lf 94566053412875)) (node (node (lf 3288473613) (lf 6125039683181291503624) (lf 3288473613) (lf 3288473613)) (lf 1414164371814629402) (lf 2023655) (lf 981870486714007580)) (node (node (lf 981870491076804746) (lf 6125039689778361270292) (lf 981870491076804746) (lf 981870491076804746)) (lf 1477237857751474246) (lf 3277089) (lf 8043600165833586163756)) (node (node (lf 12013887651) (lf 7674593220167616217120) (lf 12013887651) (lf 12013887651)) (lf 1794259) (lf 3539291) (lf 8053751860))) (node (node (node (lf 9740061023700435124228) (lf 8053850196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1450033) (lf 1654954) (lf 8053538823)) (node (node (lf 14027071633) (lf 828759097586614280) (lf 14027071633) (lf 14027071633)) (lf 864796144030826654) (lf 2105536) (lf 85769960718364)) (node (node (lf 8117288054694580748428) (lf 7305766418486741418004) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12249124497688531386380) (lf 3473717) (lf 8043699245025388494892)) (node (node (lf 100617059360931) (lf 7674593222366639472676) (lf 100617059360931) (lf 100617059360931)) (lf 1108007568218308758) (lf 3457393) (lf 918834384642572342))) (node (node (node (lf 81000833945388945089052676) (lf 828739306377019400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 105564995944592) (lf 7449944145) (lf 9060679776)) (node (node (lf 46732801122309) (lf 7674521151578461880332) (lf 46732801122309) (lf 46732801122309)) (lf 106115557105825) (lf 3260681) (lf 918834384642424872)) (node (node (lf 10805829783) (lf 7305703369191469744150) (lf 10805829783) (lf 10805829783)) (lf 6375989319) (lf 3473729) (lf 981884780365135924)) (node (node (lf 10994466657705893576714) (lf 936849888703545382) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14832853197) (lf 3441021) (lf 1035933474257109050))))) (node (node (node (node (node (lf 548869) (lf 112155823800378) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 8560181054193896308774) (lf 26941055131685) (lf 26941055131685)) (lf 6510338139) (lf 3383707)) (node (node (lf 112711552966797) (lf 5682263782215928414216) (lf 112711552966797) (lf 112711552966797)) (lf 12282388643) (lf 7315529777) (lf 85769960357916)) (node (node (lf 1252030384766599174) (lf 6051252709085342334988) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 9445602264933595545776) (lf 3244301) (lf 119852807700520)) (node (node (lf 14966579355) (lf 999900282413105174) (lf 14966579355) (lf 14966579355)) (lf 14966989007) (lf 3211591) (lf 4832313396))) (node (node (node (lf 1597603) (lf 105561169920064) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 936859785516154954) (lf 103915460059277) (lf 103915460059277)) (lf 61029808136231) (lf 3489988619)) (node (node (lf 1695883) (lf 6272568599774962565128) (lf 1695883) (lf 1695883)) (lf 101717107957927) (lf 16510501042) (lf 7084369465202851627036)) (node (node (lf 828750302433935496) (lf 8560226075896518934540) (lf 828750302433935496) (lf 828750302433935496)) (lf 56629748359235) (lf 3195163) (lf 8053850152)) (node (node (lf 12953329821) (lf 936849887898239002) (lf 12953329821) (lf 12953329821)) (lf 5436416017) (lf 3244369) (lf 6443040820))) (node (node (node (lf 1351813) (lf 119854821228616) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 7047274537) (lf 9060483124)) (node (node (lf 3288604689) (lf 7674566185375712411656) (lf 3288604689) (lf 3288604689)) (lf 1564735) (lf 206716307161204) (lf 864776895999770652)) (node (node (lf 15944730714125) (lf 7674584206371291693076) (lf 15944730714125) (lf 15944730714125)) (lf 12175256455500821782538) (lf 3227943) (lf 94564442914860)) (node (node (lf 10773096719422698307588) (lf 8781442900588476366880) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 186924762046546) (lf 3342687) (lf 126451891093556))) (node (node (node (lf 1138699) (lf 675614718748180488) (lf 1138699) (lf 1138699)) (lf 3288703017) (lf 1957999) (lf 105562176749632)) (node (node (lf 1812111379) (lf 936849886690279432) (lf 1812111379) (lf 1812111379)) (lf 1581121) (lf 3318163) (lf 1035913684256079900)) (node (node (lf 2214846491) (lf 7674755343157132083220) (lf 2214846491) (lf 2214846491)) (lf 14832771277) (lf 3522871) (lf 1035922479140995116)) (node (node (lf 26940786663461) (lf 936849888569327652) (lf 26940786663461) (lf 26940786663461)) (lf 1558297154224209946) (lf 3408249) (lf 8043699250522946633782)))) (node (node (node (node (lf 548883) (lf 112158239719482) (lf 548883) (lf 548883)) (node (lf 59926403964965) (lf 7674737340853250474026) (lf 59926403964965) (lf 59926403964965)) (lf 12913153249393756454942) (lf 3539327)) (node (node (lf 7527046286980775231620) (lf 6493920521460625080328) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1387172460461703204) (lf 1657385143260282928) (lf 8043555121041219354652)) (node (node (lf 1302679) (lf 7674566187574735667212) (lf 1302679) (lf 1302679)) (lf 5033746499) (lf 3211535) (lf 105558753935400)) (node (node (lf 1318945) (lf 8560181045397803286550) (lf 1318945) (lf 1318945)) (lf 16040714443) (lf 3424585) (lf 6442926132))) (node (node (node (lf 2483101701) (lf 105559559405632) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 1071971072872398928) (lf 792728653582860428) (lf 792728653582860428)) (lf 131407277777095) (lf 9060483112)) (node (node (lf 1433759) (lf 7453160220494521352200) (lf 1433759) (lf 1433759)) (lf 9076626847213796245654) (lf 2023543) (lf 8043600157037493141532)) (node (node (lf 85232590831888008332066826) (lf 6051225691885624573972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 15503777987) (lf 3391773) (lf 94563637559340)) (node (node (lf 2617548835) (lf 6125057710773940551712) (lf 2617548835) (lf 2617548835)) (lf 114912791199888) (lf 3424597) (lf 981896874993221684))) (node (node (node (lf 319495) (lf 112158239785036) (lf 319495) (lf 319495)) (lf 12819243183) (lf 8121032745) (lf 9329115188)) (node (node (lf 10805715085) (lf 6494001586253917896712) (lf 10805715085) (lf 10805715085)) (lf 4362592311) (lf 1810621) (lf 85767544700956)) (node (node (lf 1279039888305586188) (lf 7305703368091958116372) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 14698520779) (lf 3195179) (lf 7527136367765052981292)) (node (node (lf 30239724216359) (lf 7674701306558673305632) (lf 30239724216359) (lf 30239724216359)) (lf 1728711) (lf 3490145) (lf 100061195747382))) (node (node (node (lf 614411) (lf 5460866824533992112136) (lf 614411) (lf 614411)) (lf 3288670225) (lf 7449927759) (lf 126452897726536)) (node (node (lf 14161191059) (lf 8191291192222633558024) (lf 14161191059) (lf 14161191059)) (lf 1441187619047604256) (lf 3449251) (lf 112155286732840)) (node (node (lf 2080595991) (lf 7674539171474529533974) (lf 2080595991) (lf 2080595991)) (lf 5436465227) (lf 3506491) (lf 94566053838892)) (node (node (lf 57727112241161) (lf 828755801064947750) (lf 57727112241161) (lf 57727112241161)) (lf 122610245066955) (lf 3506553) (lf 1035927976699134006)))) (node (node (node (node (lf 1204357) (lf 8053751866) (lf 1204357) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 1044936280431722544) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 53332689952801) (lf 9060483083)) (node (node (lf 81605370723245044590002182) (lf 7453151213295266594824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1499191) (lf 974899) (lf 864776894657495068)) (node (node (lf 1237129) (lf 828759097855049740) (lf 1237129) (lf 1237129)) (lf 1663171) (lf 3326223) (lf 8053653544)) (node (node (lf 53330676293661) (lf 6051252716781923729434) (lf 53330676293661) (lf 53330676293661)) (lf 1712209) (lf 3195211) (lf 918839882200645684))) (node (node (node (lf 9463472261) (lf 981890279936835648) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 135805726941383) (lf 94561892663307)) (node (node (lf 1187857) (lf 6125012661583527231496) (lf 1187857) (lf 1187857)) (lf 12886417590) (lf 974951) (lf 85766739279900)) (node (node (lf 711654513434574986) (lf 7305604288900155785236) (lf 711654513434574986) (lf 711654513434574986)) (lf 44535120453641) (lf 3178785) (lf 819749695013699628)) (node (node (lf 11476967587) (lf 6494001599448057430048) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 3391835) (lf 119852807913524))) (node (node (node (lf 1368199) (lf 119853210615892) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 16040681643) (lf 9060286522)) (node (node (lf 11879456905) (lf 7453232278088559411208) (lf 11879456905) (lf 11879456905)) (lf 4228309023) (lf 210014640652350) (lf 918820093944234012)) (node (node (lf 103914386186381) (lf 909828289731313684) (lf 103914386186381) (lf 103914386186381)) (lf 1679437) (lf 3375413) (lf 981879282807144492)) (node (node (lf 88858040197222780681601030) (lf 8560226086891635212320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 2023623) (lf 3457383) (lf 864791189650931766))) (node (node (node (lf 1663115) (lf 6051162634893771505672) (lf 1663115) (lf 1663115)) (lf 105564995961004) (lf 7449976937) (lf 9328918612)) (node (node (lf 1220629) (lf 7010429357724455305228) (lf 1220629) (lf 1220629)) (lf 106115691323553) (lf 3178761) (lf 126450682724392)) (node (node (lf 6375596055) (lf 828753600967917590) (lf 6375596055) (lf 6375596055)) (lf 5302214727) (lf 3375425) (lf 100060390408244)) (node (node (lf 10920940888539839889416) (lf 855785095410728998) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 999920078253801626) (lf 3375485) (lf 100063611977782)))) (node (node (node (node (lf 1335431) (lf 126451891093562) (lf 1335431) (lf 1335431)) (node (lf 103915728511147) (lf 891817192172601406) (lf 103915728511147) (lf 103915728511147)) (lf 193520556703776) (lf 85770967449628)) (node (node (lf 1433745) (lf 5682272789415183171592) (lf 1433745) (lf 1433745)) (lf 11437512784544503578662) (lf 13651122103079349665842) (lf 85768349843484)) (node (node (lf 1515669) (lf 936849886958714892) (lf 1515669) (lf 1515669)) (lf 14161633475) (lf 3277079) (lf 6443139112)) (node (node (lf 10625756967207516225552) (lf 828753601236353050) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 5436448841) (lf 3457357) (lf 1035933474257109044))) (node (node (node (lf 11074117765) (lf 112158239719496) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 1108016365720617126) (lf 9060286516)) (node (node (lf 5435957261) (lf 6493974564656153624584) (lf 5435957261) (lf 5435957261)) (lf 1414162721943142426) (lf 16577781943) (lf 85768349892636)) (node (node (lf 981871590588432522) (lf 7010483405318030360596) (lf 981871590588432522) (lf 981871590588432522)) (lf 1477237857751474184) (lf 3326241) (lf 94562832302124)) (node (node (lf 801734203301724323) (lf 7305676353091263610912) (lf 801734203301724323) (lf 801734203301724323)) (lf 1728707) (lf 3162463) (lf 119853210615860))) (node (node (node (lf 9740205138888510980100) (lf 126451891093588) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 35737416622125) (lf 15973564586) (lf 8053538827)) (node (node (lf 14027202705) (lf 7305703361494888349704) (lf 14027202705) (lf 14027202705)) (lf 105565935550638) (lf 3162371) (lf 981870487116922908)) (node (node (lf 8117414157133615939732) (lf 7674701299961603538964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1495254455284244492) (lf 3506485) (lf 918828888426643500)) (node (node (lf 127005875298467) (lf 828759099465662500) (lf 127005875298467) (lf 127005875298467)) (lf 1794139) (lf 3482023) (lf 100061195862070))) (node (node (node (lf 81000834017446539126980612) (lf 7305541231908302716936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1466419) (lf 7449944113) (lf 126453166309478)) (node (node (lf 10537312403) (lf 6051225687487578062860) (lf 10537312403) (lf 10537312403)) (lf 141300197695665) (lf 3293449) (lf 100062001020968)) (node (node (lf 12819112095) (lf 7674638250666331865110) (lf 12819112095) (lf 12819112095)) (lf 7449731143) (lf 3506497) (lf 100062001020980)) (node (node (lf 11745468587) (lf 999900283486847014) (lf 11745468587) (lf 11745468587)) (lf 14832853149) (lf 3473789) (lf 105561169854522))))) (node (node (node (node (node (lf 155659) (lf 981896874993221690) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 8191291208715307974694) (lf 26941055131661) (lf 26941055131661)) (lf 6510338127) (lf 3408255)) (node (node (lf 6346382602072256233604) (lf 5903624711100845686792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12282388627) (lf 7047094321) (lf 774704902646890524)) (node (node (lf 1252030385236402182) (lf 6125039685380314759180) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 9445602264933327044768) (lf 3260685) (lf 6442926120)) (node (node (lf 12819095703) (lf 1044936278686892054) (lf 12819095703) (lf 12819095703)) (lf 16040730831) (lf 3227975) (lf 112155286782004))) (node (node (node (lf 7158066364012550996100) (lf 918839882737614912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 1044946176573243466) (lf 103915728511141) (lf 103915728511141)) (lf 108203214782563847118798918) (lf 3892641803)) (node (node (lf 1302663) (lf 6493929528659879837704) (lf 1302663) (lf 1302663)) (lf 105015642841255) (lf 991349) (lf 819740898920677404)) (node (node (lf 1269787) (lf 828744804740546580) (lf 1269787) (lf 1269787)) (lf 56630151028807) (lf 3244315) (lf 126451891093544)) (node (node (lf 106113677893777) (lf 999900282681540634) (lf 106113677893777) (lf 106113677893777)) (lf 101553310987325458780586000) (lf 3260753) (lf 126450682888244))) (node (node (node (lf 1105927) (lf 8053850184) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 66527500755017) (lf 9328918580)) (node (node (lf 5436088337) (lf 8191075019440519381000) (lf 5436088337) (lf 5436088337)) (lf 35738356244535) (lf 25502318700) (lf 8043645193033766928412)) (node (node (lf 18143888187405) (lf 828753600833699860) (lf 18143888187405) (lf 18143888187405)) (lf 120410416455883) (lf 3309863) (lf 1035922479140782124)) (node (node (lf 11611185315) (lf 891813892027105312) (lf 11611185315) (lf 11611185315)) (lf 1531287650685304852) (lf 3375457) (lf 864791188308705334))) (node (node (node (lf 106507) (lf 101164197519368) (lf 106507) (lf 106507)) (lf 4362477613) (lf 909415) (lf 9060384840)) (node (node (lf 1812127763) (lf 1044936277747367944) (lf 1812127763) (lf 1812127763)) (lf 35738356162593) (lf 3326211) (lf 94562832187432)) (node (node (lf 2214846487) (lf 8560226080294565445652) (lf 2214846487) (lf 2214846487)) (lf 14027432077) (lf 3359035) (lf 94566053740588)) (node (node (lf 22542605918217) (lf 7674737337554715590692) (lf 22542605918217) (lf 22542605918217)) (lf 1558295504352788506) (lf 3424633) (lf 918834387595395126)))) (node (node (node (node (lf 548899) (lf 119852807913530) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 855785096081817648) (lf 26941055082509) (lf 26941055082509)) (lf 14967070927) (lf 9060024331)) (node (node (lf 253969) (lf 828743704423596040) (lf 253969) (lf 253969)) (lf 1387172460461703188) (lf 1657385142991847472) (lf 774704905868115996)) (node (node (lf 1499287) (lf 7674584201973245181964) (lf 1499287) (lf 1499287)) (lf 5570617411) (lf 3244303) (lf 105561169854504)) (node (node (lf 53328528793629) (lf 7674755344256643710998) (lf 53328528793629) (lf 53328528793629)) (lf 14966972615) (lf 3457353) (lf 126450682773556))) (node (node (node (lf 1409392645) (lf 1035933474257272896) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123788) (lf 7674737351848366751806) (lf 846773498580123788) (lf 846773498580123788)) (lf 131407277777063) (lf 9060679720)) (node (node (lf 1695903) (lf 7674521149379438624776) (lf 1695903) (lf 1695903)) (lf 9076653869361651826838) (lf 991351) (lf 819740900531290140)) (node (node (lf 120407194837147) (lf 6125012668180596998164) (lf 120407194837147) (lf 120407194837147)) (lf 15503843527) (lf 3440925) (lf 981879282806980652)) (node (node (lf 2885984291) (lf 6493992592248802672672) (lf 2885984291) (lf 2885984291)) (lf 14027440272) (lf 3490133) (lf 112156629106740))) (node (node (node (lf 581639) (lf 981896877006602316) (lf 581639) (lf 581639)) (lf 16040468655) (lf 7047028777) (lf 100064618414134)) (node (node (lf 11879456909) (lf 828753600028393480) (lf 11879456909) (lf 11879456909)) (lf 34638576148527) (lf 17181671612) (lf 85768350007324)) (node (node (lf 88521223397525) (lf 7674638249566820237332) (lf 88521223397525) (lf 88521223397525)) (lf 14698537163) (lf 3244331) (lf 864785692092792876)) (node (node (lf 56628003282983) (lf 7674737335355692335136) (lf 56628003282983) (lf 56628003282983)) (lf 1827015) (lf 3514795) (lf 100062001053750))) (node (node (node (lf 1155211) (lf 5534653800828964536328) (lf 1155211) (lf 1155211)) (lf 106114751783085) (lf 16040911055) (lf 9060679752)) (node (node (lf 10403111059) (lf 8781587002582412951560) (lf 10403111059) (lf 10403111059)) (lf 175926222913568) (lf 3482023) (lf 5637570600)) (node (node (lf 4228112411) (lf 7674566193072293806102) (lf 4228112411) (lf 4228112411)) (lf 5436465223) (lf 3522875) (lf 1035922480349102124)) (node (node (lf 26940786647049) (lf 828759099599880230) (lf 26940786647049) (lf 26940786647049)) (lf 122610245001371) (lf 3539321) (lf 100063611879478)))) (node (node (node (node (lf 1335429) (lf 119853210615866) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786292748) (lf 7674737344151785357360) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 193520556818512) (lf 85765799510027)) (node (node (lf 1187979) (lf 7674512142180183867400) (lf 1187979) (lf 1187979)) (lf 30239992635415) (lf 811091) (lf 918820090991247388)) (node (node (lf 1515671) (lf 7674638245168773726220) (lf 1515671) (lf 1515671)) (lf 1728707) (lf 3162391) (lf 981896874993221672)) (node (node (lf 53330676293649) (lf 6125039693076896153626) (lf 53330676293649) (lf 53330676293649)) (lf 53331750412361) (lf 3244363) (lf 105558753935412))) (node (node (node (lf 11074084997) (lf 105561170116672) (lf 11074084997) (lf 11074084997)) (lf 3288719403) (lf 1108016365787996358) (lf 94567060275244)) (node (node (lf 1140957193) (lf 7305604282303086018568) (lf 1140957193) (lf 1140957193)) (lf 34638576050203) (lf 974903) (lf 918820090991296540)) (node (node (lf 8043492070650799079562) (lf 7674539170375017906196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 57729259986953) (lf 3211553) (lf 7527091331768779194412)) (node (node (lf 12013838499) (lf 828753601639006240) (lf 12013838499) (lf 12013838499)) (lf 5704933443) (lf 3440987) (lf 6443139124))) (node (node (node (lf 1630343) (lf 119854821228628) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 1949898) (lf 112155286781963)) (node (node (lf 14026940553) (lf 7674593206973476683784) (lf 14026940553) (lf 14026940553)) (lf 96111964126363120197550110) (lf 210014640521278) (lf 981870486714220572)) (node (node (lf 103914654638221) (lf 936849887495585812) (lf 103914654638221) (lf 103914654638221)) (lf 44535388921869) (lf 3391797) (lf 94566053642284)) (node (node (lf 88859811084653856798556166) (lf 828753601907441700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630359) (lf 3285391) (lf 8486367065097252634678))) (node (node (node (lf 1155085) (lf 6124949611188743929864) (lf 1155085) (lf 1155085)) (lf 97318457409680) (lf 7449976913) (lf 8053751819)) (node (node (lf 46732801122323) (lf 7305577262904345001996) (lf 46732801122323) (lf 46732801122323)) (lf 141300197744817) (lf 3211529) (lf 8053489704)) (node (node (lf 6375858207) (lf 7305658333195195957270) (lf 6375858207) (lf 6375858207)) (lf 6375989323) (lf 3408193) (lf 918834384642424884)) (node (node (lf 10920940892388331913224) (lf 891813892429758502) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 990912328639266970) (lf 3391869) (lf 1035927977907241014)))) (node (node (node (node (lf 1597575) (lf 918839882200711232) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 1044939579503476798) (lf 97318390292621) (lf 97318390292621)) (lf 1908901) (lf 85769960259591)) (node (node (lf 1695889) (lf 5903633718300100444168) (lf 1695889) (lf 1695889)) (lf 11437512784544503578646) (lf 2023635) (lf 1035913683047710748)) (node (node (lf 1319049) (lf 1044936278015803404) (lf 1319049) (lf 1319049)) (lf 1679555) (lf 3293463) (lf 126450682986536)) (node (node (lf 10625756967207516209168) (lf 7305658335394219212826) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 6510223437) (lf 3490125) (lf 105561169854516))) (node (node (node (lf 1155205) (lf 6443139144) (lf 1155205) (lf 1155205)) (lf 3154468903) (lf 1908841) (lf 112155286732811)) (node (node (lf 2214731785) (lf 828750301493461000) (lf 2214731785) (lf 2214731785)) (lf 12953559213) (lf 2023607) (lf 85769960505372)) (node (node (lf 1286173) (lf 7305631310497920057364) (lf 1286173) (lf 1286173)) (lf 1663051) (lf 3195173) (lf 918828887084318764)) (node (node (lf 1351717) (lf 828759099197227040) (lf 1351717) (lf 1351717)) (lf 1728659) (lf 3244383) (lf 119854821228596))) (node (node (node (lf 79791760605864921497911300) (lf 119854821277786) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 893005) (lf 105562176553024)) (node (node (lf 7674638256168252833928) (lf 7674638242969750470664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105565935550622) (lf 3195139) (lf 981870488727535644)) (node (node (lf 8117414157133615939724) (lf 7453376399873705295892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14027432139) (lf 3522869) (lf 918828890037256236)) (node (node (lf 819750800901554310) (lf 7305703376888051138596) (lf 819750800901554310) (lf 819750800901554310)) (lf 52232909840411) (lf 3359091) (lf 981884780365283382))) (node (node (node (lf 95118293082253) (lf 7674476113383164837896) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 7449747505) (lf 85765799608348)) (node (node (lf 85771907383428) (lf 6125012663782550487052) (lf 85771907383428) (lf 85771907383428)) (lf 141300197695649) (lf 3326217) (lf 4832313384)) (node (node (lf 14966595743) (lf 8781442895090918227990) (lf 14966595743) (lf 14966595743)) (lf 7449862223) (lf 3522881) (lf 1035927976698888244)) (node (node (lf 11611234467) (lf 1044936279760633894) (lf 11611234467) (lf 11611234467)) (lf 14832738461) (lf 3506557) (lf 5637734458))))))
set_option maxRecDepth 524288 in
private def p18899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173e0338adc8b83059c2e0410382ce040a2a3c0670a8d017e024805e80b7012402d405d80920172030c04900c1075602681d480fb019c03e41fb80d607ea096c069025901e60338078868701b41a14329809e0ca2195c04f0655076602681d883af01340eb410580960412083c04b020d04060258100868301b41a0434580da0d1203dc06700f50d661cf8358852312ac148428f89560a3a149c4ab05250f2625483c8878f12a41e3428d89560a321e2c4a9078916362f4858c8ac717a42b1459b8bf217da2c9c5f90b3515462fc85508a5b17e429644e18bc21382285c5f10a1513762f884dc8b0317c42c9457f8b0215fa2b7c5810add157e2c0855e8a67160429945cd8b9e17322dcc5cf0b7116be2e785ae8b3f173c2cf45918b9e1642298c5cf0a61174e2ee85d48b3b17742ce458f8bba163a24ec6050939171630285d28ae715cc2e245a98ae616a229dc5d70a75137e2f984de8a7f17cc29f44c78c02131a2fdc5ff098d17de2fb84c68bbf17f426344e78bf6131a24ec5df09390046273801089c3138400844df89be004226ec4dd00212a8e073804b15452b0e2558ac294e701cc539422180e608821a9c07506a50236037808c811701bc04541df80aa077a0f0c05503c1078e02a81e2840301cc1004a4380e6290a198c057066102260378088810f01bc043413780e204da09ac071026904ee038813a94b300dc52c4af184b22aea572c20303952ac61b383ac8aa717742a9415b81822ac20acc15b099a05622a0c5410a9d2b460b78ae515a20662572c16f009a2b92577c413060f0eec1fb4305899213341824303860e132c18145998ae61662291c5f10a452bb603380bb041e00c403c45418bc215040e245c181c60402288c17b0165025604a85110bae1704206406380a200dc0314ae581ce2b92575c511012904ae026812a95d3145403e4ae7849e09e2572c29902012b662c184f48b2b17cc2ca4aa780e6092c0594a978092017400283288b87027c058827680070a640014547805201f2287c0950a1e13e402f41038092040a285c50b0129139627281d68a3f01240f3802d00b513f617282788007012427e85c30a8e07540058003152d13f602484fd0a3e2a9a2b8c5d70ae10ade10182728257039c0b6806b056e0a640958ad90a4f146c2934a9f8022025454f84de8b1715cc2c54ae385e609e228ac51501292b860da81ca8a1b143404a4adf959a0bba56ec049016e01e402e8adb89f2141256cc0e702012b5e2a485ea9593129c5644ad585960ba226bc49509ad2b4e30385698bf215a2568c51b0a712b3e06c82788a1316a42b98508959b179c2bc44c389862b2e26385e50bf217da2a4c5dd0a910ec61d88418959312bc26145b58bf216d2563c26b05d1179e2f485e68b5717e42d54ac589560a041474a8785020aea2b3c2e9150e159a561c28105192b060c182e2957f0a0c16882ba957b129c14082bb0ace18142f184c295770e1c0594ab98726104a55ac4ab05022ad22a5c5f10a9515162f0854489f3178427c4ab1809a07a45584ab78096040a084c04b02112ad61468a7d05752ace3028566956300ac02d45038be6140a557c4f309ad2ab625384f3151915362f9854c9553013455445158a1617c428044e98b16025427485149557143c04a45878bc2161a554c1b103ad2a9e02d80010201138e27180948a37178428d44e38a3617842874109812a143c271851b0211145e2f88516954b012c01680bf152b016c2a1c095152a13d2294c5d70a51144e2898542954705b40804aa18be2150a292c5f30a49160e2f88582953f17cc2864a9d8a6a066a54dc0c50332025454a8534827301c409c4a99812a143c271851b02052a5e080805b0a2e144e2f884f489cb151c04a84e50a2504f603880ef02792a562f8850a8bb7122c277c4ef0bb52a4625784d51476130200cc019004a072a527c039149d180e26a84f38c0613cc2fac5f5098d28fe038813c85bf12bc51f42dd85be02b416e4a71897e0acc0878285055515961d0844b14e113c6278856494fb29f42b344c5894e2a442624a9382520522548c2c508062a3e2f184f30c062a3625784d694f329e42b34a8b8bca155e2fc855689db179c276857905d12a06263841b150217da262c4af09892a2652e8026950f13cc2ba4a85896e135a2b0c6050ac12a0e20b85ab150317e42e445598ab20bac276857894ff180c53ec6050aa929ae1478a5f898e297c2ac44eb89d617dc5354a7b894e13122d6c5e90b5916ce30285b294f318142f14a7789da158c14f4a758bd21562539c253040129c62608a6f882e0ec62f385e90b950ea61d4809f076129b625b82cd053929ae22f84c694d300540118322844306d4110820094ab0c6452a4a678136027c2094a6580ae12ec1984a638b1214762eb851c94c30cc421884a494bf17a42fd4a5d836e129252dc393016516f62f885bc870b0e141d74a5980a203540314a5780a2018a52ac07507120d4a526c075062a2932529c38314a3015c1898330949f014406b8062949b0d7c1c083529497131c17485f70bf215da524c3ff148f0b0c2674a4587c2131c2d986050be9290e0dc82009483084c26385530bba17f251fc4c3147b135451dc5e3147318143014a37894e12cc2624a3585060b1c15c435988be0d62260c4a7098128ce1ce83a110a1) (ReplayFast.packedGroup 6 0xfbc20943cb879604743174003848a000a317c3a1015602643178c0d066e259e1d78966981f155c1494c0d874202ac04c8057075e2582317c3a117be01544a5843f083e25140f3862f181729bc56443cb874202ac04c83cb075e255a1e5c11907420154029801b003a302c19b8bdf145227ec4c189c914560f441e580bf02ce107c4f284a50a3e13d428b8107052a0a22605c0ab0132015c4cdc3af14410406033802900f6141428084f90a36142c02d81cd0201240e481899b028a242a481c1470282240a604c4af09a5301e1a68456980b0a64122827a89d313a41954c0395ea0caa600c2cb15192ffe1868340947f029c00d8a3e97fb17942ab828c910b21c4443886d02862212438c87110e605144594871828e0504438461380a2019c036861310f60d8c4714bfb80ae0144470833311cd22c602b805300a222c419988aa9193015c02888c9066623025facbf50ccd2fe627a85830651074e28f84f503a6142a57dc27f15f527ce2ab857713e309ac17749d980ae015402888d313b207bc4f849db80aa014446b89db03de27ca5fbc2c505612fce25a8bf296db2db42e34bf58c3203e431e4bf3882e171c51c8bf188ce134a5f7c2e90afe18325b7c2c316dd2fb62ab828e97d7038c54c4be987fe0c8a5f3c0a9013209e25f2c3fd099d2f8e53b8ac493bb07a40f389dc97c3015c02888e103ce278a5efc0ab01320eba54bc4fb0b120cd454b4bdd847213925edc4a303792af61fe816287230e9c55e85a486630e441984bd986c62f5e18a835297ab03940a2812c97a7026404b83150086009a1a3c3fb068e2c6a293c16d01ce05042934bd18196295a5e7cb3315912eae25f84a48bbf124c24a8baa8443116c11084568b3b10840228b5c86bb177c2ce835c87c310141f0459f8b3e0d625e6c2c3010a08ba5e5c2cd05d5023601f808c8bb712ac2ed4bc9837e2ede2558bb6978f2dec20c4bc587fe0daa5e1c129157d1176239845c978311842cd4bbf8b3617945644bbd851e157c2f78a7a977712bc5654bb984fe0a3a478c939028623c216fc4a705a20b7a5dbca5f15852ed62f2855715852ece2598acb894e2b2c5d8c44d09812ebe21f8420975b0ed41e34bab878e0a3c53bc55f0b6124f603780730461242613c822c9203177c27784888bb7176c2ef48f591ea240214fc4b3053d23d647a893d028a24224ccca770c11240648089989267157c4994ba9861a2dd214fc29f14f62e9e27885ee974b0ebc1b54ba3850229aa5d0c40507c52e7e03a807308b52e7627785de96732ce42734b5996b20f12261c4a7098524ce2f784c0920324cc0a3890091eb05040a188f4973709440dc81e0973300fc0454b978376129226ec1b303c1013602681ad09b92e5603683770a152e4e0f889fe972302ec0628872971f060c09a4b8d896a13520bec17d01652e2e06c8b8982fe02ca5c3c24b04ed2e16125821b170706d41004b81876a0f8a5bfc26714952b6656c832896fb00a41ab807a836306c40fd4b7b8b9a17ea5bcc0c306da2a62129c07304a602ca5bbc0f1147d2dd626f84f696e715dc1754a9980962a625b8c045004d2d9611b81af040a07ea271c38916c909ee0b384e3020d09d613d809d04e915e653a857896df0ffc042816296db28e42694b6b86a20fe25b4c5cd0c152d9e0748134844309541104b6586320cc25b1cb5907912d862ef84ef09212d7e01f836316bb0c541914b5b84fe157c1464b598b5e17ea5abc40508312d56253859a96a7179c2538b5188be139a595c45f16552d2e1fd84af069a0fc45a58456969f043c5a6c4bf07b52d2e232840309a52d2613f82cd053d0aae25f810f05552d1e20183f2968b0fec1a683f09687172420b4b4188f6134a59fc40507c92cf62d785ed14f52cee1da85b78b6e2ce62d683c6966f12bc53d45cb8b92172c2d585e7078e124c53d435b873e117c1ad4b3587760fca599cacd05d5052e07c814a966317d41408ab305792cbe14082bc965701b40338b2a965b2b2c53d4b2b873e0d6a594c5e714f52b061298ac0964f01bc06680b2802b00540e54b2587f60fda591c03f01112c86017804b01722c742e08b1f8a2e140258ec14700f12b6656c805c9637103c1dd83f09633060407781348a6f01e429b819a962f035458ac03914ad2c4e0b98299020103ce09a813901e60fc2588c43509490c6e18d84a4961f17dc1914b0d86020bec2674b0b87060cc2178c2f105ee133a289c3b507c107560d6851f0a260752584c0dd04f12c1e1b8850a85f30be42674b0595b601ea54ec517153914460298510959f0bd41268ace9607090c5554a5b8312296a2a0c1af0a812bc60228322830f061c0298af08a6f140c29b4a5b84b2296a580c28105712bfe2ff805a95fb00a402d4afb851a155c2bb82e895f30e0c1d54af7819a0eba57ac42308a517fe2ff84f495e70c4c1914ae98a162a7256ec13f01fd149e55b852702592af627c805e954b0e445284a6182da039c55b4605872202ca2a0c54103f5180628e8ab685b7039c0b285050a0e146c29d810103320a5417282da8bff145c08145fd8a0a146c55b45f9898e15fc17545f7862e12922f9c1710a1517c62fd85cd082d17a606d83aa8b3f167c2fd42af897e0ac2154c2a909420aba2f0c06715d1139602684e48bbb12cc55e45d780ae29822eac1671549)) (q (ReplayFast.packedGroup 6 0x67e003805702560cac053801b033e04fc0e282db826a240a0e2c007065604ac02b819f027e01544dc815b09ea13dc29f8aa1047207a401580990026021c04481c513a20ce41b389ce838b015402b89b9116e26c411189bd15ea2aa20cfc05700aa26e40ad84f70a7e140c060802b033e273c02b801f00260c8c1aa836700f6242a0cfc05500ae26e40f480a9003a0ce44e8841f136206b40e28203040a08044de412b800e0cac015805700aa014c05f8bdf0a8604ac16d816712ee262c4bd83390742056c0f4898d09ee13ec29f853b033e014c02b805512ee107c4b881ad04ce071216dc32b000e015c02a805305b6280c4c58a1705e7038c2ea42db8656001c05f802b00ae015419c83a1033614e427c805b072e0b6c0ad841f14090b6e02b841f143104ae272812b003e004c5f482fc8257150c5ef832b000e02fc07a805700aa014c02881250cf21484501898b135604ac17282f315a228ba095c05300ae262c01585ff00a6015c4c58055140602fc05480a70132147c4f3827304522e141018923141a01e409582db145d19e600d80a7026917fe07185fe8a872f7c00380a700ae006c09f81410a8604d44d54543803604fc0538007065604d42a145d58bfe056a2a2c01f00260fec1914543828204fc05f80570132015402980470026240c4cf89a312d602240b3836906c626a417e806d06da26840ad82390a8514861d0861c89cb001c07a842780a601440924155814e006c0aa8134884b2b6c0ad439981c6040a1cbc89700ae27640f389de85f302a404c82f904e50cae028805700a622ac00388e1024223040b380e3156e146c29c8bdf11d2031c1d0819b027e051c43e80c700a2015c02988ab02ce038c55b851d00aa234c04c80470026021c19588d9043e0e841cc88dd0c2a08e4575432b818e014402b80531156059c0718ab70a3614e402a88d3014e006c035823f15320e5c195819a874b051c1d243cb805e0e9605c807a8657050433c4327897610ea13dc20f00f9040620685730a41001e00f80130646001c08e8100848f015402888d7018e22ea0ecc57f05d104060ec827b06560dec003805500a6091c19b83a517be24ac4a58175020223e41b4836312ca0bf44a7806d008e278a080cbdf06aa0c9c4a7810105fb2f9c17cc2fd05f1040602a894b00a624ac1aa80a7008e006c1ff83fb024204dc4a08101126d0c9e05b802900aa252c02381e9064e10921d2c0ab0132259a123c0511829076613d832b06f6001c0288335066622640288247083e22241d281d8848f019c036886d06c622520ecc05100aa222c0d6824700a6220c0ba8047155615141e584e503b2079414c888d084e22421e5c0ab01520144211846708e6226a195c00704f6015c5ef832b12c20e8402b805111260ce44b1886700a624a40ba8371018601544a480470baa0f2c55584f9117d175602b805111260ce44b1886706e2014c49480551292223c49f841f0c2a250c0f385d4917f107c28f8942911f0f7402b80511126219c029892902ea0dc40618047012a026402b801300ce01b403488f712be24d40a883630111219e02a8057129208e4122894d12b6109e1798be6879702ac02b806700da23dc5ec895e8657047400341d388ce109a084c467059a2e32080c0bf0201041e2af8292800f2f7c028827b00aa014c02383cb06f604244ab88e5130627ec19b81751456107c08c89e5139200b40f380bf00b613d42c18517020e040c003800d03a60caa084c27b0796014419a8333111e046445f80c7082a014408c88bf00a622a40ba801f00260c8c1aa861310ce0154467837b008e19ec0848944879709ec02b8953144204644e3841500a2015c47083cb138d0406073810095c71304545828e93c703040f482390a162a6427a800100b522de0d68203038907560f381d4912f096c0f489d8910f2a3c5644679826a22da193c239035a083c2f0807d064e14142a281d68ce707945ee46458402116a223c0a9013209da1e5c013017e015c02a805300360cd419c8981144627dc0b3841f13c6147c27d853b15ba066a188c9c9066a271a13dc3cb0cf609ec33c8447096213042f285570b5619cc1e3849b051e191213dc311079619ec30a827b0156026402b805500a601440238887112e10fc08e8c111152046425d88bf075e10f447283a508ca0dbc4a2cc051521225e443867b00a2047422588e6910f02ac04c8335066e221c08e83af1455221e19a80ab0132015408e841f075e18b44fd81e713c918e6161863886230f2c13d831100ae0154028811d11c227dc19c8a23083e2f84316431184f602ac04c83af00ae0474510429b803e004c191427b879609ec02b8bdf12c2015c02888930672258c02a8949083e0a6c4a1427b8156026413d8335066e259c13d83cb17be0c4224ec1e90c590c4619a8311084b107c4a2431180aa252c14dc1e70c5904060a18100852f17fc28f427b8796014430a80551116014c441888f0152029c023824717be225c1b78121110e031c602827b11220a54171424780a2015444580a90132091411c889115c62232084c425048e2aac2c3832b001a0c44187810905360a5c260849d0bc50f2e02883a10796303460acbdf112d304e2c485870a3a2aac0038ab6981b0f2c0558099075e3032608c05500a204744674c0d80a20e8408e88e48c5f) (ReplayFast.packedGroup 6 0x5ac1ee84131321007600f80130646001c008805300a201344378147031a007407a80ab0132055429083af115d05561ff8162809b0144008805310ca0a640958bdf115e150c19983a105fa19ec4538ac90bca12142cd401d853204840298051002204ac00380ab0132013444f801d115e0eac17d835506be21bc456802f06ea0c341d285010b020d0a00ec0510022014c02a88a3053204ac003836f11620e84063841f114200cc0d68157114e08e40cf886f02aa007444e82c3028218720cfc3a1000e051c10786390a41055e26682fc809b0484266805300aa00ac19a833717be264c4bc841f12e6079c4b780bf0a3e13d427b8503009a0bf44be404d9542014c02a8979035a08e40eb832502ae23ec0aa896d00d203940264157828e067a00ec01d0132014c0288047002605540458087113a0d8c0ab80e5115a227c1868165153d0076054805300a200740358067114a21bc11282008797054404442f3876a0f1214bc3b3078903262698a3b14f5006e0d686728023001c14c812b00a2007c0098121052e0324179801100ee006c2a28323147e0ffc4388520848f1404186804c8037001c0958299052e0324179801100ee0e5400f801306d60c8a008c12b000e0a6414b80c905e60dbc1ca812100aa0144008824711aa21dc1d0806d0a86006c17e88cc8037014402a81211176059c071801b156e2a6428d823b0a7223440cd813f02822e3c45a40118256001c14c829701920bcc199836f0242038c023801102ce031c1d08ab70c2a19ec28d8c05153214e411c819d05f313b45644011803e004c191835506de038c028804711862324036830d083e22e401981ad002216641a142f38242014400f801305e62f7c462839705f10c465bd841c85f300bc071831085e72f7c0908051118a21fc2a182f305fa237a179c05111d60dd40368055088e235a064c01f00260c8c14c836105fa0d8c17982970256015402880c900ce21fc43b88790666220420f887503ca183a064c36306aa0bcc14b8299024204ac003805105f2231445e887306de232406483cb02ea05b446388b307de28fa1e5c02f00a2015445d8239008e1784107841f11710be61b1835505e60a5c00380e30256015402883cb10fe21dc43c836f05f10f2e0b3800701c60f2a179c35f05e50f2e0a385fd0795111e07182f8873316541a142f982ce111a16dc16705b50bce055809907550a5e5ef812b066e0cd4003802b0532048402a84df0c2602fc14b82f3141217fc02d82fd083e276a179c0bf066a0bcc17c85ff0a3e18b217cc2f3066a0cdc20f8a1b04520be214bc335066e0a5c1cc841f12490e660a380bf0056004c00e83990a32140c5728078852f038c27280bf066a01544898297121d139605f83350056038c2728aff05fa276a272c3350056038c27285ff02b618b617e89e08c270cd419b802b01c601544dd89d50c26243420f84e51365184e309841f1365184e02a89bb0056011c0d6829b06c60bf44e989c300da0c345ba815a89cb06b40f38067016e147c27a85171542013455b83250126075a26fc00702560a6419b8335005604840718055008e007c00984df137627542a1841f064624344d9836100ce02dc28f81ad1752274a26fc12b066e0cd400380e30a86040c00f801306460d5405f802b00aa146428e850309f60e9402d8913124a079c20f890e888f08e416dc0c515310ade177841d0b9a15f214cc00700a20b6c5ef88e517f60a64019841f11950a6614d83550c26014416d800700a622a40718bdf11ca04ac1b7829902ea18b446d84470a32140c2728bfb00aa233c0548099008e107c46581ad09be0c34471836106c62c3443d80bd056e01f2309c2db0c260d5414d462d80a2014c4548055119e007c009823901922a641cb861285330b6c028812b17be2394199805500a60e8433d82990ca60aa41628886853319ec0288053115201544678299110d111e16d805102562f7c4728333000e014c45480e300aa233c58981c50742221c33d431182ce17f41d242fb8156026455842db888e02fc06080b702560cd417d8a13122a0b6c4df42fb815602641d7805702560cd422380b7123a02fc17d83108a87007c009836906450bee0548099002609e40d2830105f602241b484ce888f04ac19b833500aa150c5ef89fb1456147c223462b86be0eaa2a1c12b066e0cd4055809909ea16042a18a2b07560d541af8a2706ea175618683428a8713dc5ef8543000e04ac19a85030056007c0098323014e006c1aa8363123a01ec09f8145026a26922a1c00702560cd4029898301c601544fd84f500562894036830d009a111e20f89e48657059c176c0e3156d07160ba8ab682570cac02b81c5015602640958a230672266a095c1c500ae04ac029898117be288421f805513ee0e8433d844705da0b1414c82a90ca50bb602b8a11031a287417a866505da12765668ac8888f0cac02b81c517be28841d08055093a27da16dc0ab15ed0716090812a833f083c03c400382e6000a095c32b000e015c02a812b138e26e40cf89c1038a111c16d82291362079c04c8057015618ac1d5862d0736273a16dc36905f9071602b802b003e004c48580b705b60714282807b072f0d5419141c580ae242c05b8055137200ac0e242db80ae029c00d813f05b5071627c805b0a3e07b44d8841f13a1))) (q (q (ReplayFast.packedGroup 6 0x4c61fe81308207012c609400186620cd428e8103001a000456c4a1989522d8a137c27104de02ca50bc26b1495284e07c8ac49423010c1914a0d89060bba504c441129128161278b8a921b24344d14a03880a2a12309c07f0c25279e22c823908792796125827693c701c403a83f693c302a44c949df93560fda4b0c3fd12c12776165878493b7149427b496192c20fdc58d81850165276625e843a93ab071c21044ed97ee13b24e9c4bf0bed27463db82f30f79273e14089be938307e45804619897618624d5c075135526fe16582ba929702a44de41318262252a4dec3bb175526e657783f48497092c12784589367092c10049b1813a080200ac021002926ae18a8026863b0c741a945598ab20a324d4c46508b1170625585c0934b12dc5a449a385960baa4d0c35108ad267e09783f29317001c465862892cf12f405484a491b7259c4c548cb91b6232c4ee89d69337070456142e1813a026c17048e186660ce44704993897e18623b4c2f30ed102a61428992814f015405480a692f70eec4b048db92f6236a04cc09908b1264e14380269323001c314498f84ae0782481c4af1205032625780c8931b124c1e2498b8ffa0b443ec497b83de079446743bf91ce28540f489fe831712fc1df828709490436086818a92f302145e24977821e0aa24b9c45f12e312ac598496d85960ae246dc9ef13ba236a4b5c7f905a21f524b3c2cd05961f4a4b2c2cb05722b4c26c4963906a101441b494381d603b425241ed928627bc0f688da92c30ff41f8495f95860b2c43847cf850209fc3e74945976a2b2204cc9450842071c022845b058602641fe84db099d026618a838d00ea0b0c1a98bd907fe2f341278279013203640138b6f01d2057a2ccc2cb0b3123de20288f6928b107c4a240a780a6029c17082a892b7117c263494d80fe057a4a5c3c307e5252622f84c2928b0b0c118822b00fe2b9a4a1c1eb03e2233a4a0c45f159524fe20181898312302249bc38d17ad24d625d8438925712f421c45b7859a0ba21f1c3b50b6e0f8a47cc8f90be924a624d83e28bff12bc2ff49258a120e9a44ec89d09cd248e53b83c6922b12a45574913824e0572487cb6d083124362bc828e92170744214460580ae1812481ca3d14f50e4625383908917099424548fb876621fa47cc5b307c523de1cd816195060bca045c08b007e0582475c59b0c0e1362474c27f116d238e15982aa91bb12cc46e48df824e056246ecb3d05e523665378a7a811705740b080cd01150abe08782ae802f005c012832291af131c2af828d092a2cb246ac3b51741234e23084c291a312dc26a421384ca084a466c27f09660a72464c06f00ea025c0528ba4918f0e7c1d087a089130e7c244451f8a3e1292461c44b089a1baa460c44b0f4922fe2538bbe848b01b45bc41d5848a075245bc4ab14d522d61cf85f0916729fc14748b197de1352457c1c10519111e07c8446820f03e408348ad8382224a43cc40510f21872455c59b0aee0bba454c405155d229e0ca84188b9f129c2e748a5894e2cb21d8c3b114f5221e07a8bb88b9f221c27384950b9d228e0ca8bca914312ac2cd44ed89da130244fc3b51129227653a84950519194e0ca86528b8b17142f1477f89621dfa44dc83f08a21c7244cc4af110d225e0df8420912b12a45ac4881910228da449c27f0519041e08384c691232d6c263408981f219ca01ec03d0111223e0ca85f88ce7177c3394653859a194a446c5fb14be222e14785af1113126c1e343a581f20e92443c4ab1659220e07c8b38910309fc5fe487f8976129243ec56b095e2ca2337c0070cdd197e003865e90f7065416685fc90f316d45a1429184fe0a4243bc3bd004d21d656f8a7a90e712dc16684d490e329f4580486f89562e8a436cac510cf2a2c5644865888218f40c4c1890c111c4e53f84d48cf7119c2208a908cf3060407781368ce729ec333c5e50aae16ac1d2466597fa2b22329c55917710c461d083108c7b12d45f8463994ea0a4a317c793059a1dd2316cc0f0bc918761da83e08c330efc2524615880a221a309c2710465183e5978a7d158517fe5478a7a8bfb2ccc51b45e18ad6173e53a828e8b83129c25487ba8b33119c5c6454782f202ca2a2c2b30551150e1658ab48a6f001c31e4521849609e228fc4bb08a51396003861889bf001c3334447832a0522212c0e901fd0eae1688abf15a613521d2c3c709360a3a1c8c4af16590d960618390868302e429b41d3896a074a198c0c3152d09ee018827a864b00bc58e42fd8052173a026c18500990bee01783a4855b03045c8429b859a2a1214cc04b0b81091e05b8546806b00d45e8423984a2290a0ebc06900d62cba0d6c39f082d067e0d981de8313179c564415b89460ab20abc39302ab0624209412b897a10da090c441089a1c4a055c42d066101361c5862e803b0d2c22b40118b0e0ca2003c05300a2004414c812b000e0074090889e803b02ac04c83af066a014c090896e800f014c00882990256001c02a801d00560cd419b829b06aa01340aa8bdf12f223ec17e83a5084a25f20aac3fb147e0d941aa805500a625e44c988fb12da0d8420f8067074a03944c7824712e5013614d8543015602641d78355017e0cd402980ab014e0154023897906c60bf44c7897d00da0dd4186823902b613d42c0850b0682) (ReplayFast.packedGroup 6 0x2694439837f02011f6635780f90ce61fd220cc2bf0586117c3298691050217841dd83dd099a0bac2bb857d0aae15a42e6828f150e049c1f9840308321f6407c85270d5d1f6629387ea8d23178415f82c308be194c3ec86910efa06543c088b3951a2cda3ecc2bf0586117c32986a50bc20afc161845f0ca60a0c26687c30d4206543ec8403166a049c51f89be8fb32da414d45e1857e17843cf845f057e17843b982c30ca61a9625b82d1099a17fc53d84030bca2cd42b48a1c8bc30afc161845f0ca60a0435287d916f2236c2f084031165178615f82c316f21f6414084cd166a049c2f08ad28d4b0afc161845f0ca613341dd8a850d4a02243ea4a85896629ec2f285e30ad228e41688abf16662a12329c6530ff21e0c35980f90ce61ff2329c6530d261e343b882cd032a17f43c8465387762fdc32980f91779194e339865310352fde5fb87cc977b1adc35186bf059a2d8c2ff465397f609fc25b8653177a1afa5fdc7cd0ce61f4a5fbc8150d7221ec4084527858e0a0c293829a97e303c40c248b391662a125a3c7b30daa20344148b4710a10a8e15182dc8a8706fc2a14bef8282268a5f4c2cb0bfd2f9e0c189b897271e34600879a968f06544864b33824e2d1a0c2c18507ed2bfe078813a86930b44542416582ca2bfa011c349004502e60358b32806302e401841f1818207c2309c2c10c2507a60f48b9297c30dd45ff4437897610da56fc0b715bd2c760148b1c81cb05040724a9785662a5a09ec18102792d0e0688b4292c30eec4b048d78956235a2f4c3830bd1040608082ec954b2a9422b4b25819a2c8a544c4a709561efa1e5c0cd079501060208a8895ff02e4592462b840e2bfa24fc3810c55056e24f815a941312c45044b6996d2229a2cfc4671201095e254859e833f108412b819e8913117c2444bdf83ba06f247cc12911f1244e07a891297b3118445f4bb588f20ba2566c46109cd2a3656689a2842711841094a6f81f20f224efc4a3050a04d44ef414981f2052250ac0f114dd26d64b0834f0166267e208899e935f116c22b825508e526b61358a14898712cc261499987762d12293c9990c0e18342ab85690afe2b144d18527137d26365da8b3692532a44337400186de0002487c3211295078e21781e2917b2a3445dc607117315a42da89290575061609a813b030a0fc243bc98d14f503b60768876826f03a409b41ef880a243a012c45b04620e345ec401d804a080412a801c83cb22e40f288bd03ce26d20f2c1ef03ca22ea45cc9af117207a44d64ad788be22fa525c4ab149507d62268bb115ae07d25b8c2c302b910de196843693270a940ee899316e12f7621984e2971301d41c58b88931f263c22c4ba980aa2ea25e8c0f917c60f220ecc26b03b12f3607e8b6e978b0d3422d4bbf86e205dc285417d84b205f2583c0c7160d18163028472970f033c10f8b8683bf02740ef4ba983662dc202fc33500bd18161c6845a849f093c3024ba7862602aa5cac16b17292aee06e8aba974b094422c4ba386e609245554b91874e0d5452a8b8d87ba103255dc24f1575040e081832895cb03045724b8581b214425bfc1690476142a120c06b04822aaa5b8c5f716e113f627e819c80bf030c02f47d7885612923e8c7d7059a0b2c3e84b7b87aa0f342524b7990621b2c07c879e933f0ff44cf4b758a0a146c195403b807603fa573c04301fd18060b68600877f2a64081800d065107b60f683be8827104c05080b2937303c409a436186c20fa4573488981f2222445b4995832a2a4a49cc39f083922ae07c88b6814b129c45540a1814a028403a80711371132e0378073099608c2496c46116fd2436140890c91e323c44964905920a26540a2893896db14142c38a5e920f05144834891837e224222ec0a5014601d4039845c964b050c0cd462d8c5a2b22585c4e316160daa011c02307822c9456883f0945f0b2c51789a296c7100c5a2410581c604125adc4b31266224a5acc0bf00b920fe41f80f90d9d2d26041823296870d9c5914b4182e60bb2485c6e301f2216a25cc4b9121527864f08026940b0e4c5024a2585a212cc2248a25174e2b2259ec3930716115a512c1d114492cce02480c1166308dc5754b2d880a302203cc147005e02e403c846305f52ca61688283057123fe2598bb08ff7051c0a088fe8faf1fec16887d6963b02dc02f4567946a0b1c2b3492f8952166a479c92f11e524ee21d8472925f24bc0a1893a95cb00b457241f183e20182589c20104aa115a57fc02900f12bde160815e95eb2e5c1004aef87160fbc5eb4ae787162f5a572c1ef00b52b7e014805c95b3026c05783ac95a70a0c15d4ad1830a04d2018c143006201ea128c1b904a2077a558c37f06e6105a554c34d164911a6234840709a5078e12b81e286a70e2c1a94aa188ce110416f4a9f88ca2a4254bc1a1151f0b641814a8b86a20fc253fc2b3034a0c0a53ec045135529de2e486071682105a4ccc4b713322a12537c1790269143e024850e94d705d41764a5f86ea0c3419440e581ca0594096429985f62c7c14c4a2f945e15da164c2c905d1290e22f859e947f15a42bb89a2947b06fc5d74a3b858e2a1a517c569150d151602a80530a89289e07c8bb8944b0a0c14e4a1d824e2afa335c0070cd5286e1f4845686630dbc198427b817609ea192c0b90649)) (q (ReplayFast.packedGroup 6 0x60c15540a5814a000c16181b1057e149c24e82210f6d149e3cc85270f79127605282c3057e06c430f8695093a1a7230fc0a50c3e1e9437984510909187e0d88129014a230c56485e50b6a235230dc49d0d29149e2f0869a84431ed424e879683230af43518b3e814b0afc0c880a50c361f5425f81b1000620ac16186c50252198c33085270766124c11084a5062a02a4190835314aa2d3a110c45b044210840fc843f165e29e42604527857e0644161861b0362000c41586c5025220b430f85e505860afc293461f8b6a2e8230dc2bf00060b0c0c880f90d8e186c0df8421087e121230dc98d036117f62588449098112060ca89f0853f07fc22d4197889a19920c8c1b10502000c161829f090203e407b82cb11662fa459b84070ca612740c881970bca17bc034812d0c3615a42bf852905722cc456a45d188a61082240c29f0362000c16184810dae12762028be889030a7c2f081b0853f06c400182c3053e120442a81290db11206161883f000603e436e8481090b2b242f285ab05e512062288682853f194c0d8423f890a10720d8c2bf058608fc00181b10f1a1a4c3c58789032a0ed41e285ab0b922d5a0d8c2c3000606c407c86bb076a19fc2268ac90bca16ac1e241b185860afc11f82c30d7220440ca8703089a12744f840a5814a0afc16181b1047e0a7c07c887b0f190a7e00182c311ba1aea052c2c303621ae415f82c3036208fc25980031022203c0ca829f0982101415f82c3036208fc25380a508362a042e8857f14190296243848101490a7e0d882bf058608fc40881950bde15fc5e5423f8d661e0c07c87f883630afc0d8823f000612cc53d85e50b560a7c07c82f30f310a7e16182bf05e61b1a11fc003057e0b0c0d88295105a20ac362896b080a187a0d8c2830966080c1638a370bfa0a7c2f285e3065615a42b08519146a0a742a6823f0361135e3c884d70d7d182e0948a2e8b7716ac1e342a38b7616e42b7860b05451f6613586848ee304a442b80f90f7d1b8622f88b68d9311c422b46c383f226a2357c33f0d57119422b46a581f20ed449146a3867e07e422d461f825222f2279c8310f3e20d45bc813289af03e440a44ad8ee21a8c07c87cc888f0cfc22d441994d22b9a154c0b715f9061623c8ad482f3112c45f413397c62eb2001c133097e12b415f82c3000605e42e08185099a166c2fa8577156610645578403166a049c1c886c2830b17040c282a9111e10661c888da830b0e443cf4179826612ec25f81790f861f043c68aa10ef905e609984bf0586000c3e781790d7a22ac4084179826612fc3e782c3000612ec0bc88ab0dc61b843578a250d0505e609984bf0976216c42c87eb144a1c72099c133083213341dd83f3057e0b0c001840307ba17042fa8ab3030a05e426b82cb11d62abc24984950572090c223885b0f86220c371444780d2166c2e48bc7114e2ac40c881970c3e1b6c5758b390a5203920bcc5c109ce29d40bc4419899a0eec09983f30806000c25384af0832166c53b88be8833111c15f82c300061e6c36484a7083220b2223c4a7099a0eec09983f308060afc00184470d4a13cc5c946a5888e13341dd813307e6100c16180030d4a0b2c55646a5894e1a4c0ca8bc6888f000c44c41338266000c1c84133858604cc2018127057e000c22344d7859617d45578ab3092a26fa0c2c81b0ffa1afc3c881950309111e2e0859b09ce17d42fd860714ea2acc29884d710361ff435f8791088e205226bc17905960a8e26b89be82f32de4562879e826704cc1dd84cd07e20b0c58c83db06320e2400186ab02f20e4415f83bb0bae0b0c1518a1504fa049c00186a50f861a843cf8791032a0b2c43485f88d4b12ac2fa8ab30d4a1b2c4e786be8d4b12ac2fa8ab3115620c44e7881485530e44350417986320e2458c8bdd0bae2f9c154413385861a94099817901362c6416182bf056a2c5457381248d5713341618b1907761a9409983f107b6015c35546c38d861f4c46d8a868d872afc3fe88a30d7d1aae21089d514f91a961dd82c313721292348c4670911158e25584198bf616bc44442e7925e1724254839b143210740a3835c83cb06544d1418589562f1a001c003099a0b0c20c845f057e07941dd834d031606120f2c1e50daa21343d980f9168d079615682e703ca1e1a173c40317d1079640280890d6d000e2b183bb099a0fc420c82c3166a2c645a6831900ae12fc14a845f13c60afc101869117ba0aa415880ab015226e450a890f039202b404d8ad904f2048c08e803f03ca000c41482ad904e1e5404486c283cb11dc242891912fe254459089c480070a64156800305ce1a944ae400383ca23144e6896f000626ea352c2e712422c844c4429992fa253c48b829913851a461dd84cd07e20b0c59a8b19169a0c6402b89e3175610840e480a88ca721f44e745e1832a22ca2b1c4190586133459a8183137226f2293cb3716f1106622f82c3057e194c2f082cb057e0b0c22f86530a4e10643f586a510b5106616185e10832149c15f845f0ca6065435586a50db5149e20c86910bc20afc161845f0ca60eec1ee84cd0ac606543ec8a87024e0fcc20185270bfe1ac23ecc2c30bc215ac2f387d9166e1ac23ecc5690aee15bc3068bb510e5158e14083dd0fb2149c201816b166a049c51d856b0ade29d42b1860d051e) (q (ReplayFast.packedGroup 6 0x94e003894a8153001c05441df800e2a9a0adc00717150476003825281e7001c59340b3800e296a02bc0070165009e003802680ab03cc1fa4053912a124c4524051810a08c2023c00706d22a2c013401f81b21482009c1dd1255001e4c8866f00a2015c02a8053000e004c32782b30a8a056c2628b4e802719ac26f800700a2007c0098a370bca155c0238537011222b42728637034a04745b78322808f28dc2f185610bd6174c2f285ab0966137c003861100ae014c02382a7078e0ecc24b849b07720edc0ef840311b20ec42ff80c906e6031c16982d517462a642c383291301077e259800700ae015402983db097619b40e884490972077c4fe42a7800e014407a8427034a2fd214eca390691077e268829c839b0a0c0e682cf053905361b7832880a30144003865f00ae01540ef8897087e053425e843d08ca24a41658654829b05340efc0510a6e19bc003862903be0a9c33685fd0bca155c561865485df0b1415742a780ae01544ec41df887e197c02885370cde001c314845304d612f4332805500a609f424a84ec832309fc0c841cb85860214119408f811e0172028c2b500a1029e0b5819a80a3014421380f50cde14dc33984de80a3029c0c6866f000e197c3278537146e17bc2bf888105de06fc12d805500a2262a0d3c1a7129906ce22b845b04aa2bd20cbc357048d048e09188f0830704a44b8412b80e2151a091c905028e050447e410386e60dfc1bc8a30806f014401b81b314ae077c04b810306262782081c0370366077c52b809d09ba040c52c842f097a060c0df812302562c3c15282a70606065c40f870b104a117c5dd419784fa065c0e587a909061baa0e5c1cb100620f41c5c45f176d072e13e828d0aba157c2d785ef10ed065e3d18841032e1c42095c051006e06cc0ef8a57012e0c7c4f04123824606cc01a803714ae035c04e84dd0206072c21781df021e060c095838b04060a544e48983164224721c5c1830716272c19989c6871700dc0e58203052a00d41c58333130e2c8448f438b93022c8448d412b806e295c04e84dd020610bc1c5811b025625621c5c03714ae035c08d895682570ccc4a94103806e295c04e84dd0366077c20f812a80130efc0048102863b0fb41c5831c890711344d6441b83660b1a1b6c36d06ae0e9c284807c87c7274c4f0436b894a0da61e183c1004d0b1e5cd898e856f1b244d7423f86d22c8a116c0e513b6016a112c1ff08b1041e2558106844301a42f941df83be295a0acc22102b1016e01580bf00b5088655e813c837b01ac11b8aaa836303741d74149837e2b0a052c1ff0379000e16180a502921b6c00182c3014a052436f83b5036216bc1e241b18aba088416180a502921afc14081b1051a05360df85d08293029400182250442052440d885b047e217a0a4c0a5000608941108195056e052416389f30e4505260a48129044a0654052870913e6088411281490252029415b80f9032a06c45dc828f05261f4c13e81bf175a16c42bf853305d60bbc0a682c504b601dc1168b9b055d052611082b7044a06540528003029214bc2958a750b662354163ca1310310ade1128195014a000c11088570c16205211fc129047e284a14fc6a514250896052800305860afc112429985e616ac2e48227880a105a112c4f30ff9088600182c3014a0afc11086a10f3e1f0c0ca82250b92106c1d087a8844b1e4435087bf025216d45c087ba8443029400187bf080a1f0a0d8c0a5000608843e187bf080a029411087910362000c3df8129057e1e7c3e18195044a22e45b942258f220b2c3cf4221814a0b0c00181b1057e08843fe883502522de4418896307c5088611080a5000606c4112881b103220540ca82270aee0bbc1358708844f0ed42dd4225958a15542ab8ab30aee273c09481e510bd088605282c3000606c407c885b032a135c3b88a2e843b0b2c50b41b180060b0c0d880a50dbd06c605282c30dc60afc16180a500061b2c0d886a10956139435f86230da20e8408786db026603d434287d90316113c1108b61031a117c36a8321044a087418f8a4d053e009a10ec321052a133414c836b043a089c18f89ab12ce07745ed4225844a2d7c22d422184d60e8415b41b18586029437182c3014a1a8415f82c3014a1b2c35881b10d7e1ac416387d9112e2bea0d8c2c3014a10fc15f86cb0d7e0b1c3ec856705d207e42bd845909de1b4423283a1091d06462598ae2814b06c411080a510da112c0d880a504420644562855d0a62120c00182c30a4e265424e4527814a06c416186730d9912763398ac50aae15dc0f286d68323000c15f82c3090606c411080a50ce62b142aa8ab30b660a0441586c502520642241c2bf104608840018483093a04a4421449d85861b3a241c1b1014a0884562823f8aaa2acc4e74221836208840528673102108860d880a5047e0b0c33986b9032a088211fc1b1014a0afc33987f88443088417788750aee12545f642218b9e120c0ca85cf159217b42e6823e8363029400182bf036208843c687830f161e240ca85cb16ad088600180a504421ef43db83b5078e16bc2f688c1159108860d88003057e08842f08798844306c415f80a5025208840ca840507c61e5a110ca930a5e14c42d6857d175a07943cb41b18586000c34d869d0d260afc30d418381a6018a09ccaff0272) (ReplayFast.packedGroup 6 0x9c251832d07b503b605480a307c5037e0ed855c811b2e7c210808b0326023415f853308a6037c12881a50c3629a400b8b9f021e049402180ed054e2d3c22b8b3d02aa06a206fc08b0842023422984bd057e14cc0c98b9f0832037c1388b23046204742008b0d031f043c092411d84e21064229811d021e0eec4bb8125086610bc5868a1b169d047616c811d06360d3c22b40df81160afc1198301164600fc5af84c901360c8c5878457062e0c4c1438ab9169d023653480170842023406f824b0af209dc0c780cf098a26cc5e9845a81bf10840c7808b0842023422984bd032629a400b83fd0b8606941608163060600fc539857a811b064c00b8421011602342e883a9060a063c06f82f1136611640d4c42f12ed037e25e8b9f137a0eec54b89b9050e0fcc01c83cf01be279c0d4831a81bf2e7c547830301be29cc18d8458860b10840c980170116100418289b306c10c162108017060a29cc1b0c45b08b20d841f58ba7169d0c0615f8233164a0c220c9c2b30115063e22980170c0a11bc2388bd70c89022e5d7808b031e2b2425785e50b5625243f182f30fc9063e0c783fd03260c041e4c4db148d064e0c7808b173e2ebc128819286032ebc0c9808b975e12cc260808b06010d662f285ab13a20a2432743018bca15a416f870705121c0216fc2df05ff1b0c594412f874212e2045cbaf096613042f28569025e063c04582c3004a07e459482758bca16ac13a8289100e0bcc4024275902e0bcc408425189ae0bfa097c18f011610841288baf09660b0c5f284c10bca155c1fe835909b6184c58a8275025e221c5b8412f899604bc17fc61307fa0b0c2db83ed04de07f4115427586020bfc465408b8842094404582b504e9022e0c78359175e107416084b307fa13042f285570ad216ac45684c30eb21cfc1e480f5157e049c04544c389661304144862b117d107625984c10c6e17942d5841d051217843ac441d8ed21d8a1acc4b3175e0d6426085e50b5610841e283b30a3d09d613a8a69002e232c01c8b15136215ea1acc7ab0f6e2ec4144c5eb09de17942c98358839b03e42ef86670981064e45f846108be1cda0c7c193031e2ebc45f845f0fc61aa45e887ca8327063c5d78ad70eed063e210845314d2005c144818f09662ebc26085ed0b9a17942d585690aae130c22f8bb9032623ec1e2419390962014369883b157e0e840a0841c831f2ebc259842108a6108c45284b3098217b42e685e30ac217ac2c785e50b56187c22f88c70f561bb434b863f0f421e1c20e833b082e0f140e68193031e0c3e1bd830e8c9f1eac17987ac8c6f12cc49988ac8c57117c230875c8c5322fc311c45f08c21caa30fc45f0f5d02be4338a2680ab0d3460383fb135e0e4c05780548a3f005c53482890a3d06ce1a68c0708560eec0d944898d0e1cd4513872886b30d6435784888c3710b452a84568c23100c1f486ab0311182e54f8458820305d4080460588b2115c10080b117ad1806230845f0e7d028e0ff802480e701cc03780970146242208bc11707b5085613282148bff118422f875880bf118422f875e805b00b402f45c380862e7c00b8a6901da170a2fbc393135d17ce1dd8b628bc30bcc3ad4347868e0d344d745d7863e009a21cc459047210e22e7c4e31549007600e85b0877f027404f8472806f00dc1df45cb92d60b2c16687cc8b8b2c4c22d457d946615f22e1c2a70365028621784588047008c1fd80a1004d16ee0ba89a688bb11741f145b7869e2c6a2d8c34b08b516be5cf83bc8363170c0d8443b96f610ea1dec619077a009a2bec83d073e211a128c25103c6116219ac335119d15ee153845a866b27dc19a89fa8af303644f2455d8c0a1162105c9d71222082c4f643bf877e239c5158335144513a62e284c0861f013c18784e88a8f273c5f78ac4835b0e7c22f8489127206b42488ab1047a05ac54d45459692015a29bc035119d14ce01a8b17046514c623c88be8a5f07e45944527915a1c32290cb6f0396007c028450983a21e720d3c2bf034d13ce05b862a800302fc000402387f6008a012c02508b1104e0248a94850f0a1c20940e781ce18021f6c3bb07d913b60628b7e89cb05ac58344df8bee284226ec26715a9110647987fb120e265a21bc4b30efd00f601e822a877f2384472833714410ac625784d48557049c03b8af6819311340644121863e125a064c4410de9004e009801988960482009c43f002610845cf81c913aa062c1588027002b128c1898437169e119420180c8802710fc210801300322bc2009c43f084200545cf843f0842011418f80a90556009c0098465058a240a117c78d05961e6a01ec03d045d0ac625e8b9f087e062c5bd8ba908750aae08784bd05560efc15844d78776267a0f0ca7103c113161608abc897312bc20288d8893b2b0c2bc8ad488fb0b2c59b85ef0afe240c23e82e8892f02a41f143bd877a21fa24ac2d11406101409488ba887b02141ff815e884f09ac2db431b88de11c402b412b8636175a028c2c300a1001e003812a86d7001c1b54369800e0da21f1c00707c5010600380408827001c4ef43ed800e26d21e3c00717110efe003899281db001c07643b9800e243a1dbc00714f90ec60038aba82fb001c0be4349800e259a16ac007082509be003826e85a7001c50242cf800e2582153c0071355))))) (q (q (q (ReplayFast.packedGroup 6 0x864026800b13f20974161400b816a0e5406e89ef01a2244406d89b701ae233c0708a01043201e44a3804d07ae25d427b853f0a0613d428b8029013e025c18c84e3015629941e68b1103da2adc075800b0082275c388871515da083c04481c284bb036c4db80e11402086405a839501ba27bc068891101ae233c03c894709f614ec27a804901362e5412e8199027e050c5b3899c84bb037413189ee80f313ec29d84f70a0613d4024886b028e0c9403c819b033213cc12e89ed08aa17c45ca89f8809b27dc27a851701c2280406b88cf0092034448880dd13de0c241ba836d13f20f4c4ba8a61009a2672184c4f50b0613e405d89ed05ef297c178c45513f10b0e1e789fc85772b7c467425192860102125c41f03d1038606d89b701c208660b5821182ce27f41e9897481c303844fb837d01ba27bc11e80d7119e0344488802900ce02d420980d7119e03744f7820d83d2107c465420985f6251a070c0dd13de08f406b88cf01a22444014806701b626dc05a809f012e0c4c53283cf07ae0f344fe897506fe05ac20982db1196038452e831683970d34163415f978a07fc5a5832106d105261ff83c882670b0c1ff84cf09b601465cf813306422e7c161814916de10f4074841f00a207fc2eb414987fe2c3420f81ca826706941ac403d849600f2042c81d0f8a0214561855f0aae04ca042c08510720b2c0a48b010ade15a4099c5770266218a0a4c1bf0292096c0fc82050ede057c161822a8293021441c82cb05d215fc255808510720b2c174849d0aee06fc2b48b0103f2131c106876f041201440af4133810a20e42558ad503ca1b94263814912be08443b782c30266082622f88528293021441c8ad504b607e4104876f058608ac0a4808510720b2c3e284ab0aaa157c2ab8ab30aee2c0456a81f9098e082404c876e836312ac5a8415f810a20e43e286e505e224340ca88628267268c56a818d04b610f40e581270a8502c6254888c810b207409980850fee12dc16880b10c06131c232856f0a5e1162058c0b10dca02143fb845f10a60154430849510c502c63e2885d0162057c43080850fee0b4425b84ab0cfa06c4429845f122a180c2018465026209444d081a083630d344bc8c0701160dea0afc0850fee0b444318a030c0e15a42da8b290d4618720aec4b705a222a2099c4ab0f8902c63e280b105e21dbc230808511d21fda058c76f0f8a12ac058885308c602143fb84e714ea22b439340b18ede11843e284ab10c602143fb881d096e0b444548aaf10c2100c1a6897a810b06c4264881d02661f1414084ab034a0b0439380b114fe0b1410c876f010a049c55a82bb037e15bc0e5895b10a502160ae815f01ea0214370885284330a040e088af04ca118410c40b1849606c417b82b3016106c609982b3034a0b04184872710c6212422983a1089e28ac0d88a49075104ce099885308be20743e2828105e222da099c81d0f8a19f418f885d05e20ee4099886087cf07e422383e686c30d8456485ef0afe14c4174442f817e2ba21f7c71b0f6607043af435387de0d4a20ec06b16050aae155873288330c7c00f4401894e227456543f588c2122a1f6c87115890fae2bf855f0ade151a1f0c9dd0f2506860e481c7004d04360d0810c87b7129452e80f1076d018605f8060877b013c036837515550c1618286c314810b1e22d808b170504d62f285e30b6a28e409a40bb817606f206fcb9b01be0b1a1bdc38708e50db64fb837b13f90d860098a9086b30c7c5e6834a869f0c7c19084968697275401381c9084106e60e381b8814b0774052432d880a2a0c5d6431b88c21cca0f0c0f9167607820bcc46102f10c5e022802684730e8411c430388c211142338302860b1184181cb9d091508e6221859e814308e40504301863e0c8405442a3859610140f0812905450bc642e80f90dc90aae3b380f90d1d08662ad85550aa62acc10c82ab150d0b8609487be85b304a45434285968a0d3415641b982aa0a140dc80a4856f128c1f142ad8bee115a153c34b004d01ce1fe813100e50a1e14385bb12d10a1e0b68171130909e65628913150d09d62f685cd0bd613bc2f28593165606b20f0c12911a9075609485dc826b2cb435783e082472eb409188d4824b203c51386ba824705045ab410b8bca17bc2ab85690afe151a058c1e112ed023622f88b480e701cc023408b81620ada03fc013117d01ce038807507e9007e04685d1175e2b240ea84210116048c30d801f094601cc1258279021e299c5a64073975e022c04685d103aa2b24091801f0946108430d8073024a0b0c1198b5f00fe115c232831b021624fc5a64125975e022c04685d103aa2b24091801f0946108430d810f00062d341198a671645007e2f28569097a2c3c26f803f0006136c1ac8275046608c4267828103f2007c20088df0579048e5d7808b011a0754143825b049609e406c89bd05c2033c05a809b162e29a414a810f0006136c5f28ae7026a22fc09282a502462b242f7857f08be0ab456a86b6850f02342e884db175e075400b8a6900e6022c25e810f000608cc267803f0c2204720eac08d175e22fc2ff8ac90bca15a42d583c5093618040ea81da84e302f41b641db88c2117c3a641d592da0b2c0fc860a835303e4360419392862b9a091c12311ea22140ea844082ab0a145ef411d877a) (ReplayFast.packedGroup 6 0xee00283dd005a2674008813f019a26dc0a0894701d600ea016c011027e001404d89b88023012c488802d136e03644f780d3119e01e400882fc805b002c4fd800913fa0dc405a802c8097002c4fd800913fa0dc405a80cd136e00b620a816b081a15cc29e819a8013002c4fd800906de0f3c4fb4009800a002c4fd802d079e0f4c4fb89750012233c0258331136e1474530899d03462f9a004c9f7000a128403c80b5013e027406a80d313de26dc0b38009047a280406b893a805b001425084a300f2002c4fd809f013a025c4fa804d122202544db80d302b6233c4f7823b015605bc0b9899d12ea0f644fb8adf09ea160c0a68a5f061627e41a983db06aa00b2055c8cf005227bc0338079016a0834287409593ea01e405a8169012a233c06a89ef04760f3c1e989f7001225d204ac00b009627ea026c00b13f6032c06688cf136e012e1e7804b13ed004610789d7083e0042007c1371339001600280d513de002c4fd800f13ee11fc500848701ae27fa002c04d1222002c4fd800f13ee001404f809d012e02544db815b13de02ac008841f005b27bc4eb802d15b609ea055c355000a0134488800b13f60d5c4fc831d07a2129204ac8cf0016012c4fd4093933a2bbc4fc404d801627ec002800f13ee032c46780cd136e012e1e9800112e9003e1e78005801627ec04f89fd000a10544db80d913de003c4fb801107aa0f340954011801627ec24389fe801f002c4fd89fd073e003c4fc809b013a027c00589fb082a26dc079891101b227bc00882070099004604d809d013e002c4fd8415136e03cc48880d3119e03644f78079048e141427c81e9083e00b2007c00b13f610544db80d913de026c04e809f01e6244406988cf06e201e4186800f16da065a007c00b13f60d5c03c83430b2e13e41328b1c800b27f402589f7000a244406889b701a6036400780ab13f1003e04980d913de034c467800b13f60dc403c845513da003c04a854e801f081c11b804f03f62d940d5800f13ae0edc00880bb02e205d44ce80ef12e903460498067009e002c4fd837100f202d40b581b509ca2aac28685a101b615341d388cf06ae03544fc89ef090e03444ff41b58126002c4fd837100f206d446780d513de08dc4f681c30b4a161c17b41c380f2002c4fd80b5074e0d5c17841b582d6002c4fd837100f202d404f80db0b4a16fc1d3835506ae27e45c68bd681b701e404ac4f915bd024e50081c313de035406c804f08d6233c4db8067001627ec03c84e509ea2b7a002c04b13ee27f400289fd13f20c3406689b702d6033c4f7804f001627ec1b88079016a024c4f680110379024e4fc80cf0196002c4fd8093005a088c163402d919e232c01689d681270c3400589fb06e201e45fc4005819a26dc0b580cf13de013c00589fb06e202d400284f9037a013623f804c800b03344db816b019e27bc027800b13f60dc405a847f140211544f681bd000a161c0494005819a26dc06588cf00f200145ac409380f2002c4fd83710651012e04a89fd0096036c4fc8093119e03544f7823d046e01360268a008127036c4fc8093001627ec1b88079016a06d427a84ff0b7a16a45c841b580f22b7a06dc00b13f60dc403c80db0b4a168c27c8503036a27bc06780d5057624420dac079001627ec11e8237140227b40f8891106ae09ec4eb81b5174e01140f488cf01a6086410489b68433027c04b8313004e29944a141e983d22c720f8c0790196233c10c81f113fd036e03c800b13f602d41d383571222033c4f7823d0495012e02580959222033c4f7800b13f611fc2438a0113fe10b41df404b801627ec4fe837100f202d403380db12ea012c0ba809481b7002c4fd809f013a025c06d89b7170a27bc23f824b890e28045d389fe84332e9c50040ab919e00a44f7800b13f60dc403c809d06ae09c41b28203040e02ac46540db93fa05ac033800b13f60dc403c80b50432025628580950b420f741d3835506ae036a10cc0790cd108464f7847f140101e600589fb00f227fc19c88cf01aa037624389ee81b729544fc407981b62e9c06d800b13f602d404f8a0106e603744fe8a5106262dec21883d712ea012c0ba8079119e08444f780cf01b224444db8067082a092c4a380431286086457389f5027e0924217424b828e2a7419542198136027404b80a905c5084650081c3801611fc4fd4079801627ec1b980b501aa032c06989ef122226dc11e80670a2a01e2070c47f13dd03761e780db801627ec05a833513ee035406580d3009e0dbc19989ef122226dc4ff806700f2140428180d7140208f428684e50421035e06a89ef009e002c4fd836f01a626dc065891100f214042c0854b0a06035c06d85d513f1036e06a89ef01a626dc065891100ce02d422a89ed046e14340b3811512e9035e00589fb06ae27e4068c45513da107c5b289d680f300e403c835506ae2d744fc407985f6046c4a3400b81ba034406b89ef1222233c0058ae50552092c4eb400b81c2280406b88cf01b626dc068891101ba27bc1ca80b5012e13d427b85030016086403c8947038609745298313174e10d421083cd04a10976467804900ce27dc1b6833709da27fc4fa841f13ae09ec5768355027e050c5348b8f1339070e46783cf13ee0cdc4ff83a906aa09ec20f89d681572e0c4f6404d88aa27b2005c0db136e)) (q (ReplayFast.packedGroup 6 0x3cc1c98a01047a090c4f7821f13d900460b6800f05da251a005c02d0022244400580490a6d002e005802d13f61054063800113f20ddc0b5806d001e251c0188ae9027e05044ce802d13f6031c00089f900160ddc0b5806d001e251c58c8beb12e900c60188975006a0f5c01689f70072045419a4039800227e41868587005a05344fd4035805a0044488803f00de002c4fd8415018e05ac2018001001e251c00285390336067409f814104c6021c11f899d13de087c11480ef0cf2011c5ed83f0806308d4016800b13f61054063816b000a00c44f780350a3614e427e4035801e0cac4a34031801e251c071800b005a27ec20a80c702d6098c0ce85390a360712016c00b02d6003c4a3802d006a25d4195851b0a3a14e427d8039046a02440cc82e5149e233c018805a8073002c01a8975001e251c071800113f20ddc0b5806d15320b6c05f89ef162e233a01aca4f006a267401c83dd027900e61eb89f7149e00d44ce818d007200044fc8a4f119e02fc024800b06ee05ac036850d0b2a2f8401dc355075100e6077818100e2003c002823500ae0e1c500823d0492090c4f789f513da2c245c782c1170e056201ac8cf017e003c4a38049005a00044fc800b06ee05ac03683df045a0394294852315d614d411a819905ca00c612f8b0913dd00b60078061128d002e4fe83cf001600c4008802d066900c64fe802f800a0e12016c0351221002e00589fc8023003c4a381470021002e1e789f7000227e4007894707a6297c4ba8a630655002605689fb119e030c0248005001627d40b9802d0012077c12089ec805b27fc06e89fa801727fc4fd8259001500065af8001122100a62688a00802f001458a401193f602f40078947005e0044467800113f20d5c5be80310a0a0cd428d83cf001a27f2008c9fb001e251c08f89b7022a25d400880bd005e0d5c1958b1f00f5004600089f8801b003c4a383d70095000618a800f128e000400883cf07ae27f44ba817505da146428e850309f62b7c4678039023e26dc1cb82fa800300044fd835f00990006000802d119d000605e803b13ee0dbc0078947005e0cc402e852909ea13dc2c1850306520034000897507a627f401489b700fa26740b8814517aa01ec17e83dd06aa080c00b89370c0900a60078947028e1054014407d93ee00ec05e800f128e00bc02e836f09ea160c194800d000225d40c083d313fa013c0338075000a01f41c6805702fa08d45df89f480fb27dc0078947005e02f402e84f5009e019c500807d13ea09245df407d959e0382000c3310a3a01d40078947000a00045a081c5136e27d44fe83c701660934108402d96be244401d831513ee0dbc01c832306aa003c4a3811f022a26dc4ba82fb02ce00b4280403b862a0e540078947066a00e45af811f064624444db811506aa0bec5ba897480230f3c00289fd00762c54008403b8712001401d8a5507ba01f424f89fa80fb003c4a3800506e20f5c4ba8101074610541cd8079136e24440a88b2280770e24002835506be0d8c4fd8911017a0dc403c8975162a00ea03cc067001e251c00280e302ea2a6417682350a32001c28182fb136d0046467800f128e00ac4ce807906aa0d7c1b189fb0076244405e8975028a004403d4079862a001457c832313f6011400f857c80c304fc0a38b43122101361c080050759012e535897480870f7c5ea4041973e0014243847b13de093c5004029816e2b7c01484fb13fa14ec053403b87ae0cd2018cadf016e2c12016c5830a2e0ca40068ab68053031c0148adf09ee13ec281853b00f62df40b283550125004658f8a60801f00444fb811b119e003c08c8111136e25d400083a913f5003e00889f7119e00b44fd800f023226da007c8cf06ce24441af89f9001e0cdc4ff8375061a300c46780b700520d5402185850a0601ec09f8143084a2672016c01113ee04644db8001022225d2008c01115ce03ac30c85ce8023010c189832307fe232407e80430626009c0218313064604cc008899d079e046c0888119050e233c4ba89b701ce00b40db8b7a805b13ec28380bf009201a41aa800513ae10840188ae5174e24444f78a0106ce2d7c13b8103046a2baa008c04306260c8c002807101d2009c00889b7079e046c4fe88cf02d603fc09f83ff02a624445858029079a0f541978b970082082c1d78341082a27ea008c0e9029e2b9a007c30d06ea2fe456f400b88f62802004c37306e2280416989fc800b003c48880cb119e012406789ef001227f401689b702d6002c4fd841500220dc40028079016a026c02589ed0076088c465806109ea13ec29d8b77033a26741318220809701240b5841506e202e40de853b09f2067413580608077001404e803a801f00244fe802d136e05ac00589fb082a0dc403c80b500960e9c2d3853b033601344a3802d136e004404d813f0286003a026c00b13f600244fe802d136e10541b88079016a00bc0a3804b124a01ea025c011001627ec04f835506ae2f5c4fc402d800a027c04d809d01e6036448889ef005a080c10389ed007706ec100402d805a141404d809d013e03cc48880d3119e00a4008800b13f602d40cb807d13f20d545eb402d8136027404f80f31222034c06d88ce80230f74008802d133a00ec4888145128e010c00283dd002200b44ce803b122205144a380eb15b9) (q (ReplayFast.packedGroup 6 0x1e441e40bb80a21d5a05cc3bb08be20f455489b910fe0d1a05bc005160200ba05ac28d04fa0f8a059cacd0e5902b656687388157114c01840a795e60c9a031c063000902963118ac30c0100e601c87748147129c0648ac90bca178c51c864902be13ac3d8401b90e60a6c1bf82cd04fe15fc2af84f105d20bac4498a6d018a05ac00d407f810e209c22f80a300fe20c2043c0a702661b1405180a5105e20c410183210f2e004c33187f9128a021c0df8418814f1d3c386879700a21fe2052c8310ff2028c0098797128a06fc21185d0814720c43ea84b31042112c26085e31472198c051879716b606440df80f5003e14840af87f90b961b140ea882a81471e5c3a788310faa12cc410844b098217942ab852680a31184028409d8a121dca020c1c102f20102043c0350bc628e4085874f0692057c1d980871055026e0e480978642007a032c06503590256032830e8037019400d409380ca2a62048c06515d5023e39489450e79021e55985b302520f9c597407d898217942ab8ac30d76203c07c862c80df00143e7806e80f712dc1d54079873e117c210843f14861abc480406d837e0e2a035c4a9098d01a6203846d0311019e5a9803480cb01e4257807900ca01a40358bb1098218945d781bf0c1e189a032c5e50aa2019c035807d0c4a019403d863280cb17942f18a390b6a164c03c806500d201b4033800506b62cfc31f815f0c8101f62f2856903ae154431380870c6a11840e0807c810f15a40eb85930a5a01a403380870c2e052c32c40878266195c595802e80fb019c035821480f71184132821680f3192c03c862100d201ac03d81330ce225cc32e407b8c9618ec318806900d60704307865c80f3192c33b806900ce052c2958ab303ae197203ac2e10f2101c603a82a680df0a340024063958600ba01ec4590aba0efc01e40618146009a02ec4b300b729d42f38893147a1302028c1c1176d01362558a4b176e131c12d81bf0ade2704115404b85a22342023c1e3033d011625d811c8087010438a86eb003e06fc37f8ac30aaa28e4559804300261be425982d116521b0c26a4043928a1baa020c7150dd60104099868101121c42020c6eb0e2a129c3738461008210fc00986f911221082020cbd90e2900fe230845f0eae04cc41e4039807210fc01f87db0fc22b242f381b0807f00fc353843f0fc22b242f285570b560e943ee403f8df210fc099873504ca002201cc6f9007e1f7401c81330e6a11840e084010fc100e632886a701f200e439a8421037e1f24149829f0aaa1f7c51c815f0fc100fe3ed86f908be2eec3f0403989562b340e08638806b004c56440058f8600143be86f3089a23fc2f28569005e0b7c3be40058f8600ec00280390f81001600980050076108c2588034800b1bcc002844f0f4900163cd803f0efa12dc379826b084e00142bb84650ad21164297802e807f08bc3e183610f3500ee3e1873111822f6201cc07f0c8e117c3d78321063e02a40c585af0342029201ac4c10bca15a45aa802f0c8e117c3d785d100a20c8402a81c70d3a1ef422e812904fa02a415e81f90b6100c618f834a805f001c400802f1036112c3c681cd0d7a235c22f8461101204cc3a2402f8f1a00bc0df870703821d14099801f103500be0df86bd1036001c5d781cd0f1900b620285f080570fac26340298e661d9c15580b0802f12b41494011808a1082007c7ed0e3e1ee44568764801b0ed409a400b896213a4214400790b61c74226885b000e007c0df800b0fd62d6c3db400790b6002c3f580070ec612cc33a813311361b6426085e50bc615a451c815f10222f0c42a400b90b6002c416801310220b2c1b0400b9022001c3b182bf10b6004c33a807f08be212c19087b7159225142f181bf147210640af80ec800f001c408400988c212ac0e08304800f11843db8bb703821c72002c2cd116100060078947002e233c0248011001626dc00089f900da00140038ba714020de400489fb01860f3c1eb89fd12ea003407181750a32146c1228ba3083a140c11a823d13ea27b44f782f504e6080c10f819712210026002801107060eba003c017119e004400589b7000227e40078947000a001c4fd8383001225d40148911016e0f3c2f489fd06aa0ddc0ba800d00f214644ce8525008500a61b38af8801300445298383173e003c4a38017119e00ac00589b7000227e4036800502f60f6428889fd046a0ddc00489f502ee00a41d889ef03da0304209402993ea00a44fe4009973e00140c38934800f27fc008800b136e001c4ba817b0081001e00b88cf13fe0ce400789470056030c02e84f50a2e13e41ca8b9f0022002c4db800505da29840ba899d13fa0e3c00480068023002c4db811313ee00044fc830d06ea0044018800113f227dc4ba8011061a0dd4016800f128e038c027806d000a04145308b41052a26744fa806313ae00cc1a1859709c206bc56089ec805b25d44fb800113f2003c4a388cf005600bc0168a5e805f003c4a3801112ea038c00089f913ee0c341ba8335005e27f40e2803187321462016c5890b16147427f808f05d900464ba8011007627ea008c355000227e400589b7000a0d5c488803f164a2e641e5813f133a0044061811f119d00460b6800f128e038c4fb800b136e00044fc80110a32146c29283bd025a08d41ef89fd02fe) (ReplayFast.packedGroup 6 0x1540df8025128a02045ad828d09321d1c226867b10ca119c0e981770816002c02781cf05ae15c4048826d03ee0cc42474047895e00e42268ac90bd613bc2f28551003e06fc02389450102250439f4047807211343144037807211340088ac90bca15442f584ef0ba206fc04085ef0afe0e4422f803703b61a24240875c806f00e42268011159217942a885eb09de17440df808100aa00440128039089a2b242f18a39090a1d943a785990e8100465cf8047097a014c2108011006e048418081dd087500de25e8037161e0a940534061806a17942ab801f037e02945aa405380a6107c00f4053808e014c0dc805d973e0d3a02dc0b508ad014e5cf80470602011c4de8025002602841578485058a18540034047808e014c00880a7007200542288ac90bda17342f28557011206fc03783a1082e17cc0304053883e0222025cb370bda17342f285b50b56048a01cc05300720054225804a80a7007c0df805300b6004c02e845f11021bea02ec8d700a5016e0298ac90bca155c561870108be2262029c6ef0072014c22f86ed002a230c025c3a1181612e420180419332009201cc041009600d42f28557000a00e434140418096001401a85e50aae00bc56181bf003e04cc02086e88097016c03684a7000a1bf4341802f00ba1824003804b09ce03e423a819080db00140178133003e01b438c405b894e001437486fd0966016c56640af90162b0c3d840ad83fe2f1204bc3f10049023e13182c88117205443787ba81132ebc00a808b003e10845e2834d011204cc2e281bb0776301c3eb828481132ebc2538089159217942f385690b56025c01282f3015a12cc469808e812f108400f81b300a9023e3458bc30e81022600a801f173e108404b831f01122ebc045cac90bca16ac01282f300c2001a044c055178a301c0ff842b004e0da41b580f11551021e1fd802480c304bc0124047808e2e9201bc015014e0ea45798036808b0b2c026402580c200943a1804502f20052030c025008a0184043801480c301140308baf037e2632030cb9f004a011456489450bca06fc2d5801f0842025c00e845300c2010439d8761052e0d22012c045004a04cc00f81bf01122b240458945100e0a24017408b804a04cc00282890f59022601280450266007c0df844d0e2e1bc41c5870480c32b242f2856905bd01163df8819008a213c05c885e808b005401281330ed6011442b84a908c2217c1d085fb04720c4444a890116c217c42c8816b08d609a404a833a808b113c3914031873a0052012c031004a1e643638835011201fa018c031008a1a6c0ca878b03ca0b2c2ba8a3915121efc0308bcf08ea0ac2022c031008a1b7c01880450d760b2c1c8890308fa11e417c4045832a011440c8089101d011614082cb121a15640df8baf179e023a018c005004a00bc41986dd00621fc4085803510bd00c614084ab07d61834439846508b207e44b68567156611e42fa4025804a022c01880350bca155c00286dd0073001c509802e806300c40458025002a05e401c808900861a3201cc0430ec100c60458025006a179c544864316a22b343d6872f03160afc1908031002a062c01a85e3147212bc2b2803908a6100c0e3810f0089022e42f87bf10320a0404586df004a0a5425f885701f2284c455855508be28e4427818b0642064c09d82b3021e249c4988aa30a3216542ef8469015e0d142328955016b089403840af8566135423482c5068a29c4038895481171c8c3b584611512139c53a87bf13362062012c0250fe61b7c3df808f096e022a047c0f910ad022e01287bf0fe609fc40c82d1011607e422c84650e260a3a045c2d107da1efa012c0250ef62cdc3c585e505060b442b489030d860ae2012c08b057e009403ec44b002900962578025037e01f2012cac90bca15a42ab802503f2023c5948124811f1ab40e687e8811712bc00a844b010e234c39d868d015e1d82043c1790e5d018616585f8807f21343d986d517a2203200dc3a91459005601f801b002a00d403085e481030fd4361821280c3129c5e04015807e006c01a85e50b5615a45cf801500c202040df801f012e10642e883010ea6094c1f1875503ba05545d6873d03f20a2c17782b8810300fc030801b0026023a030c01b002a00fc021c09b006a178c51c85e50aae2e7c001818b007206fc0e380b48073026c5cf8060802b00fc00d80350bc628e45cf8729013600e43c982bf0086062c00a8061803e10640af8060802b062c04d8b9f038e06841f1841f0029010e00d803f01362e7c2e887a7038e048450487a080730b9401f80350bde15fc1f08042803700fc04080390966021c5d784c10bca178c2f78569147202fc084801a80872b1c021408785ca06fc021844d11fe2d6c2f7862f03b10206021803f0072113447f80bb01021e4c3a58b5b032206fc07a801f0a4206a404340818bc628e42f285ab0ad2155c01f8b9f017e2d6c0c881bf01ea007c061875309120b041ff81a502c60bcc04083630eaa022c16740c3807e178c51c85e50b5615a45cf82bf0266057c01281f916521ad453787fe817f1e1405ec2ff009502ee2308bb2817312ac05c403f807e211a05cc45f179201e201fc03f0da21ea442080f91006078443788450172117c1dd8411168a20f201fc80300861ea405d8847007e2edc25581bf0266)))) (q (q (ReplayFast.packedGroup 6 0x34e0108099016e21e205dc021013202dc025805d0266116c0fc8b2f025221e400840b78132012c02e813300420cfc22d81f9016e15b4597812907be058400840b7813200842e682268133031c0104093880a0262040cac301360a4a02fc003016d012e02e846100860a0404085d1037e0a342aa8a39010a008402f82c7096a119c025863d016610540f7408188c2018402f802101760a6405985c508b601f60dd80d28097012c5f9402188c2008402981330125008602e8021173e024c04080068043118402f806100ba01f4021829f00460082040c081005e036414f8086816f071c0ff80b681b30c84509829f0aaa02cc559845b03f207fc597812700eb01d4061805b004d035e03e80510121035602880188127117c04940d3804621fa068c0a301f2022205dc0c700a500160638004816f08c41b1845a814b12ac03c409b807203e401e40998a260f94094801080db117c023404d814a117c1ff80a5009a04fc023806d0502026c165805f013207e458089650ad202ea052c055113e17040268055007a01fc16585f514722abc24980d0809b0154202800709520ffc049802f08be17d455980a50596133400280b7149601345db820500a5034652286af09b100b6254802c806303140188490819f12ec4d7407580ea02b4061402580460094046809d05a9033615f822a804302cc04385c50186025c0108ad081970174246849108ca10fc21c401586760052064c33d0029016602c8014818f0e8400a40c5889e0052012c3f30049030e1fb802481830fe401240b3869a0092056c351004902a61f48024813b103c012408d8822009203ac3c10049016e1e1802480ab0ff401240238776009200ec023013a01a402e800500aa0074173801480ab0154011809d00ba01a42e0800500b6100c046405b92f60cfc12b4055804a016c0024023864204cc002805b004a0fec1a680ad00aa008c18380f10b5d01b600e80b308be04cc04e405d88be027400280b3015204cc190805b004a0fec1a680ad00aa0da41838bf10181012e201804a80b7170403483b500b604cc04e88f70029016e037840507ba007403a88f9092a0a8c22f806d00e60acc04e8321031604e44d3805b02ae29c402e40c1877621fa022c045007102fe03382d1007902ee2bb818480030004485408b8002022a01fc001007d01d600080748053000401440858002021205ac00107dd02ce000831a815f00042be405f8002017a055c00116f102a6000864c814f00043fe40a5800220da051c0011099028600087e6813b00043d9409b800220a2049c00110a1024600086848113000436a408180021b8a03ec0010d1d01ce000879e80df00043c8406d80021e02034c0010f75019e00087ee80c70004392406180021d9a029c0010ed9013e0008750809300043fa404780022032021c0010e9100f600088148077000432d403980021afa01bc0010e1100d6000871a803f0004399401d80021a8200dc0010ded0066000870e802f0004358401380021c82008c0010db5003e05488e2801b00042be801a801704c40124001801e00340008037006a17ac27780110f7201f40058133009e1eaa006c00b001e04cc00f81bf00fa2514017801100fa2b242f584ef0002002c0078133003e06fc4a288050d22204a000c001006a17940078557001604cc00f81bf00c6004c0e3809b173e003401280730806062423289a104a50006007800100160b942578133003e06fc09f8039089a2ec400c81f50092007400b800504ea1ddc5508786802f12bc01c8bb10016003c099801f037e00640fa801d089a17ac2a481f304c203042f1856109de17942ab8ac3005e005c466827f05220a8407b817300d2024a00ec5e50aae003c0058133003e06fc008801c803300442578039176217ac27785e50aae1134007800b0266007c0df8019003b02bc22f88a1001e0044002800d0146009200cc1d1002e2b0c0278776802f00bc34887ca8003003c008800b0266007c01c8099056a086c0008453090500060078011001604cc00f841b056a000401c801703a211240df809d128a1f1a00bc00f0022002c099801f08360ad4000809904360b7401c87d1141e07ac20f8a1e801f00440238019159217942da85570ba2072c01282c7067e06fc00780171586187401d40178c3a00ba007c011008e006456485e3147217942ab85d10396009400b8007001e119c596401780c20c8400885d100c2007406f8b9f01522b8422c855d04b20aba005c01108a600e400a8451007a002c21081bf159217942ab8043002d012e2028040807b012c01a85e3147217942b4800b00222e7c04d806d057e17440e3818b056e11740d0827d00a600f40fc80670f621a5c3c3863d057a100c093812916d60092036c00b002217440e3809b009600d42f285690bce129c0c5800308ba09f4029803d16a207e43c3896d0f29014e5cf80aa8097012c00884370072014c03689410f6101b651289410eed014e008804b00721e1c3c784490bfa17ac277804f8d220012025c04b00220152025c025002200e4002804b0d3e1a6400685fc80970014012804b006f004401c87790f1228943dc401791262b0c00b400b8016011c01c844d00222b242f384a700aa0094059800d0075002e023803705ca00e42268011159217ac27785d30a9217942ab85510ba2) (ReplayFast.packedGroup 5 0x184c0088003001a00240058133034a0b0425584c70abe17d455980f5002a01540b1827900ee0b4402480a1073e0d72008c003034a004200ac4ab001617d455988a10c0e0054255800b02ba02e40504019801a03d400480030956002c0098063034a2dbc01a839f003200b402a40198016000c0d282c102c601dc1ae400d801602c404540098032003402182650011003600c800b00a22edc03080530172003200cc4ab0016004c0318037176e06fc03c800d816a227c0064015817a0122008c00305662c540c740038042006400180ab001621bc05340038032000c0058021176e004408380388007002c00c80210022000c2b180150051000e01080190016009c0018044804f0084255800b098e157c00880f9111617ea008c011007900860348073003a007c005892f0aee1374037401180fe0064008800b0b8200ac03440198032002c2e080210086018400f828100d622dc5db857f0ade03ec0134021809a0f2200cc01900e6035405340198042002c00c826714960b2c02384ab0016099c52582cb0b3617640188036804301bc03484dd0afe002c0354019804217040a4801900e6007c165892c8033008400588a10aee2edc2e085f5156621bc01982810292009c02884dd0031009e027808f12da08742a040218266029c021826700de00dc004c0c5001100560e08090800f002c033815d000d0036059804108b6171403e82ac8017008422f80270146002c20280af02c1002e013805b002a0034057800a801b008c22f8315062603045a7806d024e01ec050400b80b6009c0258b9f08be00340d0800b007d003600a845f004e012c02d8421001a01b4011845f08ae025c0608ba700aa049c58c807b169a0282006c421000614cc01a802308a6000c25d83a916be08c422a89eb001a23bc08b81e70866282a00ac45f004e008c025800300b6028c010846508d6119c23a84771352115c04281f900da02b425d887f006a0ea42ce8af104fa14cc02e840909a20ae42b5858d0b5a032400a83c500b2025202ec9e9145223b408b81e70866281a02dc403004e012c5cf845f00060274046805b015202b41a984cf09b609bc02e81fd00ae069c01f405d819a06fc0d0805d031601b456180a1053a155202dc0230806117c01380a30042115c22d82ad00da11940fc887f015e09f420b85c90b8e15a451c82bd09a6017409385df01860154068402780962e7c190805f00e2021c059845700ea0c7c013805b01e2025c2528393019d01c6025805d0266008404c8071007a026c1964071809604cc01080b700e215b42dc809280e3012c02f805d02660c8405d807101a6004416c818b017d)) (q (ReplayFast.packedGroup 3 0x3c0c18087004602cc061400f857e06fc49e800e800f0024255800b098e157c04081bf00060afc2cd85d908ca001c115825b018e1232003c003057e0024255800b098e157c04081bf127a17d455981f904aa2c044b882c5024e001c0868011013e00540c1800f8642003a00ac0870049003e5948017063e003a008c2bf127a09bc2a2400784aa119400484ab0016131c2af8081037e0e4c003825b175e176a003c003057e24f4255800b0466020c02b808d152e227c003400980220024001800d01ea06945b78047005e006409f803b0956000c172800b0b3617242ec80c500c9004600680f50012000c0058bb7037e) (q (ReplayFast.packedGroup 2 0x12ec00280ca80070074000c0010012026c00640018956002c1408003098e157c14780090001000e003800300c201440094007800600245e880d680070024255800b098e157c04081bf0006029400480890502002c45580a280070024255800b098e157c04080030bea2acc003845903f22c044b882c5024e) (ReplayFast.packedGroup 0 0x18001003e006c13285c100160c0c2cd80850bb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18899 : (runProg 6 (evenMask 217) (s18899,get4 s18899 0) p18899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h76 h84 h90 h93 h98 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1070 u93 93),(R Z7596 u28 28),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R Z2396 u106 106) u112 112),Z3879⟩,⟨⟨Z288,Z6729,Z288,Z288⟩,(R u57 Z1242 57),(R u56 Z2890 56),(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R Z514 u12 12),Z6923,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1652,Z3372,(R (R Z5104 u84 84) u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z7250 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2007 71),Z3620,(R (R Z5325 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5588 u100 100) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R Z7749 u28 28),Z1107,Z1107⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z4115 u124 124)⟩,⟨⟨(R u71 Z324 71),Z6750,(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1365 u28 28),(R u121 Z2957 121),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z7004,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,(R u114 (R u98 Z1757 98) 114),Z3430,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩,⟨⟨(R u76 Z790 76),Z7346,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u56 Z2047 56),Z3689,(R (R Z5352 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1143 7),(R u56 Z2671 56),(R Z4283 u90 90)⟩,⟨⟨(R u7 Z340 7),Z6786,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 Z1542 126),(R (R Z3092 u44 44) u64 64),(R Z4979 u100 100)⟩,⟨⟨Z653,Z7077,Z653,Z653⟩,Z1893,Z3491,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨Z875,Z7437,Z875,Z875⟩,(R u121 Z2126 121),Z3754,(R (R Z5398 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5830 u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,(R u56 Z1189 56),(R u62 (R u56 Z2787 56) 62),(R Z4430 u106 106)⟩,⟨⟨Z387,(R Z6841 u28 28),Z387,Z387⟩,(R (R Z1603 u93 93) u127 127),Z3321,(R Z5037 u112 112)⟩,⟨⟨Z703,Z7153,Z703,Z703⟩,(R u98 Z1955 98),Z3572,(R Z5269 u106 106)⟩,⟨⟨(R Z966 u84 84),Z7517,(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2316 u46 46) u61 61),Z3854,(R (R Z5452 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5535 u93 93) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1080,Z7625,Z1080,Z1080⟩,(R u63 Z2411 63),Z3883⟩,⟨⟨Z295,Z6734,Z295,Z295⟩,(R (R Z1282 u90 90) u93 93),(R (R u56 Z2899 56) u64 64),Z4926⟩,⟨⟨(R Z519 u43 43),Z6937,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1658,Z3380,(R (R (R Z5113 u84 84) u93 93) u124 124)⟩,⟨⟨(R u71 Z751 71),Z7260,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2016 71),Z3647,(R (R (R Z5330 u90 90) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5606 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z7760 u28 28),Z1114,Z1114⟩,Z2635,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u71 Z328 71),(R Z6754 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1388,(R u62 (R u57 Z2971 57) 62),Z4955⟩,⟨⟨Z609,Z7046,Z609,Z609⟩,(R Z1787 u43 43),Z3446,(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R u76 Z801 76),Z7377,(R u76 Z801 76),(R u76 Z801 76)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3696,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5700 u100 100) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),Z2675,(R Z4296 u90 90)⟩,⟨⟨(R u7 Z344 7),Z6791,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1555,(R u126 Z3202 126),(R Z4984 u112 112)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7100,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1902,Z3512,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u114 Z909 114),(R Z7448 u28 28),(R u114 Z909 114),(R u114 Z909 114)⟩,(R (R (R Z2162 u34 34) u44 44) u46 46),Z3759,(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6313,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u56 Z1198 56),(R u63 (R u56 Z2833 56) 63),(R (R Z4485 u100 100) u112 112)⟩,⟨⟨(R u65 Z418 65),Z6864,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3328,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u7 Z713 7),(R Z7178 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u98 Z1968 98),Z3591,(R Z5285 u112 112)⟩,⟨⟨Z976,Z7558,Z976,Z976⟩,Z2323,Z3861,(R Z5465 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1089,(R Z7690 u28 28),Z1089,Z1089⟩,(R u107 Z2440 107),(R Z3927 u100 100)⟩,⟨⟨(R u7 Z305 7),Z6739,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1312 u28 28),(R (R u56 Z2904 56) u64 64),(R Z4937 u90 90)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z6961 u28 28),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,(R u1 Z1675 1),Z3386,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩,⟨⟨Z768,Z7284,Z768,Z768⟩,(R u71 Z2022 71),Z3658,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5615 u106 106) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u118 118),Z7834,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2647,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R u71 Z332 71),Z6762,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1393,(R u57 Z3020 57),(R Z4964 u124 124)⟩,⟨⟨Z632,(R Z7058 u28 28),Z632,Z632⟩,(R Z1814 u100 100),Z3456,(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R u1 Z823 1),Z7404,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3715,(R Z5368 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5736 u112 112) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2686,(R Z4324 u100 100)⟩,⟨⟨(R u71 Z364 71),Z6809,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u63 Z1566 63),(R u63 Z3231 63),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z680,Z7127,Z680,Z680⟩,(R u117 Z1914 117),Z3528,(R Z5245 u124 124)⟩,⟨⟨Z926,Z7472,Z926,Z926⟩,(R u108 (R u107 Z2221 107) 108),Z3764,(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6715,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1222,(R u117 Z2864 117),(R Z4547 u124 124)⟩,⟨⟨(R u65 Z430 65),Z6887,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1634,Z3339,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u7 Z720 7),Z7208,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1986 7),Z3610,(R (R Z5313 u90 90) u93 93)⟩,⟨⟨Z989,Z7581,Z989,Z989⟩,(R Z2342 u125 125),Z3866,(R Z5481 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5564 u93 93) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1102 u30 30),Z7716,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4074 u100 100)⟩,⟨⟨(R u71 Z319 71),Z6746,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1358,(R u57 Z2946 57),(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z6991,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,(R u65 Z1698 65),Z3424,(R (R Z5141 u84 84) u112 112)⟩,⟨⟨(R Z779 u12 12),Z7298,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u56 Z2036 56),Z3670,(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5645 u124 124),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u7 Z1135 7),(R Z2661 u113 113),(R Z4226 u112 112)⟩,⟨⟨(R u7 Z336 7),Z6779,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1469 u30 30) u61 61),(R u57 Z3033 57),(R (R Z4969 u93 93) u106 106)⟩,⟨⟨(R Z649 u93 93),Z7068,(R Z649 u93 93),(R Z649 u93 93)⟩,Z1837,Z3471,(R Z5212 u106 106)⟩,⟨⟨(R u65 Z849 65),Z7416,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2093 57),Z3739,(R (R Z5377 u90 90) u106 106)⟩⟩,⟨⟨⟨Z160,(R (R Z5769 u106 106) u112 112),Z160,Z160⟩,(R u71 Z1175 71),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R u71 Z368 71),Z6822,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1585,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5014 u106 106) u112 112)⟩,⟨⟨Z699,(R Z7135 u28 28),Z699,Z699⟩,(R (R Z1945 u34 34) u46 46),Z3566,(R Z5258 u106 106)⟩,⟨⟨Z943,Z7494,Z943,Z943⟩,(R u107 Z2233 107),Z3827,(R Z5441 u124 124)⟩⟩,⟨⟨⟨Z268,Z6720,Z268,Z268⟩,(R (R Z1233 u84 84) u120 120),(R u56 Z2882 56),(R Z4654 u112 112)⟩,⟨⟨Z459,Z6896,Z459,Z459⟩,Z1643,Z3353,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u71 Z733 71),Z7222,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1993 7),Z3616,(R (R Z5317 u90 90) u106 106)⟩,⟨⟨Z1023,(R Z7591 u28 28),Z1023,Z1023⟩,(R Z2347 u125 125),Z3875,(R (R Z5511 u93 93) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z7613,Z1076,Z1076⟩,Z2401,Z3880⟩,⟨⟨Z289,Z6731,Z289,Z289⟩,(R u57 Z1248 57),(R u56 Z2891 56),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6925,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1653,Z3373,(R (R (R Z5105 u84 84) u93 93) u106 106)⟩,⟨⟨(R u71 Z745 71),(R Z7252 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2010 71),Z3642,(R (R Z5327 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5591 u100 100) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z7752 u28 28),Z1108,Z1108⟩,Z2613,(R Z4116 u124 124)⟩,⟨⟨(R u71 Z325 71),Z6751,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1368,(R u121 Z2963 121),(R Z4952 u93 93)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z7017,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,(R (R (R u98 Z1760 98) u100 100) u106 106),Z3441,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R u76 Z795 76),(R Z7355 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,Z2048,Z3690,(R (R (R Z5353 u90 90) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5680 u100 100) u112 112),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u7 Z1145 7),(R u56 Z2672 56),(R Z4284 u90 90)⟩,⟨⟨(R u7 Z341 7),Z6787,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 Z1546 126),(R (R Z3093 u28 28) u64 64),Z4980⟩,⟨⟨Z654,Z7088,Z654,Z654⟩,(R Z1894 u53 53),Z3498,(R Z5227 u93 93)⟩,⟨⟨Z885,Z7439,Z885,Z885⟩,(R u121 Z2128 121),Z3756,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5845 u112 112) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u56 Z1191 56),(R u62 Z2792 62),(R Z4432 u106 106)⟩,⟨⟨(R u1 Z389 1),(R Z6842 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1605 u93 93) u127 127),Z3322,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨Z704,Z7156,Z704,Z704⟩,(R u98 Z1957 98),Z3575,(R (R Z5270 u106 106) u112 112)⟩,⟨⟨(R Z968 u84 84),(R Z7524 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R Z2318 u46 46) u61 61),Z3858,(R Z5454 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5537 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z7626,Z1082,Z1082⟩,(R u63 Z2415 63),Z3885⟩,⟨⟨Z296,Z6735,Z296,Z296⟩,Z1296,(R (R u56 Z2900 56) u64 64),(R Z4927 u106 106)⟩,⟨⟨(R u76 Z525 76),Z6939,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1659,Z3382,(R (R Z5115 u84 84) u100 100)⟩,⟨⟨Z754,Z7273,Z754,Z754⟩,(R u71 Z2018 71),Z3651,(R (R Z5332 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5609 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u118 118),(R Z7761 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2644,(R Z4146 u84 84)⟩,⟨⟨(R u71 Z329 71),Z6757,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1390,(R u62 (R u57 Z2972 57) 62),(R Z4956 u106 106)⟩,⟨⟨Z620,Z7048,Z620,Z620⟩,(R Z1791 u43 43),Z3451,(R Z5197 u90 90)⟩,⟨⟨Z811,Z7378,Z811,Z811⟩,(R (R Z2078 u100 100) u112 112),Z3708,(R (R Z5363 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5710 u106 106) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),(R u56 Z2683 56),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z6796 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u63 Z1557 63),(R u126 Z3203 126),(R Z4989 u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7102,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u117 Z1903 117),Z3517,(R Z5235 u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7451 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u108 (R u107 Z2216 107) 108),Z3760,(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6409 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u56 Z1200 56),(R u63 (R u56 Z2834 56) 63),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u65 Z421 65),Z6869,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3331,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨(R u7 Z714 7),Z7181,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1974 u118 118),Z3593,(R Z5290 u124 124)⟩,⟨⟨Z977,Z7560,Z977,Z977⟩,Z2326,Z3862,(R (R Z5466 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5546 u93 93) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1098 u30 30),(R Z7692 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2451 u112 112) u127 127),Z3931⟩,⟨⟨(R u7 Z314 7),Z6741,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1314 u28 28) u30 30),(R u57 Z2940 57),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z6966,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R u98 (R u65 Z1689 65) 98),Z3388,(R (R Z5133 u84 84) u100 100)⟩,⟨⟨Z773,Z7285,Z773,Z773⟩,(R u71 Z2023 71),Z3661,(R (R Z5340 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5625 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1128 u118 118),Z2649,(R Z4191 u90 90)⟩,⟨⟨(R u71 Z333 71),Z6764,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u76 Z1426 76),(R u57 Z3022 57),(R Z4966 u93 93)⟩,⟨⟨Z638,Z7059,Z638,Z638⟩,Z1824,Z3458,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R u65 Z840 65),Z7406,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2083,Z3733,(R (R Z5371 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5745 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z4342 u112 112)⟩,⟨⟨(R u71 Z365 71),Z6811,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u63 Z1571 63),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5002 u106 106)⟩,⟨⟨Z683,(R Z7130 u28 28),Z683,Z683⟩,Z1919,Z3531,(R (R Z5248 u100 100) u106 106)⟩,⟨⟨Z935,Z7474,Z935,Z935⟩,(R u108 (R u107 Z2222 107) 108),Z3784,(R (R Z5429 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6716,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1229 u84 84),(R (R Z2876 u120 120) u127 127),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u65 Z431 65),Z6888,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1637,Z3341,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨(R u7 Z722 7),Z7210,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1987 7),Z3613,(R Z5314 u90 90)⟩,⟨⟨(R Z992 u28 28),Z7583,(R Z992 u28 28),(R Z992 u28 28)⟩,(R Z2344 u125 125),Z3868,(R Z5486 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z7725,Z1103,Z1103⟩,(R (R Z2478 u46 46) u64 64),Z4089⟩,⟨⟨(R u71 Z320 71),Z6747,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1361,(R u57 Z2947 57),(R Z4944 u90 90)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z6994 u28 28),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R u65 Z1700 65),Z3425,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R Z780 u12 12),Z7300,(R Z780 u12 12),(R Z780 u12 12)⟩,Z2041,Z3672,(R (R Z5345 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5653 u100 100) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1137 7),(R Z2663 u113 113),(R Z4247 u124 124)⟩,⟨⟨(R u7 Z337 7),Z6780,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1470 u30 30) u61 61),(R u121 (R u107 Z3058 107) 121),(R Z4971 u93 93)⟩,⟨⟨(R Z650 u93 93),Z7069,(R Z650 u93 93),(R Z650 u93 93)⟩,(R (R Z1839 u34 34) u44 44),Z3472,Z5214⟩,⟨⟨(R u65 Z854 65),Z7418,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 (R u107 Z2121 107) 121),Z3741,(R (R (R Z5380 u90 90) u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5772 u106 106) u112 112) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1182,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z4413 u93 93) u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z6829 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1600 u93 93),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z5019 u106 106) u124 124)⟩,⟨⟨Z700,Z7138,Z700,Z700⟩,(R Z1948 u46 46),Z3568,Z5260⟩,⟨⟨Z954,Z7496,Z954,Z954⟩,(R u107 Z2241 107),Z3829,(R Z5443 u100 100)⟩⟩,⟨⟨⟨Z269,(R Z6721 u28 28),Z269,Z269⟩,(R (R Z1234 u84 84) u120 120),(R u56 Z2884 56),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z460,Z6912,Z460,Z460⟩,Z1646,Z3355,(R Z5091 u84 84)⟩,⟨⟨(R u71 Z736 71),Z7241,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1995 7),Z3617,(R Z5319 u90 90)⟩,⟨⟨(R Z1046 u53 53),(R Z7592 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u126 Z2382 126),Z3876,(R Z5516 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5532 u93 93) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z7616,Z1077,Z1077⟩,(R u63 Z2404 63),Z3881⟩,⟨⟨Z293,Z6732,Z293,Z293⟩,(R u121 Z1276 121),(R u56 Z2894 56),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6932,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,Z1654,Z3375,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z7254 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2012 71),Z3644,(R (R (R Z5328 u90 90) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5596 u100 100) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,(R Z7754 u28 28),Z1110,Z1110⟩,Z2632,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u71 Z326 71),Z6752,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1369,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4953⟩,⟨⟨(R u76 Z593 76),Z7029,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1768,Z3443,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨⟨(R u76 Z796 76),(R Z7357 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u56 Z2049 56),Z3691,(R (R (R Z5356 u90 90) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5685 u100 100) u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u7 Z1146 7),(R u56 Z2673 56),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u7 Z342 7),Z6788,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1553,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4981 u106 106)⟩,⟨⟨Z657,Z7090,Z657,Z657⟩,(R Z1895 u53 53),Z3501,(R (R Z5228 u93 93) u112 112)⟩,⟨⟨(R Z887 u50 50),Z7443,(R Z887 u50 50),(R Z887 u50 50)⟩,(R (R (R Z2157 u34 34) u44 44) u46 46),Z3757,(R (R Z5410 u90 90) u124 124)⟩⟩,⟨⟨⟨Z194,Z5961,Z194,Z194⟩,(R u56 Z1195 56),Z2825,(R Z4442 u112 112)⟩,⟨⟨(R u1 Z392 1),(R Z6843 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1606,Z3326,(R Z5049 u124 124)⟩,⟨⟨(R u7 Z707 7),Z7158,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u98 Z1961 98),Z3579,(R Z5272 u106 106)⟩,⟨⟨Z971,(R Z7526 u28 28),Z971,Z971⟩,(R (R Z2319 u46 46) u61 61),Z3859,Z5456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5540 u93 93) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1083,Z7668,Z1083,Z1083⟩,(R Z2423 u43 43),Z3886⟩,⟨⟨Z298,Z6737,Z298,Z298⟩,(R (R Z1310 u28 28) u30 30),(R (R u56 Z2902 56) u64 64),Z4929⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z6941,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,(R u1 Z1672 1),Z3384,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨Z758,Z7276,Z758,Z758⟩,(R u71 Z2019 71),Z3654,(R (R (R Z5333 u90 90) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5610 u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1125 u118 118),(R Z7762 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2645,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u71 Z330 71),Z6758,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1391,Z3018,Z4958⟩,⟨⟨Z621,Z7054,Z621,Z621⟩,(R u107 Z1805 107),Z3452,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨(R u1 Z814 1),Z7398,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2079 u100 100) u120 120),Z3710,(R Z5365 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5715 u106 106) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R u56 Z2684 56),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u71 Z362 71),Z6807,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u63 Z1560 63),(R u126 Z3209 126),(R (R Z4992 u100 100) u106 106)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7121,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u117 Z1905 117),Z3519,Z5236⟩,⟨⟨Z922,Z7456,Z922,Z922⟩,(R u108 (R u107 Z2217 107) 108),Z3762,(R (R Z5421 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6713,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u56 Z1201 56),(R u63 Z2842 63),(R Z4494 u100 100)⟩,⟨⟨(R u65 Z422 65),Z6875,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1631 u28 28) u64 64),Z3333,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u7 Z716 7),Z7183,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1981 7),Z3595,(R (R Z5296 u112 112) u124 124)⟩,⟨⟨Z980,(R Z7568 u28 28),Z980,Z980⟩,Z2332,Z3863,(R Z5468 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,(R Z7695 u28 28),Z1099,Z1099⟩,Z2463,(R Z3947 u112 112)⟩,⟨⟨(R u7 Z317 7),Z6742,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1341,(R u57 Z2941 57),(R Z4939 u90 90)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z6982 u28 28),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R u98 (R u65 Z1692 65) 98),Z3390,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨Z774,Z7293,Z774,Z774⟩,Z2030,Z3663,(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5630 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2656,(R Z4199 u93 93)⟩,⟨⟨Z334,Z6766,Z334,Z334⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R u63 (R u57 Z3029 57) 63),(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R Z646 u93 93),Z7061,(R Z646 u93 93),(R Z646 u93 93)⟩,Z1825,Z3469,(R Z5210 u100 100)⟩,⟨⟨(R u65 Z843 65),Z7412,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),Z3735,(R (R Z5374 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5761 u106 106) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),(R u117 Z2761 117),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u71 Z366 71),Z6812,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u63 Z1572 63),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5010 u124 124)⟩,⟨⟨Z686,(R Z7131 u28 28),Z686,Z686⟩,Z1924,Z3563,(R Z5250 u100 100)⟩,⟨⟨Z938,Z7481,Z938,Z938⟩,(R u108 (R u107 Z2223 107) 108),Z3789,(R Z5433 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6717,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1230 u84 84) u120 120),(R u56 Z2879 56),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z440,Z6892,Z440,Z440⟩,Z1640,Z3351,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z7217 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1990 7),Z3614,(R (R Z5315 u90 90) u100 100)⟩,⟨⟨(R Z994 u28 28),(R Z7588 u28 28),(R Z994 u28 28),(R Z994 u28 28)⟩,(R Z2345 u125 125),Z3873,(R (R Z5492 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5579 u93 93) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,(R Z7734 u28 28),Z1104,Z1104⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4094 u112 112)⟩,⟨⟨(R u71 Z321 71),Z6748,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1363 u28 28),(R (R u57 Z2948 57) u61 61),(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z6996 u28 28),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R u65 Z1703 65),Z3427,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨⟨(R Z783 u12 12),(R Z7322 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u56 Z2042 56),Z3675,(R Z5347 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5661 u100 100) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1139 7),(R Z2665 u113 113),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u7 Z338 7),Z6782,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1472 u30 30) u61 61),(R u121 Z3059 121),(R (R Z4972 u93 93) u112 112)⟩,⟨⟨(R Z651 u93 93),Z7073,(R Z651 u93 93),(R Z651 u93 93)⟩,(R (R Z1844 u34 34) u44 44),Z3475,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R Z859 u113 113),Z7427,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u121 (R u107 Z2123 107) 121),Z3750,(R (R Z5390 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5781 u106 106) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1184,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u71 Z370 71),Z6832,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1601 u93 93) u127 127),Z3317,(R Z5029 u112 112)⟩,⟨⟨Z701,Z7140,Z701,Z701⟩,(R (R Z1950 u34 34) u46 46),Z3569,(R Z5261 u112 112)⟩,⟨⟨Z958,(R Z7512 u28 28),Z958,Z958⟩,Z2295,Z3830,(R (R Z5444 u100 100) u106 106)⟩⟩,⟨⟨⟨Z270,Z6724,Z270,Z270⟩,Z1235,(R u56 Z2885 56),(R Z4704 u124 124)⟩,⟨⟨(R u76 Z467 76),Z6918,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1650,Z3357,(R (R Z5095 u84 84) u112 112)⟩,⟨⟨(R u71 Z739 71),Z7243,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1996 7),Z3618,(R (R Z5320 u90 90) u112 112)⟩,⟨⟨(R u117 Z1053 117),(R Z7594 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u126 Z2384 126),Z3877,(R (R Z5519 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5534 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,Z7624,Z1079,Z1079⟩,(R u63 Z2409 63),Z3882⟩,⟨⟨Z294,Z6733,Z294,Z294⟩,(R u121 Z1277 121),(R u56 Z2897 56),(R Z4925 u100 100)⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6933,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,Z1657,Z3376,(R (R (R Z5108 u84 84) u93 93) u112 112)⟩,⟨⟨(R u71 Z748 71),(R Z7255 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2013 71),Z3645,(R (R Z5329 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5598 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,(R Z7757 u28 28),Z1113,Z1113⟩,Z2634,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R u71 Z327 71),Z6753,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1378,(R u62 (R u57 Z2966 57) 62),(R Z4954 u100 100)⟩,⟨⟨Z599,(R Z7043 u28 28),Z599,Z599⟩,Z1771,Z3445,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z798,(R Z7359 u28 28),Z798,Z798⟩,Z2052,Z3692,(R (R Z5358 u90 90) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5691 u100 100) u112 112) u124 124),Z88,Z88⟩,(R u7 Z1148 7),Z2674,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u7 Z343 7),Z6790,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1554,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z4983⟩,⟨⟨Z663,(R Z7097 u28 28),Z663,Z663⟩,Z1899,Z3505,(R Z5230 u93 93)⟩,⟨⟨(R u114 Z897 114),(R Z7446 u28 28),(R u114 Z897 114),(R u114 Z897 114)⟩,(R (R Z2159 u44 44) u46 46),Z3758,(R Z5418 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5989 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u56 Z1197 56),(R u63 (R u56 Z2830 56) 63),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u1 Z398 1),(R Z6846 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1614,Z3327,(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R u7 Z710 7),Z7165,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u98 Z1963 98),Z3589,(R (R Z5275 u106 106) u124 124)⟩,⟨⟨Z973,Z7547,Z973,Z973⟩,(R (R Z2320 u46 46) u61 61),Z3860,(R Z5462 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5543 u93 93) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z7688 u28 28),Z1088,Z1088⟩,(R u107 Z2438 107),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z304 7),(R Z6738 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1311 u28 28) u30 30),(R (R u56 Z2903 56) u64 64),(R Z4935 u124 124)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z6954,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,(R u1 Z1674 1),Z3385,(R (R Z5125 u84 84) u124 124)⟩,⟨⟨Z762,Z7278,Z762,Z762⟩,(R u71 Z2021 71),Z3656,(R (R Z5335 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5612 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u118 118),Z7777,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2646,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u71 Z331 71),Z6759,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1392,(R u63 (R u57 Z3019 57) 63),(R Z4959 u112 112)⟩,⟨⟨Z629,Z7055,Z629,Z629⟩,(R u107 Z1808 107),Z3454,(R Z5200 u90 90)⟩,⟨⟨(R u1 Z817 1),Z7400,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3713,(R (R Z5366 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5730 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R u56 Z2685 56),(R Z4322 u100 100)⟩,⟨⟨(R u71 Z363 71),(R Z6808 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1564,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z679,Z7123,Z679,Z679⟩,(R u117 Z1911 117),Z3521,(R Z5237 u106 106)⟩,⟨⟨Z924,Z7469,Z924,Z924⟩,(R u108 (R u107 Z2220 107) 108),Z3763,(R (R Z5424 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6714,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1210,(R u117 Z2863 117),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z424 65),Z6877,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3335,(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨(R u7 Z719 7),Z7197,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1984 7),Z3596,(R Z5305 u124 124)⟩,⟨⟨Z982,(R Z7578 u28 28),Z982,Z982⟩,Z2336,Z3864,(R (R Z5471 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5559 u93 93) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1100 u30 30),Z7713,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4067 u93 93)⟩,⟨⟨(R u71 Z318 71),Z6743,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1355,(R u57 Z2945 57),(R Z4941 u90 90)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z6987,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R u98 (R u65 Z1694 65) 98),Z3422,(R Z5140 u84 84)⟩,⟨⟨Z778,Z7294,Z778,Z778⟩,Z2035,Z3665,(R (R Z5342 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5636 u112 112) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1132 7),(R Z2660 u113 113),(R Z4206 u100 100)⟩,⟨⟨(R u7 Z335 7),Z6772,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1461,(R u63 (R u57 Z3031 57) 63),(R Z4968 u93 93)⟩,⟨⟨Z647,Z7063,Z647,Z647⟩,Z1828,Z3470,Z5211⟩,⟨⟨(R u65 Z845 65),(R Z7413 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2091 57),Z3737,(R (R (R Z5375 u90 90) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5766 u106 106) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4379 u93 93)⟩,⟨⟨(R u71 Z367 71),Z6813,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1574,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5013 u106 106)⟩,⟨⟨Z692,(R Z7132 u28 28),Z692,Z692⟩,Z1928,Z3564,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z940,(R Z7491 u28 28),Z940,Z940⟩,(R u108 (R u107 Z2224 107) 108),Z3823,Z5438⟩⟩,⟨⟨⟨Z247,Z6718,Z247,Z247⟩,(R (R Z1231 u84 84) u120 120),(R u56 Z2881 56),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z450,Z6894,Z450,Z450⟩,Z1641,Z3352,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R u7 Z725 7),Z7220,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1992 7),Z3615,(R Z5316 u90 90)⟩,⟨⟨(R Z996 u28 28),(R Z7590 u28 28),(R Z996 u28 28),(R Z996 u28 28)⟩,(R Z2346 u125 125),Z3874,(R Z5501 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5587 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z7739 u28 28),Z1105,Z1105⟩,(R u114 (R u98 Z2602 98) 114),(R Z4113 u124 124)⟩,⟨⟨(R u71 Z322 71),Z6749,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1364 u28 28),(R u121 Z2956 121),(R Z4947 u90 90)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z6999 u28 28),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,(R u114 (R u98 Z1744 98) 114),Z3428,(R (R Z5152 u84 84) u106 106)⟩,⟨⟨(R Z784 u12 12),Z7325,(R Z784 u12 12),(R Z784 u12 12)⟩,(R u56 Z2044 56),Z3677,(R (R Z5350 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u7 Z1141 7),Z2666,(R Z4271 u90 90)⟩,⟨⟨(R u7 Z339 7),(R Z6783 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u126 Z1541 126),(R u121 (R u107 Z3060 107) 121),(R (R Z4977 u93 93) u124 124)⟩,⟨⟨Z652,Z7075,Z652,Z652⟩,Z1871,Z3489,(R Z5224 u93 93)⟩,⟨⟨Z864,(R Z7434 u28 28),Z864,Z864⟩,(R u121 (R u107 Z2125 107) 121),Z3753,(R (R Z5395 u90 90) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z5821 u112 112) u124 124),Z164,Z164⟩,Z1187,(R u62 (R u56 Z2786 56) 62),(R Z4422 u100 100)⟩,⟨⟨Z386,Z6834,Z386,Z386⟩,(R (R Z1602 u93 93) u127 127),Z3319,(R Z5034 u124 124)⟩,⟨⟨Z702,Z7152,Z702,Z702⟩,(R u98 Z1951 98),Z3570,(R Z5266 u124 124)⟩,⟨⟨(R Z964 u84 84),Z7515,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2310,Z3833,(R Z5446 u100 100)⟩⟩,⟨⟨⟨Z287,Z6726,Z287,Z287⟩,(R u57 Z1239 57),(R u56 Z2888 56),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6919,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1651,Z3359,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩,⟨⟨(R u71 Z740 71),Z7247,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1997 7),Z3619,(R Z5322 u90 90)⟩,⟨⟨(R u117 Z1056 117),(R Z7595 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u126 Z2394 126),Z3878,(R (R (R Z5522 u93 93) u100 100) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18899 ok18899)
