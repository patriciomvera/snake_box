import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s31275 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810733703893778460) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 9150449846254446313516) (lf 123705863954589) (lf 123705863954589)) (node (lf 6912794691) (lf 134705745363024) (lf 6912794691) (lf 6912794691)) (node (lf 129757540335786) (lf 7674728331454972461094) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 81000833945388945089052676) (lf 98962757812235) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994520700901422022666) (lf 1035926877187637300) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449731143) (lf 1044942874816839688) (lf 7449731143) (lf 7449731143)) (lf 974903)) (node (node (lf 14161207443) (lf 981901276328181844) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8855392024062220468288) (lf 12550856883) (lf 12550856883)) (node (lf 16577667271) (lf 7010483405318030360596) (lf 16577667271) (lf 16577667271)) (lf 3522845)) (node (node (lf 85232590957989897477251082) (lf 8043600157037493141532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094074909) (lf 1103475376589717516) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 7305766421785276301338) (lf 1843297) (lf 1843297)) (lf 3359067))) (node (node (node (lf 1335443) (lf 1080949681536499740) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 5973254153) (lf 7453151213295266594824) (lf 5973254153) (lf 5973254153)) (node (lf 16040911055) (lf 7674755355251759988778) (lf 16040911055) (lf 16040911055))) (node (node (lf 139275) (lf 954863185621057590) (lf 139275) (lf 139275)) (node (lf 11611234445) (lf 8486367065097252634678) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192781) (lf 6051198665889813790732) (lf 62128917192781) (lf 62128917192781)) (lf 2007277)) (node (node (lf 117108525670547) (lf 123154631262304) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 9150566957436944203852) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 7305604289999667413014) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 18143888236557) (lf 8855301932278463594524) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 134705744887830) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 7674584212968361459744) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424613))) (node (node (node (lf 13221568645) (lf 954857688331354156) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 837768493448773684) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 7453178234893030866952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1085498367919587536) (lf 1044946176975650878) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1695879) (lf 864793392096739386) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 9150566945342316298294) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 7010483400919983849484) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 1252030384766599174) (lf 1117019160485757030) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8120623157) (lf 1117009263874310228) (lf 8120623157) (lf 8120623157)) (node (lf 122610379350171) (lf 7305766419586253045782) (lf 122610379350171) (lf 122610379350171)) (lf 3211577)) (node (node (lf 990879889489084564) (lf 9150620974244193681436) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 1103496268921569316) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 1044943975939096608) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539313))) (node (node (node (lf 1122313) (lf 819754091852234763) (lf 1122313) (lf 1122313)) (node (lf 1368229) (lf 8486421107193269551156) (lf 1368229) (lf 1368229)) (node (lf 130306155323533) (lf 7231871349203642138632) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 1044953874094030918) (lf 1859763) (lf 1859763))) (node (node (lf 1187977) (lf 1008911878976176192) (lf 1187977) (lf 1187977)) (node (lf 16174653585) (lf 7822338323837052616762) (lf 16174653585) (lf 16174653585)) (node (lf 12544308436063486623812) (lf 7453376395475658784780) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260687)) (node (node (lf 10805747849) (lf 9150359765465805717532) (lf 10805747849) (lf 10805747849)) (node (lf 105015911276699) (lf 1103463281693196296) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 8781559988681230073878) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 14966595743) (lf 7822239236948668891180) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 1103489673596534846) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076843046387410583718) (lf 7453367401470543560740) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 819740903416971292) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 8265096202707324796972) (lf 10805813393) (lf 10805813393)) (node (lf 13893165251) (lf 134705745477726) (lf 13893165251) (lf 13893165251)) (node (lf 1941677) (lf 7674755353052736733222) (lf 1941677) (lf 1941677))) (node (node (lf 95118293082253) (lf 1080962875676033076) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550774955) (lf 9150666023434607001652) (lf 12550774955) (lf 12550774955)) (node (lf 14966989007) (lf 7969885227341442498568) (lf 14966989007) (lf 14966989007)) (lf 16712130743)) (node (node (lf 1220629) (lf 1035944469373550603) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1008911876358930496) (lf 12550824083) (lf 12550824083)) (node (lf 16577519767) (lf 7453250299084138692628) (lf 16577519767) (lf 16577519767)) (lf 3277089)) (node (node (lf 102814874558611) (lf 7527109337371195686940) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 1103472078591655956) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287299617) (lf 7453367395972985421850) (lf 53332287299617) (lf 53332287299617)) (lf 3490139))) (node (node (node (lf 1089541) (lf 810742494416699403) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 7527091336166825705524) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 6124994647185017716744) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723713616) (lf 8781559999676346351658) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 385055) (lf 1008906381149601846) (lf 385055) (lf 385055)) (node (lf 1062944631225090188) (lf 8265060179407863906358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 7305586270103599759372) (lf 132506252353743) (lf 132506252353743)) (lf 7986864223)) (node (node (lf 14295474325) (lf 1080987065200279648) (lf 14295474325) (lf 14295474325)) (node (lf 4228309031) (lf 9150593979034708475980) (lf 4228309031) (lf 4228309031)) (node (lf 2040025) (lf 7453205264187376533526) (lf 2040025) (lf 2040025)) (lf 3440941)) (node (node (lf 10477894764999764770828) (lf 8265096193911231774748) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864796144299327662) (lf 855768599447978010) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1013430876934635680) (lf 7674593220167616217120) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359079))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 7527136372163099492404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 6125039683181291503624) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 1044957172092092478) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 1008908580441292858) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 9150593966940080570422) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 7453223273088327909388) (lf 14698586323) (lf 14698586323)) (lf 3178761)) (node (node (lf 1237139) (lf 1117024657037197323) (lf 1237139) (lf 1237139)) (node (lf 171531867439156) (lf 9150593986731289870426) (lf 171531867439156) (lf 171531867439156)) (node (lf 120410684874907) (lf 8781505945485701529622) (lf 120410684874907) (lf 120410684874907)) (lf 3359035)) (node (node (lf 1302559) (lf 7084360466799689891884) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 1103475378334548006) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808136231) (lf 1044946174962384928) (lf 61029808136231) (lf 61029808136231)) (lf 3473779))) (node (node (node (lf 1138699) (lf 864790088797028363) (lf 1138699) (lf 1138699)) (node (lf 1908903) (lf 954862083760619572) (lf 1908903) (lf 1908903)) (node (lf 8707800064226900869260) (lf 1044926382142177288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991349) (lf 1044957173836922968) (lf 991349) (lf 991349))) (node (node (lf 1712273) (lf 1035933474257109003) (lf 1712273) (lf 1712273)) (node (lf 16174817425) (lf 9150593969139103825978) (lf 16174817425) (lf 16174817425)) (node (lf 119311307415701) (lf 8191264172823892541452) (lf 119311307415701) (lf 119311307415701)) (lf 3293461)) (node (node (lf 87970997764232) (lf 7527082315773431414812) (lf 87970997764232) (lf 87970997764232)) (node (lf 104466155454618) (lf 1103475376321282056) (lf 104466155454618) (lf 104466155454618)) (node (lf 8265136760400524181660) (lf 6051252716781923729434) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244363)) (node (node (lf 12819095703) (lf 8855256905078282829868) (lf 12819095703) (lf 12819095703)) (node (lf 6778691653) (lf 134705745215550) (lf 6778691653) (lf 6778691653)) (node (lf 16712016103) (lf 7674755351953225105444) (lf 16712016103) (lf 16712016103)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 918820095219302428) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 9150566939844758159404) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399685) (lf 6124949611188743929864) (lf 5436399685) (lf 5436399685)) (node (lf 1957999) (lf 8781559997477323096102) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 1116991672963498036) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 837769592960401462) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 7969903241739952013320) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 46732801122309) (lf 1008926172627337306) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074917) (lf 1080969471202197568) (lf 4094074917) (lf 4094074917)) (node (lf 1108004269683425430) (lf 7453376399873705295892) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3162407)) (node (node (lf 120409073868947) (lf 8855274910680699322396) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 1103492969312894996) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401054597152) (lf 7969903251635556663322) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 837764092583575563) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 819754094939258932) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 7305586267904576503816) (lf 13893214411) (lf 13893214411)) (node (lf 132507192107241) (lf 7969876249829001691198) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302673) (lf 100064887078966) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 9150503894947532996662) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 6125012663782550487052) (lf 132506252353681) (lf 132506252353681)) (lf 210014640521278)) (node (node (lf 99516339626117) (lf 126450683117579) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 9150666036628746534988) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7305649325995941199894) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 10478020867438799912972) (lf 8486484144393913319452) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 860289795624386718) (lf 134705744920602) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892579) (lf 7969849211738563002400) (lf 1892579) (lf 1892579)) (lf 3162479))) (node (node (node (lf 73735) (lf 1035922479140667403) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 864790091213045812) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104460) (lf 7674566185375712411656) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023669) (lf 1044946177378304068) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 1116994971229945914) (lf 2214731785) (lf 2214731785)) (node (lf 1581231) (lf 9150620988537844842550) (lf 1581231) (lf 1581231)) (node (lf 1728707) (lf 7453250294686092181516) (lf 1728707) (lf 1728707)) (lf 3293449)) (node (node (lf 12282159251) (lf 6862963500321660567580) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 9150666044325327929434) (lf 33539064422427) (lf 33539064422427)) (node (lf 990912328639266970) (lf 7453376400973216923670) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522875)) (node (node (lf 6375612447) (lf 8264952087519248678956) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1103492970520854566) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 1044953871543894048) (lf 131407277777123) (lf 131407277777123)) (lf 3408249))) (node (node (node (lf 614411) (lf 918833289358835764) (lf 614411) (lf 614411)) (node (lf 15637717129) (lf 8265123228703135580212) (lf 15637717129) (lf 15637717129)) (node (lf 1695823) (lf 7305766411889671651336) (lf 1695823) (lf 1695823)) (lf 2040053)) (node (node (lf 5570224147) (lf 1116998270033264704) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 7822338327135587500096) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 7305586274501646270484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293463)) (node (node (lf 118757994446984) (lf 810733701544968220) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362575931) (lf 909801899371872264) (lf 4362575931) (lf 4362575931)) (node (lf 15101321435) (lf 8191075029336124031002) (lf 15101321435) (lf 15101321435)) (lf 3457357)) (node (node (lf 35736342732817) (lf 837764095402262572) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289221) (lf 134705745264708) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906463915) (lf 1044953871812329508) (lf 15906463915) (lf 15906463915)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 1008892087498440732) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 9150593961442522431532) (lf 15101075617) (lf 15101075617)) (node (lf 5436399625) (lf 1044912088490803208) (lf 5436399625) (lf 5436399625)) (node (lf 16175194319) (lf 7453340383171314171946) (lf 16175194319) (lf 16175194319))) (node (node (lf 7526974222789667537028) (lf 864791188308672523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351112876580225036) (lf 7822284278442500816950) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1712209) (lf 7969930263337716285448) (lf 1712209) (lf 1712209)) (lf 136905708437720)) (node (node (lf 10537312403) (lf 1117012562409111563) (lf 10537312403) (lf 10537312403)) (node (lf 93091568025196665124454420) (lf 8265096220299510841420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288981) (lf 5903651740395191353366) (lf 6510288981) (lf 6510288981)) (lf 3309863)) (node (node (lf 8043618171440365453450) (lf 8043645193033766928412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405495) (lf 1103486372377247766) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025113761) (lf 1044949473094664218) (lf 123710025113761) (lf 123710025113761)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 918828887084204043) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 7084387492795500675124) (lf 11611185315) (lf 11611185315)) (node (lf 120410416439491) (lf 8781325793804024987656) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194321) (lf 7969885257028256448574) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433739) (lf 1116992771199516679) (lf 1433739) (lf 1433739)) (node (lf 1433767) (lf 8486457137089800208438) (lf 1433767) (lf 1433767)) (node (lf 8855446076609906966672) (lf 7674539165976971395084) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 136348502524004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 8486511196778003169364) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224275530) (lf 7453232285785140805654) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506485)) (node (node (lf 88521223348365) (lf 8486511165991677591580) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575905) (lf 1103500666699710496) (lf 4362575905) (lf 4362575905)) (node (lf 1859747) (lf 7674728328156437577760) (lf 1859747) (lf 1859747)) (lf 3441009))) (node (node (node (lf 1122439) (lf 1116987273641295883) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 7822338320538517733428) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 7453223270889304653832) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1044953873959813188) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 954868683179196480) (lf 10805715085) (lf 10805715085)) (node (lf 1417361) (lf 864793389747929146) (lf 1417361) (lf 1417361)) (node (lf 1744981) (lf 7969849200743446724620) (lf 1744981) (lf 1744981)) (lf 3293453)) (node (node (lf 14563860629) (lf 8043555121041219354652) (lf 14563860629) (lf 14563860629)) (node (lf 11584834534455804051482) (lf 9150666047623862812768) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853197) (lf 7674755344256643710998) (lf 14832853197) (lf 14832853197)) (lf 3408193)) (node (node (lf 4228112407) (lf 9150395803058917769260) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1103512761730449446) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 7674593222366639472676) (lf 131407143297191) (lf 131407143297191)) (lf 3506553))) (node (node (node (lf 1663115) (lf 981883684142137396) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 1008905279289163828) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 7305793433487435923464) (lf 5302214727) (lf 5302214727)) (lf 991351)) (node (node (lf 12013707411) (lf 112156897542155) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 9150503900445091135552) (lf 12282405043) (lf 12282405043)) (node (lf 14564352151) (lf 7010456383720266088468) (lf 14564352151) (lf 14564352151)) (lf 3277083)) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575925) (lf 134705744773128) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 1044926383350136858) (lf 15101321375) (lf 15101321375)) (lf 3424597)) (node (node (lf 10625756967207516225564) (lf 8265006130714777223212) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 116561454579844) (lf 1103496271471706186) (lf 116561454579844) (lf 116561454579844)) (node (lf 15235375275) (lf 7453340380972290916390) (lf 15235375275) (lf 15235375275)) (lf 100064886702087))))) (node (node (node (node (node (lf 286725) (lf 810733698323546123) (lf 286725) (lf 286725)) (node (lf 12953329823) (lf 7822338316140471222316) (lf 12953329823) (lf 12953329823)) (node (lf 6912860231) (lf 1103512764549021776) (lf 6912860231) (lf 6912860231)) (node (lf 130857051963562) (lf 7453376409769309945894) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81000834017446539126980612) (lf 98965375451188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994520702000933650442) (lf 1080962874132430900) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 8781532959386884407304) (lf 7449862223) (lf 7449862223)) (lf 7986798647)) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 9150539929242110165056) (lf 12282388643) (lf 12282388643)) (node (lf 14564253847) (lf 7453205263087864905748) (lf 14564253847) (lf 14564253847)) (lf 3178785)) (node (node (lf 85232590957988797898440714) (lf 8264961085922410414108) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094009373) (lf 855760902866583564) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 7453340374375221149722) (lf 53332690018385) (lf 53332690018385)) (lf 3391835))) (node (node (node (lf 1597587) (lf 1116978478555529244) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 9150666019036560490540) (lf 11476967587) (lf 11476967587)) (node (lf 5973352457) (lf 5682272789415183171592) (lf 5973352457) (lf 5973352457)) (node (lf 16040911023) (lf 7969903260431649685546) (lf 16040911023) (lf 16040911023))) (node (node (lf 253969) (lf 954863185889493046) (lf 253969) (lf 253969)) (node (lf 11611185293) (lf 8855301946572114755638) (lf 11611185293) (lf 11611185293)) (node (lf 7584096337) (lf 7010429357724455305228) (lf 7584096337) (lf 7584096337)) (lf 2007261)) (node (node (lf 117110136283283) (lf 1035951068658057312) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 1008918473428697164) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777877) (lf 7453178242589612261398) (lf 1777877) (lf 1777877)) (lf 3260715)) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 1103469879971020826) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013431976714764448) (lf 1044925284241145888) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 981879282806915083) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 8486340042399976734772) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 7674539163777948139528) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 8781560010671462629438) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 864793392365174842) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1008906378800791606) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 7453205258689818394636) (lf 5704933443) (lf 5704933443)) (lf 3416479)) (node (node (lf 1252030385236402182) (lf 1117019159478976523) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 8120705079) (lf 9150621005030519259220) (lf 8120705079) (lf 8120705079)) (node (lf 121510733373595) (lf 7453340372176197894166) (lf 121510733373595) (lf 121510733373595)) (lf 3227961)) (node (node (lf 990879889489084556) (lf 9150666010240467468316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 1103500666968145956) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245796859940) (lf 8781541979780278698016) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3359091))) (node (node (node (lf 1188959098322862084) (lf 819754097556504628) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 8855355988668131672116) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 7305658325498614562824) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 1044949476315889738) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 105562176782400) (lf 14026940553) (lf 14026940553)) (node (lf 1581201) (lf 9150503897146556252218) (lf 1581201) (lf 1581201)) (node (lf 12544308436063486623764) (lf 7674737324360576057356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293455)) (node (node (lf 14563942549) (lf 6715425576528734748700) (lf 14563942549) (lf 14563942549)) (node (lf 105015911211163) (lf 1103464381204840456) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 1044949472826228758) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 10671579287) (lf 8043600165833586163756) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 909831586185822270) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266164902) (lf 7674728330355460833316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 837755301926486044) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 954857685714108460) (lf 12953329821) (lf 12953329821)) (node (lf 15503777987) (lf 134706148212846) (lf 15503777987) (lf 15503777987)) (node (lf 16175177933) (lf 7969903258232626429990) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 1080962874132037643) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550791339) (lf 7084387493895012302902) (lf 12550791339) (lf 12550791339)) (node (lf 16040730831) (lf 1044943974328483848) (lf 16040730831) (lf 16040730831)) (lf 2023655)) (node (node (lf 46731190509587) (lf 1117009264881107028) (lf 46731190509587) (lf 46731190509587)) (node (lf 6863008549520194945170) (lf 8486511185782886891584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568621060294) (lf 7453340371076686266388) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3195173)) (node (node (lf 120407060603027) (lf 7822257242551085383708) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 1103475377126588436) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 7453376403172240179226) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539291))) (node (node (node (lf 872488965) (lf 810742500255236140) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 7822239241346715402292) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 6272568599774962565128) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 24696987758) (lf 7305793463174249873470) (lf 24696987758) (lf 24696987758))) (node (node (lf 81605370723245044590002182) (lf 1008906381418037302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 918834386253217846) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 7453160222693544607756) (lf 132506252353741) (lf 132506252353741)) (lf 7449862207)) (node (node (lf 12147925125) (lf 1117015861950873696) (lf 12147925125) (lf 12147925125)) (node (lf 4228309015) (lf 1035940071327170636) (lf 4228309015) (lf 4228309015)) (node (lf 15101272277) (lf 7674566193072293806102) (lf 15101272277) (lf 15101272277)) (lf 3457325)) (node (node (lf 10478020867438799962132) (lf 954848889621086236) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 864796144299327646) (lf 1103486372645683226) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 1044926383752790048) (lf 1859683) (lf 1859683)) (lf 3408231))) (node (node (node (lf 13221666949) (lf 1008900883859898412) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 7822284277342989189172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 7231844327605877866504) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 7674737355146901635140) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 102263910334522) (lf 1187857) (lf 1187857)) (node (lf 1433773) (lf 1035927976699265078) (lf 1433773) (lf 1433773)) (node (lf 14295916739) (lf 1044925282898968588) (lf 14295916739) (lf 14295916739)) (lf 3211529)) (node (node (lf 12282224791) (lf 1117024658312331376) (lf 12282224791) (lf 12282224791)) (node (lf 171531867521078) (lf 1080983764853358682) (lf 171531867521078) (lf 171531867521078)) (node (lf 999920078253867210) (lf 7305793441184017317910) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391803)) (node (node (lf 2214846491) (lf 7527082324569524437036) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 1103486373450989606) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 8781559994178788212768) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539315))) (node (node (node (lf 106507) (lf 864790093830291508) (lf 106507) (lf 106507)) (node (lf 15637733513) (lf 8486457135990288580660) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898132620) (lf 7305676339897124077576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958565)) (node (node (lf 1543675923) (lf 1080969472745799744) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475363537040) (lf 1116994970223149114) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 121510330671253) (lf 1044946173620207628) (lf 121510330671253) (lf 121510330671253)) (lf 3162391)) (node (node (lf 972865490509791368) (lf 7822230220953321111580) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104466155389082) (lf 1103486371437723656) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 7010483408616565243930) (lf 1826911) (lf 1826911)) (lf 3375437)) (node (node (lf 14966579351) (lf 9150404810258172526636) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 1103490773510832196) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081641) (lf 8191264186018032074788) (lf 16712081641) (lf 16712081641)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 954848891969896476) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 1008900881242652716) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973270597) (lf 7231754255613330292744) (lf 5973270597) (lf 5973270597)) (node (lf 7584211047) (lf 1044949473899970598) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835717) (lf 837769595309211702) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 8486340043499488362550) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 8191264170624869285896) (lf 14966972615) (lf 14966972615)) (lf 1693419988264583256)) (node (node (lf 10182836931262867980292) (lf 119856096378970) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094074901) (lf 1116998268758032448) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568620961942) (lf 7674755343157132083220) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3211559)) (node (node (lf 6862900449933387776138) (lf 9150422815860589019164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148511) (lf 134705744871444) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025212113) (lf 8191264180520473935898) (lf 123710025212113) (lf 123710025212113)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 837764098019508268) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8486322028001467220020) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 7453160220494521352200) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194349) (lf 1044942878440718398) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433745) (lf 1035927978913873974) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 8043735279319965663286) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670284) (lf 6272586616372495335436) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 210014103650366)) (node (node (lf 117108525670533) (lf 126453166162020) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 981901273710936148) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909905947) (lf 7453223278585886048278) (lf 52232909905947) (lf 52232909905947)) (lf 3391797)) (node (node (lf 88521223397525) (lf 8855419025868775440412) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 1103472079396962336) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1044939577892519968) (lf 15504007363) (lf 15504007363)) (lf 3285391))) (node (node (node (lf 188423) (lf 1080958477629521964) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 8486367063997741006900) (lf 15503515811) (lf 15503515811)) (node (lf 1495237412451287052) (lf 1044923083607244808) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 7969930296323065118788) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 1116994970222805003) (lf 5435957257) (lf 5435957257)) (node (lf 1974447) (lf 9150666024534118629430) (lf 1974447) (lf 1974447)) (node (lf 1728659) (lf 7674611223571009454092) (lf 1728659) (lf 1728659)) (lf 3178765)) (node (node (lf 12282224791) (lf 7084324429206577840156) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 1080987063388242016) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 7674737329858134196246) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244351)) (node (node (lf 2080595991) (lf 810742497637990444) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1103496269055787046) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1044957170078826528) (lf 131407277777095) (lf 131407277777095)) (lf 3424633))) (node (node (node (lf 1155211) (lf 954862086109429812) (lf 1155211) (lf 1155211)) (node (lf 1908873) (lf 981883681524891700) (lf 1908873) (lf 1908873)) (node (lf 5436465223) (lf 7453340364479616499720) (lf 5436465223) (lf 5436465223)) (lf 2007253)) (node (node (lf 5570256915) (lf 954875280517398604) (lf 5570256915) (lf 5570256915)) (node (lf 3557187619) (lf 8043699256020504772672) (lf 3557187619) (lf 3557187619)) (node (lf 9003002017000365523092) (lf 7453160227091591118868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395)) (node (node (lf 118757994430600) (lf 8486313007608072929308) (lf 118757994430600) (lf 118757994430600)) (node (lf 4094124085) (lf 1103492968507588616) (lf 4094124085) (lf 4094124085)) (node (lf 123710025195727) (lf 7453223280784909303834) (lf 123710025195727) (lf 123710025195727)) (lf 3490125)) (node (node (lf 53330676293661) (lf 9150422824656682041388) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561924366530) (lf 1103512763743715396) (lf 116561924366530) (lf 116561924366530)) (node (lf 16040878283) (lf 7453250308979743342630) (lf 16040878283) (lf 16040878283)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 1008892087766876188) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 1035922479141126188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973270537) (lf 8781280757807751200776) (lf 5973270537) (lf 5973270537)) (node (lf 16175194287) (lf 7453367404769078444074) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046280383705464964) (lf 864791193341919286) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068316684945203691532) (lf 8043645207327418089526) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750412365) (lf 1044949471886704648) (lf 53331750412365) (lf 53331750412365)) (lf 1121531563521933528)) (node (node (lf 12147925139) (lf 1117012563684425818) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 8486457149184428113996) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 6051225692985136201750) (lf 66526963769429) (lf 66526963769429)) (lf 3326247)) (node (node (lf 8043618172539877081226) (lf 8265006121918684200988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 1103489670912180246) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709890961617) (lf 8781623041275036631066) (lf 123709890961617) (lf 123709890961617)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 918828891312324652) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 7527109350565335220276) (lf 12148056227) (lf 12148056227)) (node (lf 13893198019) (lf 5903651732698609958920) (lf 13893198019) (lf 13893198019)) (node (lf 132507057856721) (lf 7674755366246876266558) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 1695883) (lf 1695883)) (node (lf 1564847) (lf 8855392018564662329398) (lf 1564847) (lf 1564847)) (node (lf 1080987069898670224) (lf 7969687071156861091852) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3252619)) (node (node (lf 1237015) (lf 136347495727115) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 8855446078252865290324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275482) (lf 7674593214670058078230) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522869)) (node (node (lf 121506840682637) (lf 8855446047466539712540) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047702560) (lf 1103503965234642976) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 55531981545509) (lf 8191237162221244547104) (lf 55531981545509) (lf 55531981545509)) (lf 3457393))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 8043699249423435006004) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 7674584199774221926408) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 1044946177512521798) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 954868683447631936) (lf 1187981) (lf 1187981)) (node (lf 1974445) (lf 8486367067296275890234) (lf 1974445) (lf 1974445)) (node (lf 48933972369477) (lf 1044939576550342668) (lf 48933972369477) (lf 48933972369477)) (lf 3162383)) (node (node (lf 10805764233) (lf 8264916049926136627228) (lf 10805764233) (lf 10805764233)) (node (lf 11584834534455803985946) (lf 1117019159478976612) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832853149) (lf 7969903249436533407766) (lf 14832853149) (lf 14832853149)) (lf 3522881)) (node (node (lf 10805829787) (lf 6863008545114027376684) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 909820591069544490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 7453250307880231714852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3187075))) (node (node (node (lf 1155085) (lf 1008905281637974068) (lf 1155085) (lf 1155085)) (node (lf 32438613270563) (lf 8486511179185817124916) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 7453367386077380771848) (lf 6375989323) (lf 6375989323)) (lf 8121147495)) (node (node (lf 14161191059) (lf 1035940071326973963) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8265096213702441074752) (lf 12550840499) (lf 12550840499)) (node (lf 14967054535) (lf 7453178241490100633620) (lf 14967054535) (lf 14967054535)) (lf 3375389)) (node (node (lf 32437673615379) (lf 7084369465202851627036) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362575917) (lf 1103512759717183496) (lf 4362575917) (lf 4362575917)) (node (lf 14967070927) (lf 7010528444612839030810) (lf 14967070927) (lf 14967070927)) (lf 3473749)) (node (node (lf 10625756967207516209168) (lf 864785693166534700) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 954875284410613892) (lf 1103503968053215306) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857723248842) (lf 7969849215037097885734) (lf 130857723248842) (lf 130857723248842)) (lf 126452897726475))))) (node (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 918828888695078956) (lf 15100813471) (lf 15100813471)) (node (lf 56630151012419) (lf 1103503968992739416) (lf 56630151012419) (lf 56630151012419)) (node (lf 1974509) (lf 7674737338654227218470) (lf 1974509) (lf 1974509))) (node (node (lf 95117487743109) (lf 1035926879402246196) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431523) (lf 1116991671688265780) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 7453376393276635529224) (lf 14027448523) (lf 14027448523)) (lf 16712130791)) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 981890278594658368) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 1044923084412551188) (lf 14966907031) (lf 14966907031)) (lf 3211553)) (node (node (lf 102815008792731) (lf 9150404801462079504412) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 909804098395127820) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 7969849208440028119066) (lf 53332690018337) (lf 53332690018337)) (lf 3440987))) (node (node (node (lf 1597603) (lf 1116978477548142603) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 6863008549512073887796) (lf 12013838499) (lf 12013838499)) (node (lf 1477229061658427460) (lf 5903633718300100444168) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1080995317645164718) (lf 8191264189316566958122) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385041) (lf 981884783385329718) (lf 385041) (lf 385041)) (node (lf 15906218125) (lf 9150449851752004452406) (lf 15906218125) (lf 15906218125)) (node (lf 123709085573325) (lf 7453151215494289850380) (lf 123709085573325) (lf 123709085573325)) (lf 1941725)) (node (node (lf 10537312389) (lf 1035951066443415563) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 8486511192379956658252) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 7010483406417541988374) (lf 16711950553) (lf 16711950553)) (lf 3309867)) (node (node (lf 18143888187405) (lf 8265060165114212745244) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309471) (lf 765696606900404250) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714698912) (lf 7305658338692754096160) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 981879286095626284) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 8855274923874838855732) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 7969687068957837836296) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7969930293024530235454) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 954865384912748602) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 8486511180285328752694) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 7674566187574735667212) (lf 6107586627) (lf 6107586627)) (lf 3482023)) (node (node (lf 10256632915856606773254) (lf 1117019160754192486) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8120705077) (lf 9150666041026793046100) (lf 8120705077) (lf 8120705077)) (node (lf 122610245066907) (lf 7674701301061115166742) (lf 122610245066907) (lf 122610245066907)) (lf 3277113)) (node (node (lf 990878240020267148) (lf 6715425585324827770924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 1103503965503078436) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7674755349754201849888) (lf 1892455) (lf 1892455)) (lf 3391859))) (node (node (node (lf 1122437) (lf 837768496066019380) (lf 1122437) (lf 1122437)) (node (lf 15637733541) (lf 9150503893848021368884) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898132676) (lf 7453232278088559411208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019663920054450) (lf 1044953874765119568) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1319057) (lf 105562445217856) (lf 1319057) (lf 1319057)) (node (lf 1974465) (lf 954865382295502906) (lf 1974465) (lf 1974465)) (node (lf 12544308434414017740820) (lf 7674755338759085572108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178773)) (node (node (lf 14563844233) (lf 6862999529118679597084) (lf 14563844233) (lf 14563844233)) (node (lf 102816351084699) (lf 1103472077786349576) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 8781587010278994346006) (lf 14832803997) (lf 14832803997)) (lf 3457353)) (node (node (lf 12819095707) (lf 8264961094718503436332) (lf 12819095707) (lf 12819095707)) (node (lf 5704884293) (lf 1103492972131467326) (lf 5704884293) (lf 5704884293)) (node (lf 9076870067985174806694) (lf 7453376408669798318116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 864776899422322716) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 8486457131592242069548) (lf 15100813469) (lf 15100813469)) (node (lf 15503843527) (lf 5534653800828964536328) (lf 15503843527) (lf 15503843527)) (node (lf 16175177901) (lf 8191264187117543702566) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 1116991672695062580) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550758563) (lf 7822257256844736544822) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 8781541966586139164680) (lf 13893198023) (lf 13893198023)) (lf 16577781943)) (node (node (lf 46731190509573) (lf 1117009263874179083) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482805) (lf 9150593972437638709312) (lf 1482805) (lf 1482805)) (node (lf 999917878626533526) (lf 7969849205141493235732) (lf 999917878626533526) (lf 999917878626533526)) (lf 3227941)) (node (node (lf 120409073885339) (lf 8264979100320919928860) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592315) (lf 855765300913094676) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315872) (lf 7969885237237047148570) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 819749693805658123) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 8043600170231632674868) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 7010438362724686807048) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202317723713616) (lf 7453367415764194721854) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187979) (lf 100064618643510) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8486421108292781178934) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 5903651734897633214476) (lf 123709085556881) (lf 123709085556881)) (lf 210014640652382)) (node (node (lf 14295408773) (lf 1117015860944044043) (lf 14295408773) (lf 14295408773)) (node (lf 3691307031) (lf 1117004865827799116) (lf 3691307031) (lf 3691307031)) (node (lf 16711885013) (lf 1044923084546768918) (lf 16711885013) (lf 16711885013)) (lf 3506477)) (node (node (lf 10478020867438799962124) (lf 9150539909450900865052) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 864796144299262110) (lf 909811794976522266) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 7453250305681208459296) (lf 6913040483) (lf 6913040483)) (lf 3424615))) (node (node (node (lf 13221798021) (lf 94564711235595) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 8043645206227906461748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104516) (lf 7305631303900850290696) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 7969885260326791331908) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 1035930175722176523) (lf 1140957193) (lf 1140957193)) (node (lf 12953444525) (lf 1080963973644058678) (lf 12953444525) (lf 12953444525)) (node (lf 14295916691) (lf 7453232280287582666764) (lf 14295916691) (lf 14295916691)) (lf 3227913)) (node (node (lf 1302679) (lf 6641602571436743295004) (lf 1302679) (lf 1302679)) (node (lf 171531867521076) (lf 1117012562409193562) (lf 171531867521076) (lf 171531867521076)) (node (lf 999920078253867162) (lf 7453367393773962166294) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440955)) (node (node (lf 2214846487) (lf 7822230229749414133804) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1103489671985922086) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 1044949473497317408) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619))) (node (node (node (lf 221195) (lf 918833289090400308) (lf 221195) (lf 221195)) (node (lf 1351817) (lf 8855392017465150701620) (lf 1351817) (lf 1351817)) (node (lf 8707854107422429315212) (lf 7453250292487068925960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958549)) (node (node (lf 1812111379) (lf 1116998269764829248) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 9150620990736868098106) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 8781559983183671934988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227927)) (node (node (lf 118757994446996) (lf 8043591149838238384156) (lf 118757994446996) (lf 118757994446996)) (node (lf 102816283967642) (lf 1103489669972656136) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034767) (lf 7453205266386399789082) (lf 53332690034767) (lf 53332690034767)) (lf 3391821)) (node (node (lf 14966841503) (lf 7084387488397454164012) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 1103496271069052996) (lf 46734412128261) (lf 46734412128261)) (node (lf 136355549880550) (lf 1044946175230820388) (lf 136355549880550) (lf 136355549880550)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 954848892238331932) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 8486511174787770613804) (lf 12953329809) (lf 12953329809)) (node (lf 4765294601) (lf 7453115184498247565320) (lf 4765294601) (lf 4765294601)) (node (lf 13503521126143398363182) (lf 8781587019075087368230) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112711552966797) (lf 837769595577647158) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538124898317) (lf 9150422830154240180278) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714439) (lf 1044946173351772168) (lf 16040714439) (lf 16040714439)) (lf 136905775456473)) (node (node (lf 10182981046450943836164) (lf 1035947767908483083) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557072917) (lf 9150620994035402981440) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568218308758) (lf 8781559987581718446100) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227943)) (node (node (lf 8043492070650799079562) (lf 7527136358968959959068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341815) (lf 1103472078725873686) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 1044946174559731738) (lf 123710025179345) (lf 123710025179345)) (lf 3473761))) (node (node (node (lf 2483134469) (lf 864785695515344940) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 8855256909476329340980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980291) (lf 7674521149379438624776) (lf 13758980291) (lf 13758980291)) (node (lf 132507192074449) (lf 7453376422963449479230) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695889) (lf 1035927976698888203) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 8265096208204882935862) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 7010456379322219577356) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162371)) (node (node (lf 117110136348821) (lf 131950455947364) (lf 117110136348821) (lf 117110136348821)) (node (lf 855784546461073558) (lf 9150566961834990714964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 7674584207470803320854) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 86322065875085) (lf 9150566931048665137180) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592317) (lf 1103492970118201376) (lf 4362592317) (lf 4362592317)) (node (lf 15504007331) (lf 7305793446681575456800) (lf 15504007331) (lf 15504007331)) (lf 3375473))) (node (node (node (lf 319495) (lf 1080958476085461003) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 8855301945472603127860) (lf 12282355879) (lf 12282355879)) (node (lf 1495239061920055308) (lf 8781370829800298774536) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007251) (lf 8191291225207982391364) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 1116994971498381370) (lf 5436088337) (lf 5436088337)) (node (lf 16174817455) (lf 7527136375461634375738) (lf 16174817455) (lf 16174817455)) (node (lf 14698569923) (lf 7231979437793722482700) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 10805764245) (lf 7527046286976412385308) (lf 10805764245) (lf 10805764245)) (node (lf 32439015923739) (lf 1117015860944076896) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 8191246163922941165590) (lf 15101305051) (lf 15101305051)) (lf 3277119)) (node (node (lf 4228112411) (lf 8486313016404165951532) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1103500667102363686) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7305658340891777351716) (lf 131407277777063) (lf 131407277777063)) (lf 3449251))) (node (node (node (lf 1269899) (lf 954862086377865268) (lf 1269899) (lf 1269899)) (node (lf 127554490237064) (lf 8855419039062914973748) (lf 127554490237064) (lf 127554490237064)) (node (lf 6376005711) (lf 7674701293364533772296) (lf 6376005711) (lf 6376005711)) (lf 2007221)) (node (node (lf 10134659219) (lf 981896878281670732) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 918839883811356736) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834291348) (lf 5903651739295679725588) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195163)) (node (node (lf 1269787) (lf 8855247889082935050268) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 1103496267042521096) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195679) (lf 7453232287984164061210) (lf 123710025195679) (lf 123710025195679)) (lf 3375445)) (node (node (lf 10625612834976808796176) (lf 7527136367765052981292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954875284410613892) (lf 1103496271203270726) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040878251) (lf 7231979452087373643814) (lf 16040878251) (lf 16040878251)) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 85771235917852) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 1080958476085919788) (lf 2617548835) (lf 2617548835)) (node (lf 5973352517) (lf 7231790284410349322248) (lf 5973352517) (lf 5973352517)) (node (lf 132507192058063) (lf 7674728333653995716650) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046286980976582794) (lf 918834388602028086) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351112876580175884) (lf 8265006136212335362102) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 6510223437) (lf 8781587002582412951560) (lf 6510223437) (lf 6510223437)) (lf 136905574121688)) (node (node (lf 14295408787) (lf 123154362826848) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751396) (lf 8855392030659290234956) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120901717) (lf 6125012669280108625942) (lf 8120901717) (lf 8120901717)) (lf 3162411)) (node (node (lf 1286173) (lf 864776897073512476) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 1103492969447112726) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890896033) (lf 7305649331493499338784) (lf 123709890896033) (lf 123709890896033)) (lf 3375461))) (node (node (node (lf 10000343173) (lf 954857688062918700) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 7822257255745224917044) (lf 12148121765) (lf 12148121765)) (node (lf 14698537163) (lf 6272586614173472079880) (lf 14698537163) (lf 14698537163)) (node (lf 16175177937) (lf 7969903271426765963326) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302663) (lf 1116992771199516683) (lf 1302663) (lf 1302663)) (node (lf 1958063) (lf 9150539923744552026166) (lf 1958063) (lf 1958063)) (node (lf 1080987069898653840) (lf 6051252709085342334988) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260675)) (node (node (lf 10256632915856606773254) (lf 136348770959460) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 9150593983432754987092) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224209946) (lf 7453250300183650320406) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424567)) (node (node (lf 121506572181645) (lf 9150593952646429409308) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575585) (lf 134705744969760) (lf 12953575585) (lf 12953575585)) (node (lf 1603345245797105732) (lf 7453376406470775062560) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3482023))) (node (node (node (lf 1368199) (lf 819754091852234759) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 8265060178308352278580) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 1044925282630533128) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 7969930297422576746566) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 981890281211904064) (lf 14026940557) (lf 14026940557)) (node (lf 12953428113) (lf 8855301948771138011194) (lf 12953428113) (lf 12953428113)) (node (lf 46734814781461) (lf 7453367388276404027404) (lf 46734814781461) (lf 46734814781461)) (lf 3211535)) (node (node (lf 14563942551) (lf 774704904525938716) (lf 14563942551) (lf 14563942551)) (node (lf 11584825526706189451290) (lf 1117024657037197412) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305045) (lf 8191264178321450680342) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 10805829783) (lf 7084369473998944649260) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1103492970789290026) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7453340379872779288612) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 1008905279020367883) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 8855446060660679245876) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 7674728314962298044424) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 10403111059) (lf 1117004865827602443) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 954868680830386240) (lf 12148170915) (lf 12148170915)) (node (lf 16577716441) (lf 7969687075554907602964) (lf 16577716441) (lf 16577716441)) (lf 3391773)) (node (node (lf 85231410240267290920763402) (lf 7527091322972686172188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575901) (lf 1103466580496564236) (lf 4362575901) (lf 4362575901)) (node (lf 14967070879) (lf 7453250302382673575962) (lf 14967070879) (lf 14967070879)) (lf 3490133)) (node (node (lf 10805829789) (lf 8486367059599694495788) (lf 10805829789) (lf 10805829789)) (node (lf 116561924366468) (lf 134705745313866) (lf 116561924366468) (lf 116561924366468)) (node (lf 130857723248810) (lf 7305793449980110340134) (lf 130857723248810) (lf 130857723248810)) (lf 774704900767711243))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819740903148535836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 9150503889449974857772) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106338197510) (lf 134705745428568) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941709) (lf 1044943976341749798) (lf 1941709) (lf 1941709))) (node (node (lf 112709673787525) (lf 1035926877187244043) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234467) (lf 9150620987438333214772) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (lf 2040055)) (node (node (lf 7748434236364146507923) (lf 116557561495636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 9150566950839874437184) (lf 12550824099) (lf 12550824099)) (node (lf 16577716375) (lf 7453232284685629177876) (lf 16577716375) (lf 16577716375)) (lf 3244321)) (node (node (lf 120407194837147) (lf 7084387479601361141788) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 134705744805900) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 1044939577489866778) (lf 53332689952801) (lf 53332689952801)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 1116978478823964700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 7084369478396991160372) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 6051207670890045292552) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1044946175633473578) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 981884783653765174) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 7822338321638029361206) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 5682272791614206427148) (lf 132505178595533) (lf 132505178595533)) (lf 16376496348)) (node (node (lf 12147990677) (lf 1080987064931844192) (lf 12147990677) (lf 12147990677)) (node (lf 3691405351) (lf 8855446073854818779212) (lf 3691405351) (lf 3691405351)) (node (lf 1843417) (lf 7305631311597431685142) (lf 1843417) (lf 1843417)) (lf 3375405)) (node (node (lf 33537319477269) (lf 9150503880653881835548) (lf 33537319477269) (lf 33537319477269)) (node (lf 7084410014100092207262) (lf 1103475377529241626) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1013431976446263456) (lf 7453232291282698944544) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 1008900883591462956) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 9150422829054728552500) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 6051252706886319079432) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 1044949475510583358) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 981886982677020730) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8855446061760190873654) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 8191075021639542636556) (lf 1745107) (lf 1745107)) (lf 3383707)) (node (node (lf 12282159251) (lf 1117024658043895920) (lf 12282159251) (lf 12282159251)) (node (lf 171528109342772) (lf 8855446081551400173658) (lf 171528109342772) (lf 171528109342772)) (node (lf 122610245001371) (lf 1044939577221431318) (lf 122610245001371) (lf 122610245001371)) (lf 3309881)) (node (node (lf 990879889489035404) (lf 6862999537914772619308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6644359235) (lf 134705745002532) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 8191264183819008819232) (lf 56631493189671) (lf 56631493189671)) (lf 3424627))) (node (node (node (lf 1187977) (lf 864790093561856052) (lf 1187977) (lf 1187977)) (node (lf 1368201) (lf 8265096207105371308084) (lf 1368201) (lf 1368201)) (node (lf 8117504253868195217548) (lf 7674593206973476683784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 1044957173300052048) (lf 2007157) (lf 2007157))) (node (node (lf 14027071633) (lf 1035933476472012864) (lf 14027071633) (lf 14027071633)) (node (lf 1974417) (lf 9150539925943575281722) (lf 1974417) (lf 1974417)) (node (lf 12544308436063486509076) (lf 7969903243938975268876) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195157)) (node (node (lf 14563942537) (lf 7084360458003596869660) (lf 14563942537) (lf 14563942537)) (node (lf 104466155454634) (lf 1103473177297993736) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832738461) (lf 1044953870872805398) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 14966579355) (lf 819749696892747820) (lf 14966579355) (lf 14966579355)) (node (lf 6778626117) (lf 1103500668712976446) (lf 6778626117) (lf 6778626117)) (node (lf 16175145191) (lf 1044943976207532068) (lf 16175145191) (lf 16175145191)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 864776899690758172) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 9150539918246993887276) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 5682227753418909384712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 1044946175365038118) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 1116991671687872523) (lf 95118293049477) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 8264979114614571089974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 7674755336560062316552) (lf 14966972619) (lf 14966972619)) (lf 2023607)) (node (node (lf 46732801187861) (lf 1117009265149542484) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 1035933474257403968) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568621060246) (lf 7305793440084505690132) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3309861)) (node (node (lf 120409073901723) (lf 837755299309240348) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592311) (lf 1103490770289606676) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457250336) (lf 7674755346455666966554) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 819749699509993516) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8264961099116549947444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 7231799291609604079624) (lf 120410416455883) (lf 120410416455883)) (node (lf 24696987728) (lf 7674728344649111994430) (lf 24696987728) (lf 24696987728))) (node (node (lf 1187975) (lf 100062269456395) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 8855355989767643299894) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 6051225687487578062860) (lf 132505178579089) (lf 132505178579089)) (lf 210014640652350)) (node (node (lf 14295670933) (lf 1117015862219309152) (lf 14295670933) (lf 14295670933)) (node (lf 7986405415) (lf 9150621000632472748108) (lf 7986405415) (lf 7986405415)) (node (lf 16711950553) (lf 8781370837496880168982) (lf 16711950553) (lf 16711950553)) (lf 3522861)) (node (node (lf 10478020865789331144716) (lf 981870487385358364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864796144030826654) (lf 1103492969715548186) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024067) (lf 7453340377673756033056) (lf 6913024067) (lf 6913024067)) (lf 3457383))) (node (node (node (lf 7231862348606289805445) (lf 94567328940076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 8265006135112823734324) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12248998395249496195084) (lf 7453205256490795139080) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13651122103079349665842) (lf 1044943978355015748) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 1080966174479351866) (lf 2214731789) (lf 2214731789)) (node (lf 16174669997) (lf 1116992771199893558) (lf 16174669997) (lf 16174669997)) (node (lf 1794259) (lf 7231889365801174908940) (lf 1794259) (lf 1794259)) (lf 3260681)) (node (node (lf 1499287) (lf 6715389547731715719196) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 9150621008329054142554) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 7674728322658879438870) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506491)) (node (node (lf 4228128799) (lf 8043591158634331406380) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 909818392046288934) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 8781587015776552484896) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375481))) (node (node (node (lf 352267) (lf 918833285130780683) (lf 352267) (lf 352267)) (node (lf 1908901) (lf 9150539922645040398388) (lf 1908901) (lf 1908901)) (node (lf 8707854109071898083468) (lf 7231979435594699227144) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958517)) (node (node (lf 1812127763) (lf 1116998268757737483) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 9150666026733141884986) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 1044949472155140108) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277079)) (node (node (lf 118757323341960) (lf 8264952078723155656732) (lf 118757323341960) (lf 118757323341960)) (node (lf 855786745484361882) (lf 1103490769484300296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338139) (lf 7969714100451206758426) (lf 6510338139) (lf 6510338139)) (lf 3440973)) (node (node (lf 1318945) (lf 7822257251347178405932) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1103503967650562116) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040960227) (lf 1044949473765752868) (lf 16040960227) (lf 16040960227)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 981870490002604060) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 8855446056262632734764) (lf 15100813457) (lf 15100813457)) (node (lf 5973352519) (lf 7674476113383164837896) (lf 5973352519) (lf 5973352519)) (node (lf 16175194343) (lf 1044953871946547238) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 864791193073483830) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351112876580225060) (lf 7527136373262611120182) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 16040845519) (lf 8781559980984648679432) (lf 16040845519) (lf 16040845519)) (lf 136905708437736)) (node (node (lf 10182981059645083369476) (lf 1117012563415990362) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538661720085) (lf 9150666030031676768320) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 1044949472692011028) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 8043618172539944263818) (lf 7822284264148849655836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 1103473178237517846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179297) (lf 8781559990880253329434) (lf 123710025179297) (lf 123710025179297)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 864785690750451723) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 9150404814656219037748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698520779) (lf 1044917586049024008) (lf 14698520779) (lf 14698520779)) (node (lf 16175194345) (lf 7674737351848366751806) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302667) (lf 1080963975187660854) (lf 1302667) (lf 1302667)) (node (lf 1433771) (lf 954863183272247350) (lf 1433771) (lf 1433771)) (node (lf 1080978823360118928) (lf 7453178237092054122508) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195139)) (node (node (lf 117110136283269) (lf 131948912345099) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 1008922871475208276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 50033349713947) (lf 7010510428015306260502) (lf 50033349713947) (lf 50033349713947)) (lf 3473717)) (node (node (lf 121506572230805) (lf 1008892085149630492) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592289) (lf 1103496268653133856) (lf 4362592289) (lf 4362592289)) (node (lf 1859779) (lf 7453367399271520305184) (lf 1859779) (lf 1859779)) (lf 3408241))) (node (node (node (lf 581639) (lf 1116987274648551468) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 9150449850652492824628) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082885) (lf 6125057697579801018376) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 1044949475913236548) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 918839886428602432) (lf 9731940489) (lf 9731940489)) (node (lf 1581229) (lf 7822284280641524072506) (lf 1581229) (lf 1581229)) (node (lf 14698569875) (lf 7453340366678639755276) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 10134659209) (lf 7822194192156302082076) (lf 10134659209) (lf 10134659209)) (node (lf 11584834534455804051498) (lf 9150621011627589025888) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832853205) (lf 1044943975268007958) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 6375596059) (lf 8855247897879028072492) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 134705745018918) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 7453232293481722200100) (lf 128108608413863) (lf 128108608413863)) (lf 3473785))) (node (node (node (lf 1400971) (lf 981883683873701940) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 9150566944242804670516) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 7969849198544423469064) (lf 7449747535) (lf 7449747535)) (lf 2023543)) (node (node (lf 10403094675) (lf 1008918476045942860) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 8486421113790339317824) (lf 3959873587) (lf 3959873587)) (node (lf 14564352199) (lf 6051225691885624573972) (lf 14564352199) (lf 14564352199)) (lf 3244315)) (node (node (lf 32437673631771) (lf 9150395794262824747036) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 1103500665089097736) (lf 4094124061) (lf 4094124061)) (node (lf 15101321423) (lf 7969741122048971030554) (lf 15101321423) (lf 15101321423)) (lf 3391829)) (node (node (lf 10625756950164884652048) (lf 7822284272944942678060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112163408068740) (lf 134705745281094) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040681643) (lf 7305766428382346068006) (lf 16040681643) (lf 16040681643)) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 1035913683047514123) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1116987273641754668) (lf 2885984291) (lf 2885984291)) (node (lf 5436383241) (lf 7305577260705321746440) (lf 5436383241) (lf 5436383241)) (node (lf 132507192058031) (lf 7453376411968333201450) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980775231620) (lf 918834388870463542) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234469) (lf 864791190724673590) (lf 11611234469) (lf 11611234469)) (node (lf 7583965261) (lf 1044953869933281288) (lf 7583965261) (lf 7583965261)) (lf 25502318652)) (node (node (lf 99516339626131) (lf 123152013983755) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751380) (lf 9150539935839179931724) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120967257) (lf 7010456384819777716246) (lf 8120967257) (lf 8120967257)) (lf 3195179)) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 1103496267982045206) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622460577) (lf 7453223284083444187168) (lf 123709622460577) (lf 123709622460577)) (lf 3391845))) (node (node (node (lf 11074084997) (lf 954857684640038923) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 8264979113515059462196) (lf 11611185285) (lf 11611185285)) (node (lf 14698504387) (lf 7010456377123196321800) (lf 14698504387) (lf 14698504387)) (node (lf 16175145169) (lf 8191264200311683235902) (lf 16175145169) (lf 16175145169))) (node (node (lf 1433735) (lf 1116992772475125814) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 981884781036519478) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 6272613637970259607564) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 1252017190627065862) (lf 1080990361923141643) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362526773) (lf 1080980466318475348) (lf 4362526773) (lf 4362526773)) (node (lf 1558295504352788506) (lf 7231979443291280621590) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178809)) (node (node (lf 720662262378037388) (lf 1116978477548732444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953567392) (lf 1103473179177041956) (lf 12953567392) (lf 12953567392)) (node (lf 1603345245797105700) (lf 7674737335355692335136) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3506545))) (node (node (node (lf 1630343) (lf 819754097288069172) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 918833286741590068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 7010510420318724866056) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 1044949476047454278) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 1008911878707740736) (lf 10805715081) (lf 10805715081)) (node (lf 16174817453) (lf 9150449853951027707962) (lf 16174817453) (lf 16174817453)) (node (lf 48933972254741) (lf 7674728317161321299980) (lf 48933972254741) (lf 48933972254741)) (lf 3244303)) (node (node (lf 14563860617) (lf 8855211860285916020764) (lf 14563860617) (lf 14563860617)) (node (lf 105015911276715) (lf 1103458883646619656) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 1044946174291296278) (lf 15101305037) (lf 15101305037)) (lf 3457347)) (node (node (lf 12819112095) (lf 7527091331768779194412) (lf 12819112095) (lf 12819112095)) (node (lf 6778560579) (lf 134705745051690) (lf 6778560579) (lf 6778560579)) (node (lf 8781695141208057757862) (lf 1044939578160955428) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375485))) (node (node (node (lf 80999653353768227677749252) (lf 1008905281906409524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702001000833034) (lf 9150593965840568942644) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6375989319) (lf 7969876220142187741192) (lf 6375989319) (lf 6375989319)) (lf 974951)) (node (node (lf 12013723795) (lf 1117004867103031372) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8486457142587358347328) (lf 12148170899) (lf 12148170899)) (node (lf 14967054487) (lf 6051252713483388846100) (lf 14967054487) (lf 14967054487)) (lf 3490077)) (node (node (lf 85232590831888008332066826) (lf 7822239228152575868956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074925) (lf 1103469879031496716) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926708908190) (lf 7969759136447480545306) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539285)) (node (node (lf 106113677910173) (lf 8855301941074556616748) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 1103500669920936016) (lf 1630279) (lf 1630279)) (node (lf 130857723052202) (lf 7453367402570055188518) (lf 130857723052202) (lf 130857723052202)) (lf 774704907143184412))))))
set_option maxRecDepth 524288 in
private def p31275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ca4000807e8e2b0ca438a4f2980de07541a98f2902f93e3e37a81f49c1b161c70646f580de1c2438287b30fba1c8c37a8f9c8ddb01b41a982b304420a0c39087cd0dda1b827c6cf8f03e91b860ea80550dc13d36012824484ff01bc039828304fe087c1488f4d1bad3ca637c82829e3315fc3a9c4cf0aa11be67c686f88e2b0acc02a81d51e521c5478c471983a60cb438c47158e2a1f343a94fc186520cac69c46f38fb61bca09ec0eb02793efe011800d07f13c5e0758f169f7b07740644fbb804a0fea7dcc1570a213ede0a685108e3f1c7c1414fad89261792370c0ef1f5902ae37080aa9f2f01547cb4fb581d2121c0644fb381d23ec624480c89f5f057c28545978b2e14420a2c06f02893eb6198813c9f57032406d80e5038d3ea61568f188ec31d843b3c7dd0ecd3e9e03b82b701910b8617080c89f4b149c2d44fa380ba0ae40644f9f83aa01b47cf4fa186621c627cfc0ef066205127cec283000a05f2041c02b01051afe028802f043e1afc141413f80a204fa36dc6db01553c6e78d824a8f8b1f8c3e2864e9e7f014401780629e530d4c1cb471980a23cfc3c68719049200140018f289e7f014436886f11e7d1d563d987549f2f03bc0e9806f06a60cc40be8f970def3cec37b47638f1a1c923abc7570ec51b7636e80aa9f370af43204f999ec207d236bc6cd0dad3e5e077813c9f2b0aec1d64f938fe21d2e3f1874a9f23014406881cd03ea04f47c7cf3b0e0d3e363d987229f171c943c686d89f1319e47c3c56f1d993e1603980db05463d327c1c2190b513e060f783be8d7f1c94003878d0d7d3d167a285149eff0e141df4f7d82aa0efa7bdc4bd0b193de63f887838fc61e0a7bbcf3b0e411f4e3ea87d28dc71b8c05547778fc61dda7bac37305e20d627b9c4950a293dc60f283b09edf082c0e34f6d85ee0e541ac4f3981b23ce27b5c7510eba1e2c29d4ef986b21d2677c87488fdb1fbc3f687e09ed3122c0644f67862a08d27b2c4970afd3d0e06b8f429e2b02c405b8f149e5b09f438fc0ab1e5a1c7a38ec7db0e393d8e3e687149ec31c1c366c7cd0d993d7e029813e9ebb1fbc3a44f5b818a0ec236ac7dd0da93a1e327869f1d0e1f0a7accf530d613d5e3348f558fc23d4e34f8e870fd91b1e3ce86c70fda1ac27a8ce750f393d3e75e85be8fcb1f9434f4f4d808a025a7a0c06f00aa08847a0827d0e263d2e3ee871e9e9301547a04f4787ce3afa7a2c15d0a153d0e039803b012d1b7e36f80aa9e83088412546bb819a1aea0a2c0530289050e02981429e7f018c000813c9e7b01e424280c89e771f343764f3980e606e478a4f1780a60c541a3813d0e7e1bae3ed86ea8d77018c0558f170d91051605586df0d761bb40a24f378f661be279acf110d5d3c9619283a88e233c943884f3383a604f2798c7db0e213cbe3ee86f49e5b1f7436e4f2b83ea02ac78b8702832f01d40cb46ef8dde1ecc38b4f29827a018c793c6eb1e4b1f6c36446e78fba1b9a791c67f1da13c86029813c9e3f0c5401b82348d831b0438c4f1d81aa07d278dc71901561b04371419b80ea066a78cc2210491066e07e819a9e2f1f6c36d4f158086025a789c0b101660ec2788c7f50f7718ac362c6c50f753c3e33c86af1cef39dc3494f0d8ade162a785c07503350eae28b869287530eac06183a89d9b147c2518ecc841f159c1074f098a5a1a62783c6730d4d3c1603381709e07053c19d4f018cf61a4a748c17903551f8633c86b08d871b0c3f08e909dff1a4c3348efd9de21f42399c7e30e653bee0938ee78cea3b9a77cc6c70fbf1f7c34f4ef79de6162a773c2f9063d163e34f858f1dce1f8277ac58d1de71e44778c6c30fc21a7a774cee90b193bbe33c86929ddb1a043584eeb8b163ba63bb8ee78fc61e4239ac673098e148c2b2812909dd089e34f82270e693b9633982fb025e0c7a771c5590d4d3b8634385290d3319c434c47c78f8e193a3bcc7d50ef11e063c087ef0df53b7e3f787809dbb1e043f787ce9db71f5439a42d585d20b540644ed98c621a9a107c20f0116070a76bc6531d193b56160828e9da7181c2ac843708c93b4635686291d9f1fb43f787b49d9b1a4c3c9c58b097b1f4c3ea8792896712cc05a84bc9d470f4c751431d8cea0c72765c41719153b2602f868b081d3b1e3d986ee9d8b0bec18e4ec380ee0db44624ec1817603040134ebf8cd6170c75ec69f0f42089e3ea87e4844b089411386648a1b1a2c286805f091a103a75dc641057a3ae624b80c89d6f157c2354eb58cb2197c2874eb38d0a1a6a758c56f0b1d3abe05780bd04353ab630786a68d3b19c434e4eab8b323aa624484ba9d4f030c10d4ea5857a1892751c079091a1102289c5130cb61432750c59d0d4d164e2c986a69d3f122425d80b10afd3a76287850d0d163a6a749c079079a3a4a74dc4871d33017c1e5840e9d2f121c25d4e9580b2121c2074e9388ae12142204e918cd21a7a747c6551d1b159c3534e8b8a723a2634f87811d0f1fbc3ef422984520a3a742c7d10f3f1f8c3cf4e83852e3a0634f872b0f7a1f9a73fc60f1cfb157c3534e7b8cc6196c12c833a9cf317647364e778f9e39d63f787ec934304140ca499193420dc41be8990934326841bb8adc9ce7132c26680269ce30bdc1c38e6f86e20d5a736c229057e097a349c6690d2539ae24f84a31651) (ReplayFast.packedGroup 6 0x34e47928f3284ff036c039905b18ca37cc6ba8bd11c1609fc6fc82bb077a077c8278dd7005e0f8c05280d31c121ef4701870d0372341c7a0829105d618fc13a470d8436167c386504f877a0aec06d8f85008a0a8c8285041a09e0baa1f1c0630d961b9c1f181b91a0e03b4820427f84fe06e468380ed0f9a41a610f90679bae09bc7074f2786a607540be4e0b81b601cc82d8c651be635d40ce8f851bae09fc6fc82bb077a077c10d83e301a638243de859f1c061c3620d8e0a87c7077c017821f00a2018c1f18d070d7f05547938d3887c71b2c38586e70d9201b407683150d6a08d411b811705220f8c833427f98ca3e146eb802f01b62f44157835304fe1c84366806301a6382435f8d071e72010c81182a50d4d1afe13f87210e1a00bc10f80ed062a3d0435f823705220f7c833c097008e37fa832c3ad20c70ebc180836c9f1f0abc1a983b71f1d41861a783aca0bf0e740644fe1806e3f847a04fb3857607b47d9505d8c163a3282dc2731c1d41660f68eb8a0af189482ac5b10c013e3e0e58f8ea08b00cc82250538c320322828c09b05d606ec827c60b0d4d413602683f4a09700b40314fcd83d2016c7e6504983ee0204823c6d50e0941161498f40a08700dc820c315022540fe7eb83f8a07b00ac0d08f98a077108c0ac8e228ebf125c80c43c987921d7a75cc2c91d7140e603680550052010c022804700c634246ed8e1b0d9603b410e83150dce1c2c35b811707c608da81bc5b10bc140d61968f330dde093a819c6050c0140c60ad8d3c9ab7056c6914d4d82ae1c92274cd4d1aa213a46ad502f8d923cc438e8fa905060c941a783b0a00b40147d4502d865a3cca7c5c2931f1540ae1788356a053018c36486eb027d409e2b184ee800f3b1c00347dda04a03643ee50258c761a9a811c0dd037a117c04c5021a02e1b2280fc3cb07e9407601283f6a03719c4353464f8ea2193a80cc2c90c491bde2b68f5f0dee05fa80bc2211e621c7480ac2490506404e192834f074d1be60be86f9050540461128244a01f056c801500d82aa3292805c46101353fb67f98feca013117c7f98ff69ab33fcc6ac500783a603bc7af475b8eb61a7a802c7170e8a0d1a801cff3195540060ab8ffc9fff05547f98c329ffb3fcc6944ffb85920eba7fccebd0b8103fe01080ff063e09127fbcb9d1f9e35627faccf31fe70cb47f8cfa90dde3cca7f7c15b19e53fb65ce86a69fd71bac7994fe99dbe15b429c4fe78396067c0168f989fcb117404d44e989d23f8e1e583f89f3f087c0178f9e9f1700d410f807f1f1609f27f0c2911fbf3d0c7eecfcb01353c9e7938325075d3f6e2af821a9fb30a9c3534fd787a20f3c33242a7808a0a9c231809a9e4f018c7938f329fab026c7dac4630d4d3e7e13e87210d9a018a7cec0371e813d3622f86a69e83087c18a827d046a1c343904f299ea61ab23f1c7e305053c6e0d1833c9d971e5c2c54ec38d821b4403147ef81ce12d23f5c44d0fd31dcc3e447e78a663a1a3f1c7211ec609223eec4bb1f3a12da19ec0ed0f990cd619a865d06790e5e3918755072d1b6615786d88fb700447a647d580aa3c6a35fc06f0d7d1436286850e8f9b0abc79447cb85663e7a3e3c0751d8504f60e6813c8f7b017c7da413f839a04fa041c06b01051ece1568f408f63108c765406380a2018a2e0c66b0b8105f6036817c84930154124428180de0a0213ec06f04f905fe036817e80ff01ac03f442b80e210aa203c057080d06060368180849b0154126424b80aa092a127c055049d05060298140810301ac04047af8942113218cc66f0631139e33684e689cb19b427244e38cda138a141c06f050510b6038842c89c319b4270418380da060a2e1c66b0b8516f633585bc8b7f19ac2df47ad8faa1f1a3d0c7d50f591cf63ea873c8f331f543d0476d8fc61db237ec7e30df91ae63e686b88e871f343a1470d8f9a1c3236dc7db0db51ad63ed86b48ebb1f6c3d8475b8eba1d6a3a8c75d0ea11cee3ae873a8e5f1d7439747018eba1c023cbc7990f2d1e263cc87888efb1e643be47738f321dca37fc7990dfd0f263de83c88f531ef43d747718f7a1dc23b2c7bd0ec91e8e3de87a28d7b1fbc35e478d8fde1ea23a3c78d0e8d1c3e3c6870e8e8b1ecc3a247098f661c2235bc7dd0d6d1c2e3ee870a8d3f1fac34f47c98fd21a7a3e1c7e70d3d193e3e5864e8ebf1f2432746bd8f86193a1e4c75f0791001e35e80068d731ae400346b78d6e001a35ac6b5000d3e6606880511f313f4e1a981d5055e0e5a7d4c0551f513cce07780531e653f1e0e58fc69fa31a1c7844ed580ee3b52759c6711d653a5e0718e969d57039c755444180f2110204fc073013d026e039809a864319d41904e7980ba39e212fc05d04bd0a3e03b828e845301dc11444ef8ce613ba207c05f081d02660398098812f01cc04b409d80e6027227ac67309e913c633984f089db19cc27644f38ce613ca18fc675063d0c8e33a83228d2f19c434b469b8ce21a6a4d0c0751341065603a8194832701d40c9419980ea0662762c6751d8939b602e8e6c9f9f11843534fcd85923da27e5c56703813e667cc80629f9330840d18c149f8f01b4076819f02f93f162db80269f87181c353472b8f7a1caa7cec4611d411c9639281a1033e3292392ccc30346340a36cc06f06a60a0c392878d0db2)) (q (ReplayFast.packedGroup 6 0x32407982cc992302ac15d83bd1fe630cc0f490648deb0ef40f482bb055a06740aa815d18423f2464880ed1f0a316401b8315202e3d043728291022e025c26f804718f502ae15680ab0dea35446a68f8b04da09cc6f64d4d80f635326a8c6f5055a35447c5826d1abb3fcc6994d5183423ff237ac15b0de931968168cf28deb0ab423a8f8b19da11fe1368d3288eb068c0b08ff4815731940558c6508ea09cc675447588ea072c1398dc888eb01640f482bb00e60324238803b055a088403780550dea1b8c0ce87631b4e09f4148809b0ace40040e040aba00601cc69c805905760ab4110806f00aa35d47f98d291b4e11d436f86e301563d8c3b187091f520a0c0fa8325069e0ecc1d4447583da3574062848308fe11d46b08d511ab218e474b84b70abe3fda6d3c2ad00de015406484711a0e0ecc7954d75807634e415d82ad044201bc02a819d059a026437a8291054a07b413e8f4b0dba3fcc5ce8d5d08ea3d346ac4d398396074c6944c6582b63192683c2ad044201bc02a86df0dc63d8c3b1901498cb077c1de82bb055a31940ce8ced19562e740dc904f19e634cc0769043202e1b92676c1df077a0aec156822103a603bc37c834f074e0c947f84c6583be0aec156816118ca32ac6798f851e8634cc1488f9c98cb0ab4110805503a6400c37ac05900de01cc7a180c901e70a442388f2c800b04fc156822100de015407980e101b603940748c4118e6313c60a83e3191e0d4c0d086f50df20a0c00281f700023d2c36986dd09360202079c0f3052b0a5462046d98c6e3a9214ac2731b2909e66ad8329037233ec0ec81eb81d63c8437886c11f5106060b08cfa81e704fc156822100de01540f5827907c62f3c6328b7118e6313c1a987cd0db21bd414180f3052a07dc3918f4b1e6e1b743ef8fe9030131961568f8b18ca09b46ee4c6584423c6c7cb8d06979f01ec156822103421c946278daf06a60a0c3908f3b0dc2055c694427984421f2c13c8c731e363e5c5e7427999da088478d8f9704f11f2e03d82ad0442068c2b68c731f920d4c14187211e761b840aa8c328adb15b40b08d0a8adb0ab4110835305061c8479d86e104f3056c0b08cf283d704fc156822100de015413c87cb07c631946398c15189e0d4c7cb80730dea0a0c61981f70e463d2c02d8f370dba0604238856d192607ac28280c9190a0af42408c9698cb04fc63282210f9a3e5c0768d079a0e055c7c78d029a0f3e3c69447cb84f204fc11087cb18e61f347cb80ed179f30cc0aa8c208f9709e409f87cb19ae3e5c5e747cb84f204fc3e581b90d7f1afc676cff302b6350a632c2731c811afe11087cd1f2e03b47f74279827e0ab4110806f00aa09e463283e30d7e31cc60a835300e60b3414182a50e423d2c79d86dd0dc211c4619805b019207ac64984750906323c64b863920ad1afe15682210d7e067415682211e860a4413e87211e7633b46d7819f1a1616660ab859899db0674674cf4305220884156827d0e423d8c666c3291f51319613c819d027e0ab4110806f00aa1f2c6398c1506a6075403982830e423d2c79d86dd0dc211c46198bd180b63ef23e5c13f055a08843e58cd706a60a0c3908f3b0dc22f3e0ad8caa8f970ab41108f43052209f43908f3b1ec6056c2cc871f9f823ea22ccd02d1a8509e60ce813f057a09e42cc8c15179e0b322ccc2ad0442166435fccd70e4a0d4c14187211e761b840ab8caa8b3306745e843e383aa072c6d742cd833a3d0c04b8c4f0086067c6104279857a030c156822100de0154166821b04f216641f18c73192e324c1a981d509061c7a1f1c2bd0186086c2cc815b17a2335c6768ce91956120c3e54279857a01bc13c86bf17a231cc1f18c9697a30b2c7a1427999ca09e45e7c2a50bfd0b36156822107660b345e78cd7072f0d4c0ea8329072e0a0a5e7cf430e2a31ca35fc06f19ae33b41f1c35303aa11dc38f4279991e3d0c672413f9aea37cc82d8c65027e33341f182bb0d7e2f446d38d071a720ac47088279016a03a4704841f0832383c6ff8e030796174c2074279856238440e580cd00562f3c03186c90d961b3c37986d50e1201fc0fb8291052a09e4175817d03021f7c31c80f31dbe38242c385389a0f072c35f802b07663e625e8cd751be6416c632813f199a0f8c35f80cd00562f4469c80a900c61b2436586f30daa01fc13c817d01de341a69ccdf320b604fc6668df907c518f631e86a69a0f055469c4bd19aea319435f80cd0056341c0768df901522f440314df99aea319435f80cd1f16419a6ebc0cd0056018a5e8c6c90d961bcc36a817d04f201fa35fc2bb019a00ac0d081a31b4e341c1de81df0d7d1c3607284b5096e18f475043e39aea37cc82d8c65027e3334066802b00c637e41a982af0d921c74834828284ff166410d421f8c7e12ea09fc0db00e6416c6328d751be62f4413f8da701a2087c0018df9057604fc0178031005a375c6ff8d071f0a0a9e15381bd0d4d04fe06881cb00a201b403186c90d9e1b34375870903ee0f8c69c80ef027d0f8e02d81e9019211c436f82b11c223f3475c8e0d1c110a062b186a68007001436480630002000c3e6400586a60abc379871d1e4e0014141421f81a2036c0ce819f1f0a341c6eb8043043e00bc04b806305221b247cf86eb0e3a0aac15782811bf20d3c16b83ad03d2) (ReplayFast.packedGroup 6 0x18c36486cb0de61b543738481000a044c08a8313061e120c668807f052e1c9c7ae8edf06ae05f40c181d7098214e2241cd7d005a018c36586e7090200146ed86c90dd640b469e81e905762f748278dad1fce0ecc8324481805a018c365870b033a068c66880db20723e1404b8ddb052208747b343c981e6000c09f8e1905660ca41938ddb04de389a193c21d1e7e1c4412440f3800603ca153d02d1a7905ee24a840e82ef0be418e40f398da09cc71340ab84da376a002c0ed2085000e09f8005000602ac0798cb700562eb41c282ad0442018c3648f310e3a3ea4141827d06ea0bdc77c40f381b602ac5d780f302ee1b2479f80631ae600c40168f851b120a9c67d41778392036c03982bb055a3cc480b8fa91e920ef41968d6d1a46074414a8d93092e124c6cb85c91b1503ce06d8073057603cc3648f3f1ae609bc6ca40f3855a01bc02a8f310db63ea4238832d052a348a055c0ab0396072415d82ad044203cc0bb8cc3005640bc0314177864e03ce05581d303ae072415d82ad00e603cc0bb83bd202e1b240318029006200b4239805b09023ecc1e4817a890337ac5fd904e88e735745ce904e8793036c03982bb0832108c1e4829508e6413c1378bfc88e737ac2498de4879313a4679417b9bd22fe4827417781b601cc0eb81cb057634e46e3805b052a3ecc2498dc5083236f2079c1c905760ab4110902f1e7d02ae07983c904420ab4055827d05060d3c15d81770d923cc47d4832502f607a41d84403844e0c620bdc17b1aba09bc1f1cff31abd05de0318177005609bc67543c981e60c9e15d82ad077a077c80b86c900c600ac016900d200505ee01782931956330c077902882ef3cfc031802b199103ce07982bb00e6036c156805500de05dc36486db08e20a54110871d04fa0a44141834f0d9e1c2479886eb1f520c94193817b08e631920bdc2bb00e6036c23882950086025c0ce81f507660bac1d381ed02f50c9e38c8d28852b016c0f480c882f7010c78a81bd0136067430586a7176a2e745fd81f701de1bda0bbcf3f00c600a401880db02ee3e14151826f0136159c7288bfd1fb105de06d8073057635746cf805b03d203246d38471033a341c16b809681e70aec15683bd03be40840ef83bd01b601cc15d8f3f00c6341c01684710192016c6ae904f1f0a06e45c84003800a000c09f80f31b0632dc01580630d923cc466640f39b0603cc0e78d6d02ee1b2479f80631ae600b47c281b919f505de15682211e621c747d48393050503ce6c180f31ada036c1568221076e0ca47d487130e2e1b047a587090da209f40fa806305220674014809681e7360c156822106523ea438986c11e961b4413e8063052200b479c8cfa8007001409f800301b6039407480f31b5e38ec7f984730846350c68581591c7903ce1f182ad04420d4c05582828007001409f82ad044201bc02a8295000607541f180f319ae00ac03186c90d961c7436a86e7050609f40bb817b0526055404086b51bba342c22183c1022a13641f0904d1c5903ce0ea8be307c60ab4110806f00aa01ec0798f391a1603b401680630d921b2c798871d0d6a1b9c7d48f49050609f42d7868306aa0d440bb811509861af439390430539087e0dd86a6800704fc0028295055a08840378055000602ac141835306aa2f8c66b802b00c61b2436586cf1e621b6c36a86e70e123ea47a484710d06087c68581551b5e068404081f70886160424d8e3b097218fc720421f8de60f22055c2ad00de01543908f4b0d9a3d8c36e80631e9211c4018802b0806171466e8e9919c1000e09f8005052a02ac156806f00aa000c5f280f3064e36bc2398d0b0086025c04d81bd043e1b6436486db0dc6390c24184811c7e141471a46e3857a410236ccbe500c600c47ec8e2c843f04fc0028003052a0ab407983271b5e11cc6858043012e067403780551bba3cfc36486cf0db61c240fb858108e2018413a81591c7a108c10f8e3a88e703b47f3802d033e018c36486cb1e621b9c7d4833f022510163038600864f01cc02d82ad044201bc02a81dd1e72342c076802d00c61b2479886db0d6a3d242388405019238d415e8e430a0a120c71f40ab87660c9c055871519ae40f46d740ab87660ab40018daf1fce342c07980aa80070ab4110806f00aa0d4c0018283033a1c847a58f850d9a3d8c36e8f3f00c63d242388031080617146f08e991bc90c9e1d982ad044201bc02a84730e2a2f8c66b802b00c61b2436586f31e621b6c36a86e71f523d24341832702aa342c1e4c0ed03461ad40bf8081022a16bc20284c507c20f22239c1dd00b60ab4110805500e601bc16b82d11e72032423886e30dbe1d8c366828300c60d4c0168d0a852b0ab411084731a860d4c0018283033a1c843668f3f00c634cc015829488e70ab438c42959f0a32aa079c29105463e7c6ee40ab97ca010c04b809b033a06f47cc86a70062118c7164005827e001414a82bb055a08840378055015602c405a80e101b603940748c15189e323c0d081cb01e6325423986dd1e964184141447388ee11cc64b8c850ba61b62079c0e101d2323c0728c4f016a0ab4037805507660ba40fa87030db6325423b8473192e32142e98ea4815702ac6488c4f055a3fcc61981e900b60aec0798c1503423e2c62c826f192903ce0e582ad044201bc02a80731b4e))) (q (q (ReplayFast.packedGroup 6 0x29e00180a3014a032c09f80a701a2034c06680f3175e35b46c78cb7030233ec0dcc0430599060603981810576077c3de8d8b082a106c6ca8d891b2218fc22e859f096506066c18baf0442060469183291f521c4c7a5827d052206e40eb81bb03d618f417541eb975e031c3ee8d9483af025c0ae80471b2210846c441b9975e0ecc80283151ae6060e7c2804503760a9a0c0c33103d503ce00180a7019a034c06880a5019604fc0798cc319ca0c3c66b9003077a0aec0ae8ce719d6108420d863f19ba33841758e9b052217143d940f38006029c06980d1019604fc079804303022ed41668dc48303010c0dc8155013240246ac40f38006029c09f80f3057601cc06980d10442028405280cb00aa06046818dc501da00b47fe81e91f9a1ef46e58dbd0b923d243d9871305221adc1e18db7008e3f920c0c2bb077a077c83241159fae0fd2079c003014e034c068813f04420284052805501e636bc6818dc506a603b401682830e423d8c35c83c11e9210042e281131b7903ce00180a701a6028405280cb027e03cc0c080ed061e00b41108055022a01140238ddd1c5a0c547a0829103ae06740c1904283af2f9404e845f1f9d0456016822100aa04541378ddd062a3d0414880970136067422e90431c5a060e37286e90d6a1c3c1ef8236822b04545f2806104ea087c7c241818442075c6854113890e103a079c22103ae38ea053c003014604fc0538c4101e632dc0678d6d0302060c1968d5a81e72ebc065803b01e605846b680d5059a363a079c0f31b0602940658cfb022609b46b98cfb006e02940658f4105220e5a089cbaf04da35cc01b803b00e60aec02c83bd03be03247a082911e86026c17581bb0dc609cc30584a70c8103ce08980f3196e033c0b08d6c81e7044c06580f31ada03546c78ce9037a2ebc01e82a68227028c67d8113196e033c6b6832903073ea438b8ec702b6348c0758f20822733ec0798d6d04da35cc19483b7062a4012079c27919d1029e001813f01e6029c0898183182a033c7ff8c4e830705840ab818286a315940e1433d898e13b2089c0a702262dcc02180cb1fe630cc0aa8c4f01aa323c166d023054f0454353411382ae032c08980431ffa03546ac90231fda0456152900a822706e408940a78576088405180a5014e04546108fc9182a03b406786f9189e0d3c1de81f183be0eb208ac2210142028c0528055022a1c941e480ed0df20d541a8826d03e2033c5c28cc9006e001437286f31e621ad40bf8fa91e92131434185af1d0d07c666190451b3d060e80180cf1ff904560ad80a5200611d46768cf3208a11fa053c2bb0442029c05180a5019601cc08a8b71184203b40f88183189e1be406a835506a2323c7f98c3300b607a47e68fb30f7a325c6498c850b923d24389871b1e5e1d5c0bf85330d52101c1e38e8683e32dcc15d83bd03be413c62c90171fe61b9461986f50009045606580a5022a01cc15d822103e207a415380d5067a3f343de8397052209f43d987210e463d8c79b8fa9064a0b5c1d3834f1f8e0b321cbc03b1fbd0cf601d80a50196344c1368fe11bd10b3668a85c91a210a9e01d8d0304da3f846cf41f184e60f8a08ac113033a33b41de81df0576405c372815b08e60014679411383be0ef401d815b04363d0c04c855f054a3fb2079c113022a03cc09f8221000602940f88c73189e0d4c14184830e4507c60f88ff302ae350a0f8c221014a0d4c7cb82830e461d540ab8d291f820edc7e9411381e604fc00180a502c20554089411581e6042409f82210006029408a8bcf054e330c66b81f1072d0a9e09f8003014a03cc1538221014a032c0848115059a0a4413e87211e761664110827d0e423d8c0ab871e822b15b415340f3827e088400180a1014a032c0798115067a120424d8d0b1b5e03b406a8e3b04da377401d822100aa00dc7a0904305221b9404d8f310d6a11747a483c11c5a171474a83c31c69126e11083530f9a0a0c07687231a06120e3aa83b706523f4a240c3c901da1f3466b80cf1b5d0f2668180cf19490cf609f82210006029407986bf02290c3e11081d6822b31cc19e8c20822708846398c3306a61b847bb828281e7067415381130f9603cc7c2900e822708840eb811481e70a9c0ce87cb01e6056c08942a7844231cc0ebc35306521f8a089cd5d0226400c01b8f4305223d020c1cc21033e313a08acd0b033e36ba089cc730dda30ca079c56d1841000e09f800317b635f407983c9022634240c1811519a200ac03186c90d961bac36a902d00fe34f40eb823102aa36b40e5903d07723a0a0ebc003027e03cc1e481131a1235f408a8cd10056018c36486eb205a34f40c186cb0daa01fc148806102aa36b40e5903d0766075c074903b1c41075e364875d0576075c175801f0176189c13a85e70c6e18fc2078e291c42387c15a84770b92185208ac1830226342415d8d7d17ba01cc06d8115037206f46d681d71e7e018c6ed80311fb2386a0ebc1cb00da015436486cf0d9a1bac384902d03ee34f402d81e9052a11c436f82b51c523f3475c8e210b0e38920c1c1131a1235f40ce811519a200ac0d080631b5a1b243758155054d04560898d091afa2f7406d90391f0a025c04c8ddb05220a9410e802f1e7e1b2436586eb0e1640b411a8d3d061a03d4140813882270e146be80ed005a) (ReplayFast.packedGroup 6 0x24941aac3550c290846498893f0f061db43cf80f30cf21a44038806b089e249424d8909042213cc27783dd0a2e1ebc2de869311f616ac3eb86070d8a17b425186290c2217ec22c845719dd126e49887830eda03cc33c866900da01c428d82791de20a9c34989150df223ec3ec843710a2181c3cb871907ba3b4c24d8499103e162c2c8856b034e1b7c2a547198eee1e7c2de87158c921382227c931127e1db4079807100d61c5447d844f12120fac229444f8f061db4038806b042213cc1ee849f089d1c563c180f30e2a2424108852109dd1c563c1806d00e209e448a843700e21e0c0368279022e2452387c4c909e51bf6035806f05310c8617d83208937025424d46f986fe0dd444388cd0def0bec18f46f5831a0712379c14f0dcf1a3c28a46bf85f206a235cc68f0671166626384f086b73a0414d427f898e13ba0d4c68f029e0ce2079c35b122a03cc49281090352166435c881f0702221c33a86a70abe15741ef88fb12121e14260877904fe139235cc1a906b6245407989250212158435386731212147435c459986b62454084866900da01c4035859883530d6c48a81090cd201b4038806b0c1221440d485998fbe1f2476f86ff04f206bc35f890883530e0c1bf81a886b71b9c26780f3124a1554084835b0d4e022637988cd0aaa1fec034806d00d619d4443837907020dfc474881f10a216640c68bab0a9a2df41ce839b0ae6022406446f38aaa0dcc44386ed8cea1a9a374c28906d90d6e33487c90dfe1554334806d00d61f7c0d78f5d103e0d6c4668599031a3d5c2b5854c8dcf0424334806d00e201ac37387c30f921dc437f81af103e181c47d893108a60fac09489088dcf133c07989250dce1dcc038806b0c0e182447d893110a2114c1c1837f07d6207c443813512111b9e2aa86790ff601a43ec860910a20dd41c1837f06f61a4c466881f110e23a428b818d04260bec2d4854d1f660da236cc4e30efa1f643494599870a15540c68369098b195c353435b80da01bc1ad8385071a23a4197c213077d03ce36c89090a3604242cc87910eee139c1ee876d01e61b7c35c89150cd21fec034807100d63bc422884c511f623a42ac84371da6181c2a5821f030611b406e81e701ee06d40648193103e0e6c1974599821203cc36c89090a361b7c35c891500e201ac2c5856b0b321f443b6845111f61b962ac86e3886e152a370c55b0801166636c859912111b7e35c84cf12291b6626386d88dbb1e442c546d981e60424036806b0252207c0978887070206bc380879b0a3e162c1a0856b116a1b4e347814f0a46143a200c18d0a9903ce28f80f3121219e434987d10dfa100435fc129103d1006084806d00d606bc1c084008c2b24542d7c56f0a7908460368071097e132410840f38932042428d86b9122a03cc30a879081e7042428d86b9122a16bc07946b980da01c413c84c10d6b1e14327c77909c516be08485870a36193c3f885ae8c9f126430ac77709ce0f7413f8ed311f516be0f786790d620e141db83bf11d103ce28d80f30b19166628d8eee8adb1c0434f40f38ade245428d867901e614ce3e8869289d308f40bb44c586fa0de40d4c81f024e221a079c4cf0ad60424036806b00de1bf40d4881f0ab615342a5818d036a03cc5bf8cbf0be21a9a261c13309e5126e0e3846f03de12642c844838992152a170c2cf05c1120632886a688ff195435342118a7e2452100c2110402032223ec135064111d609484ee88e7181c783445f821e06ba200c12f110d0f8e038806b093e11421efc06d00e215542ae83d5922a09e448443c9851217f21e3c7df05e23d741ae43c39dfa1a4a1cbc28906cd0d56038806b0ab223ec198c49d08a10cbe1c1838110a2221c144830f85f60d9a166c2f106b90a9e038806b054b1284228428383e606b213fc3eb126109f624484b1019109e6260853e846f0b041b18f70846b01c423e86da841f159c10780c900e6070a10fc5590aa101fe0fa904700fd07de073827e83d707840738fb083af00cc02980cf03ae04f437586d283af069403f41bb8b6217ea0dcc561038d065e01d8098830715ec0c0c4cf0a9505fe0f180fd032505f61958f20827f01fc82381f6822f133c2aa85710a95041627f817281e703dc0ed81b3032503b60c98197020a152a065c5b91f8902ae2b18f06814f159435340a187ae0f5433240058abe1192001c13f0006032c05280a3014e2f740028c6d01a2034c0668dad1c4233440dc8d7d17ba02840c18dda814334245ee80a105760ef40ef8e270c7e0bac152817d1d42067410d40a1843a342401680ed1c32028469e83150652092438987170dce1d1408b83490a3a057471140a186621b843778248800b029c00180a10146029409f80ab1b5a001406a8e21019e33445ee80cb00760b32002cdad1afa2f6c02a8d0904da03b40cf8ddb043a00dc00283150dca1ba43798f310d6a1c3c7e3817f098a0874124824b0b5e08d417b837506520cbc32783568157058409f8003014e03cc6688d7d0146029468481a303020aec1de81df015605f6076821d000a1b943798f3102fa404c1244181814e35f400180a5027e40c470c83310dc21bc43608249043a02aa079c161027e029c6be8d0904da376c01b831501e6067400286e50dd640b481840f3843a056c7a18d3d052240b411a870f0de1)) (q (ReplayFast.packedGroup 6 0xe440ae815f02b2148c29384ff09f20f0c03c807300d201d44618bf910121fe4451889b02f207cc1c4838b19ea32b46b68d711876043423d86ba97f30e541e1494b8722056428b84f90786252c655880892970f0c1c8815917ca17640ae837702f20efc1c2894a97cb0bb417b82f1063e218a4a5c3590ea219a434f45d98722145c35e84f90786229c40b8377072719f477f4391816e1af427c83c30172252c1c8881711ba0ec435e88a704fe0e54039839308f208646328d0d0346336223ccbe51a02068c660439380e601d46c28cf9196a31940d282191ad50e4605b894b04fe13e41e180b900ea0e441d382af1012228c44d8179071a14746c242af855e0d0c28e88da855f203c03b807502f232446bf8d8502b60abc1c98478872302dc4a5827f09f20f0c05c839104320ec42ec8bf9192e05ca5fcc07300ea05e41ca874797f235aa368c7511ed9176640488a302f2147464843918766252c13f84f9078601cc03a8c7302b632e40bc839111462f8c67e8cbb188a043c08680cd068e018c3a386d0872309fc65c817906ee07bc1c8890519460c7c19186610bb20c8c118866912421f2475f86ff09be06aa2ecc07900e601dc03a8cbb047a212c03e840511ed0e4617b817906ee19a477c815b04fe0e441c984790a3601d41a0832910ea0c8c13782611af111e605c807900e601a400e807519fa364465d8c45065200cc02880cd00c635dc364825f046a1b6c6cd84790bb2363265cc8091036205428d8cab8cfa0d044028323047a1ffc652c3751dfd31ce4a5827f09f20f0c639880917c605e4648c07300ea324467e4c739efe31ca651c34110fd31ce0b98c73192f0d04402826d064531ce17b8c72992701cc03a84c10a36138c648cd6f034a32ea4a5c0b701720ec44a54c738cd20ddc0bc8ef8988312ec235494b82aa0efc4a5812f1191252e35e88dd02aa042433484f90786252c40488a311360ddc0bc84c10f921bfc3c481ab0a7607cc2b585a31155252e407866906ee0d0c46d84c11882252c3274c418b4615ac1ca8f5691bb229c1a188dc901f0d0c4074c218ade14ea35ec07900ea1d4a27cc4f91882308462084f90cd202dc39a83c3017201cc03a83a70416233c0df81c30212049c2ad86bd1146218c45588a709820dcc28d864e8d7b19a403c807705ee19f41a0887510fe21e4260851b09c61dd435e85ab0c013196480851b122130866108c5984160efa620c07300ea1a940e181550389308603c80771192049c4634be39146146c455494b91b6146c47048cf80e601d42b0820d03852326464889b068a218a464c343068221aa461c8e1070e22aa27cc4f9078601cc03a88c3041605540e286a5042222fc478807900ee0cfc44888c7863e198430048c389f21cd403c807300ee01d40df81c3024e1a942b38561042223fc49788bf121e22443368373067e23c4172894b09423bc43db862d0c2217fa1e1c3c3101613e4461821111a9230e1e1880b1186049c43283411129230e1e1880b09f222540398075037e082c46188c7063e0cfc43248c78cba1a641a188d489f301cc03a815902ba06fa1e1c89500f201d45f18ee111aa19f41e1851709f213fc29385230aa6231446384c105ca232405d80ad00e601d446784bb09461a4c3e887d90eee1e5c2718591034a067c65c43c3816e02e41d883c297f7146c260864f8c9e1f9236fc6df09c10f0e44a8be31dc2235433e8669068221941df82d70432055441988c906460e0c465823117f6231428d83c297f716641ee8ebe97f333e40d28cb497cb067c0d08ca297c72f8c77088d497c7230c1a188948ec3053c26384ed0a1e14442498e98885b08ac1168664880f11e41e284070ec210b25eec12b06452f6e02180db0542026a5e7c67f0d5d2ed607281df01912eb607281e101912eae15b829f04460a3a3f6c7ed0f9d2e9e1f48ebe970b016c5c24401899e10025cec98b019201d41b64b918d8a1f5a5c2c05f0a252dc60698f3e931701dc16080c892873a8c49fc6070bf91d56246875492630d8c76a492581b6026a48ac39906020d9a484c567012a071a47dc2bb076123a624b8ea4919b0e147c047278432157439348b59f6616a2443c6131da121464c5837d15ad207e2d685be8ff7184c31547e38b5a184c2df85cd0f1a1e723eec7f10b5a1e7c2df47cd8f2e1fda3e5c127063d11d62b284748f6704bc18f47af8aba1a9a3cdc55d09d91e1e267854c87bf03dc0c9408987be022429489428ec70b041d7475d899213b23abc6050d4d1d561e9840e8e4f16a42d187259f660efa391c1090e4319b436f84e687fb012c1fb43f387e600441fe471f89461c763e186c50c5d1c6e06e809a8df3011c22c83cd07e91b7e3be87c887bf02244a182118d0e1a62079c77108a1022607983df1212022428b827f01e60f7c48480890a2e113c48a806d00e2158c2ae88fb124a16bc3c384c70ee2084230ac56f0b19113e2ab84c909dd0f7e28e808981120f563e88eee86ab10dc08b421180e201ac27883dd08a5022610886050f0619a4036807106aa24941ef8ef10d4e1954339808907a90d56108860506aa1e0c079866900da01c477885af122a1be4428844f0d4d126e17d836c889f01b40378675110e0e041b9881f119a0a240c68ba686ab1e0c3b6806d00e20d52108c7830eda01b4038821107be) (q (ReplayFast.packedGroup 6 0x24bc05d80ad00e6007c005807707ea12d424e83e50d76387466f829304c2378a35dc49d07ca38041968d4e8d0b0fac75f4537893e18a2292c5ad0cd63a1a214c2ad0db50f0e34286968713128c463427b893a162a09ec0030d7504362978698821714941084003827601e438a83890786000c40488ab0a6e042c08b88a68217228c3fc83750cd201cc034807700ea05e434f87df0e023b7c13c8749113e01f42148cb3194e06bc0d6827b021a042c003813c8e93157c408473d8abe1cf229bc2af114e157433983750cd21a7c380853710c61a9c3a483750c0e22c47a3889e8e9305e41ba8231063a0c8c17681090e920a4c0d745378cd20dd434f873b05e214ac10c816d021222c423dc2330631000e38a838902760f0c0018537055e19a41a08817122211ec43c481785ee0dd4039807502f21a7c3a48751102e0d641498329065634741308d1a8a6f04ec40d8341100a11ee2958219025e05b2001c715071204ec1e180030a6e2fec1a0887f0cea11ec7e188f688f724141ba866912421f243b9844300fa0fac23d84550c0a127c494481d84320efa40bc2f7194e0cac1ac447b85ee19f41ba8669017201e40398077003a01d42ff86010c22197c2d585b10aa223cc12f807d109e1f7c0bc847b102b39d4357481180f201cc00f800b102d14de03c8073003e002c40a85371022205e3038b8c8a6f0dd433487e50f321f243be881d07d60d044028ebf0b7a08c4324832302121392001c715071204ec1e188450abe155435282f70cfa0dd4334800300f201dc40a884b102d000e17b83750cfa19a405c807900e601dc00e80750c0216ac2d8825f000623cc03e87e51d0e213c3cc85371202244c47ac3eb0b7923ce4798e87098223d2427cca7065a32c2422c6a505ee19f41ba866900f201dc48288450ab22444425c4c10c0216ac7434845920a0dd447b834110fe1a9403c80770c02248433083eb063a08c475f43c389f222ac42583c2905f1df427043898e2a20bc4228388878701cc03a820b038606fc2ad8109024e0d041e143898b020dd4334807300ea20244258be311461f243be820b038606fc2ad81090711212e03980750aca082c0e1482f8e2a20bc42588a3055e229c0bc851f0ce601cc03a8523197601f444f85631f85212e38a88458cd20dd477887d10a3e19f434948418c02180c302862490771844357482f8e2a146c417877d1076191433e84e107d222c241dc51b194920be1ba86690f911c564178ba910822fe43ff834110562fec42583770a361c5441d88450cd2213c3e4877d187f0fa427047158cd21f243f2877d0f3230fc08483230462213c1f587150b8130fe27383eb109d2fee05c80b704320ec41df484580f201d425f84c1043e21125fcc07300ea0d04415820b024e06fa5d4cba9105d2f9609481c497532ea41a084c70a4620ac09784ee97530abc42286690aca1ffc5d2c3770da305e4368869e8e7b182c39e4b8d87f211b25c4c7a30e6d13e6039807509f12e0e08481c491c3043c5c448dd8aba148413f48c999fe0684650474d8d3e1c040d7473d80f201cc255846a89f3158410981c287870dd4334887f10ea2fec43c438b8982138a1c4c4e30982229a157c07900ea155c15743338e761dfa157c4c90aa104ee47080b9016e0f0c27c82af07120ec47708827117e0ddc17b88c906b21d3439e8f7d00ea22fc09d838b19f205740ad8d85187e2374340833291bb01cc03a8cb5019a00cc03b8d7b0176007c156822100c61b24798824b0b8a106c2078d80919323241bb88dd117d252e3408f5891c30e2415784f9078602dc05c83a70d763b8441388c9104e0ddc17b88e10ea20d6446ec17912363d4c46e48e186ee1a7a46ec07900ea133c2a9856b1dd9232603980750cda19bc5c18ba9121e22440d1812f17191aee77088be87130abc1e186bb0a520e2235dc3c3055e1aea463c7c30d8a18a23a4c07700ea0d745d287488f771eec3e146bb84220e261ca88be855f0e2415786ba91871f0c3d185bc855f0b941e182af072a0e3444d46bb8d4a203a23dc395114d0abe1c484f907860abc23d88090cfa1a9433486bb101f02ec05c807900ee1d1e82b85fe8d771a9403c807705be1ffc1ba85ff0c2217667a986ae88f70abc1c483c3016e02e41d88f7d0d4a11ec1bb866900f201d41c581ef04322f943e48ef10d3e1e5c3f8875106b205e42ec834110f2133c2a9856b0fc1176603c80751156229c26785530aae15ac5f1858c88f701e403b83bf02aa231a1c8c23d05510abe1e180b701720e9c15784f9101223241bb8669015a01e43e4869f0ea20e441c5831f04360bb408b835902f223721c8c7890efa0f0c1c480b701720e9c15784f91012226c464807900e601d4084815502b204bc451847b022e157c46e889f02f2130413c8391196911ee5f188ab03e636c2157c4f9101e02dc05c83a7071213e41e1807900ea0ddc15788dd099e154c23cc56b1ead0e2e039807508f21d1a157c37705ee01e4039807502f232d46c183590e9a1de41a188c90716149c2ae855f055e236c46b810909820e4622484e4871701cc03a8cb5016e02b410d88e11ad6069467c8159025e324c46d438989f20f0c05b80b900e601d41c8852702b205742ec894b074e0e241c5880f02f21d1a1c5c0751012226c455817903e635aa1c4c94b0bb2) (ReplayFast.packedGroup 6 0x7840fb4083819a020a114c373059903ce15f822881131814079893701120d6c035807100de182414c88548de30114122453d8bce103a228c3f709d90f8e0c6854e859b01b403782cc854f125c108c2c3019106ce250858a81e703cc04482a70c121bc42b586a500da01c41b9837f0ffa20c40d9876b0ee239d476f87950a7a210c0c68211107e13242a885f1122a0dac4168317870a3bb2108c76f06b6110c18b83e30f7e12842c5851b042221621f1c6a5042616a40e180dd114d06ce3b7860906b601c4035845303660fac41f42a7811219bc3f4808907c60d6a0d9c07100d60d6c228849908a60f7415387bf0c121a94036806f0a5616a427a879b03c23ce426481b3196e17c465946f18c1220dc2b5835b0cde01b4038806b10721bf43b787c30fbe1dc476f82a708a614f43df83dd07d6210c41f852b0de120e641b866f1d0120de304883681e7022441c835b0cde01c40358609106e1f0c42480f2906f0de41bf88369093127c1ad483981120d6c41c87bf054e1dac3b88edf109221bc304884d0d4a1002426c88b06fe2132445c06d00e216bc421486f8c1221ba43ec66f06e61f0a437c84d06e60dfc418484d8cde1f0a424c66f0f861ff61c0837f0c121ff241cc6a51053149c401c2190b450a6e1bf823305351dbe304884c862f145c1ad866f00e201ac1f584530ede1dc43cc877909ce138426e83170f851efe1ad807100d601bc3048849123e0a661bf823305360a64396435b86b6181c47c43ab86020cda1adc35b0c12181c41c435b8cde01ac037823306fe0d6a044c0890c0a222a14cc77307ce114a044c60710de22041f38609105201ac0378d8905320e0c401837b10d2181c43788810d4a01c4229876f0ee61f4c3cc87bf0b7a18bc32185ad09321284044887d0786084c44783ab0b513626303886f0e5e1f046c2c49f0c5d360e2d688f2878717a41e146f189921e6a360c7b70c55029633085e0805b0cb4075802d014a3c8405480a31d86093a052c02d0de23b1c36086cf049e02940314d818cc60cea6bfc2fb06d135f624b8d7b83da15fa6bcc04902712146428837106ee265a687c38107062762676c55d09dd338620c8d0e8f63338464d87b1193d33866768ce09aef1a3c282833a9aeb2d0c1f58b2e9ae7170c0bec80b0c5503be07781a1019e05f2124c21d056609220cbc0d7032d35c6264854c87bf079c1ef4d6f8b6a009a6b6c6791cee1ab26b0c51b1dfd357e2e9817a836706cc4d04d5d81a2018a0bec1cd076e3e340be4d5b891e151c2bf4d598c0e16dc21a85fa9aa31a2c2ed4d4d83d20eba6a1c047012d31162e48c449a7b159c0e34d398ac613ca699c4c109c134a63c885909a0f12fc28a40338066341a125c7130495348e77985909a3b151c0ca4d1b8caa194428a4d158b361a9a03fc0cf00fd344e02d805f0a26030405e844f0afd344619a88a89a1f393c20f8e5e9a1b02f405785671fb5342e2ac846a9a1301bc11086b69a0f06948244c518ac6131c2794c4b989631442088c4c9a07017c02e868b0bc134062088c3499fb184c2e54cfb8c260e3c5e74cf98cc6197428a4cf59c9e10847304cf3882a106c72c4ced8836106473247618d1e1d82675cc8b08263202674c019001219cc1fc4449991e112460b4ce59b6a10646dc4ce19cbe108c7304cdd8cbe19642884cd98cea3a3266bc2b31f41178e3458ca68bbf178c32c85de99a3158c13f4ccd8cf21ab2664c4370bf5330e00c80090c160fda660c38d0fc132fe42b888d046624e265dc2330b8532e665c88a8983f16b42de4c1d80be307420c841f1a1d307602f8059183e104460e4cb9894622da65ac01900120fe2658c6870d2d32b60b8816f024e3aba655c05f00ba016420b842318c5329606080bd00be016c652857e994f017c02d84c70a213296267851099471ac476587f699431a2434b4c978ab606340e04c9380ba016c17c833a9923231436e4c7386020da2632c55b038d311615a824a97f73b042074bf98b62180a5f2c6210b62176a5f1c459079a11025d4c1d901d605f25c6c559085e060a494c6751d59241607b8f0a840308044824913898e244634786649203053c3478900920b15842d24901899e152c3aa851491e70f9c2de48c58a3222c61f4871889bb192426e85c091571edc317489587062252453c6a503860704021809a914710dc236489f8ee61e9244ac07d10f31f0c3b88454909f15bc29c484b8a56113a422c047013d204603c807720a9202e3cc87b88d773af440f4003800622544198ee111aa19a433e834110ca232c40888c50a3a1a4c3e886bb0e2a202c40bc3831dfd204609787b30646198c118871510160e0c77f8ebf0a2e0f74278471580e601d410581be8d77049c405813d87063bc2001c6bb02161aec27c813d0006216c41387150abe181c78388108e2b04ec05c80b700e601d447f807d102e1c5448d4817927a23fc05c80b700e6007c00582af121e0fec1d883eb072a335235dc0031dc204f435d8473055e246c42d807300ea205c413856517c9205e47f813b017202dc039807500fa1c560bc8ca706560ec465a44738ac611ca35dc0031dc2216c1ba813d05ee243c33686bb0e2a01e403b86070c0216ac2d88e870d0625123fcc891021e209a38ac07900ea12fc260821f12351aee0018ee110b604f409d88ff121e))))) (q (q (q (ReplayFast.packedGroup 6 0x372625188c51b9142762b586e0a137145c2c650998466207a70cce190b85425e2b58eb4a12b143c28884930afd424e24f844ca123237c1a188a8a11f031425a508d85f61f2a83ec4d10cc93a26744907ca1173b7c29d508987ca127428c8eeb9dd634ca843c047038942161f286de8ec70db43b18368a1073bc43f886b2a103042406c4b91a0922e44780507f893215ac2c546dd8ade1b74427507d898214ea06cc1c1038a036404d4fbb801e3eea83dc6450dbd30862608c20a0f3016c02e833aa0ef40c452b837b13b141d634086aea0e714645644e9d82aa3a72838c51f15f541be8378a7f0a3229ba837c51f0a3a299a774c51d156910be244842f08c9138677484e0988301cc03c80ad01763102734ce651ba2161c734506da0aa0d9a835c05b00b205ba834c3411151419e4e5837b1491418e0ef81c0a0c30da41b5807720a9416e03a807706d541561838309004d414603a80730389413e1b385f50cc927e61bc89f8a09b127428f858a9edf04a47b750498c2618a2759cf4b06820d1454e4b8380f62e0a2f4c5e91d65411e65d880b0c5d410e1cc83bea0830dfc4fe49f986fe27e2053c673014d40f63258318a0770dfc4b0503995820e3c583503186f20dfc50045b58d1a16d43324f4b9e962c32817c04301b6025a783cf07160d40a6529837b13a9408e4e8837b149d40861c0837f12b9405e28f85bf1d0b3a14349479586021e5280ac5171dfd0a06339860b0501404e33083668e4f14ac393500f867e27aa141c07d0f921bfc14142538d161992117c2530b6a08ba1eac66907a93f363348fcca01b0f341fe500b84b23f22804c55709920134801c04909e540066ee87e09fff19c418086890cc91e4e3c98eee86df0c041b7482f905e1e927fecf77129a0dec4b34ff786f20e041bf89529feb0dfc3e44ff386fe3fc61198ebe9fdf0fac36f4c3f8a3230fa7f6c4c10dbd3fa61f5871887570e6412c83aa9fcf036404b4fe58ca2194c2ed4fa98abe3ea277ec1951dfa0daa7f0c7c30fca1e8c76d8fdf8632192c2df4f339e661e927edc34513093f6628d8a7a9fa7147c59b4fcf8a3e28227e6c51f07a93f261808fc78d1a0cea2a4c5490cc91b7e33686de9f8b0dfc1ea4e0b9c160c627e0c68f029e143a7dec34513b91a5e34486969f5312ac2d04f498cda3d227d0c2e71f3f0b4c0644f9d829e3e5e12c8f8f8d1e0cea7c6c453113e17027c5c341156d3cae79587e49f030d144ce46978bd61a5a7bec07d08a53dde1c1837d13913dc61bc837f13ed3d9e1bf82330d093d8e17783189ea70c041cc836887571a341d54f1b808a0262720ce2514de3c6c5814e259c8238927a6c7a50f4e1cec3be8f419e820c627a5c33f15913d2628e83d49e8319342724f398a3619b41ea4f379d0a3bba799c77d09cd3cbe19f8ab09e5b0d1457b4f2b8f3223ca57ac34515e93c9e2ad818d08fe1532792c34515793c6e19f8abc9e0f0cfc5604efd832a418a77cc1db03be0daa76ec301074a0d9a765c6790cfe2d6a761c56f1eb13ae61b381e503293abe34585e49d5b24dc6c54ea1818a0eba25ec58d097a1a4a261c56307e2130a74dc34115993a66334866b1509365e19a8936909b21346cb8e9591da0d0444b4e918cd219bc4464e77829a144a728c15502c6144a56ec37315b91b763c186dc9c870de41b98ade9c830d1471fc341153124de1a289369c7b0d0454d4e3b86f21f7a71ac4d1004d38b627384e1062a1372714c34314a5389e340838f0d5d389652583431455347668e8a509c07380c5274e23868628b2710c1fd0191387e345850a9c370fa42724e198efa1e92708c97306fa294a707c6131e1d03f60f180fd032938361a28afe9c1719342714e09867e2b4a701c343145d37fe1c08379134537e64bb837d14ad37ce293850a9bdb13046f5cd9109c537a66d78eee9bcb0e143574de1868a2c426eec38502ea0da20d8c56d0361376e2d688c29b97128c6914dc98f6e18a26e3c67f0c261ab26e2c381174d0ce61d283389b7b0a7c13a4db78982213a6cfc4c1109e146c6cf4db5804e0c246d8c4d30cc936be1f487190fa1367e33c8d9e9b5b01341fc4da7852a05a26cfcedd0d250f1e33783c69b37146c2734d97868a365619f88ba8eb70de43ad83ba909321244334d93871a2baa6c8c77d0fb23bba6c7c04d08dd3636337810f0c9d362e589833f159d36261a18ab69ab725d41be8a549a3b0d0c5184d13868a2d72684c9c3021e2d1267ec2190b4933d6334866d14dd33ce3098bce99c30d145844cb786822b0a604c1f31a4530164218a3906ee259a5ddcbbb07020de44cb4bbb92d60df45254bb5894618ba0d5c1f3035520065da886706fa20025dac38106f2203249bc341153d247e52a8a3506862a22489c1db043523e65de8c090b0e3002451c10f1117242c1a088a0907f20fc2c1858917750f1e1b983c690df0dcc1c08379130d1d363368381021e1d3242aca4106ee25c2426c867111a21261a1885e87ab3bc41ea484386fa0dc44b2483f9772161c602413f819e04fa07fc0f501fd00ce0678032907319fc67e47618a461d8241bc49919c120c61bb8e90905b015468447fd99e633d23dfc55911451e5633989128edf0aec5da43e38ab60f8a37ec1e71ab510060f38d1c86b7237468942cd871e3bb215fc1ed1ff50a662ad840083ef) (ReplayFast.packedGroup 6 0x16442c690f5094615bc436888910ee182c77144e38026221478087cf1cea030405f80af00b6082c17288890c4a12ec3098e0f1b8e0cac69740f18026145c345868f0766030405f80af00b601641a088b311423c043e887cf0fb21ddc73a87970bc6067410582e502d222dc3128cb9097604243098dc71a5e32742c884e301e23e422f1c8a100b6016400a80090272201c0b4810f03de366c2c883dd1839004e770892b103221ec009868f20d1004e770892b0026206443d866300ba016c19d906880273b844958013124e178c491805f00b6144428a85170ad6237c78048198026249c770892b0bc6248c33d805f00b6211c40c86630a22145428b856b22b2237e3e78e751b8d2066770892b0bc6248c3348818908f3b8449585e3124619a432e8819a2aa0c743e5891d108e08c440c881f07063af2454c68f1925004e46f88a90026145c3478ee11256017c02e805b066a0cec1c286630de604062b587ec80271a3c02f805d00b60024009801719ba144432a86630201237e770892b06860b9446f45e39dc224ac2f189270bce340c8af82e52121178e48185230bc5240e89a891d1dc224ac02f805d12060fa46888eaf0b56457c2de88a90f4619f43eb86929a23016431380c1015e12ec004801907f2017c02d891d12060fa46178d1122c644d6770892b0a2e147489a4d1180ba016c1c2832b1a21458e770892b22c31844787515f80ba016c8aec6610cb20cea8adc27505ae09128accee10d2624aa89ac5e3120543361e4828920250f2630483c883570df40d54df99bfe37e23f1c67f0fc53ff630291349fef156c866452d8aca14b27bbc3811eed3a667fb8ffc90870de442147bf8c0e1efa3aec5570eb911a63378e98821b1a24086446788d21a94233511f86520922080c68f02020cec83e911e9ebf07347af51578cd63bc28aac23d0639454e0738f6899db14ac67643bb86f60eea8a8c3771de1453e11e8ec4975b0af45d648038a56200a8a6c1f30b191fb63f68eeea29715bc776446d80e601e4236514980ea01e42a851478ffa327a0a8c1510a2244642875107a1f2441a0a3c1470675226e1a08345113543860a78fc10d73198c35c461d881a18746a84107a0aa009c08c818909a6041a06bc0d70135436e0b381c6a1133acc7014a9b8ab64382516ce3f15360d0c1a28a2f145a43645144a9ba1b63acc1a08a9b211145162938cdca287130427251418ad6168a89fc1ed0759438687085510306079c064513d8d1a1782090d055024141ce0a681709dd33ba483941218aca39cc0908026a0c3009c0c49060829313441ed41078292041a89dc301215941f6347907ca273299c6998a70a26f0dc44e3484b8252212a89ac6170bf936c632386b09a971a2c6d840f381e6352a899c07500ee0db2027c125009d448e03c9122a26307b41b4512f871a0d62896c56b0f0d44ae78c854ea2530adc15e85fca24f0adc147508f8162423a724cdb31c8e161c724512583ca3c2a891c3cd004d34be6b285871a5d3d7e0758f5ea0570dcc81551218cc60c7a774c51f1dd1447e02d8026a1c71ac477690e299eb19bc67a511d994a2e1288dc15306754466249840ea22f3c2c0e0491185f2244254ec3751ed92a6e54d856f153944560c3854c824343c40908189020e05740e050f78d1a43e43324e219c4243da889d1010f9544461e58bfaa21f0f2c880510d820a05a2885cb03071a2b9a080c33b02021992884c0b301620eb2883c68f1b614416300861b051d440e08f8026a2030bf417f8026a1f30c0c87c50ff80ba02fc86b50fd9432146450750fb899e438287cc305004d43de56f8395154943d624e8590a1e7061c0fe81c0a1e315947398027024213ba877d06f068a41c2876c1c7038a07f478550eb829e3f0428984d1081d43a60a78334a1cf049c19150e5a0de41c41a2833f20e741cc55e5071a0e22c0c28c8b0ca0e3147483850e38cfe2b42737c38d1cdd2b5e56b8395153138861c7838d15292c1e583856f161908261048e20a1c3156c2a55089952e2a648448a9aa1bf0e3467950dd893e1c7286ac49d21a9436e5278a4d1492292c86cc56f2111435e02d80bd075a0cd286ac3e50a32394a869c6090d4d417e1cd905ea1a3182486550cf87d23fca860d0c11601389628e8e249a971a2c2ee4c2f9a9e30bc20c8d4aa19b06342a850cb8ac21a9a864c0b301620eba863ca2104662a1a862c65d0d3136461f48d909b5f36bc3494d919b2234ca861c2bb075d43061a28a6ca17f42bc18e50bd8ae20a6285dca2304662a2285cc3e91ae542d685a888ca16f422c3ef50b59b2a23b2256c4ad094a03226c4c34114e534766c48afc926f24dc68e4f259e4a3bba859c68b0cca35be2d98d6ea1630fbc279464d8c9a14ea7e2c66b1f89400626087d10f9e1e0c73a90010a75403e8078a00a15f08ec12080268f5b0bbc34087ac9e5f3cbc57c50ad8d1e3c0a7bcc56f18423de47764ce199c229e27a5c34514d138f67a58a7e9c4738f41a28e229c7b38f45264e099c122a22797cf2f14c93c1e7838a769e4b3fa43e84e3f9c7e0d0c7928a2a9c7f38fc5254815902a1ed2811c37f0fc927e64fc9022a157024469e50a98ad63d62648c5191921429e528837b13a542961f38cbaa147191429d50a187ba1702296c1290a5a13ba84fc37906fe27ea648c4a31921)) (q (ReplayFast.packedGroup 6 0x3f4e28e8fd2920745cc328865522ee240a8bec6530d423e6e03b80790c013aee35086411f3645cc32886551d76032424a850aa2f705348ba816ca2f319cc7f15177818a1a842448ebaa2eb194432a81e103ba143a3fcc1090d4619c4339867520a21fe448751718cae45c28b9c6510caa016c02f8510a2e344cc09d516f92260da27d5c6a31f5545b610b85a8a2d71a041ca83770bb145a630491678b6217f275ec66b1d79459610f916387be152a8acc7190a6544d6142836ca2631844463501d801e4072883d107004d2eb624b8bac87c710dc1f1405783ce44c2029c5590a950146028805300ae30c2612c1d30396309287ac6a50385435e26390a38d1e053c28845e38ce6178a666c56f1999035e2aa8561032900ee01d80d68da7131c369509191ba15742909069809613b21abc39505ee0d5a2a4c54906d93ff62d88ffc9faf15942794f238c263c8a002c4ab00093f5630b81ba9f631a8c0e04adb95b60e545504f7b8ade39d476f90a30d5917ae2f5869c974719b47784b7f96fe2e8c0d28b7c96ff068c0cf8b7e9c2b40dc3124725829e016c2d485a30e4a168c2d48489027644cc32b86a70c0e385242dc93d10b608cc4484f618ce61eba771c01f07ed3a16216828e81db07941b180ec9a3f14c40ca40639ec2018a0e7c1cf1a3d385631e80e9096d37de05880c5096d37962ae852b0b5136560068d949b370bdc1ac42ad83ce064a125c2ad0495365601183f69ae70094011830b1fad35c601a80809aab116c3534819865a2062688c0471fa920b617c8049063d092e416824a996310dc10f4a9799422a5c1a28a2899430d0c1a08a489377053c0b849b9934a43e485649b7809a09124d4d101004e046c18f49a58b66102c2f0499b8cd63bfc3218f4e8f83198c32e850e8f7318a440585bc8bbf18ac3db879f11e508ae3dc89b904561f044db85ad0c0a26ec30985df0d821824303879f12b626942de823307d625bc4d48983825e0c8a3dcc99b05ca08ac1e18607134a18244ad89bd137626dc33c86a507ce127c31787b70f721e7c3e98cbb0d2634444b747c1933632843e0896f078626f41a0898305ca26ec12c867904de32c431587b51cea37948744ca1937208c42ef89b68f8308c44db87c1137a0b944dd826f19411f063e089b704623bbc3e8879f0c0e170c1f389a48f831a9468845df8c0a05f44dd422b933608ac3e085df12dd206e1f4851d0feb3a142e145df8fea26dc118881b002609bc1728261137605f44dc85df0b6206ec2fe83d3175642bc08d86f682fb184c0be4ca1878632844dc89831a931f8c1948c1c9a6f096419a47f58c2226dc11e824104621fd44dc82e513760af469b80b1018a12ec04b90b91ae626a41ee83e7134a158c2374d379036004c17186210191344628b851d135233c6097827e8feb05f467847c18456266c67887c1137a0d044c189b704de32c433c82311a220e143fa86ae9a2308c4874824704b21f8c4dc4cb18c22184c4dc82590d1a26362d885dc8feb1fc43f987f50f3e1f4c36285c30d2610743144915829e05ba3e0c3c3137208c430989b702fb05f440f472987320a5e18081a88457266c65889bd0cd219e44db8d1105ca26ec16b82d112b634dc4c1817712de08cc115837f122a09dc14b87290e5e1f4c3cc87c10d2632ec20e862e8457256c4dd898d1a921edc31586110c2626e412c85fd051e08ac8564d4986ea3bc269bc95b196226f4334834112de0c7476282fd131a0a3c1ba8ef10f6e18ac30885fc9a5f0b242fe4d11933632c44de8661063a25bc1a089831a2219848564d11933632c44de8661063a25bc1a089830b5619e4123825913720b944dd86130b9a1e843dc862a99e30b944dd4cb98f521fd2658c9b7196232ac4dd4cb1878626e42d6867f0c260b5c315895b0f6e1ee43da879f0f4239d440f85cd19e608cc194896f02ee260a655c5eb1961324e21f854a983b1f74679492b809a448a270ce231c7e4224260851b09c1249e5688b15067e2a1a491c3690cae24763038e8c9207121c28540e381c601640f68fb0845b0a3c11685fa91db12842c748df8aae35c2424c0bf00ba016c42490d6916716c41e4484986020cea078c8490d0e03c4442888d0d1e3652442cee111d92126078884910ce1a443478e9490930d14078868f109121ee21385fa90db0d044524847870a1fb240cc32b1bed1f1602f805d00b6352469b85c91a81178e2ab86a68b8f1d2c1ab40f18cee004c02d80590d0e1a3c74880f10b8e223445d85230e6a05c45c2882303de15ac1c08ef50b1e3d641948caa8b8f03c4345868f0bc6004c02d80590682171c45945e38026016c02c88850b8f148c5c2856b02e207bc28f8f7b1e0103c6078906b00b6016400a80090272082c0b840f18d161a3c34386770026030405f80af00ba145c27e80f11282171c17289470c4a12ec30984a31c29171e44688bb121602fc05e805f00b60054004832d0652171c6aa8d410ade0ec448b8299104604e40878cf08b8f242c44688bb05de3a4405f80bd00b6016400a80090b8e172435787f10fee1ddc3e287970982245c2f18169021204e42738299082a0ec461645e383de082c2c888230822138e08784e681e31a2c347865101e2138c42f458d8ade4002271c013110a145c02d8059002a002478087d90f2e138c09c816903de) (ReplayFast.packedGroup 6 0x3d7a0e4c02d01ce0cac15981c90d46169433a8a4f04e623e20e4c0e100b20efc15d806505ae09cc36b890300ea032427086530ca21a8432a851503921c92481c6a30b4a042433a81c11e862dfc47c896e8daf042435186510ce61a8433a8655029a079428a81c122f23d0c2378b7f12d225c4792896a856700b419580e7021205cc0b48503029e05341598385218605048b082e50d93194c32886710bda1aae13485e482832de40a08c00856719cc33a8655077e29445258a2707d23c947778ca10fa21ddc37282b2865700b40738109221a195c33a8101077e06a4513826704e60cac270c15f180d11de338867309463e6a041c6d701050aae33986710cea29bc5428527055629fa22ec48f0bf50ade3558a6e856734cc71142ab89462314694424f886217ea0fec6510caa3d12080c3850201072606086510caa41647b941458bca17b20a0c41917ed02a656682e5153d00b601680e7180e00b4600815d02ce2e845bc80eb01a6412c36486eb02822ea419285e117d100b6134826f04e6039c0848657215a00b45ff8bd502de2ddc5e180d31e7e1b24798911f17ce0ef415d8d4c805b09a432b90ad04de09cc338815d0bc20cac0a283b305ca17b42e2802d015207245df8f17172d0726159824e815302a40ec824f172d0516134815d0cae42b42f0832b0a4e09cc07280e702121a8c33886750caa213422e84e109f628b40a2821b1226250c0e4854d056e240a0a2c269065609bc13980e502121a8c338905103fa3eac7d382ab05a617b42e2802d049e2d9c5e98bd9172e2f24069847701d607640a2424f849e1c5c7988ec70d922ea45b18b9f16e22e52016cbcb173200b45b5432b86562f2c1968b98928719cc33886751c820fa45678d971461240e5cd8b6d179a2f845f680d319ad0ade33886730cea390442686a30ca61a841ee83f31fc6011c005846b084e250c15b8209120642246cf8e22920719cc33886751c82240c6fc86710cea3afc7f6831514ed28b632986a10e4b12342fd46ab87d62992270c5270ce219441348657215a057433a884d08ba19cc72080e503de1a8c32986a10caa14542f2856b03c217b410d82db05a641447d5848f0af613841ee8465145a0fa425844e18ce619c433a8e410cce138483b8ef51fda2d22270c6730ce219d4270445d81ca1a8c32986510ce2195431b85ed0ba6145422e81e120a2086a2f0c1df077a430a195c32b06522e5a29ec21d0499137e22a889f0b850d4e3398675029e28aa12bc313062a1aea0eec2130b45039e073835304ae077413981090a2e077429e806522f2137c5f8453d8d460864392816c89bf3a5c20e8c0083bb145c08486710ce619d40b7817303ba086410a906f122a45c426f8b79062a2f1c2108bf1009a45e226fc67100be17b420682d10191095e073851702121a8c33886730cea137c12b816d04da09cc392853d178d137e1a985170212194c32886710caa05bc0b99173122a142c8b88eab0f6217b422ecbad04d709a475742578a2e194432a815b0a21039e329865101ce1174135806504ae45e41a986710bda1794033867307f2007c02c85170cae19d432a84df215a142c0a690e50aee188c06444df81ce019412b917909bd1176073806504ae45e433983f307ba2fdc20b8c0108ba099c5c381090d46194c32886710cce19d42f084df02b634bc5de81c70a3a06946fc89031bb6270226fc5170ca21954288425781ce019c02c83530a2e042435186510cae19c433986a10cea095c5f884df082610746978e4117ee30040b6833b1d2e121c25b820504aa11b4256425784e6039e12b83530a2e042435186710ce619d40b7817300b62d7c6978b690a3a108c3fc86ab22f2141402680e70b422f0429ec31520dd039e0b986710cce19d424380e7097624541068df90e3a14f2355c67117e22fb42f685d3090e3aac5f98bef0ede1aaa5b4c1090a2e0d4c12b81730ca21954211841b17ea3aac2854b5f8212145c5af42578a2e042412b8b6d16bf137c697816e84af19cc1f98d8b16ca2de41a98517021219c433a816f02e60c548378217122a45c412b804716e9095e0ee8ce916ca19c42f68b5f04ae174c2eb840d16f62d9c06482b5056e41145b4425799d2194c32886550a1615dc064862304ae3aba6c5c26f16f134be33886730cea053c7204b759fc611745b7841716e92ec636a80808a7b14f458b49038ce219d4542810f137d14f633886751c1112c633886751b162a121a9c2e5120612c428b8d2f22e60d4c29e87c71f3d1aae3558be08f8f1a8c10285790b4514f63518577095216821a9c5170cae19cc03a80770016007c29e83f917e22ec45ef8be909be0d4c3e34d2f8a2e12c44818d2f216a194432b865522e63f047818577058a2e741d64d2f8ce219cc33a8d2f0a3a38fa85ac6a3040a07b42d14d2f920612c428b86a30ca619c435086750ff242d469785a30b5241640f684a9131617f2697c2050ca6195c35083a9075e1d8c1b18d2e920712c428b81090ca219548b989030a7a45b42878511092605b48ba8f9ea2db053c17286730ce219d48724f9b937a043c59e453d8ca2195400f80bb0a7a14440a79170920712c428b81090ca61a847cd82d322f645cc75d8903019112c628b91810d4612c48b6518185ca019c28b81090ce219cc33a891521c945fe5a0851916a9))) (q (q (ReplayFast.packedGroup 6 0xeb40c68d7d0a4e0cea740c55b0ac235f273ec1ed0592125c82c898b00ea41940e184f90ab63d92729c1cd1f31391e264843722ca13ca326c7f10e961e0c3268358930f261c4a9837112a1261e1bd8375130d38fe1c1837713e538f602f910e9c6b064c0cc81e70a95382663e844718f5380e025903e9b3f12142204d97888a3bda6c9c1c3008607020e2c049008a07126c5c0ad016e086a64fce651cb2107c64f4d6981f638d26afc2670669085610a8f04873f09541cf90e89a7315dc2d384870a250cee0a7868f04b233a473d833b21d2144432b86610742102c84a90f7043201940b845e38c1a178a697d1630ea534a607b819499ff010c04c4cf78cea44043324ce98d16096478190e9029e44ec331850f0a22442424981ed0576032266bd0891c792f8e30082a909222f8a664c607199132f6012828f05863562650c60905120aa264cc60b1cf9325e37b86990212145c27342438262090a19cc14b06020ce2644c61b20a531fe1f88d38905b20b40bb464f8c8a193a5ffc25917fd176e268840b0a2116ce2d9840b0bb53026024803f02dd2ffe17c90ac8487090c1904bf98aba16a25f9ca231432128450347e384661f8a5f7cb95083e32225f6c60d0c1e12da3dcc5ad0f712fa60748ea897cf148c13f4be19fba06fa5ecc37b22ad2f5630482890c012f463df83ef179b009c2dc828d179710dc2024bc981ba025a5e2c66d1d110cde3308659066d2f0e078911c8c730af431c82ea978318942488600977f10c45dec607037515062a081949773017c064801f081d174e2e985ec976f0f2c6af4bb3896e157c25d4b9f81d20af47b44b9b8c7212ea5ccc0c5016212ea5cbc0e517a1050e19681428b2f165c28a4b95972a31fc20c8e52972b104420a8c9895b72dc41ba837b14712a7e6c98b1295232a4454f839515b12a461c7838d15212a4e56d838f071a2a4a27bc50109ee19922e7c5ad0b9d2dfe58189a3021e295a0a9c15316ef1a3c2874b758ab644525b8c37906fe0dcc4f64b6d8ace11925b0c00716c12dae021813896d3012c09c4b6586fa30224c6c61713192d8e1b681e506cd2d7e10285a6958728bc4f2823315851ad626086b50a7128d62bf8841019106860818192827f068409f4a2d8c0a44a24a1c41908223202077cd991c8e358c6e680ef19dd235e1f983f9079a3adc685857e90cb003c01283f884a7131c129483390e20d1446b482b906621941ba882a9227043c2724903824e41423ffc90307021ffa481c805070620aa47cc07900ee40ca464c4a10b210e46039807707210d46039807506a11ffe1bf87fe90bb01dc89986611ffa126a419c37306fe20ca420c0bb016e01e403a912a907f182440847f98c1e3a3222ec3b908b91d1e03c807717f11c9603e845489c302ec05c807900e601dc03a820b05ca43d43a3436f817202dc03b807506de0ebc1b5436f80ee01d4270836e8d371a2434d46f9919233da371ccbd1ad2068c67f40a58cba0292270c0b9016e0eb4258c3012265126e05d80b900f201dc4204477a0b6117616b8002877301dc03a849a865712fc32490a11fad0aae11e90e68393008c26a821f055a152a0d3c2a105760db40f280c882230a24054c2a901b60262016c6690f75001e08486710ce619d40168007062a04441a080a90656069c55d82e51c81069e36b86730656069c55a40a9800e04441a28341062a0c4c01680e702121b5c19580a913362b0a054c667174e1c7c054406380c607ea088c1c9000e0c5401686710ce6044458186730ce21b5c59e82e5168a069e2518c0104de2f02088c02d02220424136816902e609bc28181408223001c08781c9062a00b408486a30ce22f04088807b038e268c36b82e508ee270a088c007062a039c5e1810f02220724189802d02120cac5d986d7034e0aac0af84ff16ca2f141a9c1d11f310aae0b48b9504ce0cb45df41a78ce2069c56441c9805a0424195800707660c5418986710ce619d47208ba70961069e338866706a62b4c16d89eb1d020a72003c02d01ce04243388675000e1fe436b8a7f034e0ecc0e483b9076e0cac27041a78ce219d400380e7005a117452b86e3034e0aac37c46e382120caa0d3c3bf070a19c433a86d714fe19cc53781090d46195451b81a703da07940e0854d12ee29dc0cf8f78834f19c433a86d714fe04243718977034e0d4c37cc2e515111b8e1df86750ce228dc47d8fb102ea0efc1c286730ce219d45378c971ef229da22ec6750ce21b5c53f8109111a1fe432986a117fe05cc0b6883f01c21b8c52b83bf05760a5482c845c8dc705b40a78bb90cea19c436b8a7f07720edc27046d78d463e92270c6730ce219d45378a8507d20ecc44686a30caa07cc4bb81c701b60d4c54482d31fda29dc54d90f3192e1be41d38be086a7199c38f432b8ca2195c781814f0567099c0b441c98ce619c433a8a6f150a2ee45db852714fe127425183e914ca2a2416d86730ce219d453786a30cce195483b8ef51fda15ac3718a76800f00b4084867503920ecc1a1800702e605a41a985270a06053c7018a3102820acc3648a350c223722159c67506860b6c4e2837b1e91001e07386510cae0194133826d04e6001c270833a800f0d0c1d980e70ce219cc33a8e411462218442e83e9180e2f5c5de8bc717e2057c10e803707f22e841e080eb000e) (ReplayFast.packedGroup 6 0x374c2c48e6689c7396473084111cc90cce271810f066525ce05b83b90759210e335866d168113ce73984f2900341f488347e19f4a13c23eec4d709aa009a3cec5a903c21682344d0911d2d0b863448f08859f3a6416d896710863a6414482cf07920b843048d5b1a4a2f02170c6230c362f3c6ad42cf85c23a644b38843051219842d8836716c62f3c1d782cf1ab50b8674c896710860a24304880510020c0476e836707460b8465080db019215242db85b1179e356c6448c3b0bfd15265ea849107910b864b388431d320a24180836707463b74304879d17aa0f2424882e11ab615245e042e19d32201440082e08f3b08c44b388431d320a241808367070a18242d8897112e619fc3ce85ff0c221f74357479d8b622f3c6ad85f30d2e25cc6fc867b179e356c74c896710860a243048805100217fc1e489710cbe19842db836716c60e141a18963074630ec118881f0f3a1e8c73a87d70fc21a4c2b585171f8130ee144860905c210c421e8111001a30ea5e7c6271ad625cc309896710863a64144866106ce25cc3158385179e1ed26b5c96710863a645ea83c909223a92692c96710863a6445986110a920c044b18f111c4d15264218e99116618442d8828906ce15241c28df90cf23cd22a4c54907920a241b38b631ff515263388bd505123ffc34483011dba15244d086e89a3334641bc838113293466524837d12d130ee77e80c5088130961f3909298471fc46e341d986ee0dcc4bb41d5984a30ec0e68c2283a718242dc82870bf9073e0e781d3039a07646b541cf839e072c0ea8d24839f073c68c50a1847a0c8a153c077054d2cae0f2836103412c6e58d83e9165541fe2db85b91f493ad6769907f0dc916168508eb48b0716146e685831cd116162c28e6892a30dcc4a8510d899e143a882c233183943ce352860098cb31940df50e3837e071c2ad91248207068408180bd0ab207248804c6598ca066a2b6c0e9097506ae2b681aaa1c30fac79988f4a1af197433085dc9a8711ac6a18464a18b10dc5de46b18cfe15bc35850b9949a259c0bc8a389dc7131c5f385231ef23e941e584ec9b63002c771483189462d920a9c57902a51bee1c6817910621bec73a8f5d1b6142d628e8a3ca163008c0088138a1131a3c84450a1a2323372848c62303753dae0bc84c11ed6366a844c5110d720b1432d4fdb9fb6258a83cc239047e009a832c0b90759414e263879aa09728e47b68a269b6336c4726504596ca25da819c3871b353f7e5d187910cda0f9424e85190e4216440d28878979f39d45e74fdd8cda19bc5254af595ea297a79fcf3f059905fe08b857102fd3e4e0ba8f6c9e5f05d42b58f6d1f263bb2653ca971e5d14360788ca682ff133c3c3817f0a193f5632e851086670ccc18c4d139622344c5414ec982fe144c28783d3091a3b227d8c38d1ee93a6e74d8a829c6b38d42a84103820606627d5c3951dd93e9e1b98ef09f4b0474096802684a719cc12941c9886607222e7c67b0b9d2e6e0748b9a8b671a2c2d94adb85222b6a31cc0e90c713e7e2b190b0800b182c00247c78a4e1f1a7bcc52321ad269634589a48907155c2414f738c0a3f520f1c4c72121066e0f1819a8eb719bc3ad4a9b899e2a6a783c7e121c51eb633787ac88bf0e0422f40ff801a03fa726c371225d10be2ac842e8b6b0c0c2da42118bf6180424a82109b0319a43378a7698f3388c7834ba9809209122a0c1e701ee06dc2a0465b8cb636025cacba9172a106c20b841318f92ea65d48c79084210746434c799c96108c63c4ba9975239327b4c3eb0a3645627a2c12f17cd365e33487e51dfe1e6432188f28a7313043e48fed0f12365c29c4f43a0f6358279fc7cd22993cc61ee88949e5705e46104f178cf63bfa651c56f19453c162d585bc916b158445a832e9e0704a40b941dd8ac20772740ce810f353bd633585ad1e553b6629385129d3b0e0c3f248038aba200a72ec52b0b452fbe28e8f2497532fbc72e424b849639b41b34b8987e60fe40238eb6954716fc5c48e7c923f247c5d48aa3068a2b4a5d4c33f06822c5a5cdc48b17351bbe345851084930cb45d486ef049132e654d843d01922dd62be8b74907316b46e38cb910713a5e30085fb0586189240ac8150c511ee630987b89d13158c2764e818b423a742d14e7d85e20dcc18c424b858a097a110c221049535f6862831c9a0716b447a4cbf870a15ac8704ca5872a27ca58ec5591201244626786e49077160c6e3473384661e7c3998fde8c6316ac321883b0bf917461f487208677032c819427d867639f4171827c8a8f0fa41f38b1c8a8b18ac3da8e750d650cee16481ed1d02070c13e856b0a8e340c19d8f650a8a06341d8868f194a145c31885d11afa244476c81c70c2204a43538609197d35f602e8657215918c631b875e86770cec13e8e810386071c2a38d03015e125c308856b0d4e18c43038609096e16a428b8127025232fe6b689471272242c65f90b89a073a0433883c31af9151e0f68d030a8e3d92681c05f00b63a0419d91451a0635f22a3c05f00ba005c0f682c90a8e06341d8915f227a1d7c16f86338c66441213ec2c903da0afc1d683010d1e41e413e46318c62432a6bec7570ebd0cee293917284fb0b240f68e8103860eb40c68d7d00ea0cec3af827d0dae1d5a19dce81059207b40e18075057e)) (q (ReplayFast.packedGroup 6 0x191441785bc8f8b3fa429947b3870a2072387c67d1ac11b9e28b8d328db30fbc1f881928bf3198418082bf0bf90cee0048cb1031e1b9421b85590c0a001476984af195e322414585fe810f002465881910dca10dc3028363067617fc82c84af010e342a286c28920262f5226bc5f906d912f60048bd107e21efa1adc35b06c632c21d3c4971e310d6e3038437179617fc2d8875e81db1b941f1865f0ab210dc5e580ed0a9d07ee00487dd1926009a0c9c00907ee32c40c88bcc81970024065410189aa152a078c523089d030608d80bf801242fa057c559086e181c372854f1d1e135c0c9405f8c0e342a02ec5591f85016e1be90b680b30fbc7444019801204c488140179c12304a004cee10011005620a8e008027147c4cd40098a1a0d6c0098019002e02bc00482d704de20f400a88730a3e02fc445401586b6017c02d83a711520c7440988a10cc619741c1867d202a1442004c0190026146c00483a70cf21a4c3e880af002a128c17282d71042214c1c191571269005600c80170a3619e434987d90f2e162c2b581fb04de0c72004c35b00260064057805d00b6016400a8009020204e40b481ef077a0cd407886450cfa03043e2885e81e3016c02e833501e2004c28d805f097a15ac28a84cf0ade20d2080c0f10026006428d80af00be017402d8059041605a408480c1097e191428a856b0fda0e1419a810106822122060c0190a3637aa00cc0af05ca0b5c4a3885700320304748888d06fe149c38f8012818302bc172894705ae005c13783a7063a260c76288230cc2242c71f8ba30f6e1c3c3154019802e09bc02f805b101a1b6418e4017803202bc16b805d00b209d40048017127209140608517015e0b5c42b83a710460e0c335805b00b21b9c0b48109025e174448546e7815e0b5c42b882307060b944a381ef0432205a060c0af00b20b94060805f0dce15b43d8401980be016400c800910ce20643d986e70026147c1fc914690cf02bc060805f00b2006400485270a460b941fc856d1285040605782e5020222da424c0f1002602bc42f82e50cfa0404444483590da21da40cc0af00ba0164004801722b520363738bc2900f181c2af86ec8db3198c7ea41018a3e017c02d8ecd0db215ac68340bf80ba016c19a8101017d1f1645188068a1b149c373435b8a4614341ad447d826a11f433184ee8e4723ec1df41fb80be016c67c41f98c1217f2051c1fb014607e2387c05f00ba18443098eaf12811bee20a8dbe874f02bc02d805904160e9a373c0af00b6016410c81708c9f155c38746358a6211022cfc3dd0eb91436097850c88df0dc481943a7824e05a205fc05f00ba016c32d86e6817b04d48908fd6815f18d442486fb0a2e1f1405f8669068622b405e80af101a224c45082fb1d8a1bdc3e582310212201c1be864f0fe902f631a80bf06861f1445683e9101a2282057c63506e21f1405f834310921bec28b88ad074e203445088191b2e22743038723017a02bc02d8059001205a4850821b1a1a025c2cf846e9033016c02c812702d208347a18012901b148c37d43a78df600640048cc2817f18d477087c50df6145c42480bf017a006400488bb10ce0e9c46883871032203420a8cc300ba016c41a8d3e90cf3b1437b8ee504620424485893907d23864273484d8f46170a37dc8491152016c02c817103de21344248ee10c6a02fc05e805b00b200540b7820d02122e142b58571032a0ebc6bf88671046245c37d88d090cf0d0c40388a50df6224a426c84900b60164656484980b60174770884d21fe0c047c7481980be017402d8818906b0cb46fa481990323502406c05d00b6016462f832d185918d6770863510ce3a543e2c05d227643fa31ac63511d61f14471866b047a20d402d8059101a1bdc0b4906b118207bc28b83750a4e205e6e58012901b016431a87c511c608c402f805b021204bc46c8cb507d2170c3d2877d09ce145c5c281711d562e523e2c635017e02bc17591552142198c32e810911c6017c02d87c50a2e14423e2cec51182439c4c1880d11b20ddc2e84635910a1a4405f80bd00be016c02c88d711ce205c44b8e9510ce212446083a7072a37ec6a38c2d1a821f1431a84191a8937ee44288d711ce1a4440b8e9510ce225c42488c1072a02f405f83a700be017402c8019001220641968c5f083610546fd8df51987148c1fc48499d8a1bdc772823102122364471851d07d216b479985c0902f205c42448d7902e017c02e85e7206d205e44288d70026147c44280f10cee19748aa87cb106a205c40648d78cba221434880c1017a02bc02f805b00b200243478e9510ce455429387cb20d605c45c28097025e07dc5ca8cc311ad3c46664865f0dc93c2633187dd1dfb0a341b64edd8096421a262c609098a1ba2730c66b1bb5396e81089d3070625c26e9c4c91341257e4af838113ad35ae33283651d09356e3528c8a9a4b0f9c44a492b8a461ece097906b025e0c8c3d9866309e213bc3528ee505fe3494339892b2142198432e8663191505161328144991717ec30082c31d09250e6ad8837906e250c6454d5b9936395c20a8e5e9a4b0bf43d94caf894e12bc51a433387020cca64ac56509e930ee64a8e630832396a37cc52716bd067e0cf86f88dc71a84320419f8dc606940cf8cae93df27341b989ee979f2d342b78b548b13) (q (ReplayFast.packedGroup 6 0x3fa63cf87771fb316f432484e49faf12843174fd580ee01cc1544fcf8ac63d127dec523098e3a224ccca4d070226627d9c12922663e8449a4fa5815a02e41754cf18aba33c27d0c307050a34a61b68b631a513e7e1be837912c5278e4f0838b13c52c8e2518b229f1f0ae412f4b9d86fa0dec4ab41378cc604da060c2fb01810e961d28b9c90430ee44104d478a56351a406c51b10191cce1bf87329dc70dd477146f58ab61bd223ec56508f91be62bc86f89abb00bc6ae41c98ab20722451c0b51145210e33488429f03132c7cf42578cde095a5f1cbe30bf93dc633587e491af1a3c46b406381a2018a0d3c073034d245e26789169c8f156472344bd855e12f2088c609022138fe2ac9164924f28cc4934e299c5243f2451c0bb1145228682d88a09c5314747e74e1993ee0e0c4cb49f59c3226541c189f49c330dec1be895495ab386456a8377132938661be8371131118363068f609c230fa45534ae187d20f9c5704973895a1692471c0b912e51af635e84cf11c5330e1dc8cc2826f0bf409b8c7f10d92b1e4368ac6899b198c26684cb017d2f7670c904120512b767b889cd06f6292a56cd09f214d282e5058383135529565ee898f06fa2b62522ca4515ba2952522c37106f22912528ce3f15b20dcc5284bdd86e20ddc4ce4ac79126008405f49c7825e2372492c1ed11f50a8e15189248183030437b496584822f724a6c9c7129a0dd44b24a2f958e146c55d4a2b945e146c5154db5843205ca602ca7d0a3629b24cfce1107020de44cf40f582e603d40b8486f90de30125b8c18f1b692b160c78ab90a9e198c02b4ab9831e1542550c34315fd27ee85c904a92bb25744fd899c946728cc1a08e2894672a841a28a3295173f645354a41958a146c55c413183da0efa00cc131048208ec00c4131863a0c8c098886c93e327c4520837513a500664368019063d276e545837b06e2276a545ca8b06ea277256dcb7115b644dc4e44f698c9217024e3c38306ee271a57bcfbd13892ab6556834315ed3d0e565834115013cf6704844e8157183c05549ff93fe0dec1bc89d693ff27fc1bf8a54992715e46494a358ce628d2799c5231b953c6649a8be69bc321b409b831e8343131c2ab854b0aa237842be81a08b8f171c3f849fb870627ea5e1cbc31dd13c2629381dc9d2334cc53a495f92be3a441c189749e07155471a4ee387060dfc4b24ed98aaa1bb24f8c37306fe27c2757c03b038d3aae05a82ea811b02342354045808a01240e342098412071a753c14f1db13a5626981509d230c341bf895e8c3f20bc30f4e8f84323a061df85a3106a16a230fc93519d9052e1d0814a84bb1a3430f825d0bb905463478150895f12bc25380c89ce702d4062821a92bb0dec1be895c9c7f0dc41bc8a409c330de48144d8d870236326dac7dd0aa527b62aa86a6930f261c6da8377070627b25bac4cf16e908b611685fe97f314ac10c8bf89c1313242ab8d2e9bf7197c2a54df5816202d42bf4deb8c0a185c3204de18ce6132433243358a961a8c332414b82960cd2182c3a3074a032209bc1370609372e2b18dcb09de13b41f789349b97158c265882f126a0fc427a4db586fa261a6b7c1e31add366e83484ee9aff078c2908d6f87ee414a6b4c1f1009205a26a0c4c91a8100ce019829c9a8f0834781419981ee0662182c123004d051e18281469a8b37845414d418ce640248084d3f9f0225c2686c37d07022942683c3a1029634da67bcb0f068a2a02674c37d1745330e37b82fb063a08ec1208675198323ac08d88e2997341bc1a08ee8996b13444714caf887e2f52410c2fb04861ba40c488208c9b0ddc1ca914b0ade05e43264c93898e15746494cad8a42414a649c8dd0a423a02644c6050c61317e1c19156985b15c48864c138ad633025f2c37522ad2f4628b9140979b1f7c1ca8e751eba3bb42b58d9b02ea237a5e1c34320e122d62d8893e83bb084c27c88b503b9066e2b0820d0382066c0b649298abe24a25d6c6210c4603225cfc62117ca12340dd4b9d8602079c1b448c38cd6230a5c2c04d105d2a6e17182d1019128d626388e2937304bc77349a985960b64064481781663a9a224c0cb0c05005e00b8449088a112c60a42019ae60fda0efc0b7018603140f281df102e080423090f493170794831400980123c22279c00909e50a9e00482a68fbb00243ee4801801220023f0c0090fc1251e004907e928300247714939801241e249ac0091f4908460048210922f002465c48b5801222d2485c0091f4123ae0048d688403002410048e7801235ba471c009216523660048ce891af00244dc48d1801233da460c009191122ee0048f3c916f00245cf41a78012069a456c00921ed22a60048a34914b00246da48a3801245da450c00920d922760049152912f00248894893801226a2446c0091759222e0049060820f0024083420980120822444c009153504860048120910b002489148778012417a439c00921e121b60049100895b00242564867801243e242fc009215d215e004905490a700244c5484980122e723b7c0090edd1c9e0048726841f002410741eb801207aa41ec00920b120d60048fb285ab002416a40c980120322013c009004d20be0048e72904715843ab482181960f2240cc6750ead205e00480c51bee0802409c60f203520361f58f690c86) (ReplayFast.packedGroup 6 0x3cc47c8755158e30ac3a1843f1be903fe277832302560c74331865d0cc22b840018e2107522d1c191816302ca145c18e82fd0256042400183f30966105427d80ff08163e9444940ff896617b472480fe95c3000c5704b478cea40143038c8a89df04bc4c1823b0a4613ba570c517130e0f52277c31f0cc21974331867509de406c3528d0119152a4e5ce8e189417098c0524a0395222a4c75e85ad0b7a360c1f48ae1154e0e1c578486d9c8a31dc20c8e38889337dc25b80c7051e112242fc5ad0ed1201e1f38cd28a430bec4368cbd0a411da63358f4e8c2f103c0bd8755018e08b2079c5e71ffa16c430b80f28c67181431985fa8e8716dc1ed8415087612d2061c0c301620baa35ac1950ec5165e59d86b5168d148633084e910d9134e0e485591082009a23ec69307aa1f443cf87770b86139c505445d887e3c0a21ccb4515a6270c5a88f6b15dd10ce24d8800878316dc6678ec10c490a8e2db860281ff2cf45948b55185a2d5a024cb7508722222001c049000609b40bb400385ca0b5c024826d000603fc762831d00920c8c01e886d05fa198432e866304ce449c4d2816502ae1f0428888e9052b1d5430140ff84e6012607f8efb009103fe07f82ab0091055600886610cba198c0a485150dfa15fc2ad843301b103fe02487cb01fe000c0aa420786ea3fea0aac31b05f60bfc02482d105c609041058169029a319406482a3171a159c88b40ffa1ce012205fc3e707d2280a024c0ff0432012407f8527137501261728155047a03fc02485271b69012600180ff040e0ef405f8049100e0fca024c1550006081c1de826f05a203fc171823b0092149c4498171052a1024091434d8a4232b41e58d6e840f207407f415581fe0b440aa83bd0a4e05c40a6847c817f19d429080bf0a42157464f415585a20c8c18e80ff05c6117432e866302160efc0aa82070b2e03242068e3c81ff3b8407f410380e60f0462040ff85ca040c07f892b0d1e0be433a882d207e05dc11d86070d4e3e141e0834d10010f0603c80ad01762ecc233434d8b6e2b1a09bc6071882032a08ac9bf169a2bac5d28ace82070b94081892b01fe31841e0811506460c7c7c282ff026e119c1e9885e822b03fc495810318c20f041a681148783002c03980791fc6119a08ac75505a20b5c817811504823f8c2338b990f790d36081840d0ada040c345892b0cea0d3418e8e0304760904137901f08410d36081840b12ca21b2081c2e502050d1e33c87f4820724ac22e810301fe134c32c8347063a0c7c0248ac7061a381480283c10bda110c1d986071ab23a5c30888e908e239441df83850f62145c61d842b0ed21d0c787834c89a703fc495845d02060d1c18e831f009217b411d88eb0cea380c6158be912850d1e17d82ff12ca2b1c08a823d197a0bf433082e31fd617b44b284d282070b9449580ff020608ec1208347063e19844368cc3047a2dde65e84e9886a10121a3c67506363302081ccc30d160c34191831d0cc6198417f82fd02562b1c615810303923a7c16b902f224e0d1c269ce1112850d1e1d982691c220d1a08ac5ed05a2378207fcee11a2a045417c868f0cea0284416817709d208ec5ff8bfb2232006c26980ff203e2dda08acd150d1e0be441682e5096619d45ff85ed125604544a14d159dc20b94259845d05a20b8c68a8e37125638f411d824104de3a14638901f8cea13dc1eb88929d0b0c6c436840918e20324281820302d138f62f68de09c6f0b94259892b1a96345417285ec985730ac28a4347972a05641a34de1863a09d417e825e9a2b117468a840b1bc208ec12088929bc31174191831d025621b268ac2d705c6027417284b3125634546a5c3f312853456661868b05ae0b8c168845d09660ecc33a830d04de09a4191831d07e6198c3308b951d0a17940ac8515068e079c5d64c2b82b2142a473c68b11ce17921a3c015099a0cb41a38c2a826f04dc71e4c9f8b52168c074863d1033122425b41b786d206dc40c4c819b9a10646e04c718f62407c21041238246451a20acc8118e2105420f8e36990338bc63784191c5531d66a58cb5004d108e2d882528843327c2118421083a326a211cc810846395a31dc63b1a292e1634589a511ce234223ec1771d8a0ec20efc1ed03bd04d663a83f31b62407409a847d170a13ba63ac5650ace0fca638cc71082231d2680c13700f20f346f0443988720322617c32d099b30bc2668d0080070ee40014d019a0230c280dd12109e1405613982670149401603c8435158d3fae25d80bb091635645634e1187e622142024449896e122c45d80bb089138162598b9b1ab137f67358b31168a43545ac4ceb978217f2669ce1115550b0e161828e999f17f42ff80790195012e02583f898570cb46154347a00a0d1c3a286cf1bae333c20f8cd28ffb0cb45554015802a1ff261ec32d1acd30ae1a390050e7e30ac7f58c3c98c3121c2b647fd98ce31842088c62802b005420f84191bf9005600a8e04899b107c20a8d52826f012c026832282471ff467540bf8ac6133474484ef07de048c09b80bea02712745984f5b818e3d6a18bce75062d402633687c30f460fa4673c5bd0c921b7a616c5ad21c1112e3478527029e30b2222c4450896339a559ca9912fe2a3455981791c993ffe1ee88789f3f3e7c513838112f53fee34f87511539)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8a78ec50772030417d867504e2040c0e7c6870141040e2598ee507e62e5477286f702123b1411885170d2a05640e78103192e1dec3d185c312ba1c82081c4b307e6040c6178014820727840818aba839f12cc1f981cf051f005426683e907ca1ff20e7c4b307e60054266832d154e0f9c55b4161896600e41dc80c1004a0bec077824b1dca453c4b2809f1d8a08c437b8003027e0fcc0b08c7102ae073c7148ee920e20dec5a3834322fd073e1f984e31cca396470b8755088a30f4669416182ca407c4a1413f81de17b2081caa7156e2ad44bf807d0942137a07fcb3d135a2c0c79f8abc81df330c01cc0ef047a00e46be8529007303bc07f892901de0b6c00180ef047a260c8508109051e0fcc07f858122aa0bf41d489650c120e44563845d033200e43048109051e0fcc1d482d9020606ec1e9843b202a12dc20a4039852217b416c84d31bbe361c7198cff02c2055c01c8cdb1b66073c09f410385b218845d684b70df103fe07782db000603bc11e89832142259407f91550c1e0e4456382fd02060b64330865d0cc640142748d591fd60a847f1831d11d230aa18ec3dd0c22042414788430cba0bb433183a9175a4054191886d02b214542b5831d072615144c843939de21b0421c431d863a29543908d1c8647145c7db431d863a2644428862b0e321eda18ec69f0e421d441c942a18542119a147ca911c421d0c22483e909ce1dec3be87a30fb21a4c32185bc822b2e745e18b4081ff03bc16d896501de18241c88ac7047a260c8aa86610c121bb42b4843f0c0217ec1c882ff0cc60fcc1ed85d3092a39e45c28e9681df03fc0778115025714bc2f5411581de03fc33a8c9901fe03bc33a8757000604ac4e38555130e210c08a8f490d0504ae00180ff138e03bc33a87570aaa18140958965013e261c147823109dd0a3e4e38675063a0a3c331865d0cc2322c1e98843130e1f943cc8a0307e60ea41918b9d183e33545978a2100fa2702191c4791be504ae07980ef81fe03bc4e38965200a1d240958ac7047616dc16140ef81fe042c191800301de2a4407f89c7130e210c3ef8e7509f62bac5ae8b1321be2d6a27dc4fb06862c446798b0e89f72b2c6798acc864703fc191852f0bd10c8e001896501de03fc4e38987064608ec27d845d127a3d2448344fb9086000c4c38a910d0613ec2d886750a3a24f45678c750cc6197444944fb930e0f545758acf137e1b445a643238b6203fc4e3884300062594077898706460c7408486630cba13ec31e868395ca26ac59986d1156d18f64218003130e2a443f287790c7a14744498ace8c7b0f541c58b4c88bb2b1c3ee802308b913be335869f0ea21f943cc8ebf0ed2207c321864b1aea3bfc2778aa1156513be26d83eb09de14945568d7489df19e46ba8683156103be07f810b01fe271c1f986bd0006261c1d485ed01de08c427b84491c661da440383e90b5a2bfa224ce210a3a1d0a077c0030d7a17b407f89c707e613bc4b2809f130e0ea4191831d0236198417e84fb09a6066431e806702c2055c50184491c661074077474395ae0e341c78a8c8d7b03fc2778cf10bd216c44b286750e86236c2aa84fb063e046c35e48079d7e2d1c40344fb8cc6197417f84fa91b708ec11880030b62259407f898709ee1da432588db063e198c5d3865d15c1236e11887690c9219ac3f287790cea042418d8e1b0ed2192c335869f0ea22acc46d8c74968f3afc1a18b9c91b7243c1a188da8e87000c27785e901fe33c433585b1130e2594191831d0212046c33182ed0cba13ec3f287790c7a1d0c570851d07d21394260889315812b8600187430cd61a7c3a88ab311271a047ac85d90ad618446f9874708162b1a3a1c66b0d3e1d44710851d15660d0c56b463d87e6261c1d483d51c422e7471844f787aa2e7475f44ef8a4e03fa269cf8f04e904ae191831d0256198c32e8661168d03fe77080fe851f0c8c18e811b0256198417e849b004d040e26981c90036224a07fc743020603fc120823b051e4014319865f0cc216dc18f88931c7e22fc49788d5104e193448d428f8e86000c71084ef020603fc120823b0462261c1d484f707e603cc120823b0cea18cc47c8755158e10fc2b4863d04da1052081c0030e86388407f84ef0752040c1f984b3051e37f47228e2f173a45fa147c003130e13bc07f8231047609043a1810309ee12cc1f9828e89ef16ac2db8769127a224a147c0031c420ea433a84f701fe000c71084ef108609041d486630cba0bfc18d84fb022a0a3c5ce82711c651d0e00184ef0e85040e120823b0cea401430382c30cc219642db831f1c06040c44942c38c0e101416185fa89ef0c7c27b816508290a3e120823b000610542818ea302d2362c7398817158e0a3c151840b0c490e4e1c98ab281ff03fc18e82fd0cc21974331832309de2e645708bb297870f941f48b2c9767000c71088430256046c1d48633168e13ec7518885022a2e747158e3108363ee46374b9d87ce0fa458f4b9981fe0c74330865d0cc60c8c095811b09de2b8400188431c42261c1d48b4709f60fcc25981151bfa3bc471787b70c5e151a570c0030e87261c5e183d489f719d40b18079087e2b1a0b1cd5b1c6903fe18e86610cba198c191812b168e13bc0018323063a198c32e866105fa03fc5708e2102ca0ea41f9812b0c66) (ReplayFast.packedGroup 6 0x428c0209110890b0864293814f02d911f610589ba88f33614514445d9d2229b2224ca6714ba0f9489c4445893e115221cc9cf070625b2219c96b22a228f220ac38106e625e2209c38106fe253a207c51d078110061c08ef0871729b41c58a7487b30f0428d83d7868e25ba1e0c3c107020dfc4ab43c1939a0e0c4b543b9864625a21d7c51f14f90ea628f8a5c8727147c1a3895b06fe25ba1a3c383068d0e4628f8a7a868f0e044e8432387060e044e5431d85122f8a041c0831bad0bfe088804719410bf634588a4816710dc6648e970166122c6a142f98a3a34ca175cea304210aae1438be28543148c2cc428f934203f4287427180860c82132c4310191092e0ba908084832d544df81f3162508f64178cec82a305444d1837715bd08ee1448d28842f127c5914205891e242a0fdc66b1ff107de24f84de82a30df41b88992808704440218ca08237002c00f83f908d9006600c8bff023503ee07d81508237006417c80030cea20b40fb823b03f6046c35f843311c6032a0fdcee7003107de0bb801882c316ac1614159848e05562d685cc828b125c74b413f9896339420f86fa826b15ac3088f10824f0fac6ed411f95ce0dc4581411781d2014a07fc36716c60eba063c5771215015e3aa8617004a03fa01cc5b90071014e89482ea8073032c02b8077199d006600c82fb0f9600e200cc0390f9600e4063866109360064008865d0cc6014c2b0811721ce0c6c11e82ff21da148406c809b01623c2a063c0390cea031c1dc82fb1d8a1bdc00c8241023e32d2063c0390f961a2c02980390cc6031c08bc5612292045c2b8801907a637ca063c1270a4e066a029c039211a014a060c18d0ab6135421f8550817b031c7504053807202f400c80770016006c02989030d4a333a05ec0bd00a600e41558011004600943029127199d02f60298d59017a0f5c01c8135004a014c2fd82a30c12449a05ec0530b6e02f42fd86090546009489340bd9dc20f341ec8053007204fc05e84b30bda352c0e781650f960aac32e80c0827f16dc6a8868b028a439a029c03900a604d409f8019120601dc05c84950d4a415c7b9840e827f00e40298135004a0f5c09f82ab0c6504fe01c82ab00a6000c20580a0826b01e41e9801882031f0c39086df0f461372033c5b716ed014e01c80530ace19d47e1405380a6019c01c89650f96049c33186610a5a0fcc1ed889700ee43cc82840b3816602d43124057819617d42f780b90781014e01c87cb0cc20aac03382fd0c6600e48738057096604d402940578a2e00e487382ab0f96019c0808056820700ec86d40578cc2198c1ed805709360062080c73507e5015e00180bd00ad03fe2db863281430af4755862480cf00e43e5865d00ce1a6429480678072439c093807900320f3424880a100a612d43f7806702e5028628b80030072439c11887cb0cba049c155807900320f3405e83d9002212441d480a10182105438d908f0fde31940aa40c18076059c0af81bf0dfa1452050ca911c421d0c1f4834680af12cc02b8a0b1a95015e11883a90baa09c420a801515220ca44ed84f680a72e5413881ce807300e41dc80c1014235640018039229e040405083b90182014c1e5867505f61bdc01180570c72119a077cfd322fd015e78a805d0d69014e08080390772030401182fb0006015c029405f80ce085c0b840578a4e045c02b86b480a700e41dc89650dee030401182fb0142000c077865900a60594033815700ae144c3b186b50a822e34454828b09d1014e00189650072453c1dc80c1014203bc37b802511d6040401182fb00a6015c35a85590a96141c0b88fe703ee017a02bc0571ced014e0808039077203040018965014203bc32c814907ba1a1c33b86f7004a23ac01182fb0a2e13f407f80530d6903fe001803907720304012810101421bdc0848ec504623b948a7896516e23564308847d01fe139c3ba8e750d5e1ab481c8b070ade389c56440ff967a03fc2b78b34820302844b2900481df0ee437b802511d60bec33a85b70cc9028607780390772030401182fb000619d408083d30142040c76282fb0a12045c35a820504da05c2081c52701dd040601c8ee507e60ee406086f705f6000c081810102ae008c66e85130292015c2008762820300e41dc810101de040c33a813f09521c34839890a827f00e41dc80c100460bec001867502b21d8c06b87568207040c077810100721bdc772867502ca352c2cd8756820703bc080812b00723b941f98ec504620ee406080230dee453c17d80030cea09c41328103027e2e520acc05716bd04fe81285550b3a41cc35a410387e6042428b81590c76040a080c0391dca0fcc07786f712ca04fc1dc80c10046009417d800302c2048c03381cf1bee12dc3b186b5090a122406b8100839f138c1508e57082e393a0b0c1651286166c6fb859503f61ad209fc0ef021604fa077c003007203bc76283b901820bec33a816101421404284840904da05c4173876f22dd058601c8ec504da058401c83b9018203bc77282e70b6e0fcc0a4843b096a250a0b0c03904de3b12081c103002a1334147832d09ce1dec3be87a30fb23bbc2e18ace82070fcc5498015099a0cb45538ab71b2e2af2077c0390772030401286f71dca0bec33a80ef0496058408181cf0966352c0b2869c854310742098e5e8207)) (q (ReplayFast.packedGroup 6 0xee42e7803d0a461b4c41988d9096e07b40f090e904ce26ea2e7c03d04ae049a1a6c6130059095e1dc81f1007a035c12b834d068a147452c434d8a3a2bc212bc03d01ae0ee42258257068a29646c88a5a84af26545788a4915e6043c6f640d7877205dc12b80d7077200f41a281271ef21b4c1ff856b058b19a47ab8ef1070a0e343d581a921d20c0412382590b9e290a12bc3b901ae00f412b86d30ad63d5c1c290e91ef20ffc3348ef10f56091c2e7825904f62c2a12bc03d01ae049e27383d481af035c088c177077103ee1f584e481af0ee40f883b901f6035c1808111068a3e743348ef10f561d641ea85170602053c89d81a9048e0e147ab856b1d4e43ac1ff8d390b9e07bc1dd89d482230ee401e81111f3a049a07dc3b901f607c61a68f7881f707c41dc803d07aa145c07d883f11b103ee30483d50a2e112c0a780fb00be198c33081532146126c17541f184ae0d14334803d1de21fc41dc83d50a2e07c433190b518263f020f8c3d50a2e3e7407dc14f215a06a42ea82c504a242c407d913f03e2144c0b8806517f517560a790ad035205b416281f084af00f41dc8111024e0f5428b82591f3a198c0a988d920ca43a2093c66904ae27dc09389fc84af19a43f28edb0baa08cc12b903d0ed11756525812714a5095e087825715fd044633487e50f3204441a2859597de25aa088c99712ce254c1f58cba81af0c0465081110dd20e5c0d3800d03ca065406b85490ae610f46fd43b9803200f41dc85950b373a644378043177613bc79245959a3227d41388ad48a8b14c4751447984ee39ba1dcc03d0d22006465383b904f6335a1dcc019007a1a441dc8ca708f20d141a086910032247c3348ef51de21f943e48a330f6e1e643b985b107ce141c65d860913b911e601e86910032247c65386691de21f243db87731dea28cc2d884790686259c1f3849f0a0e225430489c888f3006423c444592fa043c55343b9807a1a4400c8ca70cd20ee42d88f730bce37ac516842705ce126445d8c931c820fac3f543b98d22006449386911dea329a13dc51f1b2d058e3f887b71076412204eca2506ee258a01ec09d0032175433c82e51dfe147c01e809d0cd22d4c10b871c813b0b5c13d8019007a0e4c13d851f07720b9413d85170b2a0d0401e809d164e2aa447b839f0da63de40a7856b07fe124c10a88390192341c592409d8cd21f2477887e50ee61edc3cc803d05ca1a441dc83410b2a19cc04e90a5142e279412c83ab0d1a3094479814b028e109c2d584c702c612d204ec3b3045617b4171809d0b36285c2038a1487730b9401e827b00320e4c28f8019007a19a43e487730766297411589d114fa01f452e83e7088909ee1ea8595007a0ecc1dc837307020dfc11582e50a8a09ec02189888a8b3bbc3eb86c50032257c7eb895484f73bbc3ec87970fae1d943e8876d0f3e09ea1dcceef0fa20f542ca80190cd217bc1dc80430a8917be1ea803d07660b5c77787d90f2e1f5c3b287d10eda1e7c00c827b068d17ae00c82e514c516562ca803d0d2203bc2ca801907aa175616b8e5a8b2b165401e83b30bd6175401e85eb0cd21f0c3e4877d0bea1e8c01e82e50bd617bc2ca83b30bf2147c59d86c50ee21e8c1f388f30b56182428345f98a360fac47a822b0c92244a2f7c5eb003200f41d985ef0782146c1a345ef8b2a17ac01e85ef0beb147428f8b188bdf19a401e87c30f461a448528e288bd7165400c82d707aa0e041bf83c11e4a25522cac0190d2200f4837801907aa0b5c2ca45e981de0f522eac3810a3e08aa290c3e7163510ce4588432807b1484172803c8b2b16541e040e987aa2f447ab403d843205dc3478527090a26ec01e826701d2051c09c45338432149c24289bb0996019409c452185ca00642908bf9093232b41ee859d0a66174c74d459d85ae00643ff87268a670b5c299859d0ba719a438e459d86823fc44f4453385ae0064334871d12ea298c44a89d68a43006416b859d1cb60f0420785211e4a19f4191897c8a43103c29085328b3b16741a085d3156e13dc55545d385ae16741a08f49154e27842e6c2331e8d167600c859d14d213dc52f459d8b3a006416b86691e9229644b589cd093e34922cec2e5003229b427b8a628a83150442a459b846601f466545959e4a0ee22c1ce5b07a913a677787d10a420f52024c01f0091132e0118e9486bf16dc2744059899601620d5c37d03550826828820886b7006480840ed86be17e2043c08706b603b22b4c56b0b05069e06d81a6868f0d1c115452d8a5a298a2a2c96922a228ea17fc9d1139620344e640438512044417f8043001a004432784410cc23ae4374444197aa1524220454187020dcc4c745298ce614a2297c60905120f245b18bad19d514b653e880d14d914a630487ae84f7360c13d442594c20fac53544078c2614da13dc51f04f612741f3856f089a101c212452191620f020dbc2fb036d143e15784c9115913de28e83e509ed14267068a6a837f00ec0df404f811e013a283c53721261406308887a89fb131c29187e089f715743b044f78cd23bc43e8907b0d2513be28e8bba89cf1a4487744e3829e149c0b744df8aca3dba074c80317f203a440c44dd929a3b8c1c08950899b31d401386630816145225bc7610aae12d626385230d1e053c84a410382ca040a254c14f02de) (ReplayFast.packedGroup 6 0x21ac28e8e4100b22e9451c8cad11ba078c79983dd128e215c7d082531d3209fa088c385183900b604e86910026060428b8193022208fc48f8059195a23740f183dd005a0d1444d897b128e215c1c0825304ff3984493402d90c600b479989470c220a3449f423f8e7a031a088c09d1c4a0602016ca27022200b2063c55f09563ea43ce80c6832702740c08517000a388c00986910cd621bc77887e50d3e1fc43cc87510326390411f891f04fe226c656817f07ba32ec57b427f90de1a445138963144a437c1c68179124e0df41ac423f8ce632620c9c51d0303001404e8e2300261a4477787d10e9606041a0834310d6259c2ca8c5f139216741448239047e0d7c42b861f114212dc3748e41059203f480083c90a4e425a0c0c09d1f3e0f520bfc6070ac63ef413f8f33128e08e4155409d802611cc04e40b386223bfa04ec019016602740b0c6911971027600280b3013a004c303801907663bbc3e887cf0f0639d416b83d507220d1c1e084c1075219842c640e98cd60582059c09d002600642af8749043e13a428b8e8e813b006434880b3197200643358eef0fa202741a08432813b19e404e8efe81670064009855f05ca0b5c26e80b302fe0d0410c90b5072a03a20bfc0190166145c26e80130abe3e0c24c8f490ba62aea059ceef0fa213748ab40058026001405982af09920e4c6588193081e06440968bc9097902ce05980050cf2004c34880191c82111466b83231d323582059c013000a02cc26482af050219cc30386e5196227b420781911d52037425e41638ae220a2059c013000a0b9400c85590cd610dc059832302c60d040bf8c0507b23bc43f883af0ad606021d7c6790d5a371c3088bbd151505fe19184e882c7004c0028323086e006433c866b02c228bc51584cf08261b94778856b0fe21ab46e38611177a29020b0c0190cf23bbc77f87d10826258c09e89c48167156421b8ac50c0e1d244f6821f05c6194c0598bad199100160098437000a391c79e848307ba145c2b58eef1ada1f44308879f1e0a3322002c019000a19e4009869110de39046b0835519ad001616b801902fe1754009843702c2004c21b8005068213742ac86790cd60f5c1ea869f1de21d4460285ef1ac2058c51e8a8b075e45aa2f7ca3f1f261d4a2eac01909ba1754009459f89ba0f520bfc01909ba004c1ea8517039215640bf444586aa004a002c2e50d22004c00c8005088a335c2cf82811c81167e4378f38800b00641728987002610dc7b981c90d22249c0028cd70cf21a446b08e410cd63c5c6ed85170b3d001621b860b095600147b08b88826b3c3c09a87ec82c33cf40b085171e6d175633c86910cd61f0c77f87a302c23ba2167c2890b3a175416745eb8cd608cc74145d586be0c2449c45cf9472293c3268a4c83273e04264864f18fe064a2cec28919420d7c039809310ae228405e81a684f729c413d8a668b37024c1fc459590de27ea25bc28901fd111639e808c88730a344504415897e409a207c4c90db23b4a0e9c1d31e650c8e2ac88410725087e307855f0e921a9c32b8653064502363078559086e017432a86530a96087c66481e70c362304257808c82c3158c26484371c8e38d41ee802102c216f21ebc4dd12c625ac387896e875f18445de43a9999a14044274393886e2f54286865f010d0e4621c838108720dfc4ac4323872e0be62a482dd10ed027620a809c8027006400942cf851222cc31180fe84f70fa417c422b85f60a24374844116c6008c0ca4013859e09ec115834101ae08c4554897d0702004a167c22b152e0b9413d822b06822abc1a082d713be104c4be80d70462317c3db8323059e192c3b4432397f2126431742cf8682035c1188669088a100a13dc22b152e08ac13d82cf145219f44b480d70b6217ac52e887104620ea47e6881b1d9a1fd4191837714b215bc1ee82391476296c65784fc859f29842d68a5d145219f406b8231202d09ee1158a290cfa21c406b82310e4e206c52c422b84560d1411582cf02230ecc088423da03a26da115c22b01ae08c41c8839301ae08c4348823d096e335a11ec86b01ae1a4413d8f7710de08fc11c8bef1c8214ac11e882f128e04743cd888517a90e4611580d704620e441c9c3811e8d0e4606b840f059e0f5c304840f059e0e4c06b82310cf20f9c3fa85c307221e943cf85b105ca1dcc3db8507075d0f5e11884b707ad0e4e06b8231103e1e8c3eb8eef05ae0e4a207c2cf0b3a19e406b823107ce1fd416b840e859f035c13dc2311e8d08ae06b8231059e0d044bd859504f6167425b822a84f70b3c1a0897b0b2a166c13d822a8b372024393897a8b2b0d0406b823112fe0fac75f82d708250b3e06b823112ce0b3c2ca859d12de12de33c83e70a3e1fd21dcc0f51af10b3e402896701ae08c4167872704f625ba167c68512d5035e00c803d01ae0b3c57a42eb9a1a0de44b842cf80320b3c1a280d705d60b3c334897114f2127428f8b6485d70bac06b803d03e224da1bec2ed08450bae16780d7068a25c4534837d09ed0b3e00c82ce84a3094485642cf807a035c4ce8d0d059e19a449b86d30ad607c45848ef320990b3e00c803d01ae267468684f715f9095e22585270cc619840a982eb2145035e01e83b901ae095c0bb8d1884af0ee40bb803d0b36035a088c37d059d035e08880d704ae))) (q (q (ReplayFast.packedGroup 6 0xd1a1afc3b91b690d3634484ac854f08cc093418b8d22062c12a906f0166095428b804f0092062c153809502121ca426e869105ff049c1198e28812b0b140a7868f122a05b40328203012a39ec84a42a78a2e0856347814f073e443410a857b0afa032212ac0490166013c394859e8317013c12d41278cd63f82024c0b31e1202cc10581270a2e1a3c0a782c5073e11f40b6821500ca357c08c88eb0742009c0249094824f02cc39a804f1dde1f4439483d5116227bc7e28be5147902ce00c80b3009e096c33582551d320bfc0a980c70f860a9c3d181270a3a062c52542a7854e0f52063c527018d0a9e1a2851d054d098e027826284ab0bfc0a7852702a6017c1068d3921d615e40648255060743a489d8f9485ff013c12d826389ce049e1ea8de915b902ce027814f058a02cc74c80d7046209144cd8517181102ce027814f0166149c0a9805f041a34e4875856b0af2032412a90e922760e1456d8f568167049c027825b09ce013c33c83d513f22b6c56e913b101a09640599066824f013c1a28263024d0b16181825084c7053c293805f02a6083469c90eb0ad615e40648255211244ec1ff8adb0589049e1a2804f04b60bfc1bd804f024e096e13183591e660c0c12d90ac84c71cd44dc868f03e2035c6a0826285d318440dd40b38d261f443cf80b3103e2f742848d611615062e284909913ed059e2f3898c828f157410681291d5e351a04ec8e30d7d013e00c82d7009d025634784cb212a13440134083829e42b432d87c1214644642048bb8809f020c3468259028e013c4d290e9227642b486b82c9012a02dc1d6409592720aca041c2db0106053c293805f012a08344678d3921d615e40648255211243a48ae87552032214c3014095810613ec04e81670cf6062c78087d10f3e02520c5c4ef1cc1059e4cf85090a3a402204ec66b07d22eec28490c107aa184c20e88c6812b307c4cf8efe81070b6c0c58735009e0a4404e8443012a139c3fc8c07170e059c0418b7885ab195c3fc409d83161cd427386790d261f443cf834d0cd63bc4458831101390ace85682e904e9062e0c5801d0016006c00f84b110de2fec7bc812684730fa45f8418b829e1a3c16c818b047244ec19c821b0565062e0c582d90d1e08e4180913b067209540648b8d047508e616a823909cd062e11c80d70462139c33c818a847308e41acc5630ec108e606b82391282155c131c6d31ef2124c29184b51af60784874826313750d362e1881f069a10943e28e0c869b3cb4530404f85b60b5c34885ed009e054e12c8527029e43a489d8e7b02a6419446c404f85ae013a1a3c215068e1442189c39f029e148c7bc86d3096a085420685571151013e16d814f00320c4c273804f0d2217b412c8fc71f92195c3fc82d4868f10340644313809e183c2b18fbd1ef21b4c3b083ef07e2175c6bb85e71882219a027c2db029e0d1c1f983130d1e1a442f682591f8e3f24874814722ba195c18182cb04de09cc0278f95227e02dc26643478e6a0c4e13780d685d3019443342d590de0f520c5c6930fa21e7c0c542c1875a1ae2155c87f0a3621d2153ca6d14d6292c309834d076a09fe3158ecf19e50276536809d14d5062e40f899f13350366006818b0232036213dc3f9009642aa048c5670122363a045c6071d6e17ec202808b054d05160a285fa84cb10d401341e38c0e029a0b3c16502ce24220c9c23f0cbe064a0b0c6070ace11fc11f41378006019a016c02d0d25019e16b80051e12001439a82e502c2001403384e105a20b8c48b8eef07aa1f443eb8777026e1b14296862f0946112209bc31304fd019e03380e98e6a0012033c0671e120012033c0050416019a04eceef0fae1b143d487d10f3e19e42d68c1f2092184c20885ca80cf00142b3809d026e03a41df872300ce012c4c54137800a159c12781e304ca138409b80cb032509960c48119038104de00284e103c6093c04e83dd0ace0aac0e0818902c204dc13286110cf23bbc3fa87d10fae09ec18a87770d8a18ac22e42ab82c2078c002824f0232032c132861102123bbc13dc7d10fae1ddc13f86c50c560e2a0f1c005049e027403383f8813b0b9400285670c0e11b4127809d04f634f40e0808b0312061406581e304ca061c752427b813a001412785670c0e11b408c80cb04ca184413d8013086a2e6c5b6427b870a058478741878c0e10c42458b6c813b001404e83bf0ace262c47d409d877e001412785670c0e11b40b080050232032c7ad8f13013a061c0848eef0fa21f5c3bb827f0d8a0e2c5da827a84ff1ddc1a0873313c509966ac893f051a009a0f1cbad03c5093e09290aa847f10dc7fb41e38c0e24fc2fd828b04c9064e2b3843719920f8c0c68ac5074d061e3038437199206045d68e968303159c21b81870a9d03a63038ed711f203a41ce8181016a0b520c0c39d11f2181c43b88c1049d03a62b387570cae0da417481850c0e3b5c47c88c1049e0b5204ec1ed07620b04164893e805b1f5c3628fd6801306342ad86e11b260022009c4391115001600c809d000a1a44711801319ae15bc01683410686259c2e7851f1dde35b43f687d10c220e1462f90cd139100b6002809d1c461a440098cd70ade00b428f8d6d0fda18441c290cd01d100b64378fcc8027001404e8e2300261a4433581810a2e00b41a0834312ce) (ReplayFast.packedGroup 6 0x25405b801900920f0c448892f0626243c1f48294812b02540418153017202dc00f801b001600742588527029e2fec16090a2812b3b840418049012a027e00f801b001600745fd8f79052e243a04ac259017202dc89d83ad21d1020e00c8049012a0434041809f05ae086482182fe813f020c04a810d0032012483b82db012a020c0868019009237e410680ad049a027c12381f1029e149c69c816d077243ac0848fe90ad6308a056c083012a043400c8049015a0b5c1d582fe8107025404f8083051f056410ac0190a4e0774299415984b2052c346814f0a4e0e7c1be40838106056418080950d1e053c293844b03520ce402f83051a7215dc106828f0dd105660568095021a027c00c804902b22d0c1818a6e8107085416d8215015a020c0248095021a00640acc3e90cd6376c1a38a8681070254086809f00922c0c5a18b4515ce0e3433f861321be20543f984990a4e1e8416582d90df2056404143478cd63afc3f283150f321de47ec42158092027c04a821502a604340638115021a00641af4303941e09fe2d683b4842b025408680190092085452b8a89148e0e340a98a870c2609fa10ac049012a043404f8019015a08545818b43168a283c573838d220902b60a98095813e02b404a8ee100921ca400c830305ca0d1a0ecc1d9148e0e044c9434780320d1c1b98a7f023e2a221a3caef023e2ba2181ca6f06e62b9a17fc2ff13b20dd452342ff86fe0dcc4f94095815a0b9404a429787d219ac6ed90090a322d5a10ac3e906bd025602480ad013e0064770829705fe402428b906f042a025408483a904660b5c71442ff96862d141d08b3c852f02b40248ee1073e053c347809f04b239ec0a583470a2e402414b424f8416093a159c3f3096604541eb8d4f0e423d7c2c842978cd60d245a2416787d20bfa056c049003202b434b816705b641da0b3c167052e0fa4730429782ce0fa402480ad0d2e095400c8b57052a2a1a12ec519020109560a782590bce235c4d28fc921d2457403282b304ba35a20b3c09f009202b434b8b3d04aa045416d8697052e00645378a0f02ce08cc5a18303103e19fc36342558092027c05682db04a90a5e1c2829722150c0e2b5856f163a2cd212ac6970032283c12a81678d1a09640b340ad813e0124056830300323b841dcc3e9048d0c0e7708302876b08cc3b443af89460e621d3c6130f750e86251866b0733184c4634303815a027c024830307d219ac1a4c71f16790c0e1f48b44815b3b8405642ff8cd61f943bc87c30f4616f43248c3e85c33d4460f40c3829e02fc7e083b5214502fe2db8584815b027c00c8049015a07c4123811f14fe0de458640ad813e006402482e1017e02b40618e6116ad030e28c80c2815b012459e80ad168502fe17080bf013e012417f866b0f861e8c673851711b10bfe12c80190cd62c0c5378b3d0946411c50790ad11b20b5428b883113590a5628c829485c301245ac809f168a146400c8a89052b19ac39083150201093658a8379150d091e581837914dd07c658b83791511047e25188c5115502fe77084b3013e0fcc00c8049022a0f5c0c58259017e44ec522811f03e241c41bc906e83e31c6445540bf813e012408a83f309660f5c0c580bf1d7d062e2f68e56817f012404f811507e612cc1eb866b0fbe3d7405f8291064a171412c88d91c02145c10e814f21d244ec1268d4f070a1c4c38b870b1d8e1d1478f900706921c847ba8ae6818719ac3e187e50f461de460f8b431c5a2a1a05fc049013e030c00c88d903e2091c05f80190316006402782690d3507c646c82c5029e43a4856913b0cb645743e091091daa428c41e82948187027c0618259048e145c00c81f1017f151c29080bf07d20f9c3f18a5883e3062c3358ddb0f8640243d18a6b19762832061c0c30605027e04f82e103e2027a170c52b058a372a04fc2ff05ca0bfc16b83a1013e0ebc1ac409f8e6a0e84096809f05fe0b84024832507660d2c3a286cf075e006425983d70bda33bc0278dd709ba326c1cc81571abd0e8617f80f1074209640a584b485ff0bfc16d82ff074e0aac1dc43d79cd6404c5ac43c1885a02a21dcc609128e3de436983b58eaa05121d8c19702d10bfe17f82ab06b10ebe1628f79081624d217fc2e105fd0ea633587c30f46207c0938a8685ff1cd402480191d320aac027c35f05fe013a1d3c2ab07430b1426385230542132c25442ff8cd61f0c3d1835f103e0bfc1f38a0687170f741afc66b04aa376c51042ff846616ec4798a648557148c46c42638b7a190c7ac42558cd63fcc6ed8a86831727e44ff8bdd015b128c3dc404f87ce2cba024c0ad009e0124005801904aa13e400d818b027212120c5c00b003a006412284f901ae157c0c585171f0632b41ac845b1021062e005801d0032091427c80d70e92002c00e8019048a13e406b88030ad6053c1ac88471a6d02b612a804f0092002c00e8019048a02ec056807900e6007c0c582630556035c1fc846705ca12ea155c019055601d47a9882b0d221c5408482fe84c70124027801900ea09547a9882b07a90956027804900320954005801d048a233c06b873d1f49095600c826303170124059c2af016e12d2024c0b30006013c05980490316096c10c82550a2e038c2af80d704da0d7a071c2190b463e0c0a7839f1376038c6af437d9cf6)) (q (ReplayFast.packedGroup 6 0x2b4456785ad0cfe04345f2852503f61e4425f83dd09b63ad2045c62701862614066817f086e181c45f90cb015e194c2ba8573069a022a0d4c0a7157903360668ac9159e06a46e48abc8353189c06181e31309030e5698acf086e0674267821519621b940d4856b07ba075c60f8277046e2b442d88bbd0d16030c144828d06ca064482789eb04a619d40868abd16d228dc4db88e0818732c40ba88bf152a072406183c7001a234451b42158cd622fc3d187990f863a741bb89eb07262a520ebc405159e16c456882e11b8d06a665886e503ce15ac21b8607117e10bc76987bf0932037406490911e462b420c5c6e90cc22f520c0c64b08f218c20bfc55b0c0e10dc11f83e3158a195432f8593011505661f385371016170a0a9c65706d9053e33783810f85052e26c8ee8821b08cc00c8a3681ff0dfc2f540af830202ba066c6110c26431456840c7898e33447448b5502120f7400c8a7f019a26f41c080c7046203fc4268736819b131c23a40c780b224bc2b184c71b36031c013801914fe33440848b55033a0e0406687a70e76043450c814b1592219c128414b80320c9416b8cd6821b08cc07fc00b06320bbc56440cd898e006453f8e8907ba2d540668cbb14310336063892f0c1e158c2638d9b1d12032c0bf810d0185031e08e8cd0817f01bc21440b38046020a04ec0ff05760c3a043c53d019a2ec4389405789161892024c7bd0bc900f624b8fac8017015c005809d0006002e00580571dc2012444188e5068a24f2005c057010e0b5c27c87ff016609641e1800b003a0124234893d048a00f42af90e910520e142b58f54810f02cc1e1805700ea3d4c05b80491106232c49e892106e60c4c33c8086816702cc16b805709f23b84005801d009224f4122803d06b20852059c05700ea3d4c024888311960dcc02b80491dc224f449089330cf602cc043cd61120d015e00c805680bf08941e0405780ae0b6c043805700be0b5c0858049162611a46898a8502a60de405f4087810e017c08580491a8a149c0a982c519ee091c06386130a3a383c65f8d6c817f0e9c5ad4087817e017e043814f00be012434884b302961cd41f981591a8a2bd4063821707ca13dc0c5900b14a1052e02f804902b2338412a8fcc810f0b14799805f0d22015c02480ef010e0b5c6a28ce1094601246708567029e1e4c16a856b0ade3e5c48081a8810f0b14799805f0d22012407780870092017c1628f330d2203bc394854107a9017e0ac805f1dc201245428b1306f2053c6898b55165a1284234805705220c9425982570296136428c8bc307e6353c390887903ae348a12bc049150a2c4c1bc8b2d08d207cc12b8fdf018d095e369856b0b1d017e0ac8ee10092017c02b8b55150a2c4c1bc814f08d2344c16a8f97075e2d6a02fc04902b23b841628f3308d2344c5aa80ef0946017a12acd0d05d626720acc2d700ad04361c9831c81cf04347218a46818f0acc5a040879a7e34341ea405f937e2d94589405780ae021c0a9804915b2021c02f804906fa33dc28e8f16817f3c241628159048e14ca02fc08700ae012456c810b08d22a14085804908962d34162824716821304293814f00be054c12a80c7165a04543e490850efa139430280bf0212039c12b84e300ca200212ac0490216054c5ad8b13052a2d72123c55d1281021e02b8087051d038e2e386ae810f157429580e280af021c1cf8056810f015c024808715b23ce41be41a9960a0d1453940c38ab210dc71a408785ca015c0618049143a2a0c33c837f04b6358459f40579dc201245aa8ee100922a141558ee10092287c1bf80c316ba19bc1238b410742012412a8ecb099e015c18081a9070a021c5968fdf1eb242744df40578c0a012412a8ecb153e015c85486f2848f19cc2ab824685573b840248a850cde0e84770907700922d341af80ef096a1a3c15583391d962a7c761435f9dc201240618b5d20ee01245898ef10f220d7c12a8eca8743030c770804907330b945ae4247848e1d82061c0c307320e7e770804914f2284c1bf825b0bd10e660618ee100922d521bec04904b60ace7a58afc829726fc39a8b408187030c0a5851f00922b641ea414b81863b8483b84a308d21c72061c4a31dc201240618a850a3e2e4454083ab13e20f52061cee108d20ecc02480c3075609644f8814b029e0c4c73d8049064a03bc25186271f9a1f2477b834b16821e5c2b5856f0e7e2d3437586e50565030e313804906fa145c0778761098e1a94061437d89460df41bf8fcd07322d6a1beca1b1722287a1b8c58b0f9a371a1afcec3076e1852108c48d04210d2612289b720050d1e1f481fa860b19ac3ef43039686043c4e042c19a1e40ea14bca0f021e258214ac379074d093636f8649118504063358100848f131c2da8940833f19ac1f4810082730c041cb86e90746023c16c852e821b0dc41b98a56811f16dc0c480cb1272023c65040b982f23dd2056c607016a10c42528d42813f16c4205843507de0f6a04ac05910e60fc409984f48107409c1fb84f0809300640418095096220ac16b80950032020c0248ee111e20de44484095810601e4039801b0016007403a8019009202547a9809f021a13e416b821911222354413885b048a067c17881090272382455183191006246c32487310ad605e4845409f9dc2020c024809f0106) (q (ReplayFast.packedGroup 6 0x390200bc985021e2af200ac00b126d000617282e3041613840f1801504e609a41df8073000203d40b98ee1024a239c2f6400185c6082c1df807305ca0b440bd84e103c60054139826904de000427f80171b7e370c6268da51b3a349c06982b5065a0c9a00bc01504e6082c16b83bf09fe05a409482e505a20b8c0bd84e103c601cc3648001027e09a4137819d002e10646958dcf1b4236a419683f3005e17242218567010e34446624017802a09cc10583bf03da13fc0b4812909c22a6c23882e505a20b8c0bd81e300e6000409f81d704d209bc62a8c4f188e31241f983c5043a311422187130ece10aa00ac2e505a20b8c105817b000213840f180151b823734640841718a63744133826d02be059400b8dab1b4634b468282491b650056171820b00e60efa000c2e505a200041398267002a007c24b82090d16385200fc2d105ca0b8c105817b000209cc00a82d7003e073c015803b09be0fca015c00104e60b9416882e3041605ec00f802b0ace30047e1402b85ca00540188417005500c6028891c80570b9416882e3041605ec1398267002a00c4136802b0ace073c0ee869d05ae0064603800b0d4e06fc231832d1a7a055c6b340319c0e384c20b8e16805737c46f784171bcd007e1058001077e005e16882e505c6082c0bd806504e6005400b826d05ae075c00f8267005600c401a81650ace057c03183630c0e1a9c5fb8b9317fa2e845e38bd717be302c1e285c901d600dc1104063818a0b8c16888891e1500d610582d105ae01941398015003e0b94171817b005606241df800b1eb500c60b2820b020600ec35283bf006206241164031a1c60d8c2ff402b841605fc015816517c100ae105816d039e046409488651d820fcc1e785670386118c2408510803f0b4417282e3041605ec0328273002a04c400bc20b00ea007c05b80bb06a21c5410783f502ca073a000c001002b13840f1400198b20b9416882e3041605ec270883d000213fc39a87b1172a1b2448e83f2800331640f684e1153611c4171883d05ca0b44105817b03ae067416b83b302d2018c0e680151ca60004017802b00623e441968017006a01fc10a82611c0d01fe13782691ba901463648bf6806b338c5fa8e4b037a344200bc419002e09841378e12802f106410b82691bb100561d9820b03ae0b9416882e302f6316400584e1107a07b454d847102d2018c09481250232005464e8c87191e01c400b8c5b006a319c134894310ca134c2d98ec0806b073410e82b50b921f5481a80cf03d6310a00bc26f193500561d9820b03ae0b9416882e302f63164270883d03da2a6c238816900c607340ce8f1d0e0e3cec00a8143002e09841348c5c802f315c1378c68802b0ecc0ce820b03ae0b9416882e302f6316400584e1107a07b454d847102d2018c0e68f1d0e0603540948051002a32346428235056a0ac46318c6b04d239b44a18bbf07e500561d9819d0416075c17282d105c605ec62c84e1107a07b454d847102d2018c0e68f1d0e0a1b543838f3b0e0603540b8851702520494084805105ae005401a8017010100d600080351e423064196807e802b0b94068841105ae0b8c04d81bd014601c436d86a708c620dc6418269056a0052068c6c916f1028e5b98fb518f502062b5820b033a0b940e185610ab6028c040849f093a111c2cb40a3981e3064816807f84d2304200bc19d1e3a1c0c06a81b5002e305460c8c1b04d208d415a8c10802f3c7438286d501aa020403f8443088e005c1498fbb126231b2031c19d00c630e46198c35186201c406a8c3704de09a46138c29043a0ad462285c90faa1c4c38b81d50daa1c240da80a3181a12746b84063833a034411b8419044600bc6ae8f9900c61b2c0e5849d0daa348404081b5195108de6b28d531ac609bc1348d351a76357410e87111889088e20c8d3104de355a10bcf99005e37ba10acf1d0e0e1b346ae8de682f712240bd832f0ad905ee0f6883509f205ea039c83d00e609f2104c75f18b107ae0da8c1683c7082c249813083af082c03c848f026304c454d41c58016097a0dfcac3094606a65698067159905fe0ab8fcb02ae06fa0bdc0750176083c25c415d852e27620aac2c11a1e25da091c37f1e51033630986811cea1e34679832902a902be65289ea812301cc03c846a808b002c002403f84de00fc2b080af041a011201fcbab0516024400c8cab04462ea437886f5007e1594172801904c244ec066411382f6044c32040c38842044c09140778016249a01fc22300321bc45d486f5015e00fc008828b012201dc02281c503b6030c0ae8619041105761118931015e00fc00c89b70c0a32ac172826102ba17ec751894282bb197c19b8349019b329c7208c7921b2335a061c019136e18146cf87ef113a07ac2fd84870cbe1964091815d0a29024603b8567012212bc0c281c5015d02463058091015f088c00c8244811b21dc1b4408b917e10dc0458ad31ee62b440578985011a27ac1c180c3159e16b408680cd03f62af41ee84c90675030e0618abd159e03360578985011a27ac1c1808b15a610dc7b98ad10b5a04341a340c3815e261404689eb0706022c56984371ee62b4472383dd159e16b408681fa811b022c56988bf011902be0458ad30c0e22fc66c8a37011a27ac0d483551592058454a837305e210dc0458ad31ee6) (ReplayFast.packedGroup 6 0xc1c77e41c78a3a07320cccaeb0466291a095c1c3120a071a035c00b15fa006400f806b07862bfa035c12b1602006400f8a4b1fba2a642d686131a92177c188823315e2066403589f682572bf409580ab19562c0a095c08d02562c0a046c0190119073628f80f4838319cc1128237175213c20ccc38901e901a603486b68323459c02741638aaa058a0c3c9bf16aa1934575418381ea01cc573417b8d5a0e1430890cc82ef0de44cc416f86822afa0b6c4a30b21054e1ce81850382070c4918bdb06d504ee2d88bca81bf19b434f40b78006017a038ca6512ee01f44ec4069801602dc0388069068a006443040b780d20d0c038408d8d22007a044c6070862061c2fd407180e2000c0058069026e22bc1a0888080e301c400c886880e301a40058341113101be335869e80d33b8409d8ee1016e01a4770833f11dd00e601c8bd480db002c7364069811a042c034406b8abe204a034c0b7061a02240a9885900de01a4412808d00da01c403586a713da157448c890d04f21e0422f406f80d601bc33a86a10ce6223c486893b01be1cb414d415380d22094046806b00de14a4304890d01be1d3c0b688d3043a0a240b789ed0cea054c5c0888f03222dac0878b8a82df23f4412806d00e201ac48c82790f161c0422f888f045609c42d5823112760fac7c6416d80d22094046806d00d601bc1a7837704520d7444782f70cea22f44f681771dce06647c2829f1965037e0348825011a01b4038806b0dfe1e2422f8279111e3b6448c4069811a158410980690a4e3a02046cee1011a02de00c888e811b01c4036808d016e3b8448c816d121a09e43c487f702de037c4698729117a1a04356861122960e14866885900da0dfc5e240df80e201b40468ee1123205b448682790f161d4411480de82df023405b8ee10ade24620b6c08d016e3b84495888f0cde246403680710b5e3b7c39a882507021f7a05bcee1125902367708003016e20940b68089031a156c034806d00e201ac3538f270cae2ebc5be848f01b602320b6c93b0006223c469822906e63d74182413b801622f205bc0b701bf000c44740b78cde0e0406f88590d3e1cbc05b40df870219bc09d890d0fd2037a09dc06d00d61d3206fc92d00e201ac2f18949054a23f4036806f06460f1c46940b780d601bc14d893a80a30bec02840ab801604dc00c86910cf202ac00f81cd0a3636ba055c00b01d101de055805f8e6a002c06f812f04a611a409f816d03ae03e43e48773093a0f9c226842701be1cd4263805f055e155c6978ac5030626a202fc0df025e05b407c813f00161cd4129811d025a148c77a80b700be01da05bcbd50cc208ea02fc68b0e6a002c263867302f613b4352805f061628d405b813b212905b606f812f027e11a4005873504a604b43398cad1afe40341e8860d02063bc43db840700ee1a2c5ea820082b70f2c1fe40df91ba1cd400584c70a4603c41508be70036407435280df02e605b4020814d010622141e883cb02b63d942fd415b8a16387c32e831f04a604fc03b8ef501f3005407c8a8481bf0a8429188dd0e6a131c0b7804101be056c041821b07960784289416f91ba1cd440b8e73054236c42918b9702dd094e6fc800504a909465678b55169a01cc575424f804e215c89a424980f20992123c37f04fd091625685a08037006c6ca423f8aca163c77b81ef0a2e071c64a807b1ffd08de026835a846b013c005813700ed08b64f3813713d506560058ace8037008400d8dcb1f7d02ce2278dd301660652111c20320e508862b79082843f0e5483a40bf80163f6a02ac055017d027e263809e812b159404a40ad8abe02b210ec529043d085e0058a9681f3002c75640d181f2034208cc119151108560058c78841f002c87242098ce6143a01cc5b1007106061c6818083d709bc65041e38d8a1dc43d188f307ce16ac28341d78016335a0eac1d51dc229fa0eac69114f20736005813719ad06fe3378ff4837b006408141b580162a3c00c8a3f1dc20d045744193893e360c1f3889f08a905fe73e800b1529043608689ea82f735cc1fe41718aba39720a1c017146d04fe0058ca6821b0434567408b81162b0209acbad1165025e06e809682630e3409a41199506019e03386910207002c48f40f58206046457d83c301ea2cda081cb3d00162ad41a081028233002c55a833f02070064533409d8ab6027207acb3901ea0b5c50440f58cd60064533837f04661aea075c5690b1239a206aca8906e62bba04bc46117da1c6a006c00d06121ba404b40d38a623a4a068c31b1af1028e5c986a680cf002c033409d831a1312043c00b0032390203fcd091511013e027800b0032249a027c2d7009d01ce34083951d85013e03f89c114420e0c0398003009e2d6a039c07300fe27045ad801914420e0c1c58fbc80e701cc5ad807f0606002c56882ef061a2d0c33689c114420e0c863840280ff3c2403f8b5a810315bc6db85011e5101fe39a8b431442000c543837f0cde01fc5ab90c71aea097203fc00314422a1c1bf866f16ae002c56889450d0201fc3ef8aed1cea064c5a7914b0ade0e1479486111ab2093c009407f8d020e547618f59169e15ac21b90fa80e7000c543406387d2450a028c4b7072e0b244104037807e3ff201ac66f1f4d00c64088bac805f0b1c7368cea80570bec04e401f8016))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac5f783550d22006409f4067802a0024018802d00d614746c8402d81d2005600480190029002609b80090006019a004c06d026e00b4004851f06aa32da033c2d700ce160a036c067026e028400182d7001201b428e8f8a8143001c01680a1043237942b18d551959028601681370062000c0048691050232dc1a08f890351019e39a80a11dde1f4400482d70d861a441bf8341045900b616b8009026e019c39a82e501423c2433c83d506fe2814509802d1439028628b81dd038d019e00182d7001204dc06b823d00ce01b428e8341195a2ada036c1370b05019e001813705ae396c1ea81370012147c65b4061800e1fe2004c2d7026e000c518867d05ca2a0c03086930fb21e5c3eb86c50fa219a403381d509462e443148a810c2200247c380308013274c09e89711106431452f81b3119215ac0f78ef1001227c2033c00700060b9409b8a310cfa2a0c03086930fae1b1403385611f86361452f4067800604dc4e98a310cfa018434987d30cd23a744b840619106147c28e81d50e4e29a2024c60f059e15241e491290c4900c67708031001601240308137157d018600c800b026e3622018c01900620b5c10a4031803229dc5a68a1106fe00c42e68b2080b3001c82e40578c22184c0c84031800e2474018400f9b96008400780591f660a141278b630165012e0038c9880633b84018804980320852018c00b006100f60038e7e8063015c0258ee1007a2d34024891b0032360401886090a522d2425187c3118e078c30881d31641015e0258ee1007a2d34024801914ee00c4508823300ae3fcc09383dd0212314202bc01914ee08cc4da8b2107ce01f40fb4049807a3b8400c8a7700922d32029c61322d5012e77082e516a200145a54049936a2cd416b8a1104663712022c3eb1ed203ea01ec03d000a05ba01ec0191dc229dc0028a7280630064018838114e600c41c080451dc229da018c39112da05dc01889b5135e00f41e189b0807b0b7c4d9831102f900c60058981068225b2017c5b900420a3418381cd17963ae200ec0672175001e8be8049000e09cc00e8a9b0096145c111401d84e609a402482d1006245f400e86530ca21954062840d007a00bc6158b608097014c1c2804922fa0b8c06682d70d462a6c43b81ed03ca1e1c02b4007809245f406682e500621a8c33986a100c2071c5bc804b180e15b40b2800701450186029804905ca19c48be80cd0ce60b5c333867500da01845a28a6f141e03d41bf871e80db012416b8671070a45f4066801d05c6002c35186530ca2195c33386750caa2a1450f8acf16aa0dfc3408ec30bb23d645a686110ad61e1c19a85dd03ca10f47d1406187d200c400e867316f22fc41338065134a0fe2018c0530576012400e86570d420b941718061073a2124206804b00621b22030c04922fa014c06682d7077a0e14030800b0d461c8c49281e504461e1c28b8057801619d402b80ab13e23bfc78786a90fd9015e33886730cce19d417f825120122af40c18b3480a7002c024847700920efc101801d00a6103454d4053809219441df801d0ca607f444686ab1fc9012e00e86510d422e7a024c01d0ca6012416d82d30bce0b9c30e80c3019219c433986670cea03e400f82050f8e41dc0eb820f07d21c840cf8fed000e0c5410a849914ae2dd482240498ca61a8402481170092194c350804b0dae0394029404b8ce219cc33a80f90206007c08f81d680930b2c00e86a30ce219cc33a80f90206007c024826f04d20874025811f03ae1f1c293802f0b41012e33886750ce6007c07c801d0ca619442b5803d192226a43e381d6809319c433a8673003e040c07c82cb0d461a84024856b07d232445f881d707e61f1c2bb811b1351012633a8671020619c433a8673003e03e435186a107d2047c5f881d707e61f1c293811b048900be3298651116e012200ec01d0ce217b402b86710cea002c025804f003a194c32886a10caa01b4081861318163a9447482bd1782125401780a11a363ebc6de406d8ce219d416b806d0232091c51140cd8d46149c747406d801619c4309817d0c56043406687b480af012c3388675150a03e416b8a1f06fe00745ae804f0c26199c3dd404b8ce219d4025800b046a3d0a025c653003a1a848948ceb009617dc605806d17ae17243aa8bf68097007432986a12252194432a81451d2e17ec02b84951a36142c0af8140803b194c47c821b003a012c169890b1146071468d404b803a086c02580e10ca21954169890b0226228c7d7421b84e6012a00ec04b04e60b9400e82058ce219d407c87c70155007600e804b040a09b416d8671029a2f1c5eb8ba1065a0432102c6510cae446a0e2c7bd092a1b8a089c5030f7a3aea025c2e50095030e32988f88097012c00e82db0ce219cc33a801f01f209d43ed8dad0471012e061801d0c7e18dc32986a100961d542fd404b8ce2013c32986a10226071402585fa838b2f4c60185c917e9044e5b38b6f0b922dea025c673083e10645f58007079a012c5c740c38c6e194c33886a10cea126c2fd87550186149c05580f88187194432a821b040a142a00ec267003a09a4293800b0572194c33986a104be39b401288650226250c5cd85fc803b0ae413481c505ce19cc00e80250436242c75d84a71f76030a10ec6a11faa3e9210dd17520e508066ee8ec2839b) (ReplayFast.packedGroup 6 0x18247ea809d032e036c67f828900f6152489480c9031e3be46d3836a80f703c403d800f0b62064c0274111813a0444118800f01e20f243088158822308c400786610b620e5c088804e844f0a9c00740f181e2079400c81df044e002c0f34227867e0b5c0ee40f1838e03c42ab81ed0032077c08783810cda002c0f3822703be0bbc1c0825c81e303c400c81de81e3071c186800b027e079c078825f05ae079212fc1ed021e0bbc1c0866f04b31f9476d825c81e3079c177825903ca0e04337869f0e760e04078810904bb0c6412dc233001d0966078804d201a0ff41e88bd4817f0cfc05f425783220e540af4255867e079a129c0630271094617882ef02c1093e0b0833f0405091607382df047903de0ef823303c903a616f805e805f3c6c021400d805e01e40498459004e03a407b800c8483131c2918e1e82df071c0f3864d02dd00160028f9a80bb001402e4063800a018a007c005001d015e0028056811700140454199800a0662038c00500e1050e002814281ab001406a410d800a04320bfc00502fd0576002815c802f001400b40af800a02ba03fc00500fd013e002804e81cf001407340c7800a031a11ec00505fd08ee002829683e300140f84155800a05520ecc00503b108e60028d08846f001415b4151800a054211ac00507ad04560028114845b00145f9422b800a2dfa114c0051c410896002885a8447001483b421d800a37fa10dc0051bf1085e00288fe842b00144484213800a22e2106c005121d0816002834a8407001456f41fd800a2c320fbc005162d07b60028b1e83cf001455841e5800a281a0efc00514c907760028af883a7001459841cd800a2ca20e3c005134d071600289bc838700144e141b9800a25820d7c00514ad06a60028a46833f001451b419b800a29ba0cac005154906460028abc830f00145074183800a288a0bec005143105ee0028a0082ef00145ac4173800a2b220b7c00515c5059600289f282c700145774161800a2a520afc00515cd053600289ea829300145694141800a268a09cc00513b104de0028976826300144c2412b800a26b2094c0051689047e0b18030823b00142e8800e823738a41f482331e81045e180802c8197032c17c40f985b604e2066c55f019903be4888030800b002c00240e98ac611b427940dd8c1e11ac2cd846481b3152c01840c191be00c204bc29900610176070805c80fb190c0fd40638016403a02ec05d001e149c18681dd206200ee031820d037205cc051803a80c7018c85e803080c70774094801f021219ac3f2877900c5017602e80c5041a158429385a90b46079c0e18d93012e019a02ec527041a15842d485a300ce08342b085710256066c06e8461024a026a007c0f91626003c02e807d0016084c172832f0e46077c00440838ad620a203ec083006226fc03e800f15d619bc5d281948107030402ec00f00162b3c02e81870062133c0418559001e2bac1ca807d06e610dc2a58f2f0aa1020e0058acf00ba003c0c3803101062d044df8aeb16aa01f41b98fdf1659020e0078aeb00fa0dcc3378bcc80bb003c575807d06e619bc07c8b1300ba0942007c00f00fb0064542400f801e133c07c8b13127a0c3403e8559171a10dc55c8a9a801f006407c8b13001e3c2400780f91626082c54284690e522b3c34082d70106287a007c031137e03640078b4109822d0454280ef1b19036607c8b13127a149c10c8e8101f22c4c16b8a850aba157c5a0810f08d2287c8118779022a450a041c37f006203e45898b551efe3b0a03ec083137e2a141c08b2d01822d5403e8fdf168101f629185570992020c4df8a85070211a459680f91626113c3ae8d9b0212047406c869f0e020e0403e40d98aae13242a881cd110901f60ba81af00fa0b5c50f40c181f2058c589408381d2017602e8f0905ae156c49e8b5501062bac0c680c1039a082c06c8d93004d044e668805e8107287c0058083159e1a041ca858106ea0d3c10382511eb205d42ad912c81fb023c5ea40b78cde38ea026c5230679003e39a800f0e6a24f4026802f1e6501360268083803211a2026c735137e287c1c180b7159e1a045e780fd009e1a2c39a89bf0a46131c5aa893d009a16c4211830705f63ccc2348b2d093a020c20585db1c3e05346fa857f026a10ec50f8f310291013639a89bf179e2d5449e804f009a0c1c17d8f3308d22a141c080fd96aa2cb424e87350b1e221c1cc8240810724f47998b2d0e6a26fc22084fd1e62287a026c735137e148c263893d005a251c2db8585204e166404180fd165a0f7402686e9093a0c8450f8469112902de25a83a50da5003e5e780310016003c56787f1030e1a040bd8eec801f00c449e873500162b3c0c380b70a46003c1838f32816f1cd44df80b708d2100454240f9876603a600c80f881cb157c0334007800e434a070c00721a1035e00382fc819b001c7e140c3800e31d202ec00700b902ce00388228157001c6b540a3800e2472050c0070ead02360038e8c80db001c2164067800e1a9a016c0070cc900562ac80308013001c8654005803200b40338015001201b408480050d22021c1a283430a3a02346f6803102c204c4512406d81560014106806d12121a44043808d97de085a036c343011a14741a28eef138a2f643e84067802a02ac00280671096005405580670012)) (q (ReplayFast.packedGroup 6 0xe14065c56f1b6e0884783842705d102d6028800b012e006467a8067019605dc0be80f502e60dfc26080dd0d021f7c3d68e750b56082c17183bf070a21dc2ec8cf3016a1844027826b1aa1025e033808d0032066c26081d50ade038408c81df0942002c0cf8681029e0dc40d986dd009e1e3c21385b11cea17ec3088096829f006483741358a32066a070c051001e00640cd8067098201640ef82e5003207540cd82230a323fba06accf51e6a060c08c837f0bb1032e42e880e818b197c33084d70411023e09a81c9041101e6107853880eb05f413f81d480cf0444033405181c20144088800680a3003c335805100ea0a240c586e906d601e433082fb070a0b6c1e482f903e205dc308822080eb028c31380510c120a240c586e9101e0dac33083010a920f2417c863505920afc1e98d4d19f1014616b805100320272028c05101aa3aca028c051013a002c2b7818502ea01d428690cd084e18442d78f7b0f1202dc3fb86ad0cfe1a04027819505ba035a03ac00b030a430c03a808f05f10146005818900ea0bec121805101960e5a05dc25503b902d606280b501760842085c155026e01c40d840ad9296067a03fc3e9001d01be10c810b003201bc03f81a91e12006410a82d702aa33d40058143072a1a04854817080ff02b47848019042a0b5c0ae90cf001d01be00c82151e1220741cd839d070a0b9403f82d70016050c056815519ea1a047ac85d90ad618443098171009e043c3a3806f21ba071a056c2151e12006416b815d041a04ac0cd82e505c601fc0a7877104e6207443b80ad03da127c08a872484e70854784801905ae066c095814f0e56057c13a81a304e509d67848019042a0b5c0aa8cf50d3e1d447b6800b028509ce0ae815504b60a72134c27700ae45aa10ac10911b907fe0f180150586082406c80210559045e347811683e73dcc02741ad82ea00c20b8c05b035e05c42af882882e302740b8807103be016c0d7849902aa21e440180ee82e3016c0d7809d02e206b42af8cfc835b200c03881df027204dc0cd83e502aa08642d385a50a2e03e4699877b0efe1dc43808f7d035a14d466388451b7505c604e8139026e07bc06681df02e2003c0f985a50b4e03e42ae8517033608dc699877b0f461dc47be84271ee6340c02741f3801e0274066807103be055424c83e710f105c604e80cd03be04e409b8119093e22541ee8cad01df077c1f2819a80df157c4b9405b80de02740aa87e50ef2016c00780ef00e2077c0f7817107ce066c43c84990b4a169c37380f880df016c007809d027203bc0ef813702aa01bc3e187710e02455c3f88071035a05d4005819f059a0f9c7be84270a6a03e410a413d82321844309813c835704647138cfb0c2204f602781e3177903be04e805b01de046409e81ef02aa149c2d384990e3904f604e81551de21d6409c83bb00160e3c0cf40ef8096016e04e813902aa04dc0ea81f303fe09a409e87df03561e4476f810901de15bc30a8c2100b6145c20a819a84d304dc0ea809d0272055414181de83ff05d40ff826904e30054137c0f1006109a60ea809d027204dc09e87f10ade099e16680c884cb398402741ff813a04e409b81d503e604f40aa87c30ee21e440ba81df00e207fc24e8eb083ff075407881ff084e0cc212fc46f01910916298857e8063153401842158a9e00c2104c551006107fe2a9803083c710dc018418f831e00c20e4c43f006106862a18030831b15ec01841598afa00c20a9c571006104ee0c68030826b135401841118ab600c207ec557006103e62aa803081e3133c01840dd8cde408a06dc1ff02a5035e41f813481ab12c407c40ab848a035204fc27b07e5023e03a808e813b03f405584690f86027c00782150c12027409b80db0b62078c0ef855901ae0e4c21b81c9118e06a424c916b1da6342c06e819f008e082206dc0ab08d23bc43db87fb009d027604f809d0352182423480ab0fbe3d7406d805704ee03c206dc09f013a06a405584691de21fc406d409f815611a43ef8f5d0c12027c02b8277051206a4078c3570191027e07881d50a5200c40558469001e066c2608ef102b2027a078c031015611a42b78ef10fe2371c02780f10c223ca434080c881e311a445981a900e60322055c07b0155035e3088613218a013a055c2d701cd027e3f880f0812b075404a856b0ade03ba04ac11903aa128c2348f23009e025404f803103aa04640058735033e04dc5d28110813f16c421b83230e6a1a2c0d04095823207542518f23009e16c43038095006210dc09d84c9212232c434580aa812b128c791804f08d2158c3038095118e015c04f868b098e01b412f409589463c8c02785b10c0e08540aa823d0016067c3408ed10c22015c6ac8bbd051a109c04a85170dba12fc26180d684bf085478c419383520dd40b341598c120a2403d805722ae0c143f88edf02b2109c29f81750dd20dac180838520ea067a0accbd50a1a16c41c28cf3009d04460d4856f0512182403d800b00ae067c34086ad0fe2455c007407b80f603f616d811880f701ec16b821a80f70b5c10a811100f6109c07e818a822306bc3f886090512085402b8e2701f2067a03dc21500f600c43c18735033609e46db817503aa1584262407b872601ea04bc6ad0ad615bc04b40f18352036e10f80c98016067a03dc1111942) (ReplayFast.packedGroup 6 0x3c75f821b001e19ac07b8f7110f21e640388cbb00c5008e7e884c71bde008c07e87350a462f9c0268f451cca05740ad83dd079a397c06c820908360f7c64d81570dde00e2020c21b1cc100e6007804f0b5a230c188807b00a9008e01185450a46397c73281cf08360f341fb80411935008e00c8e630e6a011c00880231bde3f44007800b00ea03dc02f80e917f207340b78609007101d602380231bde3f4400783e71cae0f2c03a807985ae017a03ac7350a46399472f841b1936065c6778fd1001e131c0aa8071046606e403c8d1702ae1bbc13240478a46057439a8d7f1bde3f44007800b0d4a011c2cc8e57025e04b41f380f7042e07340548935050a05ba023c7351cca35fc7e884eb1b2a0fdc68b8041008e326c677841b1cbe01e40e2807502d61414075407580ea366429a8e67092607841224079834a068c6e68d9900eb076c68f4067835e053c854805a80cb0154007801d02323d8c0a44055847a00040aa40138cd60d3c11e8607002606bc1c6869f1de21d443f8800b04be06040cf80ad0d020bdc3f381aa802704e41a780cd03aa004c0c9819a807700ec007403f86ae087c13b8056807704643ef8e7519e6013c0b885b1007606a406f875109b2158404e81390886002c0cf8a9d06ae087c784817504ee18440d78603004a109c0914037816605c2016c00f0f861e8c131402981ce0144111402782ea04ec23781a8804b0c9467a87df1eba00040d4846f02ea00941c384bf006215ac0564025833633d43ef8f5d000206a423781751ce209dc3f287790f861dc473a8e2719f6184402785b10c06003c21380fe804302fc0a04009803215942b08111004200240128cf5003e01e40eb40258032159c09f40218032158401481108013000400c80e680030234028800f007600040518021004e019c8468223001200940eb81330cd61f943cc832b0ade04cc2b287c90f2e42dc0ba8d931dba07bc84d8c94804b04cc00782230cd608cc07b81d50ade127411f400980a200048468223004e019c01d808d001e00240128037005a07ec1198096805b19ac0164037804e002484680a30002003c11b83eb01ba0772016c7c90f1200fa013c6a50002009c09d80c501e2082408b80310be20564861836a804f4234000803b014601443028735004d00a62b781d6804f003c11a866b04461f243cb81d7041e3c32010c0a30002014400780210b62423411180272266030c211828d045e08c408a8ebe804f009c352800106de215c014813b011d00a6000908d00a200ec01386a50446028c007866b0fca1f243bc87890e6a04fc0eb801f1842130412580fa804f0144000908d044600ec01085b101460234007866b00ce1f243c4813f014e002404b802507d608cc03e8080804300640108231001e013c2d6800100a2088c3b44021809e028c0008051001e19ac7628223005218141b780670f921e24010802d0012130433f8525004a30841768200804b00ec000800f011a07f401b81d48043008401285b9004d00b601d800f011a00041b781210b6e091c0ea800f00a20004111806722ae1fc43588795029d00a602880011d8a088c027803b0146003c33587c300ea1b14081885f1fae03da009c0030129000601d83b3033a1cd4172820b014600040088029024a01940b4809f046a12cc08a81051b7239541a98c7c800300ec39a82e5016a000426880510b6e1cd405184e104160b9400c86a501b60b8c1df8a9b114e0e141b1836108760a8c01686110cee0352000c03b0e6a028c02884e104160b941d9808d033a041c00985b9051a0e7404483fb00022a6c2388235096604546dc8e551c3a337c0e88293019e07d46f1870304c20154700408989c2004c1fc82e310ee022404d415d898e366c228403b9e12423400780510446149c01d414f833e0e3c0d7414b8c26013a091c2230cd613043e487730efa04fc07fc3eb01f62e0c2294027804e0a346678601092218d2070c33f02f5023602c80510032094a02ccf0900a205f404680e100b212740f240e1811a0144050c17d0946060a046c05101c2028404681e4814301440508735030e05f407f856f07ca3baa07fc73500a238a2070c0a100a205f42b780510e6a028430381e50c0a08b4007818707d605f47148eea81430144033800f0e6a061c30381e507d60444050822d0276002c0a680f1006208242b584270be211341b583170ed5037602883b300c600de0058036807f16ac3218080806f028c119837b067e079c1f5810100ba052a004c037009e00240704037806e04a433f800901b900de02881870032066c1bf8cf500ce002401b80f5009e15bc33f8f59070a00fa070c0370b62025c03380f50ade01440c3866f06fe1f7c73a80e1084e17ec30886ad0d663dec340838502ea31cc0c840e180a2061c337806706fe03d42b78e8b097e19147618117032202d41c7806a806f01440c38ffd001e09dc07f8051006e3b140cd403f80160644340804f01ba00fc09440dd81ea019c2b78051030e184c00c809719ea048a01fc04f00a2061c007824703360c3c0db803f064102d6028800b011a025c00c8cf500ce02d406e8187025207b40c8837f0ade1a0447688cd1d85037605a808d00a2002c04b801919ea019c06e837f045a0534340820b077e0e147148ca281bb019c00587c90fbe1e2473a820b077e))) (q (q (ReplayFast.packedGroup 6 0x1b604e800480d708cc2e08605030101a6022806706f2018c00c8cf5071a017405b87c91eba1df47d8817500be13948a184bf0c8a03e4854803080cf011419f800b02c200340024045801e00640d780450406039c0318cf51de21f7c3f88f5d001608a4815827700ce32240fd4067801e08cc16d817a808b00640d7800d001e0004022800b0329018e03f808680bf043c0104051832201cc07a404d8ad609ba025c0f100623b2406c404980160522017c1770a3204a2015c00f022a0932008c2d7001b0b6c005802f002202f4028800d051200ac0d38f850bc2430c184859d03d22dac1d8402f802201440068289194217848618b6303d209b4068816880230144144850d219a0d9c1b585f309220c240088ea5005e02c468f81a1000d00be65082610c12203c017401185120d9c1838309219a1434248836b0c12203c024804b031e0044049824880230264008863480974334286849101ae3a92024c28906ce0c241b5805f0a1900361448609101e012c33083090c0201341b58049001a017e05880851a3e072442b4049851219840fc85490c12203c65082611d4a0b64017c0490cc20a24304860101ae00bc0c7404d8512012c33081f90a921824300880f21922cac0769019018200346508261009200be0f5854501490036304800d005d012e144839716c6430a006c4350019011e33585d90c8a386a021c007000b000400240398032066a002c0050086012c01c404585de0c340aa866f067e1f940bd822b1db611ea01cc00f001600e418681550036011c05d804d0286064408683eb008a192c0fd404d85de0cfc186815502f608ac03582330089011e1728004808b0fac18c8f4d0e721df40224043800a0b9400d8039061a0554005804302860644337800f021a1f243f2877d1db6046c705404380720c3400d8043067e08aa021c03900c600e41778042800b001401c800b003608e418681550cde1f9476d8064800b002c01c800500c6006c01c830d000a05540208143044d0106337830d02aa1f9476d801b05de0cfc115825c800b001401c830d02aa19bc00d8041037e1f943be8edb008e096c18c864705de06448a1805f009a05cc066811480bf3ca42ec856f070a20740b94047808200141d98039061a05540df877d0036096c33787e51db60c6417782f305ea084c0c8808b040a079c7a0874107da0f840344041800a00e418681550036061c0a682ef0d02011c08f8040808f061c260866f0f921f94743877d1db6450c18c85bb001d001601c830d02aa006c11d801b00de001433787c30d8a011c026c1bf0f12006c3088613009e003c1198ff30ed204543248bbd084e213c0f14047894618b2021c66f061a055412c40419c52047201cc01900820b9401c40418082006c0cd813702aa04e467a87c90f2e011c0ea804d0a32010c2c5404d99ea1f0c36281190b0e15bc316813d009a22540ef404d827a03ba023c01b02aa00e408f806f19ea1f943bc819b2286033407740418072006c67a804100de0334085404182aa075400d8cf50f921e5c08c816d003604d201cc01b19ea06bc02d856b033605545d180238fe2099a00dc01b00820b5c00dc0191fa2006c118800f098e015429181c10d16217c027401b930600e4011849917f23f4400d8023046a12642b180470c1e02447de806d17cd011e4c180390036008c24c8fd1001e2fe411a804301423ef41ee8ff280870754251811880733f4400580390e6a010410d800f0cd63afc461810d0c86019c11980e080833f4403b40398036008c7e883dd195a3ef411a401b9fa2003c26389830a460b9400d83dd07ce3a2409f401b804612644c182e50072006c7e8873504363afc00740399fa20b94291805f0c1e3f54089806d1f79006e7e88735001e006c07b83e70082013c2f38dea80371cd42918fbd07de0f7400d8fd1001e131c2b18d9b044a011c42b8041146a013a011cfd1004600e40018ec500861cd4097815105420f7403a40439f9e271c259403980861cd40118fbd08ae116c14080e51f7a158c5f38c411e6601342b18c411e663f4429180c71f7a0f745f3800b098e251c300828d0071010e011804309660b947e88023008612cc0748055001e19ac0058735027e0f9c038819f0d02019a03acfd1001e2f9c15080fd01a639840f940439fa2003c335800b0086017c02a8075033e1a040a3806680eb3f4402f8cad07ba003c02e80718cd604fc03188950041010e6568db10e4d008e01185631f7a2f9c021860f1faa01b6799804d8c1e3f54143894705521164300404380460a0402140479fa2003c02a8e6101e6013a021c0230ac63d147e88fbd07ba003c02a860701223ccc263866b1cc23afc027801d0d16231c03680568073003c02a866b03fe3bc475f87f1021a452c08680af072a0662011c0231fa21cd401c82a1009a042409786a5008e055402140479fa201e2021c00f0cd61f243b9807107ce11346f180470086109c00e9131037501c607b812703bd010e2f380468073006439a80391fa2015402181d8807300e41ee8fd1004601d40238071048101d67e8873507ba003c6ca901d0cd6002c2b580751d7e230c7308649009e3a2c211842706163dcc021871d003901d66d88159031a2a6a01cc3dd1fa21cd402f803880e3056c5db8be70d4a03f42a281ba808f099400740398436) (ReplayFast.packedGroup 5 0x45a4004817c802b19bc1b987df1eba3bc43f88581069e0064005825700a206447ba80f11f5605d42b580150d4a00c200cc37300490006000801785ae001a00ac00d007e0642000c30d00aa000400a805d001e217c027866f0f861e8c2df85c30c86192c1f481150016057c12b80510069005602e800f0466061c186805502ce05f2006c00d05ca001a006c007001a006408c80ab07020dfc02c81c2801b0034008c011000900360068163025200740e1801702ee19b43ef8edf1e56005477887f10d3e1d44005814901e23eac7b6856b03590076006806102c6060c094866d002e05dc006856700920bdc1ca868100e6081c01a81750051000e0018006802f003400c811900ba006408c81290abe010c0b182f1001e070c00b8153007a0fa4025801d0a2e0cca00bc0070252157c02181630032130404181c302f201bc29d878500163b6c16b8064801b001c16b81290cda074c34f873b000e006408c83e5000a058c007801d020239f4037802e800f009c0de800b002e001c011800d02f601040ca400d8046005c0058195000e050410e866f0d3e1d44304800d040609a41ab4017800e008c10e866f061a021c00f8017001a1a7c19f873b00be05fa00bc01f000e008c10e866f00160cfc00b87e51db600140bf401f8046007c0058036803f008c18680070042008c3378007043a00343e4877d0d3e1d443048087021e0cfc005822902c240ac13b8057003d008e01c80070046006409b4023804600640d74023803219b4003805b0ad633a4011402582ce003a00fc047001d001e0058001004a0c34003801e8053078c30382710412197c0a24007804e0094186802904a201141148007009a19bc031814d0fca3bc43ef87c30eb63b6c3f88edf1eba1cac72681cb00ce110c0458607021a032c019817e80cf01140138025061a00a40038063029a00240f3406384520cfc026c66f03ee06540bd800903ba00b6340802d02961762004cf67001d001e0048006808b093c012c025000200640d4402580320092016c6810fbe17647ae8611005a0d5a01ac60703c616c45de86010c2209dc071402d84ee22d2012c1af033e009c08c802919ea1f7c7ae8e7104ee3bc43f8838703360094056821f0ad6015c01d8607194d00960d780290012009c0ea811919ea01cc0d5802503bd009e00c8cf5008a00b401a809d03aa088c77887df0fe23d740318009000206a4005819f00e60b34013804c80c733d402d856b04cd00d60228379003233d403387df1eba21f43d180350fe20b6c031825300d6003a01bc33f021900b600c801f008a018c00c8cf500d20274111806d03520e3401b856b0059)) (q (ReplayFast.packedGroup 2 0xc3400081550cde1f9476d800700de0024002825103320c62004c0010cde00340038373001600540958131072a00b416b81c7001206e200ac007002a1ecc00a83730cde1f7c7ae80070172047a00ac373000219bc00a800b0fbe3d7477887f1001a03d40e28173072a014c10f8357005a013c3088277039a) (q (ReplayFast.packedGroup 1 0x66c00981df17ca1fc411e8cf5072a3eac2b5803b20de00aa000c0090022001c0da815f00020c340ec8024800f001c16b800b001200540028164802b) (ReplayFast.packedGroup 0 0x1dc2006c0018001019200040068627001e005c00281a90272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31275 : (runProg 6 (evenMask 217) (s31275,get4 s31275 0) p31275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h84 h88 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31275 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z5245,Z788,Z788⟩,⟨(R u36 Z1768 36),(R Z6682 u52 52),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7607,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z269,(R Z4291 u114 114),Z269,Z269⟩,⟨(R Z1048 u53 53),(R Z5403 u114 114),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u7 Z1996 7),(R Z6861 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z428 65),Z4560,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5614,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2223 107),Z7073,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3458⟩,⟨⟨Z623,Z4958,Z623,Z623⟩,⟨(R u62 Z1519 62),Z6054,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,Z7363,Z2454,Z2454⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1833 36),Z6742,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u117 Z2863 117),Z7673,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4330,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u88 Z1105 88),Z5438,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2044,Z6887,Z2044,Z2044⟩,(R u126 Z3204 126)⟩,⟨⟨Z473,(R Z4652 u114 114),Z473,Z473⟩,⟨(R Z1339 u94 94),Z5730,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2269 107),Z7181,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3521⟩,⟨⟨Z654,Z4988,Z654,Z654⟩,⟨Z1585,(R Z6226 u52 52),Z1585,Z1585⟩,⟨(R Z2501 u128 128),Z7406,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z5334 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,Z6773,Z1919,Z1919⟩,⟨(R Z2925 u128 128),(R Z7785 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4370,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5486,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6937,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4702,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u28 Z1398 28),(R Z5777 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2325,Z7258,Z2325,Z2325⟩,Z3582⟩,⟨⟨(R Z701 u94 94),Z5049,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,Z6382,Z1659,Z1659⟩,⟨(R Z2585 u54 54),(R Z7472 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3832⟩⟩,⟨⟨⟨Z141,Z4255,Z141,Z141⟩,⟨(R u88 (R u84 Z997 84) 88),Z5368,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1966,Z6810,Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R Z7828 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4444,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 Z1224 88),Z5532,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2157 u46 46),Z7016,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3386⟩,⟨⟨(R u76 Z583 76),Z4935,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1485,Z5958,Z1485,Z1485⟩,⟨(R u126 Z2390 126),Z7282,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩,⟨⟨(R u71 Z740 71),Z5212,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,Z6570,Z1717,Z1717⟩,⟨Z2663,Z7540,Z2663,Z2663⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),Z5270,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u107 Z1802 107),(R Z6702 u52 52),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7618,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z287,Z4302,Z287,Z287⟩,⟨(R u117 Z1058 117),Z5415,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2012 71),Z6865,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z440,Z4571,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5632 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2235 107),Z7112,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3472⟩,⟨⟨Z631,Z4968,Z631,Z631⟩,⟨Z1555,Z6114,Z1555,Z1555⟩,⟨Z2472,Z7371,Z2472,Z2472⟩,Z3739⟩⟩,⟨⟨⟨Z35,Z4191,Z35,Z35⟩,⟨(R u65 Z849 65),Z5316,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z6751,Z1876,Z1876⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7677,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4342,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),Z5457,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,Z6910,Z2064,Z2064⟩,(R u63 Z3228 63)⟩,⟨⟨(R u76 Z479 76),Z4664,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1346 28),Z5736,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7196,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3530⟩,⟨⟨(R Z674 u46 46),Z5014,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1601 u127 127),Z6257,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2506 u128 128),Z7418,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z5341,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z6780,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7794 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4396,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z5492,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z6953,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4723,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5821,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨Z2339,Z7264,Z2339,Z2339⟩,Z3589⟩,⟨⟨Z705,Z5195,Z705,Z705⟩,⟨Z1680,Z6402,Z1680,Z1680⟩,⟨Z2632,(R Z7477 u52 52),Z2632,Z2632⟩,Z3839⟩⟩,⟨⟨⟨Z194,Z4263,Z194,Z194⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5376 u114 114),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1973,(R Z6816 u52 52),Z1973,Z1973⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7849 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4451,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1228 88),Z5570,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2177,Z7024,Z2177,Z2177⟩,Z3418⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4941,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5982,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2396,Z7293,Z2396,Z2396⟩,Z3665⟩,⟨⟨(R u71 Z748 71),Z5219,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1726 36),(R Z6594 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u84 Z2701 84),Z7552,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z799,Z5290,Z799,Z799⟩,⟨(R u36 Z1819 36),Z6718,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2825,Z7622,Z2825,Z2825⟩⟩,⟨⟨Z291,Z4308,Z291,Z291⟩,⟨Z1076,(R Z5425 u114 114),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6870,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨Z460,Z4624,Z460,Z460⟩,⟨(R u28 Z1299 28),(R Z5640 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u107 Z2239 107),Z7152,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3498⟩,⟨⟨Z644,Z4976,Z644,Z644⟩,⟨Z1564,Z6146,Z1564,Z1564⟩,⟨(R (R Z2480 u46 46) u64 64),Z7384,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4199,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R Z5321 u114 114),Z864,Z864⟩,⟨(R u117 Z1900 117),Z6757,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2905,Z7772,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z320 71),(R Z4348 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5462,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z6919,Z2076,Z2076⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z483,(R Z4675 u114 114),Z483,Z483⟩,⟨Z1358,Z5750,Z1358,Z1358⟩,⟨Z2295,Z7208,Z2295,Z2295⟩,Z3563⟩,⟨⟨(R Z678 u46 46),Z5031,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1605 u127 127),(R Z6286 u52 52),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7457,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4235,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R Z5346 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6788,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7806 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4414,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5501,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6976,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3357⟩,⟨⟨(R u107 Z535 107),Z4923,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1455,Z5835,Z1455,Z1455⟩,⟨(R Z2346 u125 125),Z7272,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3596⟩,⟨⟨(R u7 Z714 7),Z5201,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z6426,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,(R Z7484 u52 52),Z2640,Z2640⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4272,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1012 84),Z5390,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1977,Z6849,Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z402 1),Z4464,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),Z5598,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,Z7046,Z2186,Z2186⟩,Z3428⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4946 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u62 Z1504 62),Z6005,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2428 107),Z7304,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3675⟩,⟨⟨Z772,(R Z5229 u114 114),Z772,Z772⟩,⟨Z1756,(R Z6622 u52 52),Z1756,Z1756⟩,⟨(R u117 Z2755 117),(R Z7562 u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z803 76),Z5296,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1825 36),(R Z6729 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u117 Z2854 117),Z7654,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z295,Z4319,Z295,Z295⟩,⟨(R (R Z1100 u24 24) u54 54),Z5433,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2030,Z6874,Z2030,Z2030⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u76 Z467 76),Z4643,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1313,Z5710,Z1313,Z1313⟩,⟨(R u36 Z2253 36),Z7173,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3505⟩,⟨⟨Z650,Z4983,Z650,Z650⟩,⟨Z1580,Z6198,Z1580,Z1580⟩,⟨Z2489,(R Z7390 u52 52),Z2489,Z2489⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z5327,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1908,Z6763,Z1908,Z1908⟩,⟨(R u88 Z2914 88),Z7778,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u71 Z325 71),Z4361,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5468,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2080,Z6927,Z2080,Z2080⟩,Z3321⟩,⟨⟨Z491,(R Z4686 u114 114),Z491,Z491⟩,⟨(R Z1390 u92 92),Z5769,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7221,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3569⟩,⟨⟨Z689,Z5037,Z689,Z689⟩,⟨(R u28 Z1618 28),Z6334,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7463,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4247,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z5363,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,Z6800,Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z7813 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4430,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u88 (R u84 Z1220 84) 88),(R Z5515 u114 114),(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨Z2136,Z7005,Z2136,Z2136⟩,Z3378⟩,⟨⟨(R u76 Z576 76),Z4929,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1470 u61 61),Z5850,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2382 126),Z7278,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3615⟩,⟨⟨(R u7 Z722 7),Z5206,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z6446,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z7496,Z2658,Z2658⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4284,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z5397 u114 114),Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z421 65),(R Z4531 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5606,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2219 107),Z7059,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3446⟩,⟨⟨Z609,Z4952,Z609,Z609⟩,⟨(R u62 Z1513 62),(R Z6022 u52 52),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u107 Z2434 107),(R Z7330 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3710⟩,⟨⟨(R Z781 u12 12),Z5240,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6654,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u117 Z2764 117),Z7599,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4059,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z790 76),Z5258,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u36 Z1771 36),Z6686,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7612,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z270,(R Z4292 u114 114),Z270,Z270⟩,⟨(R Z1049 u53 53),(R Z5405 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),Z6862,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),Z4562,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2224 107),Z7076,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3469⟩,⟨⟨Z624,Z4959,Z624,Z624⟩,⟨(R u62 Z1520 62),Z6065,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2459,Z7364,Z2459,Z2459⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5310,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1836 36),Z6748,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u117 Z2864 117),Z7674,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4332,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u88 Z1114 88),Z5440,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u36 Z2047 36),Z6892,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3205 126)⟩,⟨⟨Z476,Z4654,Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5732 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7182,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3522⟩,⟨⟨Z657,Z4989,Z657,Z657⟩,⟨Z1590,Z6234,Z1590,Z1590⟩,⟨(R Z2503 u128 128),(R Z7409 u52 52),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4223,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5335,Z907,Z907⟩,⟨Z1924,Z6774,Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z7786,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4372,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5488 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z6940,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3331⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4703,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u28 Z1401 28),Z5781,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2330,Z7259,Z2330,Z2330⟩,Z3583⟩,⟨⟨(R Z702 u94 94),Z5054,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z6386,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7473,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4256,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z999 84),Z5370,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1969,Z6811,Z1969,Z1969⟩,⟨(R u121 Z2963 121),(R Z7835 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4446 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5540,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2159 u46 46),Z7017,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3388⟩,⟨⟨(R u76 Z585 76),Z4937,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1487,Z5962,Z1487,Z1487⟩,⟨(R u126 Z2391 126),(R Z7285 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨(R u71 Z742 71),Z5214,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z6577,Z1720,Z1720⟩,⟨Z2664,Z7541,Z2664,Z2664⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),(R Z5271 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u107 Z1805 107),(R Z6710 u52 52),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2812 126),Z7619,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,Z4303,Z288,Z288⟩,⟨(R u117 Z1064 117),Z5418,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2013 71),(R Z6867 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z447,Z4582,Z447,Z447⟩,⟨Z1282,Z5633,Z1282,Z1282⟩,⟨(R u107 Z2236 107),Z7139,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3489⟩,⟨⟨Z632,Z4969,Z632,Z632⟩,⟨Z1556,Z6122,Z1556,Z1556⟩,⟨(R (R Z2475 u46 46) u64 64),Z7377,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4192,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z5317,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),Z6752,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z7769,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4344,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5458 u114 114),Z1129,Z1129⟩,⟨Z2070,Z6911,Z2070,Z2070⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z480 76),Z4666,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1347 28),(R Z5738 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2281 76),Z7197,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3531⟩,⟨⟨(R Z675 u46 46),(R Z5015 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1602 u127 127),Z6258,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,(R Z7421 u52 52),Z2507,Z2507⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z5342,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z6785,Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7798,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R Z4400 u114 114),Z334,Z334⟩,⟨(R u88 (R u84 Z1209 84) 88),(R Z5494 u114 114),(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R u121 Z2117 121),(R Z6957 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352⟩,⟨⟨(R u76 Z525 76),Z4724,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R Z5825 u114 114),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R Z2342 u125 125),Z7265,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3591⟩,⟨⟨(R u7 Z707 7),Z5197,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z6414,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z7478,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4264,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1006 84),Z5377,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1974,Z6822,Z1974,Z1974⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z389 1),Z4458,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 Z1232 88),(R Z5575 u114 114),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2180,(R Z7025 u52 52),Z2180,Z2180⟩,Z3422⟩,⟨⟨(R u76 Z594 76),Z4942,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5994,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2401,Z7298,Z2401,Z2401⟩,Z3671⟩,⟨⟨(R u71 Z749 71),Z5220,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z6602,Z1729,Z1729⟩,⟨(R u84 Z2710 84),Z7554,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4082,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z800,(R Z5292 u114 114),Z800,Z800⟩,⟨(R u36 Z1820 36),Z6723,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2830 63),(R Z7625 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z292,Z4314,Z292,Z292⟩,⟨Z1082,Z5426,Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6871,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R Z461 u12 12),(R Z4628 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1300 28),(R Z5641 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u107 Z2240 107),Z7158,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3500⟩,⟨⟨Z646,Z4977,Z646,Z646⟩,⟨Z1565,(R Z6162 u52 52),Z1565,Z1565⟩,⟨Z2482,Z7385,Z2482,Z2482⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4200,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z5322,Z882,Z882⟩,⟨Z1902,Z6758,Z1902,Z1902⟩,⟨(R u88 Z2908 88),(R Z7774 u52 52),(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u71 Z321 71),Z4350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5465,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u100 100),Z6920,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z484,(R Z4676 u114 114),Z484,Z484⟩,⟨Z1367,(R Z5762 u114 114),Z1367,Z1367⟩,⟨Z2308,Z7209,Z2308,Z2308⟩,Z3564⟩,⟨⟨Z679,Z5033,Z679,Z679⟩,⟨Z1606,Z6294,Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R Z7459 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4242,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z5347,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6791 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7808,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4415,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5506,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6977,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3372⟩,⟨⟨(R u107 Z538 107),Z4924,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1461,(R Z5840 u114 114),Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z7273,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3609⟩,⟨⟨(R u7 Z716 7),(R Z5202 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6430,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z7486 u52 52),Z2645,Z2645⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4274,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5391 u114 114),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u7 Z1984 7),Z6850,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z405 1),Z4516,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1244 57),Z5600,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2187,Z7047,Z2187,Z2187⟩,Z3441⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4947,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u62 Z1507 62),Z6006,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2429,Z7314,Z2429,Z2429⟩,Z3677⟩,⟨⟨Z774,Z5233,Z774,Z774⟩,⟨(R (R Z1759 u100 100) u114 114),Z6626,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u117 Z2757 117),Z7572,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R Z5298 u114 114),Z808,Z808⟩,⟨(R u36 Z1827 36),Z6730,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u117 Z2855 117),Z7661,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z296,Z4320,Z296,Z296⟩,⟨(R Z1101 u54 54),Z5435,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2032,(R Z6876 u52 52),Z2032,Z2032⟩,(R Z3121 u92 92)⟩,⟨⟨(R u76 Z469 76),Z4644,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1322,Z5712,Z1322,Z1322⟩,⟨Z2254,Z7174,Z2254,Z2254⟩,Z3506⟩,⟨⟨Z651,Z4984,Z651,Z651⟩,⟨Z1581,Z6202,Z1581,Z1581⟩,⟨Z2491,Z7394,Z2491,Z2491⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4212,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),Z5329,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u117 Z1909 117),Z6764,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2916,Z7782,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5470,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2081 u100 100),Z6928,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3322⟩,⟨⟨Z493,(R Z4687 u114 114),Z493,Z493⟩,⟨(R Z1391 u92 92),Z5771,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7222,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3570⟩,⟨⟨Z693,Z5039,Z693,Z693⟩,⟨(R (R Z1630 u24 24) u64 64),Z6338,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2570,Z7465,Z2570,Z2570⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z5365,Z958,Z958⟩,⟨Z1962,Z6801,Z1962,Z1962⟩,⟨(R u121 Z2956 121),(R Z7821 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4432,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 (R u84 Z1221 84) 88),Z5516,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2138,(R Z7007 u52 52),Z2138,Z2138⟩,Z3382⟩,⟨⟨(R u76 Z577 76),Z4930,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1471 u61 61),(R Z5855 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2384 126),Z7279,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3619⟩,⟨⟨(R u71 Z733 71),Z5208,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z6469,Z1706,Z1706⟩,⟨Z2660,Z7506,Z2660,Z2660⟩,Z3866⟩⟩,⟨⟨⟨Z247,Z4286,Z247,Z247⟩,⟨Z1028,Z5398,Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z6857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z422 65),Z4535,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5610,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2220 107),Z7062,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3451⟩,⟨⟨Z611,Z4953,Z611,Z611⟩,⟨(R u62 Z1515 62),Z6026,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2438 107),Z7334,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3712⟩,⟨⟨(R Z784 u12 12),(R Z5241 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1763 u114 114),Z6662,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7601,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z791 76),(R Z5262 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1777,Z6690,Z1777,Z1777⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7613,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z285,Z4294,Z285,Z285⟩,⟨Z1054,(R Z5406 u114 114),Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z6863,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z431 65),Z4564,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5626 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),(R Z7080 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3470⟩,⟨⟨Z628,Z4964,Z628,Z628⟩,⟨Z1553,Z6077,Z1553,Z1553⟩,⟨Z2461,Z7366,Z2461,Z2461⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4115,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z5313,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6749,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2876 u127 127),Z7675,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4338,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 Z1118 88),Z5441,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2058,Z6895,Z2058,Z2058⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z477 76),Z4655,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,Z5733,Z1341,Z1341⟩,⟨(R u107 Z2274 107),Z7193,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3524⟩,⟨⟨Z663,Z5005,Z663,Z663⟩,⟨Z1591,Z6245,Z1591,Z1591⟩,⟨(R Z2504 u128 128),Z7416,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4224,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u114 114),Z5337,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,Z6775,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7787,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4384,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5489,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z6941,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3335⟩,⟨⟨(R Z519 u43 43),Z4704,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u28 Z1407 28),Z5786,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2334,Z7260,Z2334,Z2334⟩,Z3585⟩,⟨⟨(R Z703 u94 94),Z5193,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),Z6390,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7474,Z2613,Z2613⟩,Z3835⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4260,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1000 84),Z5371,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1971,Z6812,Z1971,Z1971⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7844 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4448 u114 114),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5545 u114 114),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2161 u46 46),Z7022,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3412⟩,⟨⟨(R u76 Z587 76),Z4938,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1490,Z5974,Z1490,Z1490⟩,⟨(R u126 Z2393 126),Z7286,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3656⟩,⟨⟨(R u71 Z745 71),Z5215,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1723 36),Z6578,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2665,Z7546,Z2665,Z2665⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),Z5272,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u107 Z1808 107),Z6714,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2813 126),Z7620,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,Z4306,Z289,Z289⟩,⟨(R u117 Z1067 117),Z5421,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2016 71),Z6868,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z458,Z4583,Z458,Z458⟩,⟨Z1288,Z5636,Z1288,Z1288⟩,⟨(R u107 Z2237 107),Z7141,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3491⟩,⟨⟨Z635,Z4972,Z635,Z635⟩,⟨(R u63 Z1557 63),Z6133,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7379,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4195,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z5319,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u53 53),Z6755,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z7770,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4346 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5459,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z6917,Z2071,Z2071⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z481 76),Z4667,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1349 28),(R Z5741 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2284 76),(R Z7200 u52 52),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3533⟩,⟨⟨(R Z676 u46 46),Z5019,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1603 u127 127),Z6269,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z7428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4231 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z5344,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6786,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7799,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4403,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 Z1210 88),(R Z5496 u114 114),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u121 Z2119 121),Z6965,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4921,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R Z5826 u114 114),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R Z2344 u125 125),Z7266,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3593⟩,⟨⟨(R u7 Z710 7),Z5198,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z6418,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R Z7481 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4270,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5379,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1975,Z6823,Z1975,Z1975⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z392 1),Z4462,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5579,Z1235,Z1235⟩,⟨Z2183,Z7026,Z2183,Z2183⟩,Z3425⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4944,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5998,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2403,Z7301,Z2403,Z2403⟩,Z3672⟩,⟨⟨(R u71 Z751 71),Z5222,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1730,Z6610,Z1730,Z1730⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7555 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),Z5293,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1822 36),Z6725,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2848 u53 53),Z7626,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z293,Z4316,Z293,Z293⟩,⟨Z1084,Z5429,Z1084,Z1084⟩,⟨(R u71 Z2022 71),(R Z6872 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3105⟩,⟨⟨(R Z462 u12 12),Z4631,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1302 28),Z5645,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u107 Z2241 107),Z7162,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3501⟩,⟨⟨Z647,Z4980,Z647,Z647⟩,⟨(R u63 Z1566 63),Z6178,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2485,(R Z7386 u52 52),Z2485,Z2485⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),Z5324,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1903 117),Z6759,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2910,Z7776,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z322 71),Z4351,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5466,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),Z6923,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3317⟩,⟨⟨Z485,(R Z4682 u114 114),Z485,Z485⟩,⟨(R Z1388 u92 92),Z5766,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,Z7210,Z2310,Z2310⟩,Z3566⟩,⟨⟨Z683,Z5034,Z683,Z683⟩,⟨(R u28 Z1607 28),Z6326,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u121 Z2548 121),Z7461,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4243,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z5349,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6792,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7809,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4416,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u88 Z1217 88),Z5510,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u121 Z2126 121),Z7001,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R u76 Z573 76),Z4926,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1464,(R Z5841 u114 114),Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z7275,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3610⟩,⟨⟨(R u7 Z719 7),Z5203,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z6434,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7494,Z2646,Z2646⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4276,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5394,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1986 7),Z6851,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z415 65),Z4524,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R Z5602 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2188,Z7053,Z2188,Z2188⟩,Z3443⟩,⟨⟨Z599,Z4949,Z599,Z599⟩,⟨(R u62 Z1509 62),Z6010,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2431,Z7326,Z2431,Z2431⟩,Z3707⟩,⟨⟨(R Z779 u12 12),Z5236,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1760 u100 100),Z6634,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2758 117),Z7597,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4100 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z5300 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1829 36),Z6740,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2857,Z7662,Z2857,Z2857⟩⟩,⟨⟨Z297,Z4326,Z297,Z297⟩,⟨(R (R Z1102 u24 24) u54 54),Z5436,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u36 Z2041 36),Z6877,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u76 Z470 76),(R Z4650 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5714,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 Z2256 36),Z7175,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3517⟩,⟨⟨Z652,(R Z4985 u114 114),Z652,Z652⟩,⟨Z1582,Z6210,Z1582,Z1582⟩,⟨Z2495,Z7404,Z2495,Z2495⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4214,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z5330,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 Z1911 117),Z6767,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u88 Z2920 88),Z7783,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨(R u71 Z327 71),Z4363,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5471,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R Z2082 u100 100),Z6932,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3323⟩,⟨⟨(R Z514 u12 12),(R Z4688 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1392 u92 92),Z5772,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7232,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3575⟩,⟨⟨Z696,Z5040,Z696,Z696⟩,⟨(R u88 Z1640 88),(R Z6342 u52 52),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7468,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4253,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,Z5366,Z961,Z961⟩,⟨Z1963,(R Z6804 u52 52),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7823,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4440,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u88 Z1222 88),Z5518,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2145,Z7010,Z2145,Z2145⟩,Z3384⟩,⟨⟨(R u76 Z579 76),(R Z4931 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1472 u61 61),(R Z5860 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2386 126),Z7280,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620⟩,⟨⟨(R u71 Z736 71),Z5209,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6470,Z1712,Z1712⟩,⟨Z2661,Z7533,Z2661,Z2661⟩,Z3868⟩⟩,⟨⟨⟨Z267,Z4287,Z267,Z267⟩,⟨(R Z1046 u53 53),Z5400,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1993 7),Z6858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),Z4547,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5611 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2221 107),Z7064,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3452⟩,⟨⟨Z620,Z4955,Z620,Z620⟩,⟨(R u62 Z1516 62),Z6038,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2440 107),Z7337,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3713⟩,⟨⟨(R u76 Z785 76),Z5242,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6666 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7605,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4062,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z794,Z5266,Z794,Z794⟩,⟨(R Z1791 u43 43),(R Z6694 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7616 u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z286,Z4295,Z286,Z286⟩,⟨(R u117 Z1056 117),Z5410,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z436,(R Z4568 u114 114),Z436,Z436⟩,⟨(R u121 Z1279 121),Z5630,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2234 107),Z7101,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3471⟩,⟨⟨Z629,Z4966,Z629,Z629⟩,⟨Z1554,(R Z6094 u52 52),Z1554,Z1554⟩,⟨Z2463,(R Z7368 u52 52),Z2463,Z2463⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z5314,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6750,Z1871,Z1871⟩,⟨Z2878,(R Z7676 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),Z4340,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z5454,Z1121,Z1121⟩,⟨Z2059,Z6901,Z2059,Z2059⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z478 76),Z4662,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1343 28),Z5735,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7195,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3527⟩,⟨⟨Z664,Z5010,Z664,Z664⟩,⟨Z1600,Z6246,Z1600,Z1600⟩,⟨(R Z2505 u128 128),Z7417,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4226,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5338,Z917,Z917⟩,⟨Z1928,Z6779,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7789 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4392,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5491,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6943,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3341⟩,⟨⟨(R u76 Z522 76),Z4722,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z5820,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2336,(R Z7263 u52 52),Z2336,Z2336⟩,Z3586⟩,⟨⟨(R Z704 u94 94),Z5194,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1675 1),(R Z6394 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,Z7476,Z2629,Z2629⟩,Z3837⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4262,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5375,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1972,Z6813,Z1972,Z1972⟩,⟨Z2965,(R Z7846 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z369 71),Z4450,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5549,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2162 u46 46),Z7023,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3413⟩,⟨⟨(R u76 Z590 76),Z4939,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5978,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),(R Z7288 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨(R u71 Z746 71),(R Z5216 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1724 36),Z6586,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u84 Z2699 84),(R Z7550 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,Z5275,Z798,Z798⟩,⟨(R Z1814 u100 100),Z6715,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2818 126),(R Z7621 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,Z4307,Z290,Z290⟩,⟨Z1070,Z5424,Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z6869,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z459,Z4584,Z459,Z459⟩,⟨(R u28 Z1291 28),(R Z5638 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u107 Z2238 107),Z7145,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3495⟩,⟨⟨Z641,(R Z4973 u114 114),Z641,Z641⟩,⟨(R u63 Z1560 63),Z6142,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7383,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4196,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z5320,Z859,Z859⟩,⟨Z1899,Z6756,Z1899,Z1899⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z7771,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4347 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5461,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z6918,Z2072,Z2072⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z482 76),Z4668,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1350 28),Z5745,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u76 Z2287 76),Z7201,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3534⟩,⟨⟨(R Z677 u46 46),(R Z5030 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1604 u127 127),Z6270,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2521 57),Z7455,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3789⟩⟩,⟨⟨⟨Z87,(R Z4232 u114 114),Z87,Z87⟩,⟨(R Z942 u20 20),Z5345,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1947 u54 54),Z6787,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7801 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4412,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 Z1212 88),(R Z5497 u114 114),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6974,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3355⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4922,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1447,Z5830,Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z7267,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3595⟩,⟨⟨(R u7 Z713 7),Z5200,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6425,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),Z7482,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4271,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5380,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1976,Z6848,Z1976,Z1976⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u1 Z398 1),Z4463,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5584,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,(R Z7029 u52 52),Z2185,Z2185⟩,Z3427⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4945,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1499 u125 125),Z6002,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u63 Z2404 63),Z7303,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3674⟩,⟨⟨Z758,Z5225,Z758,Z758⟩,⟨Z1743,Z6618,Z1743,Z1743⟩,⟨(R u117 Z2746 117),(R Z7559 u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),Z5295,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1823 36),Z6726,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u117 Z2852 117),(R Z7628 u52 52),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z294,Z4318,Z294,Z294⟩,⟨(R (R Z1098 u24 24) u54 54),Z5432,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u71 Z2023 71),Z6873,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R Z464 u12 12),Z4642,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1305,Z5650,Z1305,Z1305⟩,⟨Z2242,(R Z7165 u52 52),Z2242,Z2242⟩,Z3503⟩,⟨⟨Z649,Z4981,Z649,Z649⟩,⟨Z1574,Z6182,Z1574,Z1574⟩,⟨Z2487,Z7387,Z2487,Z2487⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4203,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z888 u20 20),Z5325,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u117 Z1905 117),(R Z6762 u52 52),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u88 Z2911 88),Z7777,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u71 Z324 71),Z4358,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5467 u114 114),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2079 u100 100),Z6926,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3319⟩,⟨⟨Z486,(R Z4683 u114 114),Z486,Z486⟩,⟨(R Z1389 u92 92),(R Z5768 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2313,Z7218,Z2313,Z2313⟩,Z3568⟩,⟨⟨Z685,(R Z5036 u114 114),Z685,Z685⟩,⟨(R u28 Z1612 28),Z6330,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4246,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z5350,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1951,Z6793,Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R Z7810 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4428,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u88 (R u84 Z1219 84) 88),Z5511,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨(R u121 Z2128 121),Z7003,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R u76 Z574 76),Z4927,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1469 u61 61),Z5845,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2380 126),(R Z7276 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),Z5205,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z6442 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,Z7495,Z2649,Z2649⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4282,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5395,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6852,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3018⟩,⟨⟨(R u65 Z418 65),Z4528,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5603,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2217 107),Z7054,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3445⟩,⟨⟨Z602,Z4950,Z602,Z602⟩,⟨(R u62 Z1510 62),Z6014,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2432 107),Z7328,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3708⟩,⟨⟨(R Z780 u12 12),Z5237,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6646 u52 52),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u117 Z2761 117),Z7598,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4103,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5301 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1831 36),Z6741,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2858,Z7667,Z2858,Z2858⟩⟩,⟨⟨Z298,Z4328,Z298,Z298⟩,⟨(R u88 Z1103 88),(R Z5437 u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u36 Z2042 36),(R Z6879 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z472,(R Z4651 u114 114),Z472,Z472⟩,⟨(R (R Z1337 u92 92) u94 94),Z5715,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u36 Z2259 36),Z7179,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3519⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨Z1584,Z6214,Z1584,Z1584⟩,⟨Z2498,Z7405,Z2498,Z2498⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4215,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z5333,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1914 117),Z6770,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u88 Z2923 88),Z7784,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u71 Z328 71),Z4364,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5482 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,Z3325⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4699,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u28 Z1395 28),(R Z5776 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7257,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3581⟩,⟨⟨(R Z699 u94 94),(R Z5045 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6350,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7469,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4254,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5367 u114 114),Z969,Z969⟩,⟨Z1965,Z6809,Z1965,Z1965⟩,⟨(R u121 Z2961 121),(R Z7825 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4442,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u88 Z1223 88),Z5519,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2151,Z7011,Z2151,Z2151⟩,Z3385⟩,⟨⟨(R u76 Z581 76),Z4934,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1484,Z5954,Z1484,Z1484⟩,⟨(R u126 Z2388 126),(R Z7281 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3627⟩,⟨⟨(R u71 Z739 71),Z5211,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1715 36),(R Z6486 u52 52),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2662,(R Z7537 u52 52),Z2662,Z2662⟩,Z3873⟩⟩,⟨⟨⟨Z268,Z4288,Z268,Z268⟩,⟨(R Z1047 u53 53),Z5401,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1995 7),Z6859,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z427 65),Z4548,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5612,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2222 107),Z7068,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3456⟩,⟨⟨Z621,Z4956,Z621,Z621⟩,⟨(R u62 Z1518 62),Z6042,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2451 u127 127),Z7339,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3715⟩,⟨⟨Z787,Z5244,Z787,Z787⟩,⟨Z1765,Z6674,Z1765,Z1765⟩,⟨(R (R u117 Z2769 117) u125 125),Z7606,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31275 ok31275)
