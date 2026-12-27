import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s42237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 936849888703545382) (lf 57349)) (node (lf 10625756950164884652048) (lf 123155503644712) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177416278150) (lf 1116998268757737524) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712016103) (lf 882806691161735176) (lf 16712016103) (lf 16712016103))) (node (node (lf 79791760605864921497911300) (lf 774704900767711243) (lf 8781650087062056714310) (lf 79791760605864921497911300)) (node (lf 1351139264859291660) (lf 1144034162321113178) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 121510062301387) (lf 1035930175722405946) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114783975) (lf 828755799320117260) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695919) (lf 126452897726516) (lf 1695919) (lf 1695919)) (node (lf 16577405095) (lf 9150593952646429409308) (lf 16577405095) (lf 16577405095)) (node (lf 119860928987282) (lf 9372062992111659581512) (lf 119860928987282) (lf 119860928987282)) (node (lf 3211535) (lf 7453376399873705295892) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 119852807913483) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 900814488306352172) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 909811794976522266) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244351) (lf 828755800259641370) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204357) (lf 3473785) (lf 107764488994884) (lf 1204357)) (node (lf 29139809902627) (lf 10201251892) (lf 29139809902627) (lf 29139809902627)) (node (lf 7047028805) (lf 1144026463994478644) (lf 7047028805) (lf 7047028805)) (node (lf 7449927727) (lf 5534689831825006821388) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 102258474024971) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 1144000075715117084) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 9150485886046581620800) (lf 6376005711) (lf 6376005711)) (node (lf 2105565) (lf 7305766414088694906892) (lf 2105565) (lf 2105565))) (node (node (lf 1204243) (lf 1035930175722176523) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 119852807651368) (lf 16711622809) (lf 16711622809)) (node (lf 6510256201) (lf 9150593979034708475980) (lf 6510256201) (lf 6510256201)) (node (lf 3326231) (lf 101165136347158) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539944263818) (lf 123154631229526) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744817) (lf 864785692227010604) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457250336) (lf 130853695823982) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162439) (lf 7674737332057157451802) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1071965574777389126) (lf 1409359877)) (node (lf 15503515811) (lf 1008911879848591424) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 1035951066443415604) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317522370664) (lf 6272568601973985820684) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112711552835717) (lf 139647037456424) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 837755298235498524) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1144019866924793920) (lf 16040714439) (lf 16040714439)) (node (lf 1153061708849987774) (lf 6051225691885624573972) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1220629) (lf 1008911876090232843) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 981890277923356712) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 1117019159478976596) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326241) (lf 999895884366594070) (lf 3326241) (lf 3326241))) (node (node (lf 103914386137229) (lf 1117012563684425818) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 9371864818334892130348) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 127555160834080) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 109961364430920) (lf 999913478834339920) (lf 13221666949)) (node (lf 11745468587) (lf 1035940074682630220) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 9150485882748046737466) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 1116987274916986924) (lf 647199) (lf 647199)) (node (lf 1532083) (lf 9371846795140289593372) (lf 1532083) (lf 1532083)) (node (lf 123709085556881) (lf 1035937872303784008) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 936830091722489876) (lf 3350935) (lf 3350935))) (node (node (lf 10256777031044682629126) (lf 1035937872303685643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244511) (lf 123151745450024) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853149) (lf 9372063002007264231514) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 8781695096670051434518) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 1144050653250650123) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 9150620983040286703660) (lf 13758931077) (lf 13758931077)) (node (lf 131407143297191) (lf 7305649318299359805448) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 828755800930730020) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548869) (lf 3408241) (lf 7674737338654227218470) (lf 548869)) (node (lf 2885984291) (lf 900814493675225132) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 109956934729780) (lf 4899528773) (lf 4899528773)) (node (lf 136355080093896) (lf 1044936277747367944) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 110511187435657) (lf 85767544340491) (lf 8781695136252470034526) (lf 110511187435657)) (node (lf 103915728511147) (lf 1117019161626607718) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301381) (lf 9150566947541339553850) (lf 121510062301381) (lf 121510062301381)) (node (lf 1693419988264583272) (lf 8191120057635816423436) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214731789) (lf 136347495333899) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 837764092583575592) (lf 12013854871) (lf 12013854871)) (node (lf 6376054855) (lf 1117004865827668044) (lf 6376054855) (lf 6376054855)) (node (lf 3326223) (lf 7674755343157132083220) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 123151745449995) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866543) (lf 981879282806980652) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862815) (lf 11812167712) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375425) (lf 7674611231267590848538) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204359) (lf 3375485) (lf 122058140155998) (lf 1204359)) (node (lf 10773096719422698307588) (lf 136349643374644) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416009) (lf 126450682986548) (lf 5436416009) (lf 5436416009)) (node (lf 13503584176538181550126) (lf 6124985642184786214924) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 42334217707533) (lf 112159246352424) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468971) (lf 774704903586414620) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 8265060184905422045248) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 7674737324360576057356) (lf 2089087) (lf 2089087))) (node (node (lf 3422740499) (lf 1144016568994218042) (lf 3422740499) (lf 3422740499)) (node (lf 34638576115739) (lf 139646432870440) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900407449786155080) (lf 119852807929940) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3277083) (lf 999881586956828694) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 136347495612423) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231151800) (lf 900814489111822380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 936859781019861066) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293511) (lf 8191264180520473935898) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 85772108619804) (lf 1071971072335528016) (lf 2483134469)) (node (lf 57727112241189) (lf 918844285347528776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747592) (lf 1144040757645852724) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 958547) (lf 7453160222693544607756) (lf 958547) (lf 958547))) (node (node (lf 7527046280383705464964) (lf 864785690750451723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 9371783744745506291740) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465225) (lf 9150593972437638709312) (lf 5436465225) (lf 5436465225)) (node (lf 17249067233) (lf 7010456383720266088468) (lf 17249067233) (lf 17249067233))) (node (node (lf 10182836931262867980292) (lf 1116998268757737483) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855787295844155546) (lf 109956934729768) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733373595) (lf 1035947767908483158) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227943) (lf 999900282413105174) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651873428) (lf 1117015860944044039) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 945866985711370435) (lf 1035922479140995116) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 65428391780423) (lf 828744803935240200) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 114361557975072) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 10201235467) (lf 7674737351848366751806) (lf 73735)) (node (lf 102816082649251) (lf 123155503644756) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 958549) (lf 738667307118886924) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 102263909990452) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 9150503880653881835548) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1008916274136924232) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 10671562903) (lf 112155823800331) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705567) (lf 119852807929896) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008927827197264028) (lf 9372063008604333998182) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3391797) (lf 96767358271514) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 900805697582202908) (lf 12819095707) (lf 12819095707)) (node (lf 47834057990211) (lf 102260219002932) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071984270166769830) (lf 7305658325498614562824) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3211615) (lf 936849888569327652) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286731) (lf 3506545) (lf 891809494651682858) (lf 286731)) (node (lf 11476967587) (lf 981879286968041516) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 1117002666804314164) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973564586) (lf 8191237149027105013768) (lf 15973564586) (lf 15973564586))) (node (node (lf 900803497552822404) (lf 981870490002604060) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460059277) (lf 85765396955164) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769924) (lf 9150620990736868098106) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140754200477880) (lf 909823891147931660) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5436088337) (lf 139647305891892) (lf 5436088337) (lf 5436088337)) (node (lf 855785096216887446) (lf 94563771711528) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232641372183) (lf 1035940071327055948) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 8781695095570539806740) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 136348502523988) (lf 102814874558611) (lf 102814874558611)) (node (lf 9371810785588751483038) (lf 7379535393577343860780) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161129118) (lf 96768030056484) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506497) (lf 909823892087455770) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3473789) (lf 891817191635730494) (lf 1335435)) (node (lf 1368103) (lf 102264782635066) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 123151745466420) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718415) (lf 7010429357724455305228) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000833945388945089052676) (lf 123154362794024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 918820090991247388) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 1008911876090396736) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902398014) (lf 8191264172823892541452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 105562176651328) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 102260353220648) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1549304248956256328) (lf 139646433149012) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3440925) (lf 8191102048734865047574) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635348) (lf 139647037456470) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 9150485875051465343020) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 5460866824533992112136) (lf 6913024067) (lf 6913024067)) (node (lf 3244363) (lf 101166210138144) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 94568201642028) (lf 891820490707484740) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 1008916277895102536) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 99739700883462732043010058) (lf 864793388808405050) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 693631310576697356) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 94567060389932) (lf 253969) (lf 253969)) (node (lf 105564995960976) (lf 8043645193033766928412) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510223433) (lf 918844280918343752) (lf 6510223433) (lf 6510223433)) (node (lf 17248821441) (lf 8559982885914686996500) (lf 17248821441) (lf 17248821441))) (node (node (lf 702645114753925252) (lf 109960223162440) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107373) (lf 1117002666804314152) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1117015860944044118) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 7674728322658879438870) (lf 3424553) (lf 3424553))) (node (node (lf 1302559) (lf 1144037459715145824) (lf 1302559) (lf 1302559)) (node (lf 11953832472922519257092) (lf 1008900880974135340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118569510) (lf 792718205939564552) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408215) (lf 936856480001851424) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122439) (lf 123155503964256) (lf 8191291225207982391364) (lf 1122439)) (node (lf 6862972516324592599178) (lf 119856968712278) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551710733) (lf 102260353433658) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 101164465258508) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 112155286732811) (lf 1302667) (lf 1302667)) (node (lf 1387172460461588500) (lf 981870486714236956) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728595) (lf 8265123239698251857992) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 1071953478270435348) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462601) (lf 1008918473160097803) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575611) (lf 1008926169741606952) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701911) (lf 1071933684980760588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 891797393312579610) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 1008892088639291420) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 1116994970222805044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121032807) (lf 101166882029576) (lf 8121032807) (lf 8121032807)) (node (lf 3342687) (lf 101166882275366) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 999900283755282474) (lf 548899)) (node (lf 12013887651) (lf 1144008873553674284) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 981896874993221684) (lf 57729259986953) (lf 57729259986953)) (node (lf 892973) (lf 8560181037701221892104) (lf 892973) (lf 892973))) (node (node (lf 221195) (lf 1116978478555529244) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 981870486713860124) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989720716) (lf 900825484362317888) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007707) (lf 891813890684928012) (lf 1007707) (lf 1007707))) (node (node (lf 11879456905) (lf 102260219002891) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287171734) (lf 1144008871808172072) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120885333) (lf 8486484170782192386124) (lf 8120885333) (lf 8120885333)) (node (lf 3211543) (lf 828747003898052630) (lf 3211543) (lf 3211543))) (node (node (lf 120409073901723) (lf 139646433132555) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475368992) (lf 8486340038001930223660) (lf 21475368992) (lf 21475368992)) (node (lf 6510338129) (lf 12349472891) (lf 6510338129) (lf 6510338129)) (node (lf 3195205) (lf 909828290133966874) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3383707) (lf 936856486444400708) (lf 1597603)) (node (lf 10847144904496058220550) (lf 918839887301017664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 1008926169741606964) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712428351662) (lf 7674512144379207122956) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 112710479126669) (lf 126450682626059) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 1116978477548339228) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 981890277923536960) (lf 13893198023) (lf 13893198023)) (node (lf 140204310388927) (lf 5682272796012252938260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161207443) (lf 105558888153099) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 1144016568389681192) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844703002650) (lf 1144034160575987796) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178785) (lf 882802294054748182) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 1008926169741606923) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 8043699245025388494892) (lf 5570617411) (lf 5570617411)) (node (lf 1900708) (lf 828739306377019400) (lf 1900708) (lf 1900708)) (node (lf 3457357) (lf 107763951239200) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 102264783036474) (lf 999907981276201030) (lf 10000375941)) (node (lf 25841543503907) (lf 112160387268684) (lf 25841543503907) (lf 25841543503907)) (node (lf 13893214411) (lf 900822185693216826) (lf 13893214411) (lf 13893214411)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 1008900880973791243) (lf 253963) (lf 253963)) (node (lf 3557187619) (lf 900805693018800156) (lf 3557187619) (lf 3557187619)) (node (lf 123709085573325) (lf 9371864833728054919240) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 101165002129428) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 981894675969933323) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 1117004865827602472) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 1144050653250650198) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309867) (lf 7674755344256643710998) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 1117019160754192486) (lf 6375612447) (lf 6375612447)) (node (lf 13490495683) (lf 8265123224305089069100) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 891787497707929608) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277145) (lf 936859778536783904) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122313) (lf 139648178380926) (lf 8191291226307494019142) (lf 1122313)) (node (lf 59926403915789) (lf 139648178307158) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531386380) (lf 1116994970223018042) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7986798679) (lf 936825693675978764) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 5771788299) (lf 1433735) (lf 1433735)) (node (lf 12819308711) (lf 1144000075715493916) (lf 12819308711) (lf 12819308711)) (node (lf 5839151171) (lf 8486511190180933402696) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 936849887495585812) (lf 3244301) (lf 3244301))) (node (node (lf 101165338640532) (lf 9060401236) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575599) (lf 1144037459110920232) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424664186958) (lf 909809595953266710) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3473723) (lf 6272640667264605274138) (lf 3473723) (lf 3473723))) (node (node (lf 35736342732817) (lf 10200973352) (lf 35736342732817) (lf 35736342732817)) (node (lf 127007486189767) (lf 105558753935412) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032777) (lf 909823890879496200) (lf 8121032777) (lf 8121032777)) (node (lf 3539297) (lf 855785095410728998) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 999900283486847014) (lf 90117)) (node (lf 10625756967207516225552) (lf 136349643374632) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 1144019866924613684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257865) (lf 891813890416492552) (lf 15638257865) (lf 15638257865))) (node (node (lf 9740205152082650513412) (lf 85765396856843) (lf 8781695123058330501190) (lf 9740205152082650513412)) (node (lf 11068532857727317475340) (lf 1035951069798908000) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 1116994970223034426) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089207) (lf 7010528436916257636364) (lf 2089207) (lf 2089207))) (node (node (lf 7600842271574581133446) (lf 126450682724363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577405079) (lf 9150620974244193681436) (lf 16577405079) (lf 16577405079)) (node (lf 5704818709) (lf 112155958083660) (lf 5704818709) (lf 5704818709)) (node (lf 3244303) (lf 7674737328758622568468) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 119856096297044) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 918828887084269612) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862875) (lf 909811795379175450) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277119) (lf 7010528444612839030810) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335429) (lf 3539321) (lf 108864000622662) (lf 1335429)) (node (lf 29140078338083) (lf 119856968712244) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899512329) (lf 5772050484) (lf 4899512329) (lf 4899512329)) (node (lf 8523735119) (lf 5682263784414951669772) (lf 8523735119) (lf 8523735119))) (node (node (lf 1400971) (lf 105562176487464) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9371846814931498893376) (lf 7449747535) (lf 7449747535)) (node (lf 2105533) (lf 7453340366678639755276) (lf 2105533) (lf 2105533))) (node (node (lf 1543675923) (lf 1116994971229945914) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184537) (lf 123151745187880) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967253) (lf 9371954907919625748556) (lf 8120967253) (lf 8120967253)) (node (lf 3162395) (lf 855766396733489174) (lf 3162395) (lf 3162395))) (node (node (lf 8043618171440365453450) (lf 126452897726550) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171377) (lf 8043645201829859950636) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212113) (lf 114361558327376) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211591) (lf 8191246166121964421146) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 936859784979284042) (lf 2483101701)) (node (lf 15503581351) (lf 1035933477612863552) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747652) (lf 1117015860944044084) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317522370640) (lf 792716007184711692) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 112711552966797) (lf 139646432772107) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 837755298369716252) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 8265123235300205346880) (lf 16040845519) (lf 16040845519)) (node (lf 1153061708313116862) (lf 6125012668180596998164) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 46732801122323) (lf 1035933476472012864) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816351084699) (lf 1008911876090232872) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350171) (lf 1144040757645852756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309861) (lf 1071953478404653078) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 1144034160575987723) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 94563772039212) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7231790284410349322248) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260753) (lf 130853695766560) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221798021) (lf 109961364463688) (lf 1044949475108126800) (lf 13221798021)) (node (lf 102815948431523) (lf 1117004867975446604) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698537163) (lf 9371846811632964010042) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 7674539165976971395084) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1144008872412823596) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 918820091528314908) (lf 1466531) (lf 1466531)) (node (lf 123709085524113) (lf 1117002666804412488) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 999880487445200916) (lf 3449251) (lf 3449251))) (node (node (lf 1252047977422446598) (lf 1117002667811340360) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 69823350956091) (lf 126450682986536) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 9150621011627589025888) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 738675003700281370) (lf 3506477) (lf 3506477))) (node (node (lf 6375596055) (lf 85772107841564) (lf 6375596055) (lf 6375596055)) (node (lf 918844288368394372) (lf 9372062976718496792620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 7674584199774221926408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 101166882258980) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155655) (lf 3441009) (lf 8191246172719034187814) (lf 155655)) (node (lf 2886000675) (lf 918828892184739884) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 981894675969933364) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040681643) (lf 1071957875511640072) (lf 16040681643) (lf 16040681643))) (node (node (lf 684626317392527492) (lf 85771235786780) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 1144040759390879846) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 9371927876426256826426) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956185273) (lf 8781415867995595816972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957261) (lf 136348770959412) (lf 5435957261) (lf 5435957261)) (node (lf 12819161239) (lf 864785690750451752) (lf 12819161239) (lf 12819161239)) (node (lf 6376054807) (lf 1144026463994544204) (lf 6376054807) (lf 6376054807)) (node (lf 3424531) (lf 8560199058696801173524) (lf 3424531) (lf 3424531))) (node (node (lf 87421711769747) (lf 123154631229524) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551866527) (lf 1008900880973856812) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621479630) (lf 111058526748704) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408193) (lf 8191120065332397817882) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3391869) (lf 127555698294888) (lf 1335431)) (node (lf 11611185315) (lf 139648178307124) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874249) (lf 136347495596084) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 6272559594774731063308) (lf 17114718439) (lf 17114718439))) (node (node (lf 42333143932933) (lf 9060384808) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243495) (lf 8043555121041219354652) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 9150503900445091135552) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 8191246158425383026700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 82814444134824463330082835) (lf 1144016568389681163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576050203) (lf 864793387331960872) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549291054145634376) (lf 123151745466452) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3326235) (lf 792723704437309462) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 136348502523990) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231151792) (lf 900814489246040108) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 999910175803162698) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342663) (lf 8191291202118238208026) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 85772107743243) (lf 909831590682116158) (lf 4630618117)) (node (lf 57727112241161) (lf 109961364013128) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249731208) (lf 1144050653250650164) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 958515) (lf 7674521151578461880332) (lf 958515) (lf 958515))) (node (node (lf 7527046286980976582794) (lf 900814488306286599) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 7379562406379015110684) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436448841) (lf 9150620994035402981440) (lf 5436448841) (lf 5436448841)) (node (lf 17249067201) (lf 7231817312605183361044) (lf 17249067201) (lf 17249067201))) (node (node (lf 10182981046450943836164) (lf 1144019867529101376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 846779546229620890) (lf 981894675969933352) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 1117012562409111638) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 1044936278686892054) (lf 3260711) (lf 3260711))) (node (node (lf 990895282651873420) (lf 1117015861950873696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 1116987273641623596) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7305586267904576503816) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 122058139484192) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 10201686100) (lf 7674737355146901635140) (lf 188423)) (node (lf 11745452195) (lf 126454038577236) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 8265060181606887161914) (lf 44535388921925) (lf 44535388921925)) (node (lf 958517) (lf 747674506507845644) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 105557411659787) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703204) (lf 85767679016988) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322190992) (lf 1035937872303800392) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211529) (lf 855780696156258324) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 112155958018059) (lf 10671546515) (lf 10671546515)) (node (lf 11732417495893935505438) (lf 123151745466408) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 666609718919331852) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 101165404782618) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 85772108202012) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 102260353220660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108013067185733798) (lf 7674593206973476683784) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3244383) (lf 1044936279626416164) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548875) (lf 3539313) (lf 909823893161197610) (lf 548875)) (node (lf 12013838499) (lf 1008900884732313644) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1144024264971190324) (lf 44535120453641) (lf 44535120453641)) (node (lf 1654954) (lf 8560172030501967134728) (lf 1654954) (lf 1654954))) (node (node (lf 900803498022609030) (lf 1008892084880637963) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511141) (lf 837755296490520604) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 9372062984415078187066) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905708339384) (lf 936845488912203788) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 9731940489) (lf 864793387331960843) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287270054) (lf 981879282806915112) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038389123694614) (lf 1117004865827684428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3277077) (lf 693636808134836246) (lf 3277077) (lf 3277077))) (node (node (lf 120407060603027) (lf 136347495596043) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 7527109346167288709164) (lf 1581121) (lf 1581121)) (node (lf 1144037465621381278) (lf 96768030105636) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522881) (lf 936845489851727898) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3506557) (lf 936853187909517374) (lf 1597579)) (node (lf 56628003282983) (lf 1008908581313708090) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514274869385) (lf 126450683002932) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718383) (lf 7231790286609372577804) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 123151745089547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 85767544537116) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1035933474257272896) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544365527102) (lf 8781559983183671934988) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161191059) (lf 105558753935371) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 981886979388424232) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 1008926169741606996) (lf 1794139) (lf 1794139)) (node (lf 3473693) (lf 792727002972241942) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635340) (lf 139646433148939) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 9371846803936382615596) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 5682227753418909384712) (lf 6913024035) (lf 6913024035)) (node (lf 3342667) (lf 936839987327189024) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 94568200896523) (lf 936856486981271620) (lf 10000343173)) (node (lf 1333122667058085896) (lf 1035937875659374664) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12175202411205714526218) (lf 8043645209526441345082) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 6051225687487578062860) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 94563771711499) (lf 385041) (lf 385041)) (node (lf 105564995944592) (lf 8265006121918684200988) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436416017) (lf 8043699260418551283784) (lf 5436416017) (lf 5436416017)) (node (lf 1157564758855778496) (lf 738671705165398036) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 702645114753925252) (lf 109960223178824) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107357) (lf 112155823800360) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867210) (lf 1144037459110920278) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457321) (lf 7674737329858134196246) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 1144037459110920203) (lf 2214846491) (lf 2214846491)) (node (lf 11953868501719538221060) (lf 1035922479141011500) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777095) (lf 7453178234893030866952) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178841) (lf 999906875724562464) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1237127) (lf 126454038847590) (lf 8560226106682844512324) (lf 1237127)) (node (lf 1417261) (lf 123155503644758) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 981886979388637242) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 855760899175350284) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 9060384820) (lf 1433739) (lf 1433739)) (node (lf 12819308723) (lf 1008892084881113116) (lf 12819308723) (lf 12819308723)) (node (lf 5839167571) (lf 8486484168583169130568) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 855785094202769428) (lf 3326217) (lf 3326217))) (node (node (lf 101715094446217) (lf 1035940071326973963) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691405487) (lf 1035947767908483112) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 1071933685383413772) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 936833390257373210) (lf 3359035) (lf 3359035))) (node (node (lf 999903581552459926) (lf 1035913686403563548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1144016568389681204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274569) (lf 855780695350951944) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 891809494383247398) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 1044936280029069354) (lf 77978150488493595035746308)) (node (lf 801734203301724323) (lf 109961363914804) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 5436416069) (lf 1008918473160097844) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 8191291192222633558024) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 1116978477548142603) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 1008892084880736284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 8043681241621995257920) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 909828289194442764) (lf 1007675) (lf 1007675))) (node (node (lf 14026940553) (lf 102260353220619) (lf 14026940553) (lf 14026940553)) (node (lf 1107989973884518550) (lf 105557411659816) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510272585) (lf 9150566957436944203852) (lf 6510272585) (lf 6510272585)) (node (lf 3227927) (lf 7010456384819777716246) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 119852807929867) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 9150422824656682041388) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338081) (lf 108863463268422) (lf 6510338081) (lf 6510338081)) (node (lf 3227973) (lf 1044936278955327514) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 936857585956028486) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 105563317502016) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128107132035269) (lf 1035947767908483124) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976913) (lf 8191020978444014092300) (lf 7449976913) (lf 7449976913))) (node (node (lf 112711552868493) (lf 126453166161960) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 1144000075715215388) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1008911876090413120) (lf 14966972619) (lf 14966972619)) (node (lf 140203773386943) (lf 675621310113693716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013756563) (lf 105562445103168) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 918839882200645672) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844702937114) (lf 1035951066443415636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211553) (lf 891809493309505558) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186389) (lf 1008926172627337306) (lf 103914386186389) (lf 103914386186389)) (node (lf 6644359235) (lf 8265060173910305767468) (lf 6644359235) (lf 6644359235)) (node (lf 15570862244) (lf 5682263782215928414216) (lf 15570862244) (lf 15570862244)) (node (lf 3490125) (lf 108863462883360) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 102264782405643) (lf 1044943977549987910) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 112160387285068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 900822185827434554) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 1035922481355735084) (lf 385035) (lf 385035)) (node (lf 3557187603) (lf 900805693153017884) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573321) (lf 109956934828104) (lf 123709085573321) (lf 123709085573321)) (node (lf 3252619) (lf 855765297221861396) (lf 3252619) (lf 3252619))) (node (node (lf 85772108734596) (lf 1008916276754251848) (lf 85772108734596) (lf 85772108734596)) (node (lf 864795044787617948) (lf 1144026463994478632) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999919527894007962) (lf 8486511200076538052698) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375405) (lf 8191291199919214952470) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 1144040757645852683) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 8486484153190006341676) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 936823494652723208) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342681) (lf 999913472794427424) (lf 3342681) (lf 3342681)))) (node (node (node (lf 40134926016521) (lf 139648178307083) (lf 8560226107782356140102) (lf 40134926016521)) (node (lf 1351104630041640972) (lf 1008926173499752538) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12249124496039062568972) (lf 1144016568389894202) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114800375) (lf 999876089398689804) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695879) (lf 119852807651339) (lf 1695879) (lf 1695879)) (node (lf 12819308695) (lf 8265123215508996046876) (lf 12819308695) (lf 12819308695)) (node (lf 5839151123) (lf 9150593976835685220424) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 999900282278887444) (lf 3260685) (lf 3260685))) (node (node (lf 828746454143238280) (lf 5772050443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 1117019159478976552) (lf 12953575583) (lf 12953575583)) (node (lf 105784551419033653416149022) (lf 936831193717538838) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 828753601236353050) (lf 3506491) (lf 3506491))) (node (node (lf 53328528777233) (lf 109961363914792) (lf 53328528777233) (lf 53328528777233)) (node (lf 927851487757353094) (lf 105558888153140) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032745) (lf 936845488643768328) (lf 8121032745) (lf 8121032745)) (node (lf 3359079) (lf 882806693175001126) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 1044936279760633894) (lf 155653)) (node (lf 1335331) (lf 94568200962092) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 918844280247222324) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 936849886690279432) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9740205152083120300038) (lf 837755296490422283) (lf 8560289163674697580624) (lf 9740205152083120300038)) (node (lf 1351139264859242508) (lf 1117015863091724384) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121509793849541) (lf 1144016568389910586) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023655) (lf 7305676342096147333132) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 136347495333895) (lf 1187857) (lf 1187857)) (node (lf 12819259559) (lf 9372062967922403770396) (lf 12819259559) (lf 12819259559)) (node (lf 12544308434414017740820) (lf 1008918473160163404) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260687) (lf 8560181044298291658772) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 123151745449991) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 94563637559340) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195679) (lf 936833392740794394) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309887) (lf 7231889373497756303386) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 3187075) (lf 111063023878218) (lf 1597573)) (node (lf 29140078370853) (lf 123155503644724) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 119852807913524) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 666609712812425228) (lf 8523735087) (lf 8523735087))) (node (node (lf 1663115) (lf 105557411561483) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 7527046286976412385308) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 918839882737614912) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 8191210129628363997196) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 1116994970222805003) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261784) (lf 126450682724392) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120868937) (lf 9150621000632472748108) (lf 8120868937) (lf 8120868937)) (node (lf 3195163) (lf 891795194289324054) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 126450683002891) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 9150449846254446313516) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 936857581996605510) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227975) (lf 8560181047596826542106) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 85771235328007) (lf 999913478297469008) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1116998270905679936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 1144037459110920244) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317522337872) (lf 828744804203675660) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 6346382602072256233604) (lf 94561490010123) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 8043618171436002656284) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 9150566950839874437184) (lf 1712209) (lf 1712209)) (node (lf 1148553160883421374) (lf 6272586620770541846548) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46732801187861) (lf 1035933474257109003) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844221098) (lf 1116998268757737512) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733439179) (lf 1144050653250650196) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162407) (lf 891813891356016662) (lf 3162407) (lf 3162407))) (node (node (lf 846763051944411276) (lf 1035951068658057312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 981879282807242796) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7305577260705321746440) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 107764488110112) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 112160387686476) (lf 1071971072872398928) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 10201251924) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 918836584202731578) (lf 14698504387) (lf 14698504387)) (node (lf 16510501042) (lf 8191048000041778364428) (lf 16510501042) (lf 16510501042))) (node (node (lf 81605370723245044590002182) (lf 1144008871808172043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 918820091662532636) (lf 1466515) (lf 1466515)) (node (lf 1008921229322191048) (lf 1144024264971288648) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3482023) (lf 792723704303091732) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044682629126) (lf 1117002668079775816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956079) (lf 136347495596072) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101304989) (lf 9371981940512506298464) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 747682203089240090) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 774704908015599644) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 900822184887795764) (lf 1630279) (lf 1630279)) (node (lf 1108016365787996358) (lf 792724803009429512) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3539291) (lf 891809494249029668) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548871) (lf 3457393) (lf 8560289140584953397286) (lf 548871)) (node (lf 3422904355) (lf 94568201224236) (lf 3422904355) (lf 3422904355)) (node (lf 40136939708425) (lf 1008916274136809524) (lf 40136939708425) (lf 40136939708425)) (node (lf 1949898) (lf 7305793433487435923464) (lf 1949898) (lf 1949898))) (node (node (lf 7379382255801213173892) (lf 85767678558219) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059301) (lf 1144050654995529848) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 9150593969139103825978) (lf 121510062301325) (lf 121510062301325)) (node (lf 140754200477928) (lf 855780695619387404) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 2214731785) (lf 139647037456436) (lf 2214731785) (lf 2214731785)) (node (lf 16577454247) (lf 918828887084204072) (lf 16577454247) (lf 16577454247)) (node (lf 7986667591) (lf 981896874993303628) (lf 7986667591) (lf 7986667591)) (node (lf 3178773) (lf 8191291198819703324692) (lf 3178773) (lf 3178773))) (node (node (lf 102815008792731) (lf 126452897726548) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325167) (lf 1116987273641361452) (lf 17114325167) (lf 17114325167)) (node (lf 1008928926708908190) (lf 114357061681184) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 101166882177050) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3416479) (lf 130854233178222) (lf 1597575)) (node (lf 11611185285) (lf 900822190256619578) (lf 11611185285) (lf 11611185285)) (node (lf 7047028745) (lf 139646433132596) (lf 7047028745) (lf 7047028745)) (node (lf 16040911055) (lf 792714907673067532) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 5637472267) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 105558888316992) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902529118) (lf 8781541968785162420236) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 900825487650652224) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 918836583665713192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1549304248285167688) (lf 126450683002964) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3375389) (lf 792724803948953622) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 136347495612427) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119024) (lf 8043681230626878980140) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 999913474338046032) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162443) (lf 96768029392928) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 85772108652572) (lf 936853188446388286) (lf 4630683653)) (node (lf 57727112224777) (lf 109961364029512) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 7379562422871689527354) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 8191029985643268849676) (lf 1007735) (lf 1007735))) (node (node (lf 7527046286980775231620) (lf 918828887084204043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 864776895999770652) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510223437) (lf 9372062987713613070400) (lf 6510223437) (lf 6510223437)) (node (lf 17249018081) (lf 7305604288900155785236) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657363) (lf 1144019866924613643) (lf 86321931657363) (lf 86321931657363)) (node (lf 855786745484361882) (lf 1008916274136809512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 1144034160575987798) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 7305766419586253045782) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 1117015860944044043) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 1144008871808499756) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 8191029983444245594120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 130854232637472) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 10201653334) (lf 8191246189211708604484) (lf 319495)) (node (lf 12550791339) (lf 136349643374676) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 9150503897146556252218) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 765688905285763084) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 105562444922932) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703188) (lf 1008892084881096732) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229322158224) (lf 1117002666804428872) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227913) (lf 891809493175287828) (lf 3227913) (lf 3227913))) (node (node (lf 711652314142883974) (lf 981896874993221643) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11732696719620923834398) (lf 126450683002920) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690034775) (lf 96766419443724) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473717) (lf 855768595756744730) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 85772108218396) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 981886979388424244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 792727002032717832) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277151) (lf 7674737337554715590692) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 909828291207708714) (lf 286739)) (node (lf 11476983971) (lf 1035922482496585772) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 112155823800372) (lf 7047028807) (lf 7047028807)) (node (lf 15973564586) (lf 7674737322161552801800) (lf 15973564586) (lf 15973564586))) (node (node (lf 1138699) (lf 1035913683047514123) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 918820090991149084) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 7527172407557188288576) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140754200363192) (lf 999895883695505420) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 11879456909) (lf 900822189115768890) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287270038) (lf 1008900880973791272) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510272597) (lf 1144026463994560588) (lf 6510272597) (lf 6510272597)) (node (lf 3326229) (lf 6272586621870053474326) (lf 3326229) (lf 3326229))) (node (node (lf 120409073885339) (lf 136348770959444) (lf 120409073885339) (lf 120409073885339)) (node (lf 21475369022) (lf 837764094328520748) (lf 21475369022) (lf 21475369022)) (node (lf 1144036915530023070) (lf 101166210785318) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3547567) (lf 999895884635029530) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1044939578966605886) (lf 1335443)) (node (lf 10846892702916925472774) (lf 1116994972370796602) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 128107132035271) (lf 136347495612468) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452495) (lf 7305577262904345001996) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86321394720901) (lf 123154631229480) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 981870486713958428) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1116998268757901376) (lf 14966989007) (lf 14966989007)) (node (lf 141304358887647) (lf 8191291194421656813580) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10403111059) (lf 105562445086784) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 1035930175722176552) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 1035947767908483156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7674611229068567592982) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 139647305891926) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 918828887621337132) (lf 5033730115) (lf 5033730115)) (node (lf 15637979301) (lf 630578716770140168) (lf 15637979301) (lf 15637979301)) (node (lf 3375437) (lf 101166478606368) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074084997) (lf 10201653300) (lf 999906881764573252) (lf 11074084997)) (node (lf 1333122667058069512) (lf 1117002668952191048) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 12175256455500754599946) (lf 9150449853951027707962) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007699) (lf 6125012663782550487052) (lf 1007699) (lf 1007699))) (node (node (lf 647185) (lf 981879282806915079) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 8486421118188385828936) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 747678904554356756) (lf 3162371) (lf 3162371))) (node (node (lf 85772108734610) (lf 109960491614280) (lf 85772108734610) (lf 85772108734610)) (node (lf 12953559213) (lf 981896874993221672) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867162) (lf 1117019159478976598) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 8191246163922941165590) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 1117019160485757030) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918762827780) (lf 1116987273641639980) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 131407277777063) (lf 8191047997842755108872) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211609) (lf 909835981346619424) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1368199) (lf 136349643497592) (lf 8781587035567761784900) (lf 1368199)) (node (lf 24741897609229) (lf 126454038577238) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 1008908577555513402) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523800679) (lf 882782497342226444) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 5637570571) (lf 1695883) (lf 1695883)) (node (lf 12416606375) (lf 1035913683047989276) (lf 12416606375) (lf 12416606375)) (node (lf 6107603027) (lf 9150566955237920948296) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 882806691967041556) (lf 3178765) (lf 3178765))) (node (node (lf 828746454143238280) (lf 1117004865827602443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691405471) (lf 1117012562409111592) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 96766956363796) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 999883785980084250) (lf 3391803) (lf 3391803))) (node (node (lf 35736342749213) (lf 1116978479696379932) (lf 35736342749213) (lf 35736342749213)) (node (lf 113812943986883) (lf 900825483422728244) (lf 113812943986883) (lf 113812943986883)) (node (lf 7047274537) (lf 882802293115224072) (lf 7047274537) (lf 7047274537)) (node (lf 3490145) (lf 909823892892762150) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 7674728333653995716650) (lf 1106053)) (node (lf 1351717) (lf 112160387203124) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1035940071326974004) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 1116978478823964700) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 1035913683047612444) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 8265042170506912530496) (lf 5436465227) (lf 5436465227)) (node (lf 1007725) (lf 999900281742016524) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 981886979388424203) (lf 14027202705) (lf 14027202705)) (node (lf 12953526425) (lf 5637570600) (lf 12953526425) (lf 12953526425)) (node (lf 8120967255) (lf 9371927886321861476428) (lf 8120967255) (lf 8120967255)) (node (lf 3277079) (lf 7674539171474529533974) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 123154362794070) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691421873) (lf 7379562415175108132908) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 122057602801758) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260741) (lf 7674701303260138422298) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 3441023) (lf 999907980739330118) (lf 1089541)) (node (lf 10847144907794593103878) (lf 105563317518400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 1117012562409111604) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944145) (lf 8559955859918876213260) (lf 7449944145) (lf 7449944145))) (node (node (lf 95118293049477) (lf 136348502523944) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 7379535384781250838556) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1035933474257289280) (lf 16040714443) (lf 16040714443)) (node (lf 1153061708850118878) (lf 792716007721582612) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14161240211) (lf 981890277923356683) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 105558753935400) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 1117015860944044116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 909823891819020310) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186381) (lf 1035947767908483083) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 8486421102795223040044) (lf 13356277955) (lf 13356277955)) (node (lf 1605796) (lf 666607513789169672) (lf 1605796) (lf 1605796)) (node (lf 3178833) (lf 111062486171680) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 105563317338123) (lf 1071965575314260038) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 981896879154085964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980291) (lf 8043681238323460374586) (lf 13758980291) (lf 13758980291)) (node (lf 111830139851395718072385586) (lf 7231817308207136849932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385031) (lf 1035922479140667403) (lf 385031) (lf 385031)) (node (lf 3959840803) (lf 8043681221830785957916) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556937) (lf 981894675970031688) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260675) (lf 882786895388737556) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1008916274136809483) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 5772050472) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 8781587010278994346006) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 1144050653250650119) (lf 4228112411) (lf 4228112411)) (node (lf 13758963909) (lf 9150566939844758159404) (lf 13758963909) (lf 13758963909)) (node (lf 135805726941383) (lf 792723703497785352) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 1071971067906097184) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 85764591550475) (lf 8781587036667273412678) (lf 9740061023700435124228)) (node (lf 1351139264859291684) (lf 1035947771264024666) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12249124497688531337228) (lf 981886979388653626) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 119856096297012) (lf 1433759) (lf 1433759)) (node (lf 16577454265) (lf 8486484144393913319452) (lf 16577454265) (lf 16577454265)) (node (lf 14698569923) (lf 9371954905720602493000) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 1071957876316946452) (lf 3326221) (lf 3326221))) (node (node (lf 101165338640520) (lf 9328836692) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114341567) (lf 1144050653250650152) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424664121374) (lf 765696606900404250) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522875) (lf 7453232287984164061210) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 10201235496) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 981890277923356724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047028777) (lf 999895883427069960) (lf 7047028777) (lf 7047028777)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 1071957877524906022) (lf 286725)) (node (lf 2617548835) (lf 864785696656195628) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 109956800512052) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016073) (lf 999900281473581064) (lf 16712016073) (lf 16712016073))) (node (node (lf 110511187370117) (lf 864776894657298443) (lf 8781650092559614853200) (lf 110511187370117)) (node (lf 97318390292645) (lf 1144037460855996512) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8486484160886587736122) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 136348502523956) (lf 1140957193) (lf 1140957193)) (node (lf 12819259543) (lf 94561490010152) (lf 12819259543) (lf 12819259543)) (node (lf 5839151175) (lf 1035940071327039564) (lf 5839151175) (lf 5839151175)) (node (lf 3293455) (lf 8781541973183208931348) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 123154362794068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325179) (lf 94563771777068) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862863) (lf 11812118560) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3219847) (lf 114361558761552) (lf 1138823)) (node (lf 29139809902597) (lf 126454038577204) (lf 29139809902597) (lf 29139809902597)) (node (lf 7047094345) (lf 123151745450036) (lf 7047094345) (lf 7047094345)) (node (lf 69826438291535) (lf 6051198665889813790732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 109960223064104) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 774704903452196892) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 918839882871832640) (lf 6375989323) (lf 6375989323)) (node (lf 17181671612) (lf 7453376395475658784780) (lf 17181671612) (lf 17181671612))) (node (node (lf 1812127763) (lf 1116994971498381370) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 136347495333928) (lf 1531963) (lf 1531963)) (node (lf 8120967241) (lf 9372062994310682837068) (lf 8120967241) (lf 8120967241)) (node (lf 3244315) (lf 936831191234117654) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 126453166162006) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 7527172396562072010796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 999907976779907142) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260743) (lf 7674755346455666966554) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 126452897726475) (lf 1044949474571255888) (lf 1409392645)) (node (lf 22542605918217) (lf 1144019868669952064) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1117019159478976564) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317388120144) (lf 7010438364923710062604) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 7526974222789667537028) (lf 837764092583575563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 9150422815860589019164) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465229) (lf 8486511185782886891584) (lf 5436465229) (lf 5436465229)) (node (lf 17249067257) (lf 828747003763834900) (lf 17249067257) (lf 17249067257))) (node (node (lf 46732801122309) (lf 1116998269764829248) (lf 46732801122309) (lf 46732801122309)) (node (lf 855787295844221082) (lf 109956800512040) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733439131) (lf 1008926169741606998) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211559) (lf 909828289865531414) (lf 3211559) (lf 3211559))) (node (node (lf 990878240020267148) (lf 1035951066443415563) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 1008900880974118956) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 792716006916276232) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 108863999754272) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 10201653332) (lf 1044957171689521246) (lf 1105927)) (node (lf 12550774955) (lf 119856968712276) (lf 12550774955) (lf 12550774955)) (node (lf 8043708269824413548682) (lf 918836584336949306) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991349) (lf 8781343810401557757964) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 102258474123275) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 8043699236229295472668) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 981894675970048072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3383707) (lf 792724803814735892) (lf 3383707) (lf 3383707))) (node (node (lf 10268893331) (lf 1144024265575612488) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 139646433132584) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832738461) (lf 9372063005305799114848) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 765696601867157530) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 864776900563173404) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 918836583665713204) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365787996326) (lf 828753600028393480) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3162463) (lf 909823892758544420) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 8781650069469870669862) (lf 155659)) (node (lf 11208532131) (lf 94568201240620) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 1035937872303685684) (lf 5436416071) (lf 5436416071)) (node (lf 1949866) (lf 7674728314962298044424) (lf 1949866) (lf 1949866))) (node (node (lf 900799099506311300) (lf 981870486713761803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 774704900767809564) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 9371954898024021098554) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153058410315186360) (lf 891809492638416908) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5435957257) (lf 139646432870411) (lf 5435957257) (lf 5435957257)) (node (lf 16577454231) (lf 94563637493800) (lf 16577454231) (lf 16577454231)) (node (lf 5839052823) (lf 1008918473160179788) (lf 5839052823) (lf 5839052823)) (node (lf 3195157) (lf 8560289130689348747284) (lf 3195157) (lf 3195157))) (node (node (lf 120407194837147) (lf 126450682986507) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325151) (lf 1144008871808237612) (lf 17114325151) (lf 17114325151)) (node (lf 1144037465621479582) (lf 122053643190304) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3473729) (lf 891809493577941018) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3441021) (lf 882809992380973118) (lf 1204363)) (node (lf 94569074278532) (lf 102264782618682) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 119852807929908) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 828743704692031500) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 9060401192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 9371720694350722990108) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 981890277923520576) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529086) (lf 7674755338759085572108) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 918839882200645643) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 102260219002920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1549304248956272712) (lf 136347495612500) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3391773) (lf 828753600967917590) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 136348770959446) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096901296) (lf 8265042159511796252716) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589652176) (lf 1044949471014486096) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195211) (lf 96768163627040) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 10200875019) (lf 1071961177267748926) (lf 4630814725)) (node (lf 1333122667058085924) (lf 981894680130830408) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 50033081294923) (lf 864793388674187322) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 8781325796003048243212) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 94563637493771) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 864776896133988380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448785) (lf 918844280784126024) (lf 5436448785) (lf 5436448785)) (node (lf 17249018049) (lf 7674539170375017906196) (lf 17249018049) (lf 17249018049))) (node (node (lf 86321931657349) (lf 109956800512007) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559227) (lf 1035937872303685672) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 1035951066443415638) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 7674701301061115166742) (lf 3326247) (lf 3326247))) (node (node (lf 990895282651824268) (lf 1117015862219309152) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926090784102505085681668) (lf 981879282807259180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 693629111553441800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 936853181466918944) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 119856969113690) (lf 8781541999571487998020) (lf 581639)) (node (lf 12550758563) (lf 139648178307156) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 9371864826031473524794) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 96766418747404) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 109960223064116) (lf 1695889) (lf 1695889)) (node (lf 11363716796102272647188) (lf 1116978477548601372) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008921229187940496) (lf 1144024264971305032) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260681) (lf 1044931880506163220) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 1008918475777507404) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719070832476190) (lf 136347495612456) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825498701915) (lf 96766419492876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 882790193923620890) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 981870490875019292) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 1008908577555300404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 936849888971980842) (lf 548883)) (node (lf 12013854883) (lf 1116987275789402156) (lf 12013854883) (lf 12013854883)) (node (lf 4899528713) (lf 112155958018100) (lf 4899528713) (lf 4899528713)) (node (lf 893005) (lf 8191246156226359771144) (lf 893005) (lf 893005))) (node (node (lf 106507) (lf 1116978477548142599) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 85767544438812) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 900825484228100160) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1040507) (lf 882806691430170636) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 918836583665713163) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675349635222) (lf 1116987273641295912) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5839167561) (lf 8265123241897275113548) (lf 5839167561) (lf 5839167561)) (node (lf 3162391) (lf 792718206879088662) (lf 3162391) (lf 3162391))) (node (node (lf 120407194820755) (lf 139647037456468) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028256) (lf 8043618180232095678508) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 101166210834470) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 1044931880908816410) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3359103) (lf 891820490170613828) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 900825488791502912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 139646433148980) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 7453151215494289850380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293082253) (lf 126452897726504) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1008892084880834588) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 1144019866924777536) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388959) (lf 8781587004781436207116) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013723795) (lf 105562176667712) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 1116994970222805032) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002698) (lf 1117012562409111636) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522845) (lf 855780696290476054) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305586188) (lf 1008926169741606919) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033746499) (lf 918828887755554860) (lf 5033746499) (lf 5033746499)) (node (lf 1900740) (lf 792710509358055432) (lf 1900740) (lf 1900740)) (node (lf 3391821) (lf 104465416306720) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 10201686068) (lf 936857586492899398) (lf 13221568645)) (node (lf 1400875) (lf 1144024266716463176) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 7527172404258653405242) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007667) (lf 6272586616372495335436) (lf 1007667) (lf 1007667))) (node (node (lf 90119) (lf 981879282806915083) (lf 90119) (lf 90119)) (node (lf 3959857203) (lf 7527172387765978988572) (lf 3959857203) (lf 3959857203)) (node (lf 114912858317001) (lf 9150503904843137646664) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 96766955618324) (lf 3187075) (lf 3187075))) (node (node (lf 83572884127876) (lf 981894675969933319) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953559197) (lf 1008918473160097832) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253801626) (lf 1144040757645852758) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 8781541974282720559126) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 1117019159478976523) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 1144008871808516140) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805324288199) (lf 96766150311944) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227993) (lf 936857579513495584) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1630343) (lf 136349643530360) (lf 7674755370644922777670) (lf 1630343)) (node (lf 59926403964965) (lf 136349643374678) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531386436) (lf 1035930175722389562) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523800663) (lf 891789696731185164) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302663) (lf 9060401204) (lf 1302663) (lf 1302663)) (node (lf 12416606359) (lf 1116978477548617756) (lf 12416606359) (lf 12416606359)) (node (lf 6107619411) (lf 9371927884122838220872) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 891813891221798932) (lf 3195149) (lf 3195149))) (node (node (lf 84122707067016) (lf 1144026463994478603) (lf 84122707067016) (lf 84122707067016)) (node (lf 140200686117051) (lf 1117015860944044072) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364418591) (lf 909808496441638932) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440955) (lf 7453223280784909303834) (lf 3440955) (lf 3440955))) (node (node (lf 53328528793629) (lf 1144000077460652060) (lf 53328528793629) (lf 53328528793629)) (node (lf 127007083520195) (lf 918839882200645684) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500754985) (lf 891809492369981448) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 1044931881714122790) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7674737340853250474026) (lf 1138821)) (node (lf 24741763391523) (lf 10201235508) (lf 24741763391523) (lf 24741763391523)) (node (lf 44535120437257) (lf 1117004865827602484) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735143) (lf 8560289124092278980616) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155211) (lf 1144000075715018763) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 1116978477548240924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 8486403099391829803072) (lf 5436465223) (lf 5436465223)) (node (lf 208915397509228) (lf 1071957875780075532) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 936845489248239752) (lf 1035930177937129530) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16711688377) (lf 5771788328) (lf 16711688377) (lf 16711688377)) (node (lf 8120885321) (lf 8486511192379956658252) (lf 8120885321) (lf 8120885321)) (node (lf 3293463) (lf 96767089836054) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 123151745466379) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 864785692092792876) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510223393) (lf 127555160940648) (lf 6510223393) (lf 6510223393)) (node (lf 3342661) (lf 7453376403172240179226) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 3473791) (lf 1044943977013116998) (lf 872488965)) (node (lf 11745419427) (lf 981890282084319296) (lf 11745419427) (lf 11745419427)) (node (lf 128106595131529) (lf 1144034160575987764) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657385143260479568) (lf 8781316788803793485836) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112710479093893) (lf 136347495235595) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 7527109337371195686940) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1116998268757917760) (lf 14966972615) (lf 14966972615)) (node (lf 1153061708850118846) (lf 7674521155976508391444) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 7748434236364146507923) (lf 981890281211904064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 105558888153128) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 1144037459110920276) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277089) (lf 936845489583292438) (lf 3277089) (lf 3277089))) (node (node (lf 121506572230797) (lf 1117012562409111563) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 9150503889449974857772) (lf 13624713411) (lf 13624713411)) (node (lf 15570862244) (lf 792714907404632072) (lf 15570862244) (lf 15570862244)) (node (lf 3211601) (lf 114361021104160) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 105563317952576) (lf 1044946176573243466) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 1008918476918358092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698520779) (lf 8265042167208377647162) (lf 14698520779) (lf 14698520779)) (node (lf 2023635) (lf 7305604284502109274124) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 1116987273641295883) (lf 385055) (lf 385055)) (node (lf 3959840787) (lf 9150485866255372320796) (lf 3959840787) (lf 3959840787)) (node (lf 114912724066449) (lf 1008916274136907848) (lf 114912724066449) (lf 114912724066449)) (node (lf 3318163) (lf 891794094777696276) (lf 3318163) (lf 3318163))) (node (node (lf 1252017190627065862) (lf 1035937874518523976) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35738356244527) (lf 119852807913512) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853197) (lf 9150621008329054142554) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 8560289131788860375062) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 1144050653854679160) (lf 6375596059) (lf 6375596059)) (node (lf 13490495621) (lf 9150593961442522431532) (lf 13490495621) (lf 13490495621)) (node (lf 135805726941351) (lf 828752500516749320) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 828753601907441700) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 85771235426332) (lf 8560289158177139441734) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 1117012564556841050) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082885) (lf 1008908577555529786) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040055) (lf 792727002301153292) (lf 2040055) (lf 2040055))) (node (node (lf 1695903) (lf 123154631229492) (lf 1695903) (lf 1695903)) (node (lf 12416508055) (lf 9150566931048665137180) (lf 12416508055) (lf 12416508055)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 7305793440084505690132) (lf 3162383) (lf 3162383))) (node (node (lf 101165338624136) (lf 119852807913479) (lf 101165338624136) (lf 101165338624136)) (node (lf 140200686117039) (lf 864785690750517292) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424395685918) (lf 765696607303057434) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162431) (lf 792727003240677402) (lf 3162431) (lf 3162431))) (node (node (lf 10625612834976808796176) (lf 10201251880) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035937878814244998) (lf 1008911876090232884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500509225) (lf 1044931879700856840) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p42237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485e1529142a42b04743d2521388d213aa908c7a30f5f209c3d747a581460ac408146ff80d2039437f88250dd2020400391ea8e07039437f8703104a205c37487a500fe00241f5520f80ea0acc081520d883e1352905d18f040548260ee80992339481e077920582020b32901c4c30b29480601f80b2a2d345a407251ff81de0b428fdc49d00d20edc8fd51fd80d247ee20983ec8e131c2407251f980d205828fbc12d02b147d607580fd059947ce37687c08db701a436d51f181ca1c14401878306dd47be37f80e4a3db0cac1b751eba28a08da8f4c35d0635479e0348247008601f28f2c32b06d5478e0348045084a01fa8f0c1d101d603f4355836d22a30e4c168474d80d245cc3f7874d046a00540039150a2e701a4378871f22e545a68b4823aa3bf200c3c151dd8e361c9a8aac01b01ca455436c47598fde1d628edc12d23b301cc0f7816c8f37205c3cd51d784220a723d5c7870f55475602d828f23a7084411747018e0203928abc32b01ca455c0c250c981ca135486486fea3a3045416451cf80d2041c057807f239b1bb437c51cb824e057a12dc32b04b5472627b856d0a71471e0f491c5856a0e428dac0fd2369470e04d825aa383093c8dfc7531041469633391a4a37b0d8c1ca51bb828205da8dcc83b0eeb20b43ba51b78e361cf28dac0eb05a146ae08a91aaa3671f143c386fc87f701dc25983bd07f546c602f8156a35f0acc1685185813e045414a9184a35b20743c651ab852a0b328d4c689234f1a7c40d882d10551d4e4078752a34b19bc34451a390761f7e41687de8ee71dcc41c87890729207640f881c8e0f1c1c07247c9905a1f228d0c66b05ae0bb2358c6770ae21ac28cfc2d705d51c3e38788270dd546760938164a33712dc081519989861642370c1130dc1465e107822ea31b19ac16b918c8c4f01b4382874b01ca189c11e519584ba1d5e07291550ead1d564128754a327082c2e5823ca323205c3a4518f8e7a1bb640b86eca2d701ac0af416580d603948b58164a31b0bac894832ea31720e43b951898cd60bac89986888def209c37b50a98cba1a7c8548814a30f1b9c358518580b603128bcc8270ead45a68b48748a2cb01b48bc474583a606ac07280b10dfe209437a46e1813e014406246df8f56039437087088daf1d143a686d70dbe1ba43d49164a3071c0c07246db81ca1bfc38186d70db61ba43d29165a2ca02028c0c3b322ff03941f6870322fb205c3d2517b8e9a1fbc3d45179841608da8bbc3b70a220fca8bac12722d945ce03e800502bd434e02a90d2a2e302942588102a2df45ac072516da2ce039238dc8170e3545ae38d9169902e1c0a8b3c70521e2057a8b2c00907d9458e02d822e8e2f209438b516180fa450607291410dd11ca64018728a2bf1e8439c514da29a1d128aec1db02bd456e4128744a2b301c40454725904e1c923d0c8250f41455e3929155904e1c028a9c7390401068605081a08e3b1c74401874aa2a3057c03e914f8e2e453641286e8a2971cec8a4c8270e1d451e36f874ca28b1d3407286df0e0d069605081a4a287082c11a41a5826a06928a0c8250dfd02460388090901b1904372c6e5101944fe03b83bd07fd44f60128039045d430602b90c0906f1abc373c8370dce20a6414869ea27702840d250998cde426289cc0ff072144a68948772842f085c33251378172126289ac66f2259447688e8772a267206c3b4c82d0ed11b8e40e86e30f1a0e523f9c69f0b421fcc41551318cfe1b3c18f8690a25f439c01d47f3905a1fca896c6970d611dae3b583970dc61e32895c837225320e43b3512785da43a634f90e90ed51f2e40f87ca8fbb1f7441c872ca24b19ec35f51238fc61fdc3bd512190721f7288fc7dd223b20e440c511b8e62446640f876aa22f0d5c3535115857609c2889c55f08be1242888c6970d5a18fc277c8371072201a272c4e501de13ba887c6c70d1d4436010803707c5442e109821106954426108828d04e1441e0388119011543161e190c4a20b1b3434a51039c32387420a8e14a2030d441a550ff81d603bc2c650fda1c61a4a87dc4bf03de16323bfc8250efd43e636590f786aa1a9a70cc427081e386287ac07707f5000600480050002127c207850f07d60584879c7a721e3200c38e50ef87fa43b62eb8664a1d703d407d803aa1d3207c41750e784261992872c07709720fea871c67b0b15438603b868d0cfa100a86fc4c3020543762b18494a1b71b3c34a50d98cfa1a4a86bc03702b11f9e41287e6a1ab158c24c50d380e2110404750d18cf61a42867c0710232023a866c071087e023a865c4d50f42432641287bca18f0adc31c50c5814a12e423350c38b4a168c35350bb814a0efc85d458f896601dc21783bd07f9162e2c780ff0b1542de25990b6a18301c408d843d011d42fe03884b3086e0ff285ec071023610f404650bb88fe12c423350b9896610dc1fd50b7886e13b285ac69f072a20ac416878aa167159c858c3590d4d42be2b386a6a15b14dc855c69f0fba42a641c8828a14f085413850a584fa428e34f8761101e20c2850c5630d4d427e099813d0391427626d84e30205426e333866f0d2e17ac2f685ef0c3a426634486af1032425e41c8836a12b04f40cf50938c32191a848c6990ada13dc29b508f8c2e11da846c61904f9422e26584d11a41) (q (ReplayFast.packedGroup 6 0x464866c05721994b2e0f0916aa593042c025847301654b1e0ce81a1027a154a962c05902ad4b0e08e82cca58314cc2c652bf896a164a95ec037026204cc20185dd8bba199295dc6830d794ae61e28664a2af026c15391568eaf026c153832b0ead45368a68236a56f0ad41cf92aca56b47bc1f152b389660ff2164c35905914ac60289185052a03242b381c906ae0b4a957c4f50a6d4936103924d23cd4ab608e82d0a55710c41fe52a989421fda953c07303da040a904c05f2412203a952c3a30d4d4a8e01f841f08e64a8603f929fa39a02c294ec6310d79454e38b9152a5270e441a99292a53705c48835299856e0b2294bc2b705994a5608e84e884bf0aa48c1418586560a9c3918755030a005412f4185865607740c2529385c20d2a948c39f056a0b421bac37502054a3e15a81f124594a360f890dea517167c26a528987660faa921c1ed00e6490a943c03721e94a1610080b125071bdc39d5271898649c2940c30f060e199293fc4bf0805437e16190dea4fb12fc200527b8e221be293cc1ed063149de214859f010a463c1005275877a49ce25f90f4a4e31aec92b51fd8dda1c4438d91fd00fd49be16b832ca4db11cc058526b896643d2934c59f0401499e21890f4a4cb174c20152638966139a930c71b22b9497e14b86a6891b045c0e1848d018d49761de90f4a36f166c2858201236e058292dc51102c149663fb9152a4af0b0c31c52558a06052a885d10b045d47760b091dd030d494e015822ea3d746448f552518b82100a927c3bd07f94936374915b0469492e02a9158a4630ecc1f6522f8982040a914c7bd09a948363b391210a6d482601a8158a403045c24580c8a3fb052c28b8160a3f31a7c3c98396a3df0f0433251eb83be12848c151cf83be1fda8c9c07d229e4572868c6c721a11b9e37386aca31b014c8ac51878f7620aa18cc12d02d90c461888661063145ee8bd83eca2ef1bb43c050d7804a435a8b4c06d23d5440e0369168a1df1a5c8c34627855a189a3a2c1090e89426603b90ee8dbf129436f46d780de1b5a3a4c06d0e91096e04d825aa11f043c9064e198556482241cc06f232520d625391769067025c8e748318d2e4262417c5ef2205057e0ea815e905b01dc918482780ee48ba412c1d523f1207e24f91fc902f025c90048158d364632407c05f045d20162148e18810301a4040407d80d201f2041c069010501fe034807e810b01a4042453f8d3214fa29dc6990a7514de34c8536830b02640c2423580da08d2059c0970165097604d825c830f02640c34189813206221f7c06f07dd0fb603783ec815f025c0574453813a114a1f5c06f07d50fce03783f287e301bc1f8423980da08e211ec06d047908de0368236847701b411d416180d605820b1c06b02c5114604e84508163025c0584803899a423a177c66b05dd0bb633582ec85e319ac17845058cd21412175c66b05d5097e04d825e88ab027422a46898cce1a22356c6970d590cb634d832c8a7b1a6429e45398d3214e2199c69b06650cc634d8330865f1a6c19746af8d2e1aba359c6970d65200603992288257207c09547fd903e1ff23a8c81f0ea11ffe41688148f6f20b43db475d905a1d72397c82d0e5d1f5e40b87d68e23205c38847f7904a47ba36ac8250da91eb641288008f2b20943d647938f2a1e4a3bec7950ef91dc63ca87708ecb1e543b247378f2a1cda3fac7f70fe91f8e3fb87e28f9b1fdc3e647bb8fee1eea39ac7f70e691fee40787fe8f73203c3dc465d907219723f8c8390ff51e1e3c388048fdf1e1c3f847db8f0e1f6a3e2c7870f891e7e3c3879e8e871fbc3a147ed90061fb23ecc8030fb11cfe401873e8db3209c36c4799904e1e6234fc8350d3d20ae419869e902b20ac34f470b90621a7a36ec82f0d3d197640a865c82571c2c095401b8dba006a36cc6d900351b5636a801aa42f01b490b515d824e01ac8ae524183a64902924c11300a245628cfc66b233d472634c91c88d631a5c358511581464452884c0a32211491e03190cca17301dc85c50b7823642da233c0a508cd033604f80cc8193027c064424580ea0912138c0a304e1429e05190a687fb01dc1fe408d80e20232049c0710125031e04f80c6818b027c06240cb813e032a0b6c07302d9023e038808ea12b028484a419f8142067a0cec0a10339068e05081a287ff01dc1ff440180ee1002872c3c321c9433e02a90cea1a7046c86952458d921a9a921c2c32335490604c8125035206123b0c76d038f203c3b041c5838e1a940e251e58da20d5485051cb83ba01b48e5514380b20542201c07708051e163f78784875b0aac03681dd23ca0eb48a1474985560774195914306de0eb63a488170f010e9e1d686a3074d48fe2b88bce8f671e1c3d9510780aa441a914c05324511c8e412872282bf048c0af408b80ea046404582b3247148f614f923b822a0b4291cc31d05a148de05081eb245948d615982cca17b03ac07785948eaf1d5c12f478380ae42f2382c07100aa023a072c0e50e0a200c3c1836ca4671c1407252318872023a917c11d0966040a916c11d245712d4081522982de022a913c2b705a11c4e4018712a2cf01a4072806922cd48965858b0906c62c62911c09b02c948863d086e88dbf01a404e86df23f5487e409921d8f2a1e4c1cc521b88d213a290cd1b70405) (ReplayFast.packedGroup 6 0x453c8b5536f85664da29b6c05d019109e633587690ffe09e4178536b843219929b4c20f04894d9e2c9936581d613aa9b1c11d09d54aae1de92aaa6c3172c1f8535f813a129c3fb535d855607948c1535b8b36167c70d53598b3215fa7e9c5990b3e3f4a9abc115051603229aac1e9068206729a9c6750d5d4d462608400a69f0ac4166534d896613a29a5c2b1050e4d261088270a68f13d429c534588da11ac71953438c824d063728820a5b74b6c1f551a3a34614e299fc03f08da02c299dc53508a149560269254a65b028c15d8102a64342ec71b53158a0614aa387c4230a061c3c03f53058246049c711470f8e1e052a97fc13b227545be031803a9f0f1b2435e49db8d0a19924ebc2c706aa02ec14e49c7895a170c1f649bd820203bc1228023011d269625c933a931f07548b7816292e70d7412b834485a7045406442cb85a603b41654961a2321e324a2c37105c20d12481c5670186073a44ac3af251e16ba3f0c6cf0d4d056e097819c82ab056c01081548c97192c39a80970fc2225404c93148c97192c4ed8697131e19a441589611206185c4a2492187ba16da481d3210c0e275a3f0c7e1138e4c844eb86cd12c22376303867f0d191f864b088dd137a4c844eb864b13b6026404e93030fc21ee430385b707960f74401897291bb4c844eb856112061a9c36689c7012e026c49088dd0c320a043b187bb12c2181c97f89458b6e0f744b949218ac2240c35389451f0e24824a2d32113ae1b3c4a286cd138e192c4ed809901360d8c198877d10861ac44d24f87832a4c844eb856112061a9c36689c71f0e026404b809b267e099c72b49038132026c1ac835311ba240c49082d706661de40e386192609442615e91089f0f15843538f87039d4c1e334870a9f0f158499089d70c96276c04c809b0d9a1b3c4e38945260e237406189730c2e4bfc3da918b1f0e065499653078c96276c34b8097013618641408765260d4cfe2b081b91f0f192c04c809d01364cfc22f85571f0e183415e84c30c714cfe32589db0b2e1a5c04c809d012e25cc30b84cd08f21eec4158d851b0212c499ec11709d54cee1e183fca6731cdc0da53378cd61c2a99ac70b0dca191a999c11701914cc602e8487265f0efc1f153198f9a20aa4b0c9612632263a996c92126570d8c19853298c2e1b72993c61725fd4c962af866f08be154c306861d0ad61ab2991c5b90b6e018c1e083e2a643263c28c89a4a63f1ddc88c91a0a63b099c880530d8abe4c32981c56f0a754bf632d83329aff0aec1c84847899a185c23c464b8c961b244e389a50a2a263a325c64b138e35fc4de855d108d35fe97e86991afe1f8c32589c70ac625cc4c786170cd220aa97ecd7f0fc21f943be81c725fa186446e93030d4d4bf604b809b0d4e4bf4981c09901360d44981531b86a21a9a98cc51713494c1604b809b06b24bf614088dc9aff192c4e392fd260a26f4423c583131e19a442389731afe154c32f86c10c2e192c4e386130d4e0cd4490869b263535fe42389730c2e263c334864b138e160c98c86c10d7a182c3538d7f26354c2e0a281b49aff026404d869b261635fa98dc09d012e20ac3dd8479098a16aa98cc67b134a14644eb48478c96271c2c18847261b117c2a9484788be192c4e38583108e02542ab865f0d8207a435e82c30c62040c27085aaa6170cdc49053058132027498552fd813202742ae93188c97026404e864b25fa4c143bd87e326354c1697e864b261a22542b39304a61b4bf43258099013a4c344a292fb0e5a448498dc61712e6157c98cd30b13794c3697e864b0d06026404e930d0d8215ac98c872d224214ec4de855f26094c6604c8097262b06d44818145131d4c1630b8972a5fb4bf44909305112a026404d931511ba43e4481894505ae4bec1999317a3161cb298ac6190c954bf632586a706a24bf2988c2670c1d4c1632586a706b24bf630c88dc91731f8c29e464b8c964c444a2930512421a9c04b809b25fa0d4439988dd1206071c141822511714c16982869b0132026c98a53118132026c98889210d36240c3359312a62b240c989c82905ae462c19953118c964c3e1a786a6a61b026404d835d06620ddc490530ba5f2263a6c1c2670689192e325930d1129192e32589450132027497d87330e5a1cdc3dc9121261626f434c853d0c921a7a325c68301320274325892106ee1b042b5930f137a157c2a1854112e6360c6c0918725fd4c3e04c809d0d3214ec3f1930510554c3604c809d0ac2159c4c789bd12e64be497f93098f721f82325c69b0d06026404e809b26120cc4199835d0c961b0438588290ad61ee4890853b137a4c2e97f855f12e54c263be93078d3e4c16334898ea6072484481930185ae0cca97fc09d012e133423c52fb8132025c97d52fd8132025c1a9889525f707f40d952f989ea14f297bc06d0f5245f48a39183002208da97ac09d09521fda979c021045d4bc62af8558a50707fc94180aea5df017406352ed8dee1e8a975c3b708324ba61f6922101013a361578e8ca5cf01ac288883521e60582972c04700d60424970815f25c71c5c37a52e1835e02ba96fc565039d4b76022840d07da4b6e910807ea5b3105c2119036a5af15742b1819f0042031a96ac051018d4b4e0f3813503394b462a690948b5b16b435085a6a59f02bc9418200a59b))) (q (ReplayFast.packedGroup 6 0x10b493d94430912168c8ce815b00ee03e40748029003a40fc40b86a707460b240a8481781f203a491c433d848e49320adc06724f612242d1919d01f201dc0ad92d9254a4ab20adc0e9080a03ec274846924f6510c03384890b4646742da848b0d4e03dc03b807500e60cf498783a302b63fcc79d8fbb1d1e3f947c7810d007e091c8c9433d80ee01d4a0a8ff31f763a3c7f2810d007e479c37586f7102e02c41398275034e06ac808835b067a3e3a244d19d080a01dc211842920da41e424485a8a33b03e403b86d1082e46742d29424a33b01dca0a8e19885240ea033d27b080a01dc03880671c32385420d8e0d1bfa1b44a0a8df69c3301c4202840f0812383c6fe86d1282a37ea6fec5af005a00742b183e29be701dc0388e03081e3812033c07700e601c40338dc99c0637240be943e80cf101407d80e900ce13a2407c4091bed019e93d94431bfa019c40785bc9bcb0e8c956480f80520074015880f21860d640ac433780ee01c419b4dd18cf61a3219bcdff082a37da033c48b08fe49eca218dfd0b4a168c07b807700ea01cc0388067261e430c1cd83a302b637cc6fb8de51bae371c6fc8db71ba2143c25281091c310cd60ea820280cf122c23f927b1bfa03e495690c3289601dc03a807300e2019c6fb8de51bae371c6fc8db703aa143c04e84a5021250bc6f98337066a37446f682a52339512ea21927b1bfa11fc86180f9005600a400e815906b2384613886129bfb101407c807700e2385c20784091c36384424485a90da24ab46fe4489805a007424483e2a8930654a23c2e1068d503e341940ea4f749ec79889cb0a4a261aa22c65305d941ee214842d20f5510e038807302ee21b4a20c51710cd50262029408a87f143c436543d8d0a17b2a1dc7a722fa43c48c1800f02c149ee2cb927aa87300a400e856702b11d1604c8744a86f0aac3a6542d8ed20bc293dcf3128593dc600983f29cef06bc93d4e5f9cbe3dc40d68e769cbf06bc0d48e5ea86b1c5c8b554338cde1ab2a18c45f0c1950be155898ea85b149c28d89aaa853030c24c513586c644d2a13c3530721373e1db84509b77076c8ce4db39b6636f46d88db5835636ea6d9cdb31b6a06b46e74db3835e06a46d9527b816249ec0a552e98032001c974510f8cf6443aa0bc353282d508e022807f275b0f443cc86eaa5db4bb405852dd8cfe0c7c9d64e1f8826104470f4f319e62508496e941ea84301cc038832102f94b76262807700e2181c224508987664b72807d00f12b6145c4ce500f8a2a14844a94f31a1120c84798900f28421b1c346887110ce14843038860a84303ec07b8592a83f21c4430851b10d9403e07d80f7201d3cc6a0f9423284e508403980751e62508c3038f5f049650a2a13d41f2112509c191942b90e21454433542780ee507c287942720f150a645885151155509e03b80f9284b4ab481e542380ee01cc0388dcd0a1e385aa0fd089064221b2844d089283d5086039807701f603a42768f5b20f2105c2878952a83f418433f80f90d221b3c9569028a11303ec07b90890d8e164a844c0fb01ee1a44807c67b0b25403611e871d02c1402e844900d2016170c8075089a11241fc2e29080a113171c2e59088a83b187c356541b872a50663c9884292070d6448154178ac206540e4541581f203a4168541384963ebaa08c5610d4d503e03a8073070e0b8418d4fe3848e3f8aa06c07700ea17aaa05c0772045502607d80e909d9501e03a807306fa0c42a02c6ef0f4e104c1f59403801201faa00c60b0bc91b5e36b8236a7ff198c10d53fd827604c40e453fb86a20d1a9fcc561039d4fde1d9840907d54fd610393f3855a08da9f8c051022602329f7c49d08d611441e793ed8f361ec29f5c4c107f94fa62ed9368a7cf18b42f253e5890e4f8e1df8466a7c31a0c35f454d8a9a44ea9efc0c501924f761a990ae831314d40c453db83b6049c0b053d980d6078c38353d781d2039c1df806100754f562a790c4a7a70a9411e53d18226023a0adc1bb02b54f3e1ac81cb25be04bc89d4945869e25129e6c84910ce051442a53cb80ea0914018810283671f740d953c98d021af29e3c6d121ed4f162b285aaa7171a0c1be938aa213184c884860ca787117c24b53c18b7216dc031932ea77f098430753bd8e161ee423e53bb8ade14da8c3d18710054ee61ac80c305394ede1ec83df00754ed602e80cca7670874874c66b21d14ec66f38ffb081a3ff29d7c67d275b1b3c34753ab8dba4464175514da29a02029d4c6030b6d4e9e1ae86bea74b132c31f53a3876e45529d0c3cd20a54e7e26e85aea73b425c357539b8ace12529ccc81b272f18643ff4ec79db23b1c0d58e2ea72b0d5c9bc53939da606ac7135339a6721a7a874d0e9233d4e4640d938f8ed2467a8d3c667234e3aee2fd868890af17bc2dc484d909a215c0a2886a9d733ae471081ab1d754e363b887cea7171b2c36053898fea16829c3c70b0dca18fa9c2c80d0e154e0e14e80f301ce0b42975c4a525d54e0638593758dca190a76dc0a50146184a764c69b0ffd39ce76493751db606b47394ec99d923db29bfc61710554dde3b89376a6fb13b424a537b85ae449a8e6c03f00fe473440b5379813e02842b281ca9cc706bc0d48e62a6ef208c3444ec99d9206bc72d5375835206ac7185373857208541225371a3c6) (q (ReplayFast.packedGroup 6 0x535e15d94d583d20e42a69c11b011d53460c09300a7a30f749e854cf89be040aa66c6cd0d4d21063f188410d594dee34d866b26f544761b191a5223a49baa65d1a122664692a64d0ab25f1531e34085eca98b0efc2db54c3842216e2a2ec61d28b952762f8941d107b527441e54c187ba4ea2a5fc315297b079c09a819ea91b0ddca4654978d2e525aa22c7ff0dba206c88c94450d1152ce30094b2a97707f40db54b9828a0bc2a5bc6010b6d4c6698c8504a83b19d4a0e54b5870a0c52a59c67d0bc952c688c82f09a5315bc2b88d28a95f05144fb54ad8a3a149c66d54ab89ea4eeaa52c4f5277619bca52482fa91e145c6184805905e2012a54c14513cd529e4b08398a94b447c34454a3858e0a82a46c6cb291944a69809129233d528684b9352a93f18142f34efd87ba16f277dc3e1045a16f2779cef31dfa1aac77d549d903a4692a4dc6670cd230aa9a9c61f26a552661f08498a92f1ffc40d91a4931f01ac4c748ef80ce23baa4ac66f234d524e291851513553b6677c8ed90b3a3beaa48c5210a2a3262a47c5210a2a3022a46c60b0d85522e33d86c0a91304bc0ac54878a42148c28a8ceca90b148428a8a4ca673147453253138cb60bb2838c69b26253c36334814526713b8e78685990b3e3f4c2818ee29e1b3c34838859b1fa1520e291851518695096290852318213c362818f0d0b363b829e7c565279d4b3e08492cea36f07648db515783ba455a93bc10f24ed1d5e0ee8756a56304549585413821a50926e4c1091b91169e33a85a6a80b043ca0253ef876a4fba7e0d4131f814d76036935ca90304341005367896a4d9a9acc4a126b14b9e0f192e6a3db0a9c8f652bd89824af236fc10f0dbd437e04f90de9bfb01b46fe418983be06229e1c55f27854d862569360a4db042c936547f823a4d3296bc56525ad4b8602392e0a547042c951425b854e096aa3dc4a908a920e61548838906b01bc41a4833807e20ca418c667106143f688290fca8bf1584a3d5439893a50e2a05c1eb281550a60f5924c9be7011c6f953d18ace50a20afc06b02bd20b608c882ca24b1b2ca2f454d83d615326e8c6c71ba1429e02893d0a03f07ac968448d80b2123280ec6c722490ae615c90a69bdf407c80e840d1bdd51f62e586d6a8f706542ab5479832a51de2aa8663069551d604c809b26013f9e26182bd020537e67f382471bf151ce34b870aa8e31a5c34c89c2a8df19ac34d870aa8db19841a2546b82820bc2a34c6010d1e0be42f35467a1460a02a32c2e10625518e3dd8810a8c30ddc35f545f86fa4f82a2ec35d27c11c0e381800300264b6a974c4670c2508e69748238a8b7198c18b54598dd201fa8cbc055232d515e1d983eea8ab045c06546d7a5d21b5aa29c4c303e21aec2c853d384164f4aa28c6c90d81513e02f8158a89b19e433986771ad141ee34285e4905f41ec417544b82320b42402d07b100a387283dc41720f5153609e854ca1bf01c408990dea887014422093d0a883081c1558234a5ab044c96a543f80a604b40b78152a8730ed42358450a7d7174c9f5542f827a154489d4e779cee3fcaa12c1db22a64572a0fc04f083a0f4295dd2bb0721502e25d854f0b21502622e860c9993502465885191991502628a851d19694fce1338298a6b70d5c952c6cb07514a161598244933b01740624987933a261c28e8978933b148c28c899ca50721c428a886ca4f7172c9f952538ace073a6e4c0471b9149362a7819ea3fb06bc0849282a33b140433251658d9a16ba836c65f0cc60c6a808c47f09d1403e0f1925a9e8b11fc1f14eff8526371277bc55f092939de1238fe49bb7048c8fe4dc5803a494a033c0671b8a376a6f9c1af1be5386614780c49bfb026c10586d89be704240584ddb80e201cc0a0817710d9372e38887269b9306bc9424dc580ce01c4039814102ee51026e1c047021239da6e0c3a525592346a0a83a5874a4a922d3c61f0b990e8e1a9819e866f1dc4178415b9b823bdc2098ef880cf0cdc202802d003a019c2b1856507c600a400e815900ee01c40ad8dc508463bfa0adc4170812370a033c40500e601c40338177283d019e19b840500ce03ec074943909cd019e033856b0b5a0e8c0ad840500ee01cc80784291ea6142c4bc43a38ad616b4202900f0a1225e219bc06707460cdc4688dc90ad601c420785090b4e376c4ce4dc980ee01c42b580731c2a372c2cc850b0b4e2672468c077082e386219bc337082e0e8c03b80731e76019c1d183371b9250242b5840501f603a403b92d9102e10b4285903f11a213a26ecc68922660bb26e4c3370746105ca05433780ee01cc0388dc92812019c1d1833700ee01c46fb80e9080a03ec274856b102e01c428484091bea234626285b509160a8446886a70bde1a2c36489ab1362424c9a091a4902f1a8c2d443a380ce205c6f983a31bb1376e2cd8dda87470e8ca0a4df38d4615ac20280fb01d216a4276481780ce01dc0398071102e372403b807300e2105c7a2850b02fa21b26ecc0771be6105c2149056902f1a9c1d29414891314444ce415b8ad601dc03980711bb24d6c6e5850b1339019e033841724f6019c8ce840500ee056c21184291bfa41aa164c2a522c9056e93d8067233a03ec07c807700e601c40ad817d10da147c43a86910cfa19ec31c887310f2187c82e415b80ce) (ReplayFast.packedGroup 6 0x1914a16d42d1011593e2ca85ad098a526cb278bf1183e1a6cb2ac6172669444665591111989590e6b086992c8544462b986172221550634491a52a81594e3388d56ac9f31249a0964eaca3159405284650076064c27f85550b4a100c0e48445029a4562624c689234a3122b27c5950b5a131431f86171832305c6108573107959361b18830ac97030c9dc845f056e0b4407593ceac930d6414f8299016e489ab23c4bd014a197c27f803b01f2503431c563f8c2e469aa3bc35904ce183c1ba963f032a1584a3b834905861aec0f89292ac8b13442668cd2ac831484612563f84ce183c30984bd2c82119c1e3963eac87351469386690c2e4e12b20c37504ce184c052860f06b2030c2b38efb2772117414f82b704560b44074803b0322072a41ec83d286558fe133835905c2554c4ed925706890dd6133894486e70dcc1ba563d8aca4f1ab1dca6f14ae145c53c5639947628dc28b8a3cac6f28ec28c8a3cac5358a453656359826147c61b563389ba16b2b18c52514c958be5068519141d58b6339895297872f0c292851917552f0e5e1851f175158ae64b851f195958a652a851714ed589e34285e6ac4b13d42798cb8ab8b571441456238f5e1efab10c67d0d9a181434651a38cee15cc27b91a30d59587e366939eac3b19dc41b561b90761aba1c5c353071606341a3553189ea54c2a95c4f52a5555de1c495770689586627084d90205585e05381ceac2b196c29c56138a3a148c5e15611832a541ab07c75d0f1558368d984d4aa4f549c36e4cc9999232eab05c51914e54e369c68504ac1357143b3539da73a201ab03c67709ee15cc8d1912cac0b1b1ca4595eb0b19580e05f9252ac0318146e855ff83020722afec3210d1d57ee3288538abf31c043d79438a47f15bc91f55f78ade15c453855f5806a1402af9c3210d21487e90f8646abe3424caf7d5db072955363ff835d1012553480e55ed92c20bb2af5c6c7203a130ca4555e989761632a67c4d7299d48be03b922eabcf133499a55e5a2424242af1d2b9080557862658476abbf072496281caabbb16dc031822ea1b7436c525482f905e3032ae1d5c314a1555e1a99556abb71b943c755d9a6c6047408082ceabaf17bc6e855d58c0e3742ae9c61d0ad65432ae8c59f2125573e34086beab9b18741ae901cab971864ae4c5f10c3e558aae3d1490f4557168908538ab87145c53950db8a362992191c32321b557062b8941cab7f133432155bda76e16daaddc2d529f156e617c8344ab6f19d467555b5806a00e428055b38cbe1562ab7c0392add56c630f8640ab5f30aca418c42ab5b03bc2c951558ffe20ec359414382864552ad5c61d0d7956a6a7e8c26ab4f08945ba55a58ad61b02687c5191a1d42ae8559346ab33008c01c83e2ab27195c175551387b616f2a4cc567017e5262624c67118915096a128c112b26310aa12d4ad284a149c60354ad981a1494613537d813e029407380f526f921860338860804f02840139586a90f544ca4394ad2b3155be01a85012add568eabf8344ab4300ac10d82690205566ea8994872b0629b2a89d5a12a26566aad0cd2b1a7a147c66f559fa1ea17a2acec6d327b9566e67d85171aa15666697851b19c5565e0b68310ab2b13342688c04ab27146c61a55918a3a3022ac7c51d185d563625d84bd2a1930feac68c3f0ada30daac6c5710ade30baac5ca250a3a2882ac4c3530391561e1a38349014655faac2c0a101460d22ac1c51d0a4e2932ac0ca510a3e29caabfc2e705d200eaabec2ab0679449e3359126aaf70ddc1d4557989a2424aabbc2bd0d7d55d6080858caae7052c8a58200aae31b2c1bb86c0aadf0b9c332517580d645d2ab6c6010d2555ae3008d5aaad3506c357553386e20b84a995567844a0baaa31d4630c7d55962b99432aac74d0c8d255618c3e17c431f555f8bd6179caaec4c121e9556e2b986acaab3439c11754e389ee538aaabc1952aab0b841c38346aaa70b841c38344aaa31ffcaa7c78b073106de0fe8731036d553630e864088f313340568478aa970d7485a551f8ade5072a86c6c72a1952361a7948d0d96547a398c66b0e621cdc88c869f0cae0bb2aa4c4f70a6d551e27b8d54aa8b15cc2b78d50aa8719bc3398d4caa8319c43398d56aa7f03fc0cf553da1ca17a2a9dc2e107060d12a9cc2e12a6f19fc33255358a362f0aa99d46506360c740b6553189ee2f0aa97c6e30d1154b6170834caa5713dc69751378ace44daa94c6690ffd54963b89524aa4f4464a92c65305d5548e28c8d52aa43095c14f551f86ee51b2a8ec5710d591fc63f88818aa370d741ca551985c2545e3428316aa2b145467755138a32149467455118aa21992a87c3530d4d543633d86bcaa17016c06654798ac20d4ca3c5509878e199219bc3370d3d541e1a782e106e20d1aa82d0a3050511ee056882b0f7611eaa81c05b018d540628e8aeaa3f307f48fc54ff8a3a340aa7ec519186153ee28a8d12a9f3087417554f789fe066c2aa54f58ede1dc43e6869f0caa1412a79c3870d061b02a78c14526274c4c28254ef85c2276aa76c44300ae1122a36d46d0d81447e88f92f8a9d7146457954e985c20e141a254e7a2020d140f4819ea9cb030414e54e38ae614daa70c6770ae643baa6fd11f0a7953761aa87e0a9b71b1ca45496380ce258aa6cc0671259)))) (q (q (ReplayFast.packedGroup 6 0x14e2b66c6170ffd5b2e0a291a0ad9301841f156c78b1216aa88dd11b23415b161c0837f02055b0e2c185aaaaf70d3cabd55edabda59bab60c94506e20a1c1d554a3816e528ab5fc05701215af630782b90bd95aeeb4382ccad73027c0528496ad6f02840528558ad6b197c330813e804f0d4c05080a301e203cc94980268227044c064569381d65a4ab59c36317c95ac639286eaad5f177c33256ad89ea1412b55c1f107215aa634285eaad4f35fc0f481caad4b08ac2dc56a3839e072c09791b0aca700ec0c89586a3d347a4a97544da89a594ab50c3030cc958aeb1585190a4a3262b4fc2d72d19089e113919eacdb0894b36569d8d362fca645c6990d36322ab4dc0a101460d2ab4cc3632cd95a5ead38c3cad2b1a8c0e75693a276072ab3ec0a52cf95a462c8940b2d1f07c41a3568d86c60cbab45d2bf0aad59660c99658ad13164c2ab568785620adc3075685856209c2b41c1e702d9590e2dc96432d03018c2db526d809649b2aeec2132bb959fe0f4913aa5e700d4979567d877e00eab2dd65b18be149463a565b8a46596ab3dc5991fb959e600787f6acef048c0b05675878e119a3b5c76b05d5526e335949aace70afc1225671837205fab37c363072d59b61ca8961233d59ae232860cacd3063c2aa56678b964222b32c5cb16f5598e32f955e96571a14a52866496372cac58d5661808201fab2fc61b0509560e1129128ab03560cac0565d844a093ab2dc52718b1595e112919eaca332d41b18c78ac9f0c5cb25c1390cc9592607680eb07214216a528312a0ff41fc70f9084ac8f2ebc2918ba8ac87184c8e985b8a94b0b8ca52511180ea03e4888563798d644ea900c05d240158d65d88bdf0a422f2aafbc1ef02f956560b381768b4b169430754a585ca00eaa50c4b509cd46e6160824493630d8c89691b90661265e4cb85151361523eb1b8a44a90b523c611851b180d518e0b48176a7fb31ec8cf8c2ca757198c18950718cd641c29d0c52518b54e461b1832ca1b757dc53d857314e540a6a4290da9fc72a04771c56d14f137c67f88fe31be11c0e0378702963f01840ab4b1d963a146458f4def86c60cb48dc86b29a5331c42b98c729a3f1594a664d1d8c2e3192595d19f1655343609881330cc9341e300867d0bd5331e1728312991f3fc41258df098df159c24b4c6b8ac2154a601c321062524b69c891a48b4b24b42dc822b0b6e018c30983bf0b4a02941ac8c6b0ac2591c35386d31806158433e940d0cca4ff401d4c038b4a184c49685b70b72018c1158c6b0ac20efcb2384bd014a18e407c80fd0076064c6014c6b877e12f4052835908ce4f942b393b9056e0b44074803b120604bc0e5492dac9216942da892d296e4ea4a43492d8c2612f431c822d0456169430984bd014a187407c80ed01fa0adc161892d0ac2119401d819309fe300e2c98554925b4ee4275861328ee119c2c88037078e44ec30993b9218a0d6414e80a70b6a08b410e85ef089a51dc496867f0c0e199404782d51806331c0e18c6f18d6343464782eb0eda1d9c3729097224232a4a5596450c8932a663290451a0d323e7718ca498d71a5c16a8c8f195231ac68f919f06c652843b34c8f8cd6185c9d54c6f8bde323c6868c6f19b213446f7903306563e4a686c4cd0c2e518c4234cc78bde1a9c3458d1d198e40a42b785711a52591468693a119cd331e34b866b198e0bac3b38771212e1a7c30b8c6b1a3e41161b19352998f32746618cc7197615cc1f390589a3b323c175876d0ece1ee489088471a2a424468e4c8f8cd6323c6918cfd205f1a6c624c4cb2ca9300e62494a5180640bcaca856f208940be5f78c27183630341b183cd205d300e61c8c1918163094b228c02a94b2ffc5fa852117f131266228c13184230b4aca8c03879a40e2417c82f184d24b610e86d324be070c496866b1806590c624919f191a3b8c63c4c498d2e1d9c3b891210d3e185c6908d1b29563422601c66b1806195c32982d70d12206c62487ff107a185c633857318d1312659c963f18dd300e175877110465502496c92d2c862fc46008c1f18860d8c2669032925b3124b288bff18062ff4a528bf88b4b184c25e80a528ee0d642b286a72c9208ac116964b125a16dc1df84670b4a1a14317940d2cad16962db83bf097a119cb238565014a18e407c80ed0076064c2aa85a5080607249e0814d22b21122496c613097a5924a3b964b045a08ac10e861d0bde16d4b278639275224b2888c07301ee0e44188492d86b21594a6680a52c6a24b44b1911108ca595a888c467078e276c16a911105d61db43b486e50f1619041ca861718da0d8c6935111a22232fab26c6170d3d44466558ca1199a132c33b9110925b0294b2d84652cae019c4b3892d2c9a2452b2bc56506b200ecb2b8193016e072ab2dc467078e276c16a82eb0eda1dc437288230c821a248d286170ce634529e7c103016e4f3ab2bc5652cb6040ab1ac3590aca5334b1a8bf11802307c6258c1106c6132c1ca95db0c8958d6b2b9634acb7063c2c2803b2cb313fc2aa5657aca2595ab1ad1a52c69595e6018bf70c2e558ab28c82110461b943c986410c2e0e54610836317cd593e30984bd06b2159435396490b6a17bca3b964b045a08ac10e94cd0c3a03e407680fd0c5e1824b28856508ce00dc89d81c9028216542d684c52c9e) (q (ReplayFast.packedGroup 6 0x39ae05180a105c2440272fc1ad1cd536f61ae952c9b6b36d46de4ded9cbe3b326dbcded1b6e09d46ee57a98b2615742ac57a7814602841c3952c932b26bc4e7851513295e960d58200af4745f41f657a1814602841a88348af3f0d3c1a44fed8d023fb2ac3c03709fa4bc4b9d855284c70d44ac382632b45561e01d819b2b0d115e22b85810aa50ba601b826705d24c443099101097a066c233579d84ce0d449f9829f022a031abcdc6670be24e12bccc28b0dc1495e25e9256af2f1e843e95221a4425bf2bcac6f71be55e4e9108082af23165c275578f8f421e5abc6c48b25dd4bb608596fd08da4bb2bc5c10f25b55e2658081451a795e1e2918a82af0b04540e7578389c616bab70ca2113da051453250db809a5b827f1d0db1fc62a1abc0c68506355dfe1a1901f0cc95df60979428aef71a6c85a57799a1a00ea9d3c3950c3a4e9ab00d60114d15dde33283050bd95806ae1960b2c022a12bbac26322013fb631585e49bc7378c20b8fecaee71874322577180b20332bb7c62b22495db634c86dca8d31b1ca34901caed7132c323545f88be517abb4c4c309761832b47c1eb2d1d5d9e340862b0bcd3d7e0ed81df1ebd3ca60ed81d303be3ca2bb2d50d251e4072bb1c56f286555ce09181d52ae55d862ae8565033d5d7e352829ca7db0ed422993ed07a1044e0288112aa2354441a5575d84ce0d241a2813b2852184a7b5c6690cd6287a738d75d1ed639c2baec1af1ce139560d781a91ca95d6e155823aa757197c9d5547d895a51f2bacc50f2dad4eb602283b508de4eb40838080ad8b075c0888708abf712cc2004f6f8ade425c89095fb0d593c4636596c50d8139d62e385cb1e21397672e81ad035239d272ece5d035e3dba766cecd1c695b667618e289dbf49ac76ec025011d3b2e76581ab1db93b3676f81ab1d993b5625696d89d873b0c0d58ed4adb30ecc20496d89ce339c40d48e589ed706b47b549d193a2191aaacc0552ab15d5e30c9334aeab010c03f5753848a0c0410b57519a1a0542ba7c127030d5d361ab81caa6d74dac138574b8976153c9f157498a665d1e25d93e2ae8b143c4f65743a6d6445278dc1d71e355d0621783faae7f00fc03f573d81d603fc274573b83d60672b9cc30b05fe0e9ab9bc09b0132395ab9ac4a3095a3aa290cc1d5243245aab99c207046d01260d5804901615cc63cf86fcae5f0d6468f5269822249a2b96c6010b715cae08c91aead0704d4b41572989720f0c2015727886e023a97bd2f707da004c00c9168a837506c9a94a3d947a07f44f649f7948e2a1c0fe89f6ae4b0adc8ff90c6a517103c9454629895e18a2b91c45f25e15c86120822eae3f12ec233571d9426148c506571bac5e285ab8cc57b030e1c943f4571786f60e9ab8ac7fb107d5c4e2328552ae230c741d354978cce525ab87c0632cf94cf6241933cae1b1b34346570b8a6a3deab84c3b5009e006ab83c1b9033d5ac60208125035204340c396b100fd5c1617a83012bc55c0e0f1850b2ced5c0625593f6adff127c28793f6a457046c03881f124555bf625283b707d55bee2179274adf304940e98186a543108c23792a0adef166c0ec9480adeb04d4a14470f80821c3ab75c1db02c15b861d984092b4b140c1e752e39be64b8c0af5493822e12c424180c7004a119aa15c31d280d508626687f2a6835bac3c55283a85621b2798c35d2b49360e1af8394932f127c8b64987891201cc0388d83130e05ec4cb887526823cc24cbc07300e205ec28e886c930f261c2448997250615c428a8f3113214a0e4d5897906424a0a8c3c617230d360e6c18997932e12226c1c4891b0615c479896e09b0700a400e8157091225e4a4985232842360ab79c07300e205f2a49c4891e62524a895d12b23415bc6a0c966eaddf0d4c1a356ed895a081cb6c56eb8eea5b92b74c18323915b9ea468552adcb0b5c19756e3821a07fca1ed18f00fd4d0643c857110d9360e4ef85711355341e07b8029261e1a9c1ab819c93a34d0434449cb9bce172c70148b18c3e3d5a244c48911612716288882492df01dc03a96a892b70d446c14489adca1224438c07700ea341a244c48901f603e431c88711396019caea895a90e327142fa84890c3a01dc038867100ce3aec4ad88210dca19043228617098a25bc1ee84448913019c4ad8871139650f44e285f51e6215aca8689d100ce256ca1e89c50c3e01dc03986071ec21224841543d80ee01d430285e890e35b8ca1e89c510e244944e848718ce23aec40c909700ea01cc9a9835d06220c7443855638bf61864ab1543d80ee01d4a1e56e380ea01dcb7185e900ce256c30296e4adc703a407c82d1138a5b8cb72c98713955b8e03b80731e6215aca8689d10c3e41042448f42adc3261c4c8851513955b7e2f091b8a80b127ca0251ed83ba47b2abdc6cb2af531be0618c6eac3f158cb0f56dd8da24f1286fc1f121bd4fce1a893f2a8ff10d4a3f52e182124b82a45c6c7291559662b0965899171a5c64556db8cfe1b34af951e1855e47828b6c06b22d950ee035943aa8d319f4a3456d98b9645ec93d56d783aa59da96dc41f008a01fa412d405082643c44128017000a4b6a6ddc0991b755b56a5391a0ada71a7413cc2792a9d5b4616382c502055b0e364855d2d85522e33d86bd0586522a31bc6810c6e1afab67c4f70306) (ReplayFast.packedGroup 6 0x459e7168db1021a459c71181eb1c7612bcc3181d101ee03c40349173049a389c717820f06020bd4332813d22de38cc8f193712cf21ba28b9ce311c7604340e891730f0a4782c33c0fd0bc24da2381c10d03a203ac07e84190a2212ac38182a71c5a38acc32c2870599459ec318db130ca38d42569166b0cb049cc318db122ce128c2548e391c6e0f0c0e880ff1b624dc4719842f21e9459e093809903a2459ac31cdb101a60aa41578e2b1c6238b40f681e91c42388cc318e27008609348c95863870a4d2abc9c5c308325e4c1f858618bc25f5291ccedb2472617ec088e30a4730abc91c5817855248e67168e3f023a12dc90742398832092c2e38238888712ec71d408b82320acc122844322b2022c0bc44439c42046415980571c5e617c91c8119012638e471e84430bc2605ac2fc0571c66170471281191c7a1084c2f8093086e38d428797e121e6515ac2fc11924716176713985b8b6a38cac2cd36f3062389ac2bc3090cca47bc09c8500b0ab1274c29c3b508a561461db83ecb09f003c8b5584d886e3b7485f584b8c7a38e2c24c405084a0ff41de8e32b01b6034274500d83c201ac008918302ca464400a823c8023003c008900cb08f0a8c1598e29041608f438e93daae67091cb995845b08a3882b25c1372c9561161858e30b08718f471e57fb85f638babd4c1f10d76182cbd48594a1934304719811b011e432471a97fb30171e9c8788162a19301547138e2d023238941248e3d004a432485c8e38a193602c24e809d022210e48668093011e38cc9a2802527d638fcc208e2900da0ab471781711c42167c20d81d52191610621c85db137a0ff2c1fc0710232040ac1ece25010e01a403c810502fe0bfc18e82fb1c5238c415581d70fee0cf404d8e27307338acc19c28705955d6e0d3819ca457047471c8e25020a03bc0758e33268a4b6c20f86e90de61e543e2943909aa14cc2cb859d0b1a38ea90ac09b054e460a043c0872eb542161528e2d242a38aa043c0871c7260e47188307061e421471a84ad24560b0c71f5085a57242e2043c17100e6127c24e84a31c6a38dc71f80a507865ca487298330d0a17840439084aeb7126c6d8817f05fe0c0c17b82fb1c5238c4bad9839049638e471e849f094638d471f85d32bc55d6e6d880d5093605fc18182f705f638c4c1c8e39093e10a471a80852bc61ba42e0975ab07360e4c1dc11d1c5960e60b4807301aa126cbff8db102fe0bfc18182f71c5260e471a95e325721704935842f086a38cc71e91e304961ba4badd15b2eb560e624d84a5095a38dc71f80a5020660de15b8e2cb06b0f0c85c58338936029424f84a1094638d471d8e3f078643d4044928cb063091c71782ff1c5145be8f7916eb05f6054717582b881e60ac716582d86a64b7ac15c111076e12740388119259a4d14c158e3b305a075c0ea81d31c62388471180a1251a4a2c71f87c122fa0fb42e5830b1c5160b6966934502320444037849d013a167c94587bd0f861fdc39f82a322a34544101582ba59a4d14088849d0b3a13543e0917d304d60a69609438b04f1424b7e581f842a083cc0f982586aa0a7ac11c39f1c5d60862518e3eb03f0854107972b0535607601c8241080548ae255922b1c75606e9fb90c11c6560660878080b02f18f471f581585fe3882c09c2ff1c5d604617c8e2eb01f0edc1da8e351c6649ee21997c08033172c256917d23220fb400c927aa8fb104ca3e522b894a127c71b8e39014a48aac06c47f1c651bfe2e286ff229b000c008914cb017439471b5809810a36c2c03c74d1c4160161a99252b0074dcc7155735882e36c28bdd17b1c7a0924713929b1c5d45eec008405259a38cc21c84411c6a5cd42e583b322f620e2c00c11901265ffe0b88e2eaffb3b6c31e8e391c5a0ad441357fb8b960ecc25683f2aff34c7cb7257f7852a4802bfac43127d55fce1ac80b7039d5fc61ca89612acd3ed62ce8fb4afdf27ac4f8852313e93b1e7388ec6a2030d4488057ed9e5609d47214ad38a46051456957eb996a2b540a28c00ae3b5c7450b54afa95e29ba502ca0d13ca051450256698ac259a2bf4c56709215f9ebf38f0908de38e2bf3c47308d638dabf2c3b3138d5f8e26096df0bc200e420157e183aa143c0b157df824645b28e6c10723995f7602c8158afb71efc3d78452afb301840ac57d78d56336237fc2ad04961bfa4f1c9f913fa05144f157d58982100abe9d37326de0a7abe8c16528763fae00b83ea9bbf377c7f59005048e38226efd7d1049609246ef57d19fbe09346f35101a20207a41a25689991e40aa7e0cfc11bad52bea578a2a8b231644b448102af9f27a4be6c9eb0a2e27b2be5c61b05055f2634b869b18c556de33b95b6abfb19fcafe57c786420c42be2d2610df15f0e08c97c180ae023a2a0c4850a825d1a83cce1b083241e2bdfc3632ef55ef621785b693431e4c8de497d92fa146429189a092fb25f428e898aaf77051489357b98aca4912bdbc66f106d5ed62b5938aad1303d407880a501425a22bd9c5012a715a6e1a7969aaf63448c29e57af8066100abd6c0a501461852af6c6610bc94e4e30c90b49ed302b423e4f6385ae57b2769ced71cde06b47b44ec1a7263b02734ce691ec606b476953a3894a4e8abd5c4f70a715ae634d955183fa55429bed37d07ba5ae2766c2e12d35))) (q (ReplayFast.packedGroup 6 0x44471243f38b82176471a81711c720fcc6d88e250c4e10cc719859f0bb238d4b9481711c7238dcbf383b516635f6c26a46278bb238d407f840087e7189c03d8e29055608cc718917307e5189e2e085d91c6a01ec71480ff0c4e38cc9558e3d04962cc400191608c4f05c471c807b1c5201b40e892db0dd21c5c3fb8099001e388c8b581e71c41176631385d88fdb101c94445d982e238e42ec8e211c4a07bc71d859d0b5a103c2848ce88c4f05c471c849f0bb238840f38e230132074403d8e2900da389408881ed1c620aac91987ed230645f40f78e3b01fe03f4202850926b20fc49b086a90b8218e471f45d99c4a143c0b88e39081e127c03d8e291ad604442cf97e10e421eac3e287db07e24d8426a852f0c2e5e6a0b8c07b1c5203ac2ec8db11c4a472c71e8e2d02e209247178e270e0a4a6c21b86271c4238d411bc7a721e25f820b8c5d91b62389492d872102e23884bf08e35086e478a0b8ce2d0bb236c471792f7239638f403d8e2901d607b494d81711c62389c8ac82ab040e009485f8236a5ef1d3c92dc7ab23c6189e8e58e3d0bb236c403d8e29080a10dc21e8e351c66171ca2b85090a1e189c71d52178a1e388285fc5c10b8e42fc71a51e38bb236c407587050b72472e2ec8db11c5a110407f80eb01fa0b3495684ed23ca5cf2313c1ef1c4117662ec8e311c5e4adc71645d98bb238f403d8e2903a203f415586271c42079c0f78e231c76389404c810d1c5a478c90b87392395485e03d8e2900da07449af87f71c6e12bc2558e3f1c6a10d41e193eaa3c70e4c95651cb8b36080a313c07b1c52074431391cb02c6388c0f5850b1c75189e03d8e290556074407f80fd0e3e43c43c2914723c6091c7138e2d25864ab414383931c4a38ac1b6810d0136082c9e986a90c4e17048638e3ea3c701ec71480fd2882485c7138e2b1c5a1c0e14392c28bb3176437fc10d1c491766381807b1c52092c0e886ff1c6a171c20c92f7055638c42ec9173a29e021237fc6ff1c6e02743818b3180f638a41258b311c7610b404286e90dda1c5c9ae8e3103da07a47108e230a164c14b7546ff80f638a4125870303a24394202842f1c66011437f8e3f22c20a948b3c60b1c55458603d8e2900da07448b080991c46079cc0346ff84960ab437f470380f638a412580ff01d603545988e3b094e38dc3818405084a6032381c0d5166238ec2558e350e061ba40424b3180f638a40e881ef03e23884a1b8e308e07456c071807b1c521c0c2e0823a8e07035403d8e2903a22cc471887031c7607bca1b8e20966307c471d8703894e5ca471b45d983a207b40f481f11c424c1492d8e3a87e707b40f491731c4101eec0983f300f6459c07580230e0501ee03d8e3f1c4203ac07e8b311c6a478c2e08245004600e42ec808e966303fc07e981d07df176c122407b80f60fbc075802326421c0e8ac80ff02f20bd41808703303a4ae4c2091668e0705e47108e2500f638d428797e10e421eac3818e3b0956166cc0d85ad16d51c0e71a830105ea0be403d8703042a4dcc1f785c11c7e478c2f2470383d6388c7188e2b069a0cac598407bb05e1c0c03d56798e421eac1f847038e061704b3c85d50bb638fc71a91e381d643347198e2501fa478c71c8441012638bc716831d2559478e25683b30222101c8f183ed1c621e9c0f481f121e24c148078e3aacf309040ae9167811638b2381c0eb01fa091401191591c5e38b418e972a8bb338948669841088238cc71a8e392fc243ccb7f407b81fa36c403d93691c4e60c41f9ce211c5e0be41f9407b8e0638f46d885c10baa176c2ec8e3f1c6a12b403d8e211c4a043484491671c654fa61668e2ca2cf03dc078824130620c240b5916f1c4d01ee3818e3d0baa38fc2ed8e35095a36c403d8e3b03e20fce8b38e2480f738d42888e3f0b8207440b187210f564dc41f9807b0026005c8b682af30bd1c0e71782ff05f238843818e2487df03f412285d51c7a5b7c71a85c103a210549f481691c42143c0b1872121e21eac37783ef28ae0fc40048e33093e020c71c90c11b614fa6b6f8e3501fa09142ea8e3d082a170407593e92cf238ec0f78e211c4a1c0c28797e122b21c8402b87ab28ae38cab3cd6df1c6a14244ff53e983da07c47108e3b0a1627fa990cdb103a2083c713804327d24c8471881ed03d207c47128e21260a38ec086850b00fa453c0b053219c4a085471582a706ba36c410793e90136389c021806903a204348b08e2d2cf24c8471d8e3d03de1c0c710567989565f8c71a53e99c4e093471e93211c5915fe28497010afe1fb43d353718a220fc28b3c7031c7a36c40868e3101fe459c7168e2f264238fc8f18e350bb65c12990c0eb01fa175494b82d126e660928f1c1d1055e12b48f185111c7607ac7119305013245b28f1d43b131e026c8f0c0131c560fcc2e09372a2cf1c0c71e8db1021a03f49f493691c6a17042ea8e3f095a4224c2d47039b62043471881d101ee03c48b38e3f1c5a47841268e271c5e083c9b7986706020bd42e08e350cca10643818e3b03d6388c982915d26e21c848788e330f561bbc8b7807f09fe002440f83ed1c72129499051e19b6204340e891e11c4e010c8c9807d1c461ba40f587171c76142c0b151e1a2ce38fc6d8810d1c62619c71a84190e06021471d86e903d61c5c8b9d15d1c45) (q (ReplayFast.packedGroup 6 0xa4017807b0206209cc1f81051c7236c471281d522d645b4878809900061bbc711807f027604f4202842b213238f240fc81f1c7e17841225251a32249449e9572ba56e38bab82d7fb1c615bb603d824b1c5a60fc6d856eb8d6e1992b6fc029005e01ec08285d9020612dc71c45e38bc61992a20d83b1c710626b6f8e3f2dd638d40c480e3024200bc03d82e52dda17042ea862b0c5a5abc71e813909fe38842ca8e3b201e4b9c3908e370f56182c9b88e2b0822510471c56ed83120a8c01a8244adbf0abcb6f8e30add70624c2f8189006e0abcc308e3eadbf60440c4561b82c243ccb7e49c5a5ce38820c4ce29054a38ac1558e31138a0d04b0d82ad1c7e01ec0c48e3b0d765ea427f8594831338a41528e2b055a38fc3058e37055638c44e283411c460c9c716807b005e0a8cb0d983f1b6238940718121006e14d40c487270e561bb43d9845500120edc71a955d080a45ea4e2ce291c5a01ec01782a32c3660fc6d882ab1c6200a47128103210a38e41528e2b055a38fc07180d3006e00d488a82c71afe0b9435d943b0c5638ec09c97d51c42271471a561b805238a48428e391c5a0aac71882ad1c7e034c151812100f6130c71d961b2dbe0e441728e2507260e7c2ce964f061e486471056df855a38fc25e8e37098238d41db84c31c760a9471582ab1c62038c09083270682388c29a81890e565a863d98454ac370ab43188e3ea10b0ab471f807b096e4212a20d817054a38a2a1dc6b90cc9507e0f282fb1c614bde25092f6a80713fc59552f780d2176497b53458072100cb9497d507fe38dc9a28e3ea7d7078c0f29844a68b12fc71d849b308610e42188db11c664d142cc83b52fb6423a8f3c61d040a00e401185c10d0a09042f38e29105a0ab411e8db122b61ba49b08e390bb24b6c8f3985ca6c310d4935481f894612b42548e391c6a38dc052882681170784376806b0bb2485471586e90f42057400780170fee0aac7148e2d011636c49b985c10bc2207c71a408b842a4dcc2ea808aa6bf078403585d926424d7c37486ed0f421c5c8b5800f002e3b7471f97e31c6a127c40f92150b82600a9afc5d925b638cc8f7807f080a104c2158e351c7a176c1ff532183c201ac2ec800300120014021916b1c4e1c8438d936f0f56170440f8e350bc238fc76ec4a3055e460a6fec06d1c56026c37487f70e0738c40eb8e2484b71ba43d086eb080a4adc21a843b1c6238d471982ab07661c0c715820b1bfa048412d82b71c7e12b42e583ec84b71c0c71592b71c621bbc39f86e90eaa01ec95692c3072609cc71291c304b6075c1938e232eb607fa381c2b10e0515fe2ce81d91c6a127c76e861f0afd3b762ce81d90ad638d424f84c50c7a38f42d685090afe18944cf8edca60b38cc71a83b3093e01bc05284050bb201ec25d93051c7e38949908071023260fc90787a5056a38a47158e310b96075cbd19214a64302949828e3f1c6a38cc6d893210b82172c7149359a6e6183a990c49f0bb24222982ce351c66389403d84bb056e60fc6d8849f0bb24c142e09088a60b127c03785d90c1649c47158e310136075c15392f7a3064a6e37692daa4b738bc864c2e502725a8276ac4c100f60adc76d983e969f110408e807b00e23b6c8cd8e3f011e00949668e3321a6389c92d8e29040e2d3c9358e34969f38945a78e3b03b23b54c008e210a22432292dc11d0882024cb9591e3863a38ba8cdc2b72335472e8bd8e24a3034854715517b821a01fa8b0d16122e70764712516188261764256806f0552026c91987f70e1243c437487ab22c245cc2e58e2926de389c021808130b238842888feb9fd6403a8b9c09b055212b48b0806f0bb21c1c8a387090f56104c36d93711c42616441c8e28a2c301bc2ec87090f561fdc37484130b82500c40f50bf8272276a76ec5d900de4b347128e3303b2101c8c04e758a9a5dda6b5c2a904b90db62e0836d1c520acc16882cd0f030d54be9436d8b82127c2ec806f00f6172c71f84c3056e431c93886a91c620db43d281031c56028410587571c450db615580731c420784a0a839306da1e048ef871b309e48ca5a7c3f31c6a35ac71e84151c5a01c425a811b00f638f476d81031c6a483c15b8e291cea17a43138b4e9ad7046c25a83f31c6a3894038807b21a6389c71687a5259a38ac76d8e330206483c94783b308120adc7148e311c7e075cb76917b1c42143c864441da8760faa1f9d27307e638f4012882d1c590fce93983c31c6e0ef471983b11ad638e4bf3849d1c7210742ec8e250b3e13543e0879b283e0fca6b5d27302363b723edc07b054660fc716462784920fce71390cf1c5905c68a393d280f70fcc6d8807b080a05c471c80eb2f82106c71943f380f605c42148e3883a34b6c719407b82e238e403d84a11c7607bc7108e2503d64c142ec859f22c2486203dc1711c72176403d8e2903a235ac1f98e250c4e42fc71881ed03d207c471093051c761674285816502c20ab439087c50fb61fbc26a852f0a564d6430b95290cde586a85fc1711c7217641f986271c4a01ec714806d03a20aac919873f217e38840f78e3b0b3a080c8b0c0eb01fa0e4c1688e2ca17f01ec714806d02e238e42ec862703a20aac8c19191047a00548b6462782e238e42ec807b1c52026406d8e2303ce07a40f58e211c6238ec285900c8bb3) (ReplayFast.packedGroup 6 0x474a11dc3f31c7a08ec2e085c31c6a612c08d984c847715fc71c83ad1c6a12b41f98e3d218238cc20583b307da1ea48a3874b1c520ab408d83f31c7a08ec9e982491c561e1e7168e270e9f0ac4c32474b8e960fcc2bf8e39023638b415982452d4a0b323a5c3ad07e6187483d4749a18216ea313c2cd04e635aa221c4431c6d0eb61d684b31c7215fe1f99842875b38b41d683f31c7a3b6c3ed8e2500e201ec08c87a5307e483c71582b51c52026c1058e3100da189c0eb84371c7208f42ec91911db90eb676d807b075a38a47168119241d0eb671683ad1c7615fc71886ab1db61f6c038807b02321e9471582c90e9e1e1c314457f9db601ec71682b5307d0eb61f98e3d1c4a01ec1d681d72ffa38c21d6ce2d1db61f6c038807b02321e94c1f8e2b056a38c4164874b23be1d1c3d78119000e01ec1d689bd0e9215fc1b749bd87260b243a3917904160d8c8f643ad800e01ec1d6836b0aff388c193913b0a66153c71b84a9301e1152009c49f03aa103c287857f00265f421f9c3f31c5915fe2078de4883b10e42ed89bd08010fce76d841d07e638fa20ecb4f1c72389403d8ed5201a38d4c158e3687e73b6c1f992cd1c662d3c71c8e25087238d42bf982b1c764c1471b43f3a59a38cc77f8e21083a143c2858e3507e638ea20ecb4f1c72106c712859f0946176477f8e2103aa33a42d683f31c6a60ac1d9841d1c6e12ec3ed4b4f969e38b2806c4bd056e60fa77fc00700f65ffc0b64de583aa143c20e48d1893e101c91843ef91a2130471f9843268a0fba468c8d100f64f2a6e0c07b097e38b415988d12795265e03d920f11a3047471c871f9c5e1c7617f82f906020bd4710935f1c611ade258860c8bc738ac0eb921483130624716430d858217549e5425b877a5fd20c4ce3d096e047415b818904b605c46e08e2e84b717547148b4f1b621704202843b1c66011471792b71c4a38c4086917b05561ba412d915b2e66389a0c4c2b7023a38f425b807b218e4f2c7148e2f255a379495b8e251c620b340eb82ab21f205c42028441087636c4719810d008a01fc12d8e27053e091c3d28073300d05c6274856309d9034608e919a805f36c40178e2d00ee38d42528e3701aa038c03a8e291c5e03a424d833d1c4e3bfc46890c3090213aa017cedb00f638b415b922c800f01ec0178029006e001c71a85e31c4604ec09e80d1093612b425584a5093e38fc71d8e371c72153c23386650d6e502cc1b961881a30c3471d80d10e3a47842f18e23000e38d492d8e2103120484014802f00f638b491b8e391c4a07544128db1307e12ec71b809d02c903468f089971c52001c71a925b1c42062406892171c7e172c8068e31056a38b2068d1e1132e38a40038e3524b6388409080d11c5a0adc15881611c7e38ac38f85cb02e1485e8f0925b1c42062409082c3057a38c471581e1244547b68e18273059545168a293d2932f265c1598e2ca3c3001c71a925b242d265e2f18e23027a00dc0108029005e00d459582448e3b00a4017807b020a176408184b51c710c3638e8e29132e178c711813d02760c3433249978e3a38a401a89971c5a0acc8f685c10489265e71891e1000e38d4090925b1c42078c28885e31c4604ec0c48165132e38fc18a86830d5626ca8f0c0071c6a048492d8e21201e1c843d5871b0e3a38a40f1851100d606249288165242a4782928c5e31c4604f471682b32ea617048f6471d9c5a001c71a92511c7e172c38e925b1c42078c2888189024247b400881648e3b001c71a925b1c4204841588e2b0e3a403a928ce2d24b638840f180071c6a14440c48121056e5b7c0b2899781360274715860b1c6d178e71685e31c7e496c71081db0132001c71a8189024200a4017807b056e5b7c9288103023a265c71c52518bc638fc92d8e2103b602640038e3500d6062424d84bd098612dc3848e371c7638e43d583b70a22103c1f545e39c5a49440038e350bc638a42e5925b1c420ac4715850f308d4a168fd8e36a4a3001c71a84ad0bc638a42e5925b1c42076c04c8189024245b48f6c0071c6a496c7108121005200bc03d81050bb2040c71c84b5096238ec9738e368bc700d42f192851c59178ec0885e2903f1aec85e45e38bc638f440f85d91c7238b45a7914d8dfe36c240fc5e31c7a17540038e351c7e12b492d8e210132076c09081890a1e05922f1ce310302001c71a925b005200bc03d85ef0bc60b0440f849b093e5104081481fa4b6001c0c085ef0bc60b04b6f85c11c42076c04c8e3500d606240908037004200a4017807b0e0e1c2491987850f5643c48078e3b0986040ca20841107da0edc71b881f0d52500c2ca481fa3da459a2f1d6b50bc908d62598e3883a304ec09e85e2800f496c71081890242001c24d84bf097212cc71d8e371c72078c04e85d90a160592003c03721ea001c7148e2d006a01ec92882b3103d001e0e88db1229a43c4377871f228e001c71680d524a1074621b8e391c5a494476a9820800f10140c48007049638f421a843103a238e2003c081000e08d28a6d25b1c424534965c1d51c49453692d8e21024245aa881c24b229a440a928d25b1c4201ac0c48121006e5cf415b82b3056a0ac471f8e291c6238ac0f0809b24a2460c2ec8e3921ea10d471e85c527a6451c38f92ca8e3b1c749e9573da4b638840c48121006e))))) (q (q (q (ReplayFast.packedGroup 6 0x35aa0b8c2b30bb64f2a040c2391c7a039425984350101039603282391c7a38d407282c5031238fc186840d010305c4040440d887638cc1d9823b1b6210ec7198045080a12b41f687ab0de6472a1b6c171278e13b2186c36d047238f416280e51c6a08ec6d8830d1c6e0eb4719840d1c6a08e471e80e5058a0c3471b83ad1c660ecc0c48e3f095a019411d8db100d20fb48be972b05a238c471282b1021a178a1d6c43b20210c3671a8239058a062471f84ad00ca0edc18683ed0f4645e416882cb056209cc715820b1ad50c3611d9734858b039471a806500f638e41628e37061a38ac05187a5241e38a41d680731c4208ec6d892cb0dbe0aac221430d9c6a019411d8db11c720b1471b91fb0f52451c18693d31c510c3612b82c501ca08e471e807b061a18521b6d1af1c510b1671a8e39093e08ec6d885d901ca01a403d80a5241e38a41b683ad1c560b4491382b51c7e38c438182c4875b01eca0a87a486db039403d80a5241e38a471a806506da38fc8b3849f047636c42ec80691c5e0e7c7188703242a46449e9436d893e08ec6d885d900d20ab41d682471c4e38bc1cf8e251c62075c3a78e2b058b48548c8883881cb38d408080e505a2481424d8065047208ec6d882c51c52389408684111c72107c71f84c3097a0db471d8e3722fa02749ae8443b04638c220fc23b1b620ab41d682471c4e38bc143839f1c561c0c8b086df0885104611d8db11c4a043424d810101f603d4034800700f648b425890851c7638dc0ec809d230645f441a8e2123c605b21d6c23b1b621764a3e436d847636c40c484bd250a38e2162d2050d4a08e471e97d30baa08d435b8e38846b08ec38f8db081cb04041688081874a38ba032c2351c52170411c8e3d00ca489c71f85cb1c6a02044d280e51c7251fc2c784b302e2125a072c065244e38fc11a8e290b9638d42e08081134a38dc11d8db101ca44fc71940e5898a12a4022841f2fce4fb2040c2391c7a01949138e3f086a10c471985c12e5238e425185d9047636c471b97e7076a114c94d87b080cb08d471485c1047238f411d8db100ca4a5c1668e3f02020a8c15a82b10b9638d49558e33008a02044d28612810308e471e823b1b62101421a8e390bb2128c6fe91ca80cb08d471485c1047238f403d82c5075a38e407280811c6a01dc0328e2b01360a941b68e3b097e5ebc081436d886238cc11d8db122e64bda032c2391c7a10c403b823b000e01ec14387a500ca0fd49a290ea810303942028239046a38a416283ad1c721764139823b1b62172c24f836d1c7e38ec2088e2b0c160a1c71b8e27048e010c04086e90f42609a208ce3b0bb208ec6d8806901360a9410598231c6207948ca43f38b6a1112072c239046a38a416283ad1c7209cc2e08e3d047636c430480e51c6a172c209836d1c7e08a471382873046536c8638301897a184a114c247040e010cc0c82290e861bc2072c2390b8208d471483ad1c7201ec4d28301097e03942608e3e81cb38ec71b849d013a17641c9823b1b6201a415698231c621aac0f280e4860301dc1808102875b170471e807b031238fc2e58e350966209c21a830180660ff211ac5c105664dbc9b982351c724ab4c1282cc846b17049b98e2b00f60c0471f82b3279608d471a823b1b6245841b68e3a86030acc94b878105a108e611d8db11db608e42e083f3060238a44cb936f075a389c02182351c6a170c20c8e3f010212f426186e91c6e38ec3d096fd1c5e1444c0a4235856608ec6d883ef04690c0611c8edb00f617142e38e3f1c6a093615b922e847308ec6d8823900ea38a412588b7047217bc4b742399db608ec6d8800700f608e4208824b049a0fcc7148e271c5e483c107830105f2126c17a86ff22de38cc212857f211238d22bfce331c6238fc25f84b909660fe471d86c509265f9cbeb4411847238fc11d8db100f6104471485df0f4a38ac8a682c922b61ba4042823b085a36c2208c411047238fc76d85ef00f6483c24d857f1c6a57b436b8e39096212d491c8e371c7608ec6d8809d08324fac37f86da8daf08ec6d884191db6001c2ec86d71c4e083c342916f1c66234402287ab0de660622bfc2b31db601ec2bf44119db608ec6d8807b082238a44cb82b326de389c1d686d71c6a209c1f78e38842f085c12246d7847636c420c804309364bac0408e370dd212ec3d08e3b26e260ba208c2391c7e08ec6d8807b055a177c3d28e2b229a0b248ad86e90dae38d425684108daf08ec6d89849047660222efc2ad1db608ec6d8807b0202126c1d684111c6a15fe413984a8823106436b43ad8476453211ccedb047636c403d80d1056e38e408185d90936130425e8e351c6e47ec3d49147075a0fcc97580431c4e4dbc11c8e2887e708ec6d8824b049a38a49b78e26875b01ec76d80d11c7208ec6d884bd1c6e130471a91fb0f561bcc3d49147098638ec24d842b0bb208e471485df00fe08ec6d88007000a01140218e331c4e083c8b78309138908e611d82391b6108ee1d685c10afe08ea1d6c57f075a38d41f98e3d0e9638a42e3823b9c5a0eb471a823b1c7e0fcc71e8edb1c4a01c403d80d1056e40341688e39020638dc1c985d9093e104426183b71c760fb40ec859d0f4e1cfc101474b847638fc16091b90afe607c9f4457f823238b21d6c23b1c7e3b54716424980aa) (q (ReplayFast.packedGroup 6 0x191c372876c9dff012c1e79731016138fe0b3831a9c7b07bc2c94e3b86c61ac2186cf331c760b0c0f886bb1c7a38fc77f835709860dc42a6830d0da249c4342866505e60ebc08e85ae9e6707c435d84c30b263bfc36882c303e21aec71e8d071c7d3bfe16181f10d7638f471f84c3072206542ca4edd80ce258c4188966904b127c4124ed583aa080271fc1cb2e9a509a71ec5610aca514a71dc6bb03e20b0c261928d265a0284949974d272a15848cc42c985ee16f49e1805b051e0b2231ac6810b0e18d435e4e398eea1f7cb0a832e9c6f06740d181eb0aa538d6bf68f32944f4ae487a49f393e629ac0a28a269c671b449874e31863a0ea2124c2870491035629587d30fae1e8439e83eb01c203541004e2f8956166c28483eb2f2e14aa716d0c5088a38ae25884669c53129c2cd857a9c4f108c712d6f7231e45ea711d26922964952710c1250e1d37f6253933a9bcb03fc9b24dd7839601640e44dc180be016c0e64db1813a4e8a5a7c35104ce0ba4a3b94e694ef04bc0cf49c580b2031a4decd1b0c362f724cbc613053e12f49f248bb807209c415e940890733eb46eb82471f5d20d61a0854c8123015404847db84ce0d4414f463f899a18fa3d8c617292d1ea633590b48f0f541c4a28371026a4dcc18d47818bf6470475d474d8cfe1a4a3a5c16905c252d2128c5fb1d7646fc12846ff8ce6351c196d5430dfe19cc329866d0d921afc1ae838706fa31f465c83950f161dd4196874784ae183a3a1c35903911bfe37f95428e5757bc320471f898a16b238ec617270d0e8e1d183448e0719cc3388d488dff19cc338862b1a911bc601b802502a11b7e5ef84cd177d1b6ebc38a6a8daf137486a46b7869e0ea22efc5df150a189e536851514ed18560f595e88bc70b8497f45df8bbe582c53445df8a464ce22edd1b90c1d17461f385d08bb31b441ab83a88b1f5a0c18a457f80ea08e223dc61b08f5110e30d80ad2a09107e13d84118ec20baa206c61d0c1d0fbe30c869e875b09bcade439f824e4772186c1f10b250c06133861285ef117c30942c9818a045c88942c5822e0312156c6990cd242aa144c697047b187c9c2423b894207943fb4235825e5c1a103cf19035639120b8c3570755022e250810b08da14d40c3872b0e521ecc37d8451001202c2043c6a12d2901ee08892a880cb0174b3e4043860218e2017c4590c19001e71680071c52617c032811d1c72001c7148171010e388411d8db1005e038c06f8105055e4c8471f807d0dd2022ca1a40079c5e021c710823b1b62019408282071c4e010c01782ab1c6238b41cf82a51c5605c4003807b05960a248c98e2306824d549fc913a840f00bc1558e311c5a0e7c152983882e300bc11d8db1046a38a415582a5048e38b47188e2b1c4e38bc1cf9832805f05c40178e3501c2021c7108065020a03bc07680e7047636c41038e29047a128c24e8e3f1c6e0f0c3a696ed24ca38f2103c065288200bc71a823b1b6212842518e3b1c7e17846e0402f8476127c25684ab1c7200bc71f417182e238a4c08820682e305c40438e2100ca041411d8db11c4a07543a64171810e3884032810501de03b4073823b1b6201a4b7682471c5a38f4713811d1c7238940ea81710fee1ba4156800522d905c60438e211c4a07540b842ad80ca041411d8db1085201fa103c2071c5208d611a823da882019211ac23b00ca131411a811e8473083c8b74207810e388471881e100ca0414077823b1b6201a4a1b833d0496389c71e8e2d023a38e40b887f7230645b43749191000a005496d807f047a38cc20985c1255638d20b8c065023a38e40438e21020a08ec6d8800f22d616d48788e330dde4b6a043ce2d2e0a0194712811d1c7205c471a800700f605b40438105047636c403481d7302638a4155833d1c4e081c2e585c71c7e38f42da8e3324564b6c71b86ed0c164602105c32121a1081e0328105047636c4155833d1c4e38940eb811d1c72104c84491031c6616d471e417180ca5104003807b02da021c032810501de08ec6d8842902e238fc7168e2502fe1c7417d830305ee38a471895e30556075c2e085d3220638f20c4c51d0a4632b20b8ce2d047636c4214800700f605b4032810501de03a4073817f06060bdcc1e95e325721ba48f3803b007a01fa072c40521c9020625883ac805f00bc71d4065847636c471682391c7a03940408e3900ca38a415985db07dd01960408e391c5a039403b807b03120194251849d1c7e38dc15b80a50205019610381711c560a9404d823b1b62020471c85d91c5a01940349144840f38bc71692910e0506260b88e2b04160a9411d8db11c5e020471c85d91c5a03940348101093612fc2608e3b1c7e0624a0f81e31c41062604d87070eb2189a0b8c23b1b6205c4123878682e3020471c85d91c5a039403b806500f638bc0c487a502e2126c25f84b90982389c71d8e371c7e081c04e93f5055a451c1869168831338bc0408e390bb238b4072807700ca08e471e823b1b6201a403d8e2b01360a941649191228e0b140c48103093612fc3838e3b061b507c9ec8e20831302940c488ba858b38ac04d85d9047636c403482b7056a38fc71887031db906262e9861482e31d3c71640819c5a01ec11c8e3d01ca12cc0b88e29010201dc3d28e2b0416062471f8065059609cc9e9874722f2) (ReplayFast.packedGroup 6 0x15410784332e0e0f74860840502463abc159907b07b25be40ee8fd72d223f62757d0c11f7d0926038805508665c1cb8a83dd011243040ee90490492410c0918405041e0acc91a827307b241ec97296f91d525a447574249a1825c1c731843300aa01c479f8f1d1ea6392c7a78249024a01bc08496b51e6a455c2528f58a0934304b8a80892d823cfcb8a80892d82410e09190c12e0e07742e08433080a5ccc81d90492c12586c8215715ae0e3b6c21990c1220e49240e29715217e3cfcb988e6313da5cce287903aae633dcc7eb8e79035a5d12b95c1db2d2142fe3428071061242fc11c5715a49207148608ecf1dc2001c0d597151d7e0bfc77c5715ae8a3c0ab83c20f00e20154b7685daa0d33d3c2879068a0933cfc81d90492eb2143cb3c56c1852a48d29acd6092d824d62b04c3bf00aa01c4107967d014a52941ee9608ae0b083c8838249056601c4a25831d02f2059cb878612acf312b4b3c45dba6e6176ab80c50f27b55be605284bd08ce4fa4b0556ed87b202849db813d16555b7e2879678ad8310cc83d56b5841e59f417283dd2bde582430756b18266276ab4acd0d04715a46287961aacdf4ab40808e84acc7185c26695d70c8d59563038920aca751048b4564f8d9216a2b18d44f2fb216f2b14c48f25dd3db618084bd26213c8e34b869b19253c6e35a85929e27099430741dd83ba076c0ea81e11ed9077678981d303ba3c8a789cf1b1e2558561a8826705390e8e3358145066d0d361d1834cac1701d401d824509fe276ab04c4bd23724f8c27f96aeabff180c83d55efa6e61a14a0055ed89fe04fa7f3c0a31fcd473e04c91cea52f142c9ed436d823a4a5c25b836d244d579607580ff09d9570e6228573186156f62b7856d19dd560618d831d23b12ebe2928523175d4ece03880532ef148460a681c4a40b30dc28c8c2ca15342a40e250f3a1e64f6a884c2cb204d42a69fc81a49d0b0474276499dab0229522d9c09b012e3a122d8cdcf24225bf224ac6610bcd089e24a899d0921050e1ac8af715de050c28b8ade82870d6455c814315d20f741a88ac715ee1a9435185bd043a497c88482c9233e1b5c2268aff0ece5794580414386b22bdc57784f315720d4456382d70d3619ac44b889b06aa2b549d98b030cf2185c34f870b21521e4c3b886e50b6216cc54f83990bea089c32087a90c8e449c088920509460d840a155a1843a467a9d9c35915de2bdc30b851715be0d441ac8ac70d362ae49d994a2ab0f12f49f155438c2e20a2a9ac6830b065142513ca270bd95476132821aaa1f16e41ee8608aa0b1a6434d8beca9eb448c981429185220a5c2de93310c25539e29089e8a9cb133432354458cce5112a5ac6710bee1a22a51c6030b714d069a08396a8ff12f4233547d813e0a6aa2dc2c3072146b61cb91ad23492f965f4852517c92b2656482f0a89b060c0d8c14503615106317860ca86f5a94ade5435886a5ef2a0fc183283d509e30b97baa83f58248d05419a8321cf2564cbf31592051463d54198e364f6aa0ad10d2fb1288e53381451445500e53689f5028a28a29fac3630d2e20a4877918b0ca65a329f6c1fd2cdd4fae334866b17f14fa617295bca7b30d8ca0d511b8d1a0c920d8d11b03614ebe2de84310b714e8e15582a71fdd44ae8959134a73f06a4b3753819c6e1562917c1d3245d4dc630c86408f0f0b943c3536583a65ac2713c0451c4d4d7e255937080270444009535d8cee547222dc45b2b0d4d561a8975c80930424024534586ae528a6e7c4a51b9d4d0e2359854a32304748c8519b8da2466a99ec4e30b591d36190874c8fdb127c3f6500d814a403294cc11d2531115e2ae8456a677041cb9f533989624cf2990c5092e014c160d496f8a5ef0c74b8b401f8066007a932c68724c918d63648634a5d7025cb9b41a583ce0692973c1172f194b6e17395a0a59712ecb4852a986a6594a94dc2e52c9d4a4e30c9380a52319a4a7a528589fa598a013c3552d81007e00f8026a4cb19bca26525ba2c258a2928c563273d48e62b0950ea46f339c67b857119e10fee87283fb092948c6333866b187918562a78614a25f017c897522f82125e92916c4a708d61674a1c9623211d48ae2b18490a44701ac0f0870687fb567c1fe50118962404290fc0730142079c84e43a183d24cb21cec39d07421a9a205c40b2fc9485e32f945a9c1b383420b840f0812383a706ce0d0846106c70a4e0da0d610a470652158ac613741ee8490a41f453419952058c42190277bc1bd1ded057e39e871b02bd47ee1a194e52afd47b630293ae9c630d5c71851e7a6e60d1231fc6170c7d478e18f957aa3c319dc1b191bd283244b244ad6db02d91766368856506ae22542ec51dd8ac649128e5c1832b8947069a18688a37f0504aff51af8c3e20c28d4c619292d466e2b285a8a32b186436e51938c024b720d8c1450361464625b84eca30302b48518284a2e718ac30651698c2618348b3c2bd0c7145868b0851f2c61458652585191499456e81495c314d1453604d9194a2971e2c8de51478c3e4d4cb8a85cea28b09bc10d510385ae0bba875c5650b5d3ebe7f7832b1ff13eb67d68faf21d614543038baaa1d73ebc7d6860717513ebeb098faea1ab199c8d450ab899a5952844c1fd243d3ebe7d78bcaa10b148c7d7c51517a93eb629095349e67))) (q (ReplayFast.packedGroup 6 0x1a142e0810501de03ac6a9840706165b6c7468e750a1e5f8439087ab1d1e12b47b8898e9d1f41d42048f029ceb17047ae8e4b1ea2025c2048ebd03ae074c7a78e751e39101e2d684070a1212ac674899f0812263c7a84d538b2e166c18584079eb6421c75a850f095a025c4c7430b8b1a164c103948705ea43420b9c0550116023c08d8173219e40ea0b9c08b214e433c74780550116023c0769369012241ec7de90cf0b6a05cc792830b0b3e3cec81b816f08e63724776430b82e6015404590cf011e03b49b4907b0c02101c0eb8f3b061640c2203c0550116023c076936900e2039c1078685023603bc0758f2506160c2477541738116433c7dd80550116429c048808f01da4da483d85b501c604142038d531e0e05cc82e4d538116429c02a808f020a038c86780ed26d241ec2da840703aa01ac04b84a30fee1bd477680550116024404780ed26d241ec2da8173232e09cc9649050880f075404b812325c645b42518f34878f11cc025840707662344bc783d081c7022c86780e300aa023c076936900e2039c107907b0bde1a1408d80ef01d6087479b86011d1a18341e38eeb294a119412185ad0d8a354c15790309aa741f46a990809e6f0154045808f01da4da483d86010116038c02a808f01da4da403880e7041e1a1408d80ef01d618341e38eeb06123d5c1578f4c9dd7081c7c743c7841e0154045808f01da4da4342809106160be418283c702f13a3607780eb01ce0b8410394870b5a42f41c3824281c7465c02a808b011e03b49b4907b0b82046c7468eeb01c6037c28781630e421eac1f893f7081e16d483a4eeb9d1a0154045808f01da4da483d80df0b82046c867850f1eea103c20485b520713a367e182af00aa022c04780ed26d2024410782730d0a433c7468f3705f20c140bc83c70c193a3615780df0116024402a808f0236433c853830b02de3a348198fb71dd6167c02381af259d3f0e04590cf1e860bfc8164fbd80aa022c04780ed26d2083c342811b01de03ac073807106160c2410386011f1f090c2d694869eeb59e40b14f4983c61444c05935e9d533aa483b846f20d507860ea81e11f9d398604b809d1cc13d1e04c9174878f029433283c727653d063328f3f8a9612ecb3a4f35a0de11cc7564f29869a44ea790c5fb20553c7e3298677197e3c666f78c829e2f060cb034f09895a0fc2781d07d28ae41d26a9c50b0b3230c46a88c7f125a354a059c49d08da13548d980b29e03026c04b809d1d0d094633982510a322d9a75ec3b31d71179679f8fc28117179404585b69d7301bc256917e9d5f140c7174e4589ee32ba40fc61f2ec5179610786030bb5090e121858c87a7140c02683d284731b2431b42078cca057e27f815e83e715943a1415f89fa00ea045c055041e01c476d81f322b203b49b486851d5e08e4686815f03e601548ac80ed26d21a1421f8edb00e2083c7578433047204848f792492e2a42fc2f2831520f65bb4b059609103e3c8478c8f471c8a3d2410381d30115179621f8edb00aa07cc8ac80ed26d242fcb8a815f0d0a01c41078eaf0866441c11c80ef01d6492475c85e520f65abc27f8fed0b293ae621f93588bcb0be4090907b2d5e04f40ee8f4082bf10fc02a81f322b203b49b4843300e2083c76d8eaf0d0a3af4b8a815d0472048492485e50cca582409e84ff1d720c5440f8f0302be3c02781c15d03aa3ca40f18f749e03430402a9159103e16b421f90d9249207142e08433080a5fbc7ec8dec9d73101421f81f3220e492402a915901da01c41078edb1d5e4da4342843304723ae475e85e52c12199409e971502ba04842e082f903ba057c7ec90309d7b01548ac80ed26d21a1476d80712d293ae60388055041e3b6c0f98eaf22b203b49b48685047234340388055041e10fc2198edb03e6456407693690d0a3abc8f782390242170488390c1080a3ae475e84ff0bca18ac85e85ad1e023f8c81e4f0183c23f6275ecedb16553ae621f805503e6456407693692e2a3ae40f09249086657bc0afc49d093e3c047538fd5035e057c9344eb983e601548ac835d01da4da4342843f1db601c41078eaf220e49240ae8315232e0a74351835522353abe17293b683e7083c0f985da8487165436486be83e710fc219820f00aa01c4121907b07b20f74b7c822f03e60926147861283e7083c038843f1db64edc0908055086641ec12183d907ba5be42e08f35218210140f98ebd02e60be4b768eaf03ba092475c4ebd841e3b6c1ec86851e6a4ecc0bc4eb99e063c242528fd883e701541078071087e3b6c0448f350d0a10cc83d83d9276e529411782730242090c1ee96f90e9a170420296ed24224eccb0581792e0a0be40ee862b27ce040c0f9858b0b2e3af47698ded093e3ae2769cae315d214645724ebd899e131c75c8f1722d63b4c75e4f178e421c6c3d5873d1f1e0804c288fbc9da73c7c7218047259d3ae66f68ed31fb23ae40d48f169fb35b7c8b54f8f9f763e3c747859f245d3f5e28c852316d53d067a08f169d5f3cd48608eaf1d7d3d067a08ebd1e3e390c79e81a901153cfe00990409e6b3b6c107807102ce4eda757ceaf21823cfa757c43f1db610cc8608405041e01540388119220e4dbc15992352d82170483d827307b20f749db96f902ce3d647a98e4b094a61443d186f725c23c9a124c24900e2) (q (ReplayFast.packedGroup 6 0x532a016c0f901d201d403882cd1b8a37c403a807101f203a41668dc5003a069c06280670da2165c2028073005600b4353930f1a0e0e6c138883903ba03ec033839300e601c46db8e35021a48641018005287903ee033831d10a100b607c806701f603dc016802900561574bb0856308ce541c70848738d324352438cdb51d86091c184486d9dce36fc1238ee490c337e47fa4489848e3cb2033c067128e218424488792baa0c92244c06701f203a4168848910e221cc498886c91570d4ca2448a3893e0faa2f2c53308cd173629981868913019c192894680ef19fcb8640679156019c34180f90b9a03ec31c807700e6122445b88c1115e22c4a4e44899156019c34180f90b9a03ec31c80e905a219b4451807700e617ec75d88210dca22f424489a32a5e187c1b286450bca3d0a45ec8ab00ce19b475d881b0ed21a0c07c80e905a201cc038890d02ee050417891a1043a089449493f311c5122645580670cda228c75d88230f26206c3b4894701f203a416882fd0cc217340398071003a12248de8901123e05dc0a082f1043a089446d93fb06a252240dc82a09157251c03386830b9a0c844ea89df135612262e680f901d20b4449840678b9a251c19088a300ea01cc03880670bde22ac4ea88bd0eda1d9c3b486e5212e1e2c1ca835d06360b8449189ab208a277c0bb89910052007428a81590912159436485af0d7e1314bb948bd915622f42e689470642275448388a300ea01cc16a82d70636248c1ae940f2836277a45ec947064222ac483807300e222f2455c0670bde1734451807300e222ac4808e6f11de206c3b488bc91df1a2433989a2915723cc45188ab296a206c3b480670bde01cc0388e6f117b46ec17648ab928e0c8444cc8bd1156146445740679132019a454c5f121a9019e4a38321117a173445b867100ce01dc038844708920f7426288a90be2185c4e848998b72087400e802b045e23bc48a8947064219942db83cb09e22644483802d0052140447b87cf0ee2467c178892302820514a078899130e06540f948f7932201cc03888f6922b251c1908907132201cc03882d50b7226ac10e84f305d61dbc2db87cd079623de8dd850491df01d403988ef06ba0c6c16a88f30b7208741758771104652d42e6898d0a32268a479c8f30a3223da477c8a30b9a23bc48086e3296923be45183950f161da445180f901d201d403885fb05a237fc7fb8e6f048e0baa2e6c0670d0a180ca064067928e0c8403388a300ee01d403985cd114e17bc47786850bda18744af835d2f020b8448a83631286259a4afc9431db923be4a383210b9a1824453c21d0b7117364a388ef0642258c03388a7003a00ac73a896f12be17dca5a8671103620843b487fb05d6467c32c82d5122a16e41178e8d0b9a39ec2e74e8d8c3a4c4273dc067281e257c2e58edd06ba256a73ac5ef1146251c477832112c6019c30486851cde0bac3b888232c5a1a22737c07500e60b5432991e89beb0d6406182a092f31b24ae74953a29e4f6a498c0fb01f201dc03986a90c3e18e44984947928e5bcc433495183b208024a3c9472de614644364947928e01cc038817d10e9252e4a585250a3e25e24a5c9530a3225424a3c07500e6485ca9c90d1222124c67a1850f2081203e4078df4914753644988947114657544a5494380ee01d449bc62b298d228e73789311146251a458c5090a1622c2498c9370a3224c2451c9370d52536407d80f92c42250c31c8e750bea228a73ac61f00ee01cc30390830a1e3d82737c6a9130d39a6137834a9ca70b8498e43438cca0d0c9b54e438c1a184c15e936a9b774dcca324d538c5651a261fd29105da195c32d931897cb185c9d24bd1841e16e24c7d61317a214645e3441d80a6023a184c3091d81101e20381ad03563b82203c007035239e2185c18320e10c2673481af0352394a17acc3f2b8630e2128c55d0a010786056800681c74394306408b80aa022c04780ef01c6107492e85b682e71a6c30b90e881c7022c8678055011e046c07180ed26d2175430e820f0d0a039c04890a7043a08c403c8071045e16dc0b9830902be081c59594ef05aa0bd418282e5077e43640bc83a72fb2521c0a08c6b0aca0d64b61856b0ab20a740c0825704a20784177830b0a3e14947908b5c86170c2c78c8d588617145c8348c7906c63512177d62b197e145c65a41e18d0a081c17a81e1084e416a128c25105de20eca198f1f0d590bbe3b4877505de0ccc5f28c1084a334041288cee83c3057c3428173040e0bd486c94872d8605e40a08305074e53bc2e0840f03c2143c7a48ced1932316c604912b19dd0c260388055041e022c04780e7012203b49b4868501c6046c07785d50b6e05cc11780eb061247bc9d981790642521c2d68fed21790c2617a82e105ca43640bc944f279e521a0f0c49f081e1a140b985c10a66057c59583b1077e0fb43d187af08aa3cf20b9c309040e615a071c20f00aa022c04780ed26d21a142e080910236041407780eb01ce433c853807120f6038c2da8fbd02e607841858f39078e390a185c49f081e004c2878f4907e245f43e08407041e165c1858e7b078e3f4a203c4d51f7211cc73741e181ce1a142e0810501de03ac2038f271fa239e47ee850f0766102404b84ad1e923ae46dd8fdb03c23dcc18597772db63a342a6440781ce) (ReplayFast.packedGroup 6 0x2c7e0998b1e9e7317e479c5033807200dc7ed42b3848a0acc14c503181da04042754ff78bf627fa7ebc5fb1e9b3f5c7a64ff58d0e521a7f6c68517a2019c26085ea9fbb16142d54d0f8a46343a5f7cbef06c62ffa7edcedb0bde247c2db45f78bee3f6c28e8fdc8bef148c28c8d4f0bee2daa7f3c24523724efa7eecd3b0bee2d827edcd2d0bee2d720b4c169070a0c427eccc710a3a31d27eac14d2b293f4e219808b0bd53f4669f851d1a613f3e0c48cbb0a3232c27e1d4eb15d93ef60f4945a9f77540c14e4fb9abba16e27dbc683071e16243604f879f0e29aa7c7c141282d3e1e28c8a749eeb15743534f71a6e64da414c4f6182f205f402994d29ebb05e40be814f011d3d5e1ab93f89ea303acad64f4f82ee0bec0bf4f4d96ba14745b04f49871a040a7a1c383070a040a79ec313062e0e0c9534f3b877a557255ecabd03fa317a561cac30ae62b1279ccb490a322d1a79bca1f0a32288279aca790a3229ba796ca790a3a2a1a6e4cdc905093c9e9c584c322493c961708371297e541a0b6c31d02d93c8627b941e9e3f186c8c04db58d9236d448085ae8d6f0dc435b496192c246f278cc6172ed93c461db8eb89e0f0c742ec4f038d9215944718db512013bae17083532aaa0e1c773d6830635090612096a89dcb064caf64d0786fa341a770c697106d3b761bd81029d8704bc0a94ec1843a5482747c4f5271a468273dc5630b5d39d691b856f0ae633a2737c0c30ace072a71ac6d1075d17669ca85d9233537e6316862f0205371631693e7097218322f6c5ed0c1936de341938b2efe25126dac5890b5106ce0d9853c9b130df4892831d01a20e9a683c31d2549326e35186be969706344ac4b2b8c3a4f8211cc38d0471289e22f917291630d6445849dfa47a0a623c3d6830391160e3318a2683bb0774341950727161e1c2c4819e83bb160c0ee48e38aca238a065c1150195007600e8fe6840f0074103415f803a057a4eac01d225d26ae00e9436934700749f443a1803a0e822ecc01d0bb1267600e91fa875b00741d64991803a45c2032c01d00c9263600e916e930f0074b8740d1803a0342131c01d04c525be00e8b2a8b2300742c84967803a3c424b1c01d2ec9257e00e95a292b30074b684957803a4aa24a5c01d2cf90dce00e8372928f0074b0c4943803a5292498c01d279d24a600e94ce92470074abf491f803a4eda3d2c01d0f49245600e932c921b00749464907803a4a3a081c01d0205240600e909c8077007401d48f783fa0e62479d7cf028a286a477c35104ce554a471c6c90b5d17b687285ec91b74b1c2ab48c18ace02e4b4947e186ae159c3f048bd81fa03ac16692f6916f0d749c948b181860a7a457c0a7038922667f690c522e521e60c180ad036921d632f96751e7e4a72438c355075d219e318950c90b314d467340cd819a4ed402d85bc81d31a5c07488590d2e03a44338d012db6295a433c69701d22152432d68723a1216667e951519c92156677851919c90ce6261859281d303a40a888550cf61b1c348832122b503de00e92391db603dc19c82c890ab03a40a8948686730bdc1f0826f0672081a424c01d02be5c4c01d41518aba054240ac1fd14a11c766048519180d0e6e315931081f3160c7c340f78abe1a9a074c0f701f203a41c3901c81d31a6467a871d0c9a1a2441187930d320e6c64d895912ae1a6c34e8697072a03a41cc471d8d32575c67a85fb169503de34c80f90e3a33d41c380f68e3b1a643158cf30c3a17c440a40f78d3218ac67980f70bea2d2a07bc71d0d3218cc30e884919e20e6c64d80f910ca03ac0f580f704ce2164167838b1b1207f456e40f78d3203e41a4835301ee2b740fe885490cb2124b02485985c203e238ec6990c56187438e94db102a33d2424c68310910e261c486330d7d21561cc95db26e1212634c884919ea1a64b6d8a4e90931b2434c88490bde17c4679862b01c63fb2424c6990736326c326868910461e4c9d388158c9a1a748e0439b81f2193434e86990d960ddc1cd88490b06205467a86830d7e18743158cf30be24702428ccf10a3a339a424c0f92af60c7c18e899c9073095c2064815a3c603e238ed4db0d3233d42f88cf2873703e436594f283bb55c432f855d2dcd05c631593c882db0df49ad41518b06593a07dc257050103e634d8a2d0d365f2407c820b18c103e634d8c590d36146462d40f78d361a645d6835118b903a60eb91c113a20abc251811123e101d634c90ac80e70d040d040718d0a100a033c2412c4d00b6b25816c803b0074898806680571b441d4401d913200744b1801d129500a6266871c803b007403380292856261a014d283003b019c368859701f203a403a807300e200740158029005a0c7407b80fb059a08bc4288855109208940b88f2b1bba20e41ae83712826205442c40fba78e019a016c0670da200b41aa86a72de600a407bc565109100b607c80e900ea01c400e802b059a08bc6f8402981f600b4033831d03ba007401481a702a2019c07b80e900ea01c49e393cd2ec2158c0638871000d077607d8067063a00a401680f7043a4f1cbb085632a0e216442a886710ca1a6c30b83a281f7019c03a80732de603ec10e940706220dc443a885910f217ec496885481f7069c03880751bbe17bcb79806700e6501c188837110ea216442a8879279a)))) (q (q (ReplayFast.packedGroup 6 0x3e631a862b0d0245cc07c93e2a9cb185ca7255918c0616ea899c6171d912ef689994b49707185c30c8b8297771a6c59c481f8c2e18645de8bb91776207c5e054ada95a149cac848db88be50c42af830122d2130c07f88da932f0d441338996a5e3117ca1882f704ca00ec0af92f1261a04ecb75506fa21a56641f1815f20dd56b635282a0ab475e743edc05d0fb546068c085b8976f14940744ba78c32185c5db8ba6ab0b117ca1891691c3e12dc1135581900618fcaaec44d2ab9277e9b9823f13bd55fe13285a4aaeb174c862860ca70337e49c0555d8c3a1832a91c69b2c7d50362dc9145281954869b995b8aa2b08fc021550f8da23dd2a80d2710c1909c6307860d04e204049f154ff8c32185c5c9416b8d0605aaa7ec265132d53ee43a8612a9d718ac30754d99db65292a69c38f1e9105ae1c7816b0635533e54f8b59015a2c5a73bce771bed531e13e960f072952fe30c91c0a953323463c8515190552963198631020551a62fa8d62a8b70eec75c42d380b60b4a8e5c5fb23952ed630c8617176918deb0b828486ff1b2c1bf8636a8af095ca24c44d0c2550f65e58bd50a2a2f7aa1bc667270909ae9ca826b2bea4daaa19c6031bd550aea7d8d20a827117c2af85570d6a50c2a07d50f0b79503648f8608a80f280428e89fea7f73d345bb8b6f0a2a2d929fccb0115de145457b53f78c32185c5df53f38c32185c5054b0d8c32185c5864f418d0205c47a09172a7d303b427653e78c324e129e7c94721b94f36a848496a793352c28a8d5ca76f34bc69b96e91a793e961f38fa48aab0b0c2aa53b39f5a2f7a9b7c65f26de15521e4c3c900754e9e6aa8d410a2a358a9d2c6130c1a18cc9a4539f8d060c548ec86c09d97410c1df86129cbb39747658006902f1a9440b539584e2445407e81010c66090c362523d834207a40f586c094bf297c91e538d84d6040a9c1d1ef23390f260af83c88aab5354b558554a703183c051966b00754aee07f92ba89df1a1c79a9107291e5c6c89590450c3e13ba9b7c2c30576183a9afc4c322d13f667ec85190a4631fa9adc6970d323582277c4ef26e14d660569466a65b1a8c2d552e3823a4b8a98cd39314894b6e96d89f4a5ef1a943519782a5cb10ec2d752e3ad0e0b3a83cc15f0aa922ee45d928e9c3f03b407786388dcf1a5c3734e17a0f210ac70f8e16879311941e443f587860fd48b452838c2637a4306508ba1164a0a96dca8503fa2912963c6cd0d21205640a8a36a553175430752a18d321a6c644499581fe45a24bec97d13294a761388042906f187c41b506f88ca41ba948c6a12e994a3e22e86129d0b481c742528d896a13a2709c0ad2cbd383e709842d0842109c707528b884636ca839d3e322d1387625584a11c29384e709842308363872709ce13085241ca941ccd7099a33ea91eca49099a2942804d6a10e11297e26884cb14bd171e87293510c1917168048de68b87170c2e285c720b9170e7fe85c3200d48de2de894b0c2548d601283fea0133ff420990009bd743942e9860c9bd30af413842759fbe39f413a8fee8b97172c6f5840f1bd1172e20b842920110f1e2e583c69ceb39d491b95bd19f9486693e93512a190c5eb3983168fe31fc434450bda6da4ccc85e85aca3f7333c78c8cdc9acb19c43378d64a3e35a7c9cf91a0a3d3186486a51e38146027c9c151d18aba49128e5c69b21a946ee051809f053d46ce8538de698472f3428c8bd6976f147c5db471d8e3a149428f8c2298e3316428f8c70a33753fc6825197a9820f7490a84dd0dae5ca43708444a3031a1c304517fa14e4b341505083a106308c28e8c269c8b58947225175923e16f28b8d4a914752fbe5f78c44a2df02dc081516b822255ca8a7c107229d3f762ae8fdc8023036c008511b8222446a412c10d104901ce0f48072a2b315948b2445b8abe116a7dbc6c91f6d398604c8e60933b1a6c8e54997932e183a19dc33b133936c60378db0a2af12b4bc9514f80964a82897c1df2e3100c601892da9bb701046ed43ad81460eb2714c1d91c51004606c801080f7076403d512b9f0e2a2288dc49f2515445e04e9708a1d31a6c8745111975e58d223cc61b08f1098ebd0826292bf56144af4bafac8e2ebc2938bc69f873f0c2919500a20f28bc28c8a308b07197c2c1485590aa147c2928d309c8b391465650bf8d02081a169c29505a542b627b857323952a762f885fb1539427636885aea10f1b4492850838a4653f2840c17f025a05f283ec1ef03da1b027e8cfd10a46548a83bc19920ee155c331968ea0ef06642ac4f659bda171c72fd6d91caa397c7b24d659a86148c6b24fbb9f760a6283ac1172a052d7628f8b5ca0df15749c0506b81fa55d2834c6730ce230ca824c3db0b6d410e30786130c62119a159d3730565410633288750c1a49c42d6429787ba477414b86d6a07b4bcc89e822f0a02439a81dc683062656049c5503992b20d541d5503782720c527fbc05b00be073a5dec6190c2e2ef2772c167029a3b927f6c5650da2445a79ccc6b25a52d8e0af85528087010c30745eb8bf617ac2f88b630a322db22f5c5eb13fa14647fb45eb9db63ce49d483d910ae018c4a185ef0bd626ac3428fd32d6256522f5c8571e723f5c76d93a907b2018c4a194c10d0a17bc1178bd100ce3fb42f59643085e1774233854b0b59) (q (ReplayFast.packedGroup 6 0x3b6c1c3906e931f1a0caab8fd90d36263c30c866715524e141ae861d0b01207e10a81dd0bd6359434488230f26207c7e88fcf237a3f6240fc687042a07742f58d650d12206484b86d3043648e47e88f4d0d2e207c8d34875842a3fd2277d0ff00390f061708ee7068d0ace4ef82b2829b0d4c09fc2e1032205340b3909f027d02ce08580b2842b086c34385b9042a18242de85b90876238a10ac687043608540ee85eb078213bc2d28257291e441c79a911d1e6d0f06343821b042a17aca3b92651e6a44acb1786190c3e470210ac5bd0b72086c2b28687042a1b2471a421583ba1a1c10d85eb0b7a4994344881b0ed23b6c2dc8667078256f421f83d907be3f5401d82152afe1ffca4b869b0cae308c5f99567167108562de8edb05c208521e0c1dd043617ac2de92650d12206c3e487691db616e45728af92afe21d457283cb07821c740a0861723424c4c6324af983ba1a1c2f585bd24ca1a2440c909710361da42dc8bb5170653fc3048519087632a458685ad2cae15ac89a8c2295cb0f2c1a9947721020504a0b92df26da02d485e43c1a21a0d642b292df039202f499883e30c1a45a41e080ff098658da10ad40d042a545243ac43f1faa247a28fcbe52aba578218ac6730ce2269a17fc68306a20e1c6dd955284372b9410d83151c7e17ac28f82ff0d321a6c7ec815118e5147e572821b062a17ac3338af90a3a19cc28f8689103a21d4681c6171a0921d62de8edb0b721a0c0a88ecb23f609941ec83df0876247c4a185db0b5a199409c887506352be630b8d0295cb0c5410d85eb0b7a38fc1e5851915ca0bfc34c869b18fa05447ec4ae595ca206c34486710c2e3442572c7690f92185c60b94f115c90c5657c92650bd607743448819212e206c10d86671c7e0c5463d91331a150c5618a949695f317ac0ee821b0a322be471fd5a30b792be693286891032425c40d87691c7e2be461b96cb190938fe34b82ff1952185c688904518cd32a630b8ca6862b0c5430b8ca8862b185c65242ffa1aa19cc3388c3315ea5114696421b8d0e086c2ef821b03ba0c541ae82ff070e2aa63338fcf131e3f6434d939290eb49c432acf3f0c190c5610d85bd1db617ac34382ff0d0646041ef83d91286199418a85810c3a263c7ec86190d3650da2c0c60d1e7e1b1218ac6830cca16f418a93730c2654b42a88eca862b16f476d8e3f28190bfe10d85eb131e46a47e8421b8b7a3b6c2dc918107be0f6421d894304360bfc34186c902a2410210dc6872302077410d83251db616f41ef83d912860bfc3418fb7005a0c5217fc5eb2732086e76d85bd23020f7c1ec894303ba0b2c2dc843b1cbe033408f8e7306b60bfc10d8683071e474436494a50cca21d4306421b8b7a086c83981012271086e76d85bd07be0f644a1855d26de086c10342ff819a460472f85b90b7a10ec0ee82cb023e3b6c7c38e730b7a0f2c2f5926505fe322c344881b0caa43543b48bb5170653fc5868519028a2aa217fd1810b7a16e40ee8e73019a397c21d82cb023e17ac88a821b806a58c476d85bd07be0f644a185b90876397cadc81770b5a518c17f8581271a086a88ad2651db60f2c48f8689103619540a095949553595c55446558f921da433390810ffe525c34d86550a0a31ea840cbb526262e0a739d1811cbe16f476d83df07b2250c3438e73070e0e0c0219373281a059c840817705fa3432739c0cd2302397c2dc85bd08760774165811f1db639cc7c3cfb70d9252949f04e738b7a46041ef85b91db60f644a18e5f1ce6451413795149ce70f7c76d83d91286247c73983470d461a949724e73a9125652663c9452a0e4dcc6634e5f8b7a10fc2dc4df19a1a58c2184c3091ce636ccabe8e5e998f52f41884a5b998e4764188462f8cce5eda0eec1dd0b7a3b6c2dc8687252218bcb4392cd290e528c52d85df02da3f548398043123e09949034a5b8d0e521c88a8357282248dc3658f4d1fb2263c6b28619239518be2de868703ba4a4431785b9087e3d342ef831d02fa5ce46f8462f8b7a16e4acd9599221a182418e97111f0e0dc452d862ea54b0c742ef529183ba16f42dc8687290e177c18e95b8a46f5a1c1aa8edb0ac2504487c804304ca0a2c48f81932521445676d8371128a41be13795ce9f0f4d141aa85bd1db60a84998860d2e2e37e252dc5b904d65c4452d9115029e48da52dc5b904d616f41d3817f222a015c91b426b8d0a0b841b8950728ca19942ea85510c1907767f686d10b7a3b6c2dc85eb0d0e077413595a306aa40e4438950f259a322c52d8603282a57ba52dc6870c1256e47c38f350c3e50dc30b8a590a32296a135c1dd0d0e3fb42de8edb0b724a9413595ed0c065054317906f00ae57be0bf925aabdb1b443438e35a5ca1822135c1dd0d0e4a942de85b90d4a157431794a31c2215743529073240e38d20eec5bd1db616e418e95ed294610ec0ee90391e6a3e1ca4e856b0b5907762dc85bd2bda57bc1ec94a31fda57d434181dd04d6410aafac31d0bd64e663338f352c5e1a5c9cc91a4abdf1b442ae92e4abdb0c748b052a58da21ada81cc6d106fa3c9c7db90389c230df4952462f8c125664138862d0c5e4f8c70855d7a92e2ca2ae7c3df07b2255aae1d575126d560641086e510361edcac04b5d96ba2d1aaded49710a951160a29444ab7310fc0bf90812fb1) (ReplayFast.packedGroup 6 0x1864604866b049e187407482252ac633b48c98c992d32316c170875119a23c7c56d835312974e4c4b990a48ea31a1482485b707c2557cb9085b88bdb17aca4b424f9812093c5d580e319da183c12b86850bd617b45a48231044a4234b2e87510ebd093e0718ced169217ec9888c5b0c1a3c4c60486850bda08c44a5821d233e1db43a9824e929730240718ced12aa16f40ee83cb07c2252c1df9431090e25bc66d8ce7027a3a3c0a28a4d24222b6a64dd553070e326a071c0e3296537866f18429081e37826eecddd082e3f928f8c7930ee21df48f8562d9826467c63156279a0232841b18c60aa7f44f4979953f08cd5896b598bf4ac4708b4115803aa85719fc19253f98ae2478281fcfc327f13cb67968a8c9fe750ac684424ba07e37dc1258ff2ac3704340424fe99fd23814800905720ca091cb325619887e5afa820cc23275124de35182cb236a1e9414f4245848a24da317c6970c5d2aa61a886cb06ee2aa459c4e11a082117c6378e10ac2f157c46d9584ac2b4f9c41c90a4a8bf210c71d50bd8d9248e283bc3530ac2117ca2f9077218642f270cc61316964d22249c3dd0b7a53048b486130c1a03bc26b8fdd0926016c70c56138bfa5daaa8fd0972a3d582e4d08812ac134394afd913f0921581e36890a0ab6b087487455158c32429445393e6866f19ac19b50cb9fd6588ca1c48d188e6432c4684f49903620643ef90971e91439e2e993508bb74dcca8a85da9fd71274235908e867f0cfc97f4fb38e2e1e8428884ab1fd53cae022807f2f1604347d94dc7ab6a439a240c4810d4d122673b850f1e5612246e34a3d947a29cab02d4db203a1624a5255f584c20a7a8ffc10123fd4b1ea8484669bf7046c2d74ded856a40726d9c40f1bf5101e6d98407082637b282cc67f258d12be25784ad20b157be93e93510d7918e625b8638abdb3ff42559002abc317ac418468f9afe471414e43f58c021a3a1e4c3f507913b3e689851719ad398e301972907ea5f543064407880e3dcc2038e631d9d46e6b3991b9203957169b99673068956f6b52803b045a16e296ec60725b9565611585bca9bb157ca6e548fa91e33faabfcefb25e1451e33a9146a06f40dc332557d8d8e42caa8cc45f2c85229e2f788a6a9e31314949548f8a2e3502a3ec3cb28c50ace2f982b2a8c708742de4e118b7a117c9d246e18dc23842a22c619171946fe34b870b0dca46fc6aa85f52b6146fe8df93a6a86f1874949507f8a96163270bce1720fd504e30e94310b0108f630c85f504795036303874ca7af1a5c34c8d4ca77719a43358c06841f083c2ed53a18cfe00d42ed929aa5531864502458f85c2163c1a3424585724aa210bc2452b6a085a9cfc3db07c2250a9cec28f092d4e6e232908120753846bb8817e9b133edc70886a51b1242729cccd41028a2c0a663ccc70d0a3c929c6c6971ace356428a8d44a6df05145b2535f9796051455653458ad62672986c5150a422d22948c3551c212eee34b8bba8f0f06bc14242e3806a0b8c9cf431986321e1a90bc18318793c9e0c196e48aab3c9c2c6938a89b31164bf4422781de116426c822687530d5c1bd83a8892b5464a8b8311242e155424a52718cee15cc373523788ba31ba8fdd39d26e147461ab8fd2a3970b844ad51bf8cf2187c8df42c580b60b128dfc5710dcd44d63419134a3374c3422f90809a1f343c8cd4b118a3a2c425aecb5d0a3214945a4511388be444c26b9168a3035e14167514584ca40ea24cc11b093144e685b849288af158cb5b8457020520de34b8836a26b0e1ca32513386e25192895c0a328f9447622e83d72fd104fe1a98567027d44563b487751fa1437613288b0a17b4374306861301720072840d35f0c1941be22e803a9beb030c1ac8567116237d448181cb04c20994956812f05a24e6c9eb8498867341041a98338a083159c1a990410d4d04fe7e9813f1fa941060ca9412a0771584b2c884889bf137c89b4fdd88b212dcbf443f587ee0fd2554caa92c293f56a04860f04de00ea7e9c14f2c050ce62b3845f2862517c83b83389fa346848df96e49f9f255c137895e9f0f057c0c097229e9b1e549144f49aec655749dd4f4788be0c0279ac2e722893bae12b86129dcf206c41187690eea1e4c8f84deb85c237aa739c6c91c6938fe3648db501da38d67db8683294a1af49f085871e9137aea8d895a9b771a5c36e4db7823613a26b2c6c92d8d05ae172816a9a171b447ee4ca98d325712638c5650391308e21f8fd297cb0df481d4bc19b6e541a5d3c6831dd5212610a884896c7076c7a342ef880a0bba5a5c1012ca5268e17189a28677028419d4b3984ce4d54a364af98c3643a2572c62b12f11ade18e86b69553099c180979f262212f45a549df8ca620243b495668567187c5f24215814202942ab41dd842a1a1c0ee94a30b7a03e4a4341dd85660854a5181dd0bd62154b1591a510461e4c8de898f98e214649d047db86b25042159c215056616f4a51868505c21f6c95a487586a6554a40fc61717810ace10a94a30b721a142f58deb056618acb5e82e1070e16044ed42b3974e56f210dc94b16c508562de887507be0f6434381dd042a086c40f83590b723b6c21f89430566547448f8fd50bbd207e2de881f0d0621d41ef83d9042a086c0ee85eb1db6250c332898f1d96277cada939493bf))) (q (ReplayFast.packedGroup 6 0x4e9a2a3c10d24b112be76d8df8890b44f42de447199ba302c0a28adc88c72d6460f8225177d0f1e284840926421e9c3ec852e84b3153cb8f42238df611c4253809d02124b84919822304b242921d3c5151449097e04d825e83331cec3928127030e04fe299858a816b14d4897403da6be2e3200cc13f0bd60d3c4a2826f05c202d4ae2848506ea44c435386cb0a8e197c336868919d620843a9874b2c22466c06681dd045e017c0318055007a16dc30484050332087400c4199a102154a00cd50703320d3c35386cb1c66251413682e12d360dc41c9860b2816118c081810511520e9c08e80191de63bd476c8ef9000e11cc691401992ae00648278fcd1c163a7c0f281af2dc500664ab84af132a00647d88fc71f8a0f1c7e4401983b206bc00c49959cfa3a646dc96671d2d00660ff96e30e7a380c6f382550031255e8308e9d20aa381c7e581af254522a6719913125491d2e05a91311152503c4a2826f090a38cc1ba837122621d2c9528cc6915325141378485016a04fc1a786a70d960dd4a8381dd25e61d2c0cf953f13291d2e1a7826a8a8f0d3c17095c506e222a4899413f890a44c409f8e330bbd09ae7fb822e83372eac4ab413f86e20c741d3834f05c25a6c6838371063a00ac1ba894504da066c05a97290c1622f489882cd240e60fc08e85472c2204fc839826a8a8f25141368375059a0474170969b240e22f4c1f8371069e09bc05a95c5063a341c015819b2e52182c898848504ae331cac293f70a8e0874a4d93fb271a42945f191bf17bd151e7f4908b27f6377cadc85bc83370dc41a780b51a0e0dd48b492072e2102d64a2826d05c25a6c1ba950706e20d3c8988685033602d418e874b1e4a00ac0c89711059a481cc1f811d0cca14049c192b904d71114a4340b58d0a12141709507069e199405a8b1f02aa06e4b5185bc816b541c17086850a8e09ac306819b06ea0dc405a94bd06361754b2140b5aa0e0b843428665027a09ac30686d1090a2514137969b069e44c40c68df9039e492405a811700764ae48f784452b35151e1a784850d4d09aea8382e10d0a199409e95090a02066e1709507033615444ed419ba262151c1a78371063a00ac34282e12d36251413794ef02be541c0cd81992a66183413585e1074e0344a7694868a8f12141a791310d4e1b442ef448586ea1214b088bc12a0e15242a386a106e20d3c17089db22d2481c1d54485869e0dc41ba86a1128a09bc170969b226212147f68e310756481c35093dd05c233b489e822f08ce018c67795c5174e45a2677d3a92b3533b62de95cf2b3512161a783712a0e0dd43508ced05c25a6c5e0819f212a008401b92f312de33bc903916908ce12142de4cef869e0dc435083aa99db47d41d54cebae52171c731964299d3544c0ee4ce78cce549c8d34cdba62e4c2a668c3570d9642ba64cc67d2ad9316e339802898130d4c1c39553175609bc4ab4bab87c216f24abd51312ad14fe30e86ab0c1a113429f4b498d3e549486a4adb8a3200a2526cefb06a23d1c133931106024a3c4af892324ae4c74880909512dd277e33e83f4932f51dc13385bd132e0bdcad146af8a2a00a2127d6f11c7500a660486af005232641be8683049e277c62d88a92af5277e0148c9913be0c7452649df849e33ac5a485f50052326435791250c3a4a445d596570c32277a454c31d069e25523f0d47716711abe1278cef2b6e00a464c866b19d6187c35788a90fc22eac30c8adb0d9e0d5ca088e750dcd2b6e0148c9906ae347a3f0c8a90d5e5cbc0148c9911521b3c35787db049e33ac677866b1cea507441d87e119a2185c764947718b522a63578cef005232641278ceb19da52742b588a917561824b5285b70b7258f4031903b1ce922a612795cb19d51abe66d8adb049e33ac677861f0cd603a40a28b490bea4f9c5d586af19da00a48988c988d5f093c67585f500523264a65837518b500a63578cef049e33ac454802919da19c42f88689103620843b486e526e22eac30485b9043a467c4778c5a80532d24454866b049e33ac07485f500524f9c5d54029849e33ac2fa86af19de22a40148adb19ce316c52696db19d2336c7f2c1fd028a5b52673c6af11de33ba014c66b01d255f4b978cd1005233a2454c6af19de19ac1278ceb01d218746738bab115233b445b901c9153186433888a899cf4c4462d860f04ae1abc677824f19d62d244d0835d203a33b430494b50b72206c10e938e93431dcc93746af849e33ac30f824f19d61abc1ae941a8d5f1abc62d82e10cd603a44ad8bab27ce093c67585f516912556170952107811abe12795b706c6255435789a110852556127861f19d51d461ae91ca849f1a14127861d12aa30243a885ef0baa18048738b4919da25cc5d58ce70c2e334477d862b19de469484d881b06ba1da48e58c5b233e08742de939f07b60c6c189951d219200ea673c24f0ea217bc3008ced19ce202c40e91a50c5633ba6f1c66b1d91339e127861d0ea217bc32049df901a1db24b9c619297e277c3204751849e18ac604868512aa33bc3a88bab0b725a942db821d045a0f2c4b98cd120924e7cade8cdb040e339c6f18c5b12de04f498e4de39d1e05040a2890315b525ce2348de319da464c64c89732d32316a4b9c68512e5378e34285eb125a316c4b9c2e125691d466778b4904e6) (q (ReplayFast.packedGroup 6 0x4140ec847523063a7c74e44759d3a0764468861d1c0e40042508e6f020a03bc6ca8d971d3e1f043f584d508d211b423a84731ffe3fec9f1860b0a664e8c2be961d0af523467039001094239bc08288d11ffe0edc2368b3091a3401c7f8811900de382c7f88fb103b204646f38e0720021284737810501de188431288d11ff63a7c3e087eb09aa15f42348ef38a664f8a74fce6f0dda4cea705cfb1012e381c8008e6f00f61ba47054e979fd61efc3d7934281bf3a148018e9701be3a766f385dd82323fc206fce9d1ffe037c7039001094239bc0828fb11d3e1ba437786f30fce1cfc3e284d508d24314299857d0c4a5ca480385dd0aa25bdc76cc1ab1ef53a7e737933a9d3b381c80084a11cde3a643e086ed1fe2045408c8e0b1cf93a667378e072002041426a846d1d093a5e0068e859cfa272608a8ff0801b3ec404b8e072002400c2508e850f2a01ec00689c91ffe11b422949c980d2379c70390e52e5210e42d6900521b217ac4e44e859cde381c80081050dd21ef426a847308da3fec7ff90e508665cfc6f34e6f9c0e400407784050836103c7fd925d1ff9398e7748e399c623ffa71ac1af22a65b5a12dc423085a105c7fd900504b63ff2718c1a703563dec097924c9c174cec6f34e07823a3fc26fcc6c727b936e622f9431210245a42ab84b71dee1a9a6b4d13d25e614026b1cd230b71357e11296989aab1a0ca6d831b180647625e8c60117a135061a982e1032a22ac1a5835d04ae531a692c61d26e1348e22f8e1899ff073412b94d099df19dc3378bd4980719fc6014cedab2a5a94303959899d70d641508299017a4512665c3952bb6190a05fc0bf07c2125a424d4f705920bdc13783e11091331e16480f707b655fc1ad4c9182be25ba638c2c905ee099499283e102bd2f4633f94b729820f849cf8665040e2f449424c478cfa1a32479c8f314952c0e28c85250051090e48a801d04850dee1bd83aa93b30d644818e6f025e276477d8edb2c46437401d49d987b648da454d477149906c6b6587672242462c97c9457260100ae623802b03623244477802b115206c464889d91606185c5268d24960735a434b88a927322c0c61f8d4097c35a1c7dd402b91522c0c5f08d41188e4e640158c6f8c3230fe5bd8b1fa8fa0e8a015c02b199622a458186970d32195c6b48d5f05da1da43c58b1f03fa05446b14b1f80560e6466549d7832a394a454c8a91a811846a2992cb0c2122a64548d630a2a3552454cc47036232444eb86191151275e0d88c91163e0d741a98c6f1ad20b841a38181187e357c34c866b10524484aa389d70a7131be0d88c9106a627643648d5505c21a0cabb8d410a2e3c0c67f4c3f86ba06c44558c90963f30fc6af8b1f0362324434b90bd1ad130fe34c8b1f8cd606c4648802b19964e4c454d47717c11dde335869b0c2e550c34f918b163d1d2e1ae86bf04ef187432141b184ee06c41ae8c3e8e8f240c0a091a10ed20dc63c5839484ef09dc0d8835d188e00ac6658ceb04ae268213bc1b106ba1d2c5818c4719da1ddc7938d5e836306c413b874706e109de13b8d6903624f843648d630d461a844548c4705ae19ac34d8c6f224e05044818d25099a073c05393bd0a063502637c2771ad206c49f086a30d421a0c4548f1313b2185c6928efb2812250c66341b184ee35a434188a913b206c41b8835918e2185c6758d250c16099477d856718de0f6c9cf8cc7998e00ea638c8a906b2187462382d70cd61a6c87490711d92449c10e8181101205044818c711a4a358c42b863e86e3311c16b869b16061ddc98081831abe0dc4676c8a904ee35a419389d90c2e3494494c45b2afd1dde623877722324e648d041b18056332c623866b0d36095c0d88ced160624a46b191f903fa185c9a08d2503060bdc6af492984ee35a43418c472a6a51446aa8d5f0ad613dc0c189290a7133b66758c3f988e19ac015977b199506c612b82771ad218744548c4713b20cac0d8835919d643a461f821d1ac60a7c36480b71c6933ae454835904ee35a434189d90c2e349494788b11df6159c4a19623198f427c3324c3f9152311c33590e91d92087440488b12b7e34920d8c02b199609dc6b48683188e2c0c61f8d6303fa06c46a04c3f960609dc6b48c47187e51446af8d550ad613dc9cc941e91532f846238619115130fe13b8d6906ba54d213bc277188d2f062b781831c7109de0158ccb06c60e543c9866b0056332c1b186a90d360e54b4c878b0eea49bc12b869f04ee2f842d2802b1996311c9cc8ba792c246825bdc669187d2c7e3b88fd093af15cc6aa433b86aa256c133931106024d5494786610692275c25e8967218e0cea544c35504ce4c441809355291a12f470f90c71f7524a689196e4875315bca55955d0dcd00ae01586d1274d00ae5448b1f1c620de418e8357075e0ea40158c91188e2e9c6b1866b0d362dec4948d25114f185c26690e9114e4cd2494c9d912520f749e8913705992dee5bd8d6319fe182426885fd20c63a1485984e4974f2c7c7838a88915322a48744b1f963e349430b802b19221d2e3a58c46963f00ac6488c471aaa2c7c1ee948e963f2c0c2de82c9043a357c8cf818309ee1d9c8949121132b095ca24853c92af089484648a9844a2dea3a5cb030d360b5c1b8d7bb1a8100ae015831d151100ae1a783710056) (ReplayFast.packedGroup 6 0x5f4219843f1ffa40147d98b6b0fa615f62fd852e86233b0c76c89f0856307648008111094216640b18ffb0062101400688011bce01a418884d508d24bbc73e8097007e4cec71c86e907260ac403d431182221f04376933b2eaa39f47ef819fa30a3fc20b1d00100621014006819f200616642508fb102c63cbc4008de72f16389c37981a70f8a1434847416383b2044425085990a16058c7bd8127252e46dc39081a70f8a143426a41638622143426a87c10e36058a188c1a7037215f473e419f9f620f2c8008031001a167c0cf8f2f03de20046f3844508965e2c87d84bf0dd21bbc29985930f2a1cfc86590d112ba3ffc4be8f7b07865ca42a5922f21da39f402c8942833f40042cf81110062101473a850d06223dec09781eb2852382c0cf43119d3240042cf922f1cfa044473a850d00622d346f3815d080a49843e084d50946401c86f83109d33400473a850d00622d346f3859f0222101439e873b0e8245f437b87c52dfe13547fe84a3093a401c7ff8ff1201a47d413992c91cfa4af4bee4e7583aa40040d392690e7a1cec38d86f724da39f40dc915d1ef52d360ea90010b3e04440188405001a0114bc58e390dde1bcc1c9873f0f8a3b540d3850d211e128c80392271fe1257625f861503d660a47ff4815a1e61fb22ebc1110b3a3ecc39c8ed48a1b00342348473138a39f2216d1ab1bbd107640a89e885630a8c1688ff08063521c0188ffb001a4344158915b085a400420e858b0a66379cbc586e90f2a50e47ff84bb2bee164a158c2b120050f1e20e8de6856343443438fb100623fec006859b078e3ff48728fff076a129c1588de7008a108c086807f1cea1ba42998795245a1144800846924c50ac68ad80311ff605bc85b8f2f2002142c20d80288063003403080311ffa1434801850905611436a4390d122b600c47fe83cb028215ac2169001081e00a4792850f0a1a141c6f38f2f021e07bc7d885930b3e12ec2618cdf12ba33f47ff90070a0a0edc3e390970c3e189489681d71d7110b686892bf03de3d821ffd4891ef50ff6245847f1cfa39bc7ff432ba2be5bf2158c029082e3a62018c0312fb244fc686867d290d00c603083bd07c6159c9be8061077a0f8c4ec803125e60ef468685b90bae0ffa018c061077a0f8c7a68f7b007627641fe8ff10b723f7c00682cd01fa040415882b500624aac7f78ff919320cac88894252cb6089459b43fd877a00342da90052f82379c21683fd2d122d1e5a3930d16990ff61668101056e0ff27a6c12f2c6201841de83e30ace06e41fd415780c204bc7a68f5d02ad3d3603081532f8205f2795c50b24e6400a77fd78b0de61f147f58efe9e4f003420d84291ff6379c030808e9e4b143c792816f1e5d3c96284850f2006476c7974f078b3e3ec277fd0e51ffd3be628480289def10dc6f34ef5801a3a7625884ea8a5b5e5c2964e99811e379a742c16f0f0539be20b89c89c0f4f6c7bd49c9a4424cea468c50f00511f0eba08ffc8bbb18f480340b384e602ca06fc4731dfd019623684d4801b3a1403290031f62076470390010b3a1284737810501be13543e1873f040217747748fb1001a03ac0d381ab11a1037e703900108e6037c7fd45dd9c0e400403290031f6216742508e6f020a011c0d7857d1ff6037cb0680b081bf0034703900101de11a423693e31ffd0036299800d0bba3dec06f8e7d0fdf06ac7d840df81be14cc2ee8f7b001a069c7d881a91dd204c4bee45dd801a069c06f80eb02760b840ce400d9f62381c80080652006128406f81050b3a07640068ff9060e3cbc2ee857b0fde1d0410045dd80ca142c801457d88e65834936400d80ca400c0ec8e07200216744e48e7d020a0804032900303b2381c800859d012e128473781050e721d043f387c50afa1354355846d200e3ffc30593a3001a1fdc09bc06f1ff901967378e07200201947fd85dd1bce3cac37586f7026e49b474241379d3239f47d88e9d1ef606a477480df026204dcbee4e9d80ca3fec7378e070bba379c79586e90f2a04dc06f900101d604ec0cf94291ded3a660328ffb1cde381c2ee8de71e561ba43ca81371f62037c80080eb03563bd47bd8fff0276067c29994389cc7014c0ac4213824e3cba09bc1a700ca3fec70390010bba379c9518e8480cb3a747d880df0cc2381c80080ef01d601e409b8f2f03aa05f42cf88251ffa0ef487a84310d26398c37786f30e7e1f14a408e991ffe3bd473e811500ca121cb44821303ba280a77ac1af1de93a667039001093a3a62412c50f1049019606f8e6f01de01949f28131027614cc7748e9fa6ca3dea09bc07901be04dc8ec817f01be04dc1838ff91f623a7c0d397d89d3f075c703900124d21cf47f88e9f022a39f277bc53328723ffa731cde71cde4cecb0d8e7d022a5a2271cc59f241645ea06fc0df1d0911d624e8ffe81bf3ec42ee8de7007e037c7378e072002167c8bd86eb0dde1bcc37b873f0f8a48bc7bd8e631ff638e4234846d08e938e67378e07200204140758df301621354774849d1c71398e2ee8de7007e39bc8bd86f30f8a1bac37b8e072002167c06f80eb08e649b47f58df31cc53bd67188ee89c173ffc299849d1e9a50e2598c1ab0a66234653b8f7a8fd73dec23ad74b1ffd037e70390012006166480180df1ffa272473e8fb1012e01bc70390010942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec476a873d0e3600147fe83bd02ae3cac703400580623fec7428f2f034e00042cb857d087a3ec476a873b0dee1cf438d81d5001a17642878161000a4b3c058827308d213a408082cf1fe100c62be800d00623cbc025815303773dec000859708464cec377873f01c348bc7d8404b80623cbc09681a7001a079c0dd8fb101c23ff4204804b08e611bc8008fff132220046f38e272006153c89d830784da54ea025c04b001a12340a9c8011bcd03867d880a100623cbc02581a70002165c00680e108d202c437d873f040207640eb90031ff212fc93c8307061e3d0c0a795e3257215344b740e19f62012c0d380010b2e054c05886f50df61e5439f820101c2076480193d530a63ffa0a9c47308de40041958ffe8063012c0d380010b2e00c4287850b1ffa400c0a98fb11daa1cec37b80b108d211bc9ea8ffe82a7012c0d380010b2e0c4423480b102a61bea188cf7b0002012c0d383112f8a02c2188c15d0bb21594239846f20023ffc1e190c52e5205449b08494806300042ec804b034e0c443d386fb006249b40588ffd200211a42378fff218a14cc1958f7b03b60e7a195c4b3034e00349ea90031f62389c77b84e88623069c000859702a71cfc76a8fb080630ecc204804b0b2e5bfc1f5900101c212b48038fb1259e09cc94c8ff08003003401884050002054c7fd83110656069c2298469090639f4025848d1bce110421b8801200a3ff479783b30a1e163405886f90dea45f438d8fb3138e4f6c80190071ef606eca0586b50901163600084530622120c73e857d82123ec2246d33b020e4a7a229c0011dea0c421ffd68927f50cd684195ae86570c44000800d0656120c4e2432b8656379c01880010882054c2db432b806239f4000831109620cac018840500020c44258800d09d611a48e6827324110cae2028e7d001a13ac23491cd04e609d47f891f50f490c460a98ffb001a0c444008de7008a00c4202832b07fe39f400683111002379c0a98ffb1ffe0ed437486ef0f2a1cfc19a81ef03ce400c7d88f7b2dee37f40d3846913890cd637483ff1cfa0c4420183351db6003400083111002054c01884470966040c15183ff1cfa12346f380691ffe3fec0d381c103723ec43538f7b021a389c0e992f520063c6c8034403825a5f721ffc00d062220040a980311bce3fec7ff83b5080a041c2379422866b003418888011bce054c7fd8fff076a00040188405086a3ff425283351cfa4cec23789c90dd214243ca900308a212d40f792c0866b3ffc0188001086a3ff425281531ff6003418888011bce0114034809d080a027c19a81a703723ec47bd810d22f6389c0e986e920061fdc25a81ef07fb0a8c081433580b247dc188cfff02a63fec0008031080a3cbc188843508823ff46f3850f008a5bf43d586f3065745ec7d843119ffe054c7fd8031080a0c4402c805300be39f46f38ddf27590c46797800100620c44285850f20063ff425a8437065605f437885df21b2100a195cde71ffe054c7fd8001034e453c73e848d037205f42ef90fd2b661a4a188cf2f1ffe0c440188405000210dc7fe96fd0f4e43c4bf08fb086233cbc7ff81531ff600c42028de7008a0c4404186e90e2e4f6c1ff40839bce020c99d96891bbe461473e431182a63fec0228031080a069c8a78e7d03723ec47bd895322f5054e0008031080a10f42178de71ffa054c797850f06223ffc4e496fd1cfa1e9c97390f10372381a188cde71ffa3cbc28783fd1de9054e000800d02a611fc74e4153801a00c40008fb1085e3ff421e8de7080a3ffc0a981e70656069c0dc83111cfa400c99d84b50dd216343ca85332426373a195c1e725ce4b4c73e89c90a12400c89a92be82a700c4000843b1f6204b40308f7b06564b9c0a98e7d03561d3481f432b801a00c40008edb1f6210bc7fe8fff087a379c20281a70622400c25a81ef020616342c9838d0ac24eac2ac43118a120cacb7b4001a0023c1c000416388da39f2000c1631ff640040188405001a3ec40888001086620047fe8f2f0a1e127c00981d50546019439c833507260666a258ff080cb1e8438b83eb002e0582000d0011f620444000900302c63fec0308031080a379c0cc81e31cfa0c4499d82b102fa1bcc0f787c51c623ffc24e806483c7044400689c508d2121c7ff849d09aa1f043df86ed0f5e45ec004c00908a506666f390011f620444000900302c63fec0188405034e0ac473e81b91ef6074c934873f0dde5d547ef81e31e5e05f441281991ffa58041de927e8563044401f933b0dd61bbc37b873f01624cfc91784690fd5078e0d38de70002400c0b18ffb200200c420281b91ef6074c934873d0e761bb4392917b000a061c29990fb0b6a1122000c1631ff640040188405001a166425082b1034e000479788011bce043c7d881d92dee49dc0f1873d0e82142437687c51ffa4cecbaa84d5086239f47ef846905a65a220f1c599080a0764b7b92770e7a1cfc3eb94050a5e3ff42fd895c80030ac40d3900102c63fec018840503c6142c2be8de700021c5c0b08fb1000a38922bec2b1034e40040b18ffb006210142198ffd0bae3ec2158c2b11f6100062858405000215f47fe895d886240122bec10f0b321ba43e9857d0109000608781e300023ecca2c42b1a00216640b18ffb00620ac4797850b14e63cbc2858599080a) (q (ReplayFast.packedGroup 6 0x3ff40048ffb000a003425f81eb285229dc0818fff0a660a8c04e81551f6205f40ea8053011e10dc800849d022257e202cc04522f5004e00280131cfa01642018f2e80b3019400280010ac600247fd84090a1e00a426e9001092220547bd812f285216b2009c06500123fec20480010026400426e805900ca000400480a70ac6023424b406580123fec2048005001a271473e80651ffe11bc0938f2f287e379c8a7933b1cde1ba428487952006373c7d881ef1661049e0328fff094a003400289c51cfa00247fd846f0812143c94489c90b621e9c6f3853321e246349ed8f7b025e29dc0b481a280cb003400289c51cfa0f940008597011a3cbc28780652bda3ec4093977d1ef5049ea0c922e811b00247fd8409000a50fc6f3933b0dd21e8499090032dea06ea032c00500123fec20480010b2e143c94487a721e21f649ed852f1ef60774097944e802700247fd8409000a00042cb800d093e1434085803109aa379c3e0880122fa5bfc79740098002004c2ae80091ffa02340328fff217603862a085ac811b00247fe840f082e0e7c8004065801a12941db80651bce2004797850f1f6208dc1f54065894a001400680132c5239f4000933b1cde1bcc28487c5200602342d1900080b323447974013802640040048ffd2182379c20b8013200243046f3800525ce39f40048ffd00c24cec374871702b204b40978f2f2e023dea009c0091ffa0014006849f081e004c3e087bd0dda01647ff80e11cfa4cec6f388011e5e3ec428781d500c9038624389c4802700247fe8161081e127c26280010b2e004c6f3810f024e023426a8e7d1ffe11a499d96c90dde112439f87d90b6a0774297850920060964070401380123ff42628001001a2004797909d1f62004c151819882c3103c24f8005001a0efc7ff80590f8202346f397c107ae3ec49778163223502360008597021e049c0b184d480b3103c00280010b2e45f437696fd1e4a379c99d8fb103c639f2004c061001a0ef40048de7086602340b78f2f1e5601648008f27005101660048de7077a42e2004c0092e824002004c0091cfa01641de800102ae11a42368fff014a12e48628161200e18f4933900482c313140068ff1056e040c68591b482af10a499d86f30f8a1bbc39f8107000a00042cb84d5094212748018fff285203860708f7a8013001400689c525ce121c23490011ffe12740ab8de7021e10a409387c10f7e1bb43d7800900fd055e030800d0866023a02cc3bd000a00042cb800d024204b40978f2f1ef601ac04c81db00b239f44e292e72002021479581610e421f1409397c11bcd049e00292e7200200344e280010b2e043c214803e810b121c7ff849d080a10cc2188de7200a043c01f87c10f7a1bb43fb8085054610b46474059825a3cbc0978f7b077a01642198431085e379c80290010fde0c4202cc12d1e5e04bc7bd81db024200042cb8f2b02c21c6c39e80e0809f400480284b3213100c600280010b2e1434bc591f3211d001600080051cfa049c0188ffb009e40047d881b91ef6074c2cb81a70222080439e86ed2f16379c3a087c522fa1ce420d85ad02ae01647fe8f250fd9016602c90c509aa11ac7ff415780623fec0279001000a39f47d881b91ef6074c0008597034e0444100873d0dda5e2c6f3873b0e4a0034299974f02ad0166251849d200e01647ff412780623fec0279001000a39f47d881b91ef6074c0008597034e0444100873d0dda5e2c6f387410f8a1ce423485ad2456106c26a84a3200e016686f860b1ff206147f7404f80623fec0028e7d1f6206e47bd81d30002069c2cb804f1bce011408682010e7a1bb4211807e809f001473e81b91ef6070402c81a70002003402784b3086e02340b78f2f09d2049c2cb84831ffe430c80185350a16129c897404f80623fec0028e7d03723dec0e080010aca3ff4204804f090613747ff90c32006155c2848858809f00c47fd83b300de001473e81b91ef602640e08059000200340648ff1052a4d5c8618fdf1fde400c027820926421e8c36c8801042500c60028e7d1f6206e47bd81d3034e00040189741061e0e7e8608de6861f3ff42cb810d04021cf4376830f1fbe105cbaa430fafee3fc2018c0051cfa3ec40dc8f7b03a6069c000859720020444100873d0e821bb43e28031061e379c2e29755007e3f7c1698ff0861f40040188ffd093e3ec40008597034e0444006840f061d00c6006803124f6379a018c0051cfa3ec40dc8f7b03a600042cb81a72002044410087410f8a1cf437680790062586cbaa8fdf007e0b4c2da9688807f11a4243847509a900c62149000800b00042b281a70b2e029c0188ffb000a379c7d8803f20020ac420285c5077a0fecb6442b1820e4cec15886ef20061cfc4a8403f807e3dec7d880051bce00c47fd80010142041c0d385972e823ff420b933b0dde1cfc10096f703ae400c7fc832b920e3fc201fcfb1000a379c01f8107014e00042b281a70b2e00340c0922f03961cf439d86a30dda1bdc99d80b1080a11a4875928d0b510c460ed803f0856123499d846908da1ba47ff87232e9e14ccac385dc800b3ec40029001000200c47fd857d001a069c2cb85ad00963ff4207849f061f054c0abc8011e5d054e0ea8ed50a1e019439c404b886649d2002c00100623fec2be800d034e165c21e8e851e5e) (ReplayFast.packedGroup 6 0x401c284863d1e12172430f88a30a5e188434485790772473ca6f4045801240042cc8de7085212840008ee9008201fc37987c509aa11a437487172e063cbc37787d9014a01a400693e30a66019408182a3239e3dec09a80452b3243944c38ffd03ba142429740459bce400421480011dd2010403f86e90e2e5c0c79780650fce1e842cc84a1008a3ff422485090bde228c1f8857b0af20eec0f29146808b01144ae406580023ba40f38e9f1f6100266f3800d0962002427580011dd20104234848308fe39f47fd8423091a06bc7d8400980023ba46f38041001211a423f8ffb0846140c03f80538dd61e641ea40098b2e00047748de70082014c03e86e90dde1e8438b87e70fb25c0c79780651ff6108c28193210a623ff41e19361001101962cb8de7217614cc2b580a500023ba4020800d01024044802842f1ffa57b428491570af6401c0f292431ff1014e6f3800d0166020480896891bbe10bc1698ffd1cfa01940298f7a8167165c0008ee900823fec211850300fe1ba437787a10fb24c842988ffd07864d842fd900480c700047748041096212cc7ff8ffd082e142402bd22100fd005e7f8801701be05bc1398057080a17141de920721e9015e00b8de701be00047748163024a3dec8008047091a11a42368fff077e096480181611f61005e06f801700c60004774816302463cbc0928f7b03ce4004023800d248e401404784051f62167c31e90071fe2403415b8fff01660b3200bc0a7001a005c139817c802f400408580011dd2011c05786f922fa068c80280df0332015c0b181251ef6028400b800d011e10142198fb11ffa167c967849f07da075c0ec85c31ff2243480141a38332037c00690cc833306140b7cde7200210a44194163a002058c072816f1bce20cc1398ff1001a5aea0c2c273014e00340becff1269e09d20b7c0df001a49ec7fe8163014a00340b785090a1e400c79784bb03de040cb438ff082df40040b180df077e05bc234805707c610fc26690050002029c31e90071fe2561c80682b72896342c7ab8af282df40047fe810b00023ba402380b10dfa1f140b4d11b1f61039620780e51ff9058e06f9001021600047748047001a3ffc23680b10df21c440a581631bce05a420297c082d3037c0008ee9008e40047ff846d02c6379c08580b10dfa1f1424e800d09aa1454976927b1ff9058e214848c81bf40047fd841b20023fec0008ee924da1be4388810b0a06495400b80de82c3000477481af0b3a0ac20a4d4bd300a069200dc1d500023ba4091806b035e0424023809d001a36546cb96d71c6a1c6487885970dee45246f9814908d211bc7fd8057087a0f8ca5083b12006088c00d412d80023ba40d48125025a49546f381331ff50576006899109620004774872724823fc43d282b51f5d055e15b8ff082670efc02b843d1e8904b60008ee903a649a4800810d2dee38848018ffb2df642ec7fe8533082e4d92046c1d300023ba40928f2f011a379c0868ddb1c421c9c7fd8187024f14cc85d408d800205e47978ee9024a1e0c7fd92550e1a1c5cbac8083b06a3ff2032c5971f62025c255806f00023ba400681d9021206bc92c820105461cf44c8871b03ce3cbc288967680a700047748597035a013e0008ee9024a12ac284912f0a6642ec7fd8031a642571c92a4005801a001493d8005077a00c487a84bf0b5900c68008de7021e00047748041080a10c403f90050dde1cfc01880459db6003431e8ff1049a401a018c5970b5a004e0008ee903de07ac7978fb11ef606a476a40098bd64012002c0011dd23fec0269001001a140c20d80051e5e048c7d885ad03aa12fc71181af035239f47bd81eb25ae16bc3648008800b3fec800841b00023ba4281804d0b5a12fc0f780050aca16bc35186c9039200262ca85330a9e4fbc7ff40058b5a3ec47fd9001083600047748503000a05fc0048ad90872401488285eb15dd00260f780011dd200340d781a91cfa3dec02880c725ae5bd4248400580023ba4b4189eb03523dea000c00500123fec0188f2f025a0004800850d287e379c0ab8064800300040188f2f025a00247fd8005287e379c211808c8003004c7fe84b3000243d400290d680031bac3cc80131ffa00247fd800500020034202843709ba379c4e280451cfa013c1d883c31ffe11bc1e8404f80263ff421a8edb00623cbc0968009009e198c33089d50b75013e0098ffd001a001400084dd138a39f476d86ef0e7e12cc0188f2f0b2e3ec49178f7b25a6013c93f86851e79013e0188f2f0002487c09681e72ec2001496985a90d460c1a018c0131ffa00247fd80050002165c0068053006e04c4099812f1ef6013c0938de7008a00c4800815d01061ba437787170e7e4f6c79584dd138a3ec49178e7c82bb12cc21a90988063049c6f3805300263ff40048ffb0062128c95e9006824f014c0098ffd024e40040ae8439200a4af42ee415d80263ff400085ad097e4a1a093c053006e004c85c8ffc809f04cc098803700263ff40048ffb080a106c210804e80a700247fd800d00a6101421183c680a7057400280531ef6049c7318de6824f3ec40048ffb000a00042cb807900b205f4377873f245e450c73e408d800a4cec032d7dd1cf9014e032815d00263ff40028001001a16b4029817d02a9014e029972680cb02840ae806b0026))) (q (ReplayFast.packedGroup 6 0x39f402892d50226069c13992551fe200549ab8d6b1fdd01660348423021a450402c4045a00600147ff80011dd200340f88045096a24547f780711ff6013428183b500f6379c0348423021a016437486eb0dda1e543cc83cf08de39f404f890d200e097ca3d81d303aa14cc7bd8f2f1e86069203dc0011dd201c47fd8503200600147ff800d00f6401c86f890d1cfa02842378dc3024a3dea03dc0011dd201c47fd804d200607c40068045096a24547f780051ffe0aa47f889070142027c7bd81c51d8e39f4422846f0e8901c6022839f008a01c420b87c280e304340008ee90082400c022917b0dd61bdc0388e7d035e02bc1398ff1056a4b0a038c09f0655011680180051ffe0004774800d2002005c088859f1cfa027c4869007008a379c0208e97085245ec7fd86e90de601743aa87c51fe200fc064935705a609cc7f78fdf041235aa022c0171cfa400480180051ffe000477480711ffa01147fd846b00fa01ea022d001001a400c00b8e7d013e2434803863d200a10fc022407b88d6436a022c017008901c6006809f03e212fc08182b51fe1014e202841b081e3fec027d2751ff901168538e7c802f000477481af002d002680785110e421eac9444005810239f40048051008a00147fd848708664cba002c005034e01141e184b900e23dec029900303be00047748125010239f492a870d0e46061c2998467090640047118fb0800b01140408e7d00120144029900300e23dec0008ee9001a031c241848720023fec20d85990a06013c2988687000a020c81f404f80023ba409287d52292020c92a4045810239f4004805100a6400c0008ee9001a3ff42848045018e11a4241848720023fec3f6978f21b5011602990031ffa1424af6800900023ba40388f7b024a020473e81a700623fec2438133200203942cc8029225e10fc29990052b0e170c2f485ad1a9d0026029900300e23dec0408e7d089a00346f3800920023fc42588483008a0b4c7fe841700f6069cbc8804e80f714240008ee925ce07747fd85030a5a4c82029c0011dd201c47bd8125010239f403d8483090e40047fd80531bce043c387808383523ec2029c07b010239f42438ffb0906400423480011dd2014c7fe90db0f361f040b4405380f6020473e80530182121c04185bf105a3fc2041c07b010239f402980c3033d014e0008ee9010239f403d84871ff6140c02684832002106c23480711ef604940068053018a069c92a87150f3e0f52029c0011dd2140c026841b00a2379c029978a80f70004774807b1ff612ec0388f7b010239f4041802500a2119c6f3853308464d947d8408380f63fec0408e7d001a031c0d38fb100023ba40388f7b024a495438881d31c4640040ae81ef011901ee03880811cfa0004006936d0a821d0c9774071810239f4052800d00e2400c25d854f03d6040c03d81a728520684010813b018a256c48693be80f7020c80080811cfa01c480184bb0a9e4f947fd80011dd2140c026807b1e5e3ec42cf916a80f701c480181eb0a9e12ec0408e7d014a0034b7a8135034a01ecb388f432b2d01ee0408e7d00e2400cb7a8fb1037a153c0d284bb27ca3fec0f5800d014a040c041900100a201ec23480b304da3f3c486860e8167106c0008ee90a0601341d883c3079e3ff403ec79b0f82446a03dc0811cfa01c4801854f034a07ac052800d02264c44a52920280e3020c80080811cfa11340008ee90b3200240388fb103b2035408882010e7a1ce438d87d72e063cbc0f3813500f63fec24380e5016612e409b807c8167029400680df020501ee088859903b2080439e87d70e221ce4052844d00023ba4006841b24aa002c007807d07fa01ea038c0811cfa11340419001001201442cc84a1014a0004774800d034e4b5423484871ff60134281841b016613543e0917d0e361e6c9909703079e3ff479783b109724b4c03889431e7902ce041900102223ec2004cde7021e0022041c0811cfa113400684830106400c05981a725aa379c004810d1f6102ce0598551001a020473e80832006120c083966925aa4b9c7d88de71c4e3fea083c0b30a92000400680811cfa120c2588ee91322041c063945525ce540c0108ffb03ba06742818aef1fe20d44a669362820f02cc00680811cfa020c8018483014a1134b2c8fb101aa037c6f3810d0011037e02881130076055c78940d58b36000477483b1077e0f0c7fd8ffd0a06102428480d4816700340408e7d0106400c24184b100023ba49f290c508ce3fec7fe83b11f62140c2048e2e8107120c052854f03d60964a498037004a06f489d80c92622430ca52919881030004774800d014e011c7d88109035e020400b900301063dec2a781eb217626447fd850301663cbcab985970c2902ce2a796f5029206941a992df2061020e7d880812006000477481af002e04940e9808d03de05743889255025a3fec39d90bb0e4a1732040c44d01020004774810903b206bc2cd8017040204cc39e8ffb22fa4c8404140819bce041c0044045a86a4392004cfff014a00047748de7008201a40068009200210a42cc84a100fe1ba437786f30f421c5c3d687d90f8a5c0c26a8f2f08d201f40228ffb0a064c842958ffd218a3bfcb948533089617042e98065200e040c15186290aee00144c487f680fb1f9c3d084a10b323ffc25c84bd1ffa) (q (ReplayFast.packedGroup 6 0x140c1da8405086e38bc7fe4031800a3ffc04e80131ff6002c25381d9001201646f380011dd2140c2cd804b0fa6014420280310a55014602587d300023ba40028fff0016004c7fd801b1ef6027425381d9001201646f385030b360ed40068045009e38a429587e908121ebc7fe84510966486a027c1e70ad600142848ffd096649ac20083c513b653bc79c85e2809700147ff809d00263fec00584a703b2002402c8de7076a00343d087950fce4c842288e291ffa11a4018934c803704940d4853524aa372c982400980160034004801b1bce00c40198edf1ff900ce284800a806310dc019401b80120a8c005804b0062006c019c5091ff9006e20280011dd2003425997031db63cbc00d81028063004c03c804e803700147ff81e72e160192004c0d300023ba40098ffb009a00147ff80091e5e006c6f3803100663ff49d8805680670a8c00684b324d610040148033084a4a9c8028ff90ba60abc803404f9bce3fec0008ee902fe140c2118a4a8063000477480131ff60134005840500fe1bbc3ec859b2629006e0028fff00263fec1da800b00023ba400d8405086e3abc7fe401b80123cbc7f882a300263fec0008ee9003604947bd80a103ce209c7fe84090051006e0048f2f1fe2433c7ef80dd01a6004c7fd800b03b200147ff80011dd2003400d8fef27460aa41048ff9200e445c92191910e7e028404f85971caa080200dc0091e5e3fc415180131ff6002c0008ee90146006c80382af1ff207b44138ffd0062000477481a7035e5e6473e401b800a3ffc00584a700023ba4068919103ce165c7bd81a9016900260028fff00263fec0008ee900165b5c0258de7003639f485380011dd2048c0028fff094e101421b80091ff9012e87886ef0e361cf406982a300023ba40098ffb009a002c0ec800d00f201fc9d88405096613b42cb804f0405004e00581d900023ba400980531e5e018cb6b871b0e7a012c15180d300a1012e00580531e5e018c0008ee90246012c20280051ffe129c0ec809d02ca04347f897c31bcd018e28887c280a7004c8608de700a63dec05081e7021a01a40028fff0016129c0ec809d001a166c03183fd0a8d014e6f3810d00023ba40348013000a3ffc00584a703b2027429a93050e521c8c9198739054601460ff804f87264ab47f8404b8026002c0ec80011dd2166c1cf8047808245ec8c794808027000477481a7035e4b9c73e400b800a3ffc801800b094a12747fe900100265bec7fd4013a00600147ff800b094a3ff425490070026000477480471bce01048bd86eb0f32126c0068503076a0f3c237844f1cfa4d9404f8070808f400c0028fff001612947fe849d200212a4803801300023ba421b92751ff6140c93e90e721b240142f58ce2808b00047748503000a3ffc797817902464fc403e8e7c8027101493a8ffb0842004a005d003001601140299000808b011c803800b04b6379c02290c11ff5011602390070016101420484211ffa004e87390048017011c80380451ff2075c80180051ffe02740008ee9001a002c6f38041021a45ec04186eb0dde4e8c37b873f1fe20074027801303d639f42cf8f7b051640040d48e2124023fea005c047200e01147fc9003000a3ffc0008ee9001a01ec0058051274600740f581ef1ef605e409281a900961e0c7fd83b524aa0f4c3cf8714809700047749003008e401c00680451ff201ec0058051274600740f58f7b035204940f78f2f03ae40042cf8e2302a63fec0258ffc8017400c0028fff00023ba4035800b00de3cbc7fe808d2002012c7fd850308d60202046c06f1ffa000477496fb086e3fec281894e80f7400c00081110212400473e8ff1013e0344a2181eb25621d22028d003008e401c26180451ff2075c0028fff013a0004774800d0e021fdc37b8739009e39f404f8051035201c67bd81eb02ae040a028c1d7000a3ffc04e87f70e72460c3cd925924d2165c7f89001232210f40388ffa809f075c0008ee9035e005c97081ff04e63fc41c99298808f01147fc81d7000a3ffc04e80011dd20abc0288ffb00f639f40238109002e013c1cf808380d20232027c0511ff6400c20280831bce105c027408380f639f400b80011dd204240288ffb008a3fe415781d7200600147ff809d2df63ff403784150e02401437b90d3030a4b8203dc0511ff6400c006807b080a014c80084b524024b9c245808280f701147fc82af03ae00147ff809d00023ba403d8de700d20104086808da28245ea03dc0511ff601147fc82af200600340258ffd00de01ec80084b524024b9c245843d01070d6486184e680f7075c0028fff013a0034088859f2d8a49643e2803f834e00fc9774051808a3fe415781d7000a3ffc04e80011dd2140c02c8de700a201ac005806f1e5e3ff403e8e7d00f602042359001086e253a040c0051ffe0ed40008ee9009a0f3c3cb879d0f2a1c4c228814b0a66069c0d494bd1ef501f62378dc280a300147ff809d008a3fe40eb82af00b2379c0008ee900a201ec73e810908de5e54380407b880a429a028c0051ffe02740228ff903ae0abc02c8de7079601440888109200239f47f89443200a01c43cb87a108163ff421b90cf0b7d01c60028fff076a00041e98ee880a300147ff809d03ae0abc02c8de7076a00047748503009a460c38087110f3645e41e7846908de) (ReplayFast.packedGroup 6 0x6c40e38ab7211a095c30993e3272635045f74199981a06645c581d92b52310c3008c450d2e19f447f8dc50b7216dc16592f32bba44f46cf857f2b3e18749f341d9ab52310c18f95a9188647b441741d58be20706344881b10421d740ddc6e500cb423441c9370800b18ac340800500c906c6221945708f5067e2f5819f0d1106b61ec93a88347341cac5419f8ce630c20ccc5fd1645061e170866525a255520c2c45b25e105f634c869f0efa4fd4b46932b0aea08348a641718d461a848c0416f8cd6186441541698166265a0b3c2f72a3216d48ea93c282cb4124ade4163a3fe4a52049d3f101265afc24c41619fb232340ae940d146505760098c5f0a2e31fa0adc1450025055e1928316826b37a413840719e6e28a40388dd100c501eea9c838705c241b409c8d5480e33cdc514860700f5018e03d8071026a181c03181572e1901c689889f900e2287430b8a2b0d2e52545144071826a287c031961f00e105666dc961682af50ac88241538c0219f4b86414b8c02311a0a4d335098a459209bc6990ffd04d679b8a288267158c98d412dad0e48ea092c5b901f240f2091d1f10d3d044e5c68bcb007a2dea085c14516f5041e47989f307ce5b8207cd6810b710396b15885506c6263a06fc6752ad103769b9952c81ab186c36e40d3a27a474c97440c9830606c2063cb9b17c60d8c5d240c584d254ea032c6cb0c560dfc0b8868100c90306343940f03b902d677e81dc81670c04115822d05d2119401d40af9c220b22051c4f51e9102365c19496810b138489b40818ae613dcab2955d0a6d01f607c85b680f7287c038ca210a2e286a032d4eb2d7a5da415c936b26924ebc2c14063943e0e9c51040578ace0d640618cff1161014633887f10b9d013e2f5804a807f158ca664013984e005c01f8012808b2034a37401380262f1c4c5804f1a0a27640288045149a31d2022c0511a7e005c0228cb12d320d8c10e941b2e5a34ea028c013178e013c68289d915da2d840228cb1002e19fc4c286c7221e0fd43038d3b05fe337c63a8d2b24320f9c81191b52cde3f1c82b84c900a218ec82e863327423beca25923b033a0564738815a80a307e40fa82d70d3619ac85a90e9224e0d7c11081a9229a41c2027c0170cd619fc0098bc7009e34fc363910f07ea17bc30382ff19be40bc63a404f8c2e01146588013178e1a5c3d4835d06c6472c63a4045a262005e6138d3d0bd6005c658804518ea1a6c027861d00a234fc3158d3b0ce2435430b8d050d12206c3b48053a33e0874a07405186c65782027cd3d002e32c40228c75009e34fc613868300a2077468195b480a31834226860f04ae004c5e3898b13b250c4a048efb15da34cc4a181830cca4c0427897b0809f17ac0228c75009b0d8c025c6e3234901160098bc711de472c69f801b86ba3a34af0401780262f1c00b837518e9005e34d8d3d0bd6005c69d86710d12435440d86170ed23414a0795a1184d005e0098bc706aa34f42f5898b002e185c682976f13b23bec69f8c27234a24b4a658819043a050484b85bd19d229a463894fd00760c740b38178802f1a6c2f590d50ce634aa009c017196200640098c74802f2d8400b839304e60b2c00d8d99007f0c84534401b802e006c61380338c3219ac1129614806309cc3038d9f0b724f9c979861d075a183a00dc5fd19be503453440178c3234f42f5801318ea0b84a4b8d3f0d060e1c33280170d32193469994132381005e69e85eb184e199c86a869f0ca61dc4ab38b608027186461390e9044a2d82006c431227d002e32b956680130e3436040058d965182000cfb10012005c73e8013000201a48d9400180160024800859d022200147ff84a703b202740008ee90062460c38092590e3645e40d381a91ef600cc00d8ffb0016000477483bd001a5c0c797400d801a002400b8e7d00363fec02e80c504e6027c09a94bd25a600ec1318327068208148e18fee8063006c7fd801300623cbc02280331e76401c01f8ff0806700248008ffd081e00147ff83b722fa002480080331145011600480171cfa006c7fd805d013e002c800859d022207642b5800500023ba4006873d0402069c0d480c52c523dec7f8828b052a04d4a5e821b27fe154a018c2a30012002c800859d022207640068ff1007e401c018871b0e7a4542018c0011dd2048c00d8ffb002600c4005403f8546002400b8e7d00363fec02e800d055e0aa47fc8fef26ae0a2c247839d059d00c68078f3b1ff9006e0098009002e39f400590010b3a00147ff8e972365004e00580092002167408880051ffe129c0008ee9080a004c7fd804d076a11ac26a87c10f365692009c01b1ffa101400480171cfa002c800859d03b200147ff809d00023ba400684331bce01a402380850025006e2028009002e39f400590010b3a04440ec80051ffe00341db801b1ff6142445187a722fa1cfc3e0803f24d1006e0028fff076e002c00490010b3a0444253846b09aa1f04019917d1145004e0d392ee801300240028fff00263fec00584a703b202740008ee900b2379c00d8f7b00960114027802908123ff485b80131ff600147ff80011dd2002c00d8f7b0096027425381d9001201646f38045009e00c429994bd034a00a4210900506a6510c96f404b800a3ffc04e80131ff6002c25381d9001201646f380011dd2)))) (q (q (ReplayFast.packedGroup 6 0x1cd403581291d921f441b186dd034e0c9c05580ad23fa020c00a812b033a07bc283820325a6375485b8fa284073d5485b8dcc83df144ca2d865c833b1a5c2b8851b0c4a187c33b865b05ba144c75e8db1230d04ae27d82df025504a60d38327033a02b40d58fab25a63d6c00ad22322da1d6400a812904ba0cca0cec46908fa3ad402c92d51c3501ae23481a7064e4d9c7a8806b0b2612ec25f819d035611f41e580591d7a3aa496a8e14833b06740f792d31f4e3c447d041ef9eb23c447a9419d8a1e45b47d08121033901ae23481eb03de080c78e806b2fbe45b40da8015025202b49074203834e06a40d58b631d7e271472541f782b211a430b84cd03c6189431185970d52080c2c593670a6608140fd81f7076e164c0f581ef1b0a2d8c6bd43b7897612fc6d48da5013a01bc1db9008840b1aa42cb820302b211a49b384cd1b19080e0ac84690c2e13340f186250c3e15c46d68d8f0b2e139420281fb03ee080c25984b11b4e36ac1db809d1d71080e9b18d9c83c74d749ba883e82b3078c0ac965503c60564a6083dd0a3a1aa42cb802b2b8220ec3ef851522264eda0acc51b03c6080c1b1851d034e0c9c2b886770d52165c0ac883b2b821ab430e83b9040a038c64f43b98c3a50c4307860d04ae43941dc81832dd21f943be9301182252cc60743b999ea464c679415983c6080c1b1851d0ed21f7cb7481591bc65b2c30c8c9719ba338ca6e8ba882b31f7cb7481e30406147419386a92c4a0c9c6088c0b0d9e157ca6e815884071ac4421879310762f0428e85150a364fb464b8c0719ba338c6f194dd0c322ea20f1c2030776069c0f183b90a3632521dcd1930771078e1dd851507861ac4421879303c64fb465243c386c64b7465243bb8a3a145468441e383c629621dcc3b90a363354ae0883b0ed23014b658cce8773146c56b43b38c1e010c70f8be08763133430b8669260e42d4372874a874f4b64407437f94620d7c1bf816086bf0c8c898835f06460e7e36686070d1a50ac34a41599ac618040ac435f86be084a1bfc515145d0d7e5188517145d0d064ec8c70867f199c26695e70c9a274219dc653065717ac3444323a20e28d218fc8ef1151084e525821315b62952188d119103a0bac3298eba861f08948744213a26201c451b831114120c3c1098d53059a294c2fa80dd145a595cb36876d06ba1b94692901c81bb1a8c1a994f3070e54e403d901f01b9084e18783111412186403880e9042628b41a982cd13d208941d18a4a861f0c4450486190cfe01c4074832314ae084c51682e1059a54e418f80710cd6218c07486012e5a52dc6e280f92c8644f4979857f23a65444a9e967512be293c30e803f06ba0c3c52842138426295a191c311141201c40748d53059a0c7e52983178bea00ca188c0710cd603a418886c711de354c51682cd14a60b5c2fa8317063e292430b95e7224e2944b9788f2863f1a9c8ee89d90abe10744f48a4f289a292a18bc8ef145a1b1c33f807110c60d644f483170c2e29246638a4b0192293a18bc35913d201c44778a2d05ae03a4bdd8a4a862301c451b8a5710c60c4410e9699145a22a40594311ae5a265c52993d914590c3e2b79154860f4b646fb42ff80c25d42169c751072d0b3e2b290b0859b27fc1668a030a3227f2166c2b50d9a27fc4fe851711ba093215aca0113fa14544ff419f8d96067a0b4cedb02d102fe2b380be85634104a5142278ac6089a098c131289d0aa63418c9a852b41dc19c428183d20cfa017c62d005d09d632f858084e310fc8bf42698d3242b212fd5c32ecd096e30d8f6884b31864140424f828a13d40c1941f1e625fe2126cb4704365b6c4fd42378c1e095c84642238c2e0882059c2e101662d3a110c6671691086e5ae8b508427282451b8d5f13f5083630c90e88413186430b8bb113b2335a102ccfb1a02318456f8ca1040707f4127420186a60d120ffc14507462dec10e83cb0b7d07e63359195044a52c20fac5eb2349079e8da91c483c7181c1914199833206c20edc33b151106668988198833f0d541bb87e08333012c60d861703b605840cc8c430cce3b2440d819e8333078c0cc8d531881078e0ed8bef02c21a6c0258c1b0c2e2ffc00986692169077e0c197b12655076e02581991882306c30b803107360d44988830104ce3db4622861d03b618bc621867d05c254e4a88967480972c8c0258199188217f4a608c0c8097012c0cc8c410062276455b9173144e0e6c6a9844d1872058462181830026447c0cf404b988a066462088ff03b6012c62181df17a230e20efcc4503b600c447f81df115205820efc1e30c3a079c5ff80312ad2194c0ef968c83cf1dcc5ff41e397fe00c4988860f2862058412b8c390ee600c419881df8306276455b404b80962ffa0ccc199188a2ffca0d81db80620d748e58bee83b30b543324199833206c68418c428333082c512403183b606c45ff81991882311430f86752ad22fbc34b81d9181a56a46218b8b16460b2c2fa803083b7076460695a92baa310a0ecc1b103323104ad48c43171617cc03881d9188a19d430f91fb26e20d745f7880b05c2300c3fe82310ba230c20ecd5a90416310a0d8d5a92262310a0ccc1992b52354c621419983b22ffc62286972b52310c33e8b8b0c0216dc2dc8dc5079608740cc94c11836004c30d8669260e) (q (ReplayFast.packedGroup 6 0x53c75940d7a8ee018406b810101fe563425e839103164bfca17953681af0364a3b80610006035c97581c3025e19ecabe94db05024b1a097d2eb012e026c7de8e8305764ee48da812e8577026c04b92eb034a390474490c50b6608f628881b4825f44ec01b812f1206119a0e1c00325d60364a3b83592a1a070c8e3829c8387025c001809b1d160364a868e8928ee01840a78e8281af19fc06c947700c2182ca8680d71afe062c97f942f0cc9062e06c950d28ee01840018099012e3994733814f1cb5035e06c94770c16543400183590132025c0e185672d4e062c7328e67039a396c355814101ad062e1ac94091e26000c04a818b24a600ec02f8df483870364a86947700c2000c04b90c508ce4b1c01b81c3034a59fc11481b5047a06d404b814f1d5a14447274229812e3a947508e470a22267c4d9856f1335070e06c950d28ee01840018099012e3994733814f1cb60bcc72c414f8d5606d44e9856d1385036603080030132025c04d80d903d607c47308e570c1640742c540d980c251dc00195e921c6398497f854d0cc901864eb806081af24ac1eb890e80c30d6403086c7282101862b0800306b2072c06c8f5101de15840c98003012a070c635846501ae053c132803b0452017c03085bc84531584bf9414f86b20a7c8d881ce81af31ac232856106b2073c0a7903b0772099478990c701ae0a7a0e1c3590006063c3478561012a027404b809b0aa23a1c7518eb104ca057c0da822903860c62114c09d012e142c72441b5927226cc1b1891a81b302540018561036a0d6406c81c3829e073a0dac193031e0d640da803b077209947899687095e010a0dac193031e00e49c0939a81b3064c2b0800306b2073c8d882a12bea0b4206bc67d13a9000e1ac80d70d8e504406b86c70006030c1ac8273034e026404e8ced2162070c6a98fe701b20a3c2de85b90c0e09c42729331227e374c0da8fa71efa08a47bb40d9801e036404c809b0c263b2c7b38ec526723e147118f88837351d4487417d922651d447540d7818609cc06780d701b2036c04c809d013606e41da82bb07c625044b889b902c2185c995817d0ef6192445c43e38132027404b809b08561ed4423842d125d0ed64e9842112ed0aee0018e52851715cc4cf41b98006030c2b081b907c6030c04c809b13ae0ed420584251f123e74147828b05765aac67544258132026c2668977122e4cac3be88431c7625aa205c0c3081613344bb8363122d102e04c809b1f120a2c7c943e3a6723794b4543b58132026c49789130c2e41c447541b9800602f406189710c2e275c2b089d303721a5c4a080950132026c0b0932b0efa210c822864b08ca324404c809b04ca35f434f41b99282025404c809d1b0215642ab84ff09fa15ac1da93f502c1000e1f18003031e02dc05e860d0c26099400e903a80070f8c20586c70372030c13981a70132027404b809b084a0694001842b0f6a211c4978977085b245c4b694f5265510ae04c809b231610ac49e89c326562472215d18b2242026404e809b260614f497e892a8007033c00180d701b2036c04c809d128225c44e989b902c2185c0be86691b1635e4ab98d76884b0f8c18044218132027404b89c31366211c98491c887c7102c36383e3051e16921f1c0bd018616f42dc83bf0c0e0f8a205c1bf21611006b978401118a347c1a988e7081623d2200c4011a3d107604b809b04b11006b6d83530801102e34d86690807025c04d82590c32428a200c0970136214c42d83fda8ea0fee3bc81c704b10fb611288ac87a70964b078398869f44c41a743cf8132025c9858070869f24241f6889b0132025c1e7834f124a51d43bd873507a50f3e1f6889b079e026404e80972a1e26fc4c983f5a5f21f7498543f1a61624221f6cfed079d0fae97c899287cb51d448443d7a63e51d21eac099013a4be4848897a87a33d1c0b443cf879e44c41e843d3a616264a1e8c9ad0a2a264a1e7d13113990f1e11288b286f30de476e43c58abe43e2095c12b03310f0e5748cab03fa3482123cde10b96091c6d98e768777485c5f843b9a3ae0a821dbc03904ca0b7a1dac03b12465dd21b4c10d1bfd0ca6052906e85bf183ca3f861285bb2d1454f8b7d16ee1a5c8fc42b78d3e449c3b882d705e22cdc1128b9a84d3500c893425dae3a501c4b9958a847b39342878eaa8127158cb0f8092840b4a2c72e4203900a44fc70741fb8d2e08f20fbd42d26e107be34b938483c71a0ca2841b59ba63e9c2098f9e833b0c746c441598d060d44aaa83872aa653cc0f584ef0d7d04ae8d08160825339dc24485290fa61e84b7e886081a3174c939950c81570adc6f6408392c646d4068406b93ca281c0fe8a1280b3467c0b040158ae219dc35486970b2e056430b84cd03c6187c311862503ee09a48778ec9105220ac3f985150a360da43e8918b0e6a1eec0fd932700d600540c0832903562d8c0f7884709e213e4226808308a900562b881590c2e13342cb867703c6188c312869703ee43bc3f983691052462c41587bb03f64c9c354861f0a361cd403581291d921f4428a8269034e0c9c00a884708fa06d422680591d7a0ed4bef85130406115427892d301071ecc2ad897f0e1100562b881590c2e13342cb867703c6188c312869703ee43bc3f983691052462c41587bb03f64c9c354861f0a36) (ReplayFast.packedGroup 6 0xfc404c809d0e5a44841f5400f87e2264a001c003013a026402e875b2242003c1f589be801f01740e380030022237c007815113c21a5c30c9307132501760018011083a237a008d4770006003c1a78949013a025c49283e50ef61f8c00889bf02a227841b1805d12ea030c22f94311d463ef4730405d80060f948c5869b132619a4aa140118006026404e83ea801f000c4e68909002226fc02e87e50efa003ca3a8924801f000c007947711bd017604c91c913590046001800f11be00444eb89248023000c484866b001e237c34d947507ae462c0a089032a8625d2007c0031212000c00789bf0d3219ac201400f8006026404d8909001e24948948225117d003e00189090cd60d3c4a483392aae22ac4ba89e106ba186c34b90b480070d3c20080d9002219fc17080ff00065424bd940038006035c0078011019e0174136800306a602740df86a702e240943459642819f003c00882e1019e036c04c809d2dde04bc7308f9906420be48ea92491efa3ddc19e8dd2825f03fc00882e10cfe542406c97b281ff017400882e10cfe036400183530132025c0c8955501fe0c8472c88651f1903fe2c5819101320274ac486a10ace03fc9638fe31f5103fe0c8802101de4f7c0e240618cfe0c844aa405d8006004406c805d01fe0c8433f809d012e018468692c481ff026404e80971f323a6c0c6823480bb0044170867f01b25424a9c8d0d0a01003e00882e101b2000c1a981a7019e003c04b809b069621d4a74834501fe0bec02e82351e02390473692cb236e3a2202ec01106a60b841a2800301b254ec04a80970136017489e860f0c260b7c25e93dd1e8605c405c8e7e80bb00441a982e1068a000c06c80ff05f20d2c0c8867f012a3cd402e803b2a12184a02ec01106a60b8406c867f00ba3c04b0192c7097a183a07fc2e106a621d404e80970136405474092cb203203fc097805d80ba16f2097c09b1fc2027480a80971d020a040f488d9078e066207fc09b013a405404b8e8100b60a040f489d3051626e206cc0110cfe0b841a980950ac206541a5826f1bae081a008c18b01b2000c04c809b002206d404c809b037a2392008c67f00220364001809d013603fc1ae812f202a0ae418982192d0a409207fc099013a03fc0978f9881ff027404d80ff238e535c80940ff813a04bc825401181b203fc2b58003031600440d2418b8006232448980990136062a0dad32b029f1dd48a54011829e000c00882b901b203fc25d81c30f1646f41ca835d036a216a0e1c09701361d7412c414f8006004415c80d901fe12ec4a6892b029e0d7443d81b59c7a5f1a0a7c09901361dcc198401181b2000c0a780030132026c0e180d901fe502c008809901363e04097c32106fd00462b58099013626c41b186750cee3e0c0f88391057e3e047bc82fb00223c5207fc0d90006053c04d80ff025e06d442d823d864240620dac00301b204bc04d81a5013206d433b89b1031508a611288a4836b24e406c8003025e06941b181b4834b026404d88c9118e23944d8867711a504be06c8003025e069411488d90ae2234a114c00301b204bc0d2822902c215c448d4229825e06d604c809b06621de40e3809704b1069604c8097013623940d2892a825f036400181b5029e15c409741e99f6a405a0dec90f2b06230a0d2c3fb0661053e04b809b11ca24ac1fe890e81ff036407f80030c160ae40a781e9025e08a40de823d034a192cb94900a847b54f432589a5201506f60de81bf0d4e1a2c7e5859f20c108a6001814f012e0b2c74a41e9829e4ce404b800325c63a520a7c00301fe03640f4823d0576053c6f296552bc9069633e949e829f12c430582b9285e053c33e85e70c0a4fa49b5414fa9ae182c18c9431034a053cb948228863350bc818867f06850aee11e80030596000c06c812f0b32025c749423d8006036499c812f10ca166c2cc8fbe83d3025c00180d9025e182c0f48d731ae208f426282bb0ae24a4c46942bba526239211ec60b012e166475b41e980060364097860b2672166cb3d40ff81fe182c0018099012e07a473288651f2907a611e81e88503120c999423d8132025c99c8e510b3608f20f4c09903d208f42cd8f72847b0364001812e83d3000c06c812f0b3a133411e81e9129a24bc2b79431127908f646688e5286215bc46b41e9812e026c1e940ff81b2000c04c809701364bac7c593391f12166407f412f8132025c04d80ff9282274c0b088d907f64caa06cc0ff2b1a036409794db2a1a522c305838f012a040c04c809b25d604547bf412f81b203fc001812f0132026c1658f7e83872324489818b91d61864838412fab1a19ec305901d03e241fcba140d981fe19ec00180d90c16543480e88352e85036607f80d90c2a19ec04b809b29b607a4a178e8102030bcc33240ff8006035c04c809d01fe21947c840ff8006035c06cc6c7037a06fc35340d7812e0274030c2cb1d21000e001806128ee036406b8e6101fe536ca86967f050204f4a1d40ff81fe000c06b8e61012e027404d8e8728ee040475196490741040604e80d7012e000c0808eb300c251dc06c814f1d6104060018097013a035ca3b8e611f7a3a8c03081a51c920364758850b036903fe03094770006035c06c8867012e02740808e61034a392475894d51d4603fc260823d1d4d03fe04e80971d62))) (q (ReplayFast.packedGroup 6 0x25c04d80cf0186233c1f688f48187087400181dd0386030a06dc67311a5033e12c80110ed2000c462833b05d5027633989b2813311647ee860c80bb05a45a740118eea004402e809912d2038c48c8f470022017441187930139026640c90970022026204ec00f1bd6036a04cc09d01321f7c97c805d0eea000c04a812f13b23bec07f899701b6033c0c28341121d04be478896d28ea062a07fc9d9045608b404a831f01b6116c978815f05924e7c4ed919a80bb017410e812f038603fa097c75d012e026c13d88ce81ff2334061c8c5013a02643ef92f911ae1dd4397809728ea4c2c4638295110101763ef87750e5e000c04c809d012e07740e1805c8023000c23480ff0186077404e80990fbe4be43ba87690eba1cbc04b821d0022235c462947526160bc44638f8f1101030e234812f043a030a097c1dd0005030e234812f0fbe1dd400780950132026c061822d045602cc0af88e72656243c199868303b104be00185eb0ed20bac32b822281ff11a43ba875d000602540ee821d0022233c47a947501662462008c09701365f2a007c00300220cac00186710c9619bc339800f2ede26ca071d47511e9033e3ba872f0132025ca3a80ce81b71f7c3ba8099013a030c071947501b5038e3ef8775123251d406140dba5f22472061c099013a030a06cc267063e0eca067d30b1109017646288cf28ea4c2c97c88c711020a5446b401b8cce2edc3ff4011801e206c3ae80970136004400d82591189006e001809506aa006c48790390345006e40d8819212e1f7c3db8003012a026404e809700360664423930311e20d0447d401b86aa000c2f586d121421ec44784011903600643ba94750eba228400d88c70c320894008401b8eea51d43db872f0132025c00d88852616246200dc9d91fda245c99381608023025c04d827e801f23ac00888c90c32025c04d800f10361d7411482828023004400188ef2396006c4a64011801e206c3ba817c801f000c2f586890ce624e2001c34f000621741a78003001e5b6c4a089330a2a24e2001c0030022017406788d925f61cd43c888f6819f017400880cf10a5030e47d92f911e901760018011001e025c04d82590ec61cd497d80d901b6017406140db8022003c11280c281b322ccb6d884e80bb19ac04b809b00b9030e01896db00e1000e0088003012e026c44088890cd2220c43e822500bb107c32b84028023030c0088003069e026404e809700ba23ec4758883033223d427a81fd0365017606d80c3001e0174008834f01b203fc0a280e307ae247207fc981002624cc1ea87dd25f5038e04c809d012e0fd206dc05d0186003c008800301320274447888925f21f943be9475110a036636381588187026404e80d90e5a44848c580c300ba004447d947511de247206cc003019e212c1e78868819f5b6c00740c3a5f214f427b897a80bb00440018099013a025c02e89c3113e266497c87e50e6e05c202ec05d019e030c00880131372026404e809725f21f9439b930b0331033e0618011069e026404e8097019e24f406c92f90fca1cdc98588ea81b30d3c49940cf801e030c008947101c603644bd800f01c6036404c809d013619a497c84f50fca44840ef8737019e550c06d40e3801e1b340088099012e2604071856312da185c78688fa81c7004498d891d11f605141eb40d98132027427b809b03be468c30e931101b1036e0078099012e00fc06d930b11e1036e007803f12d1033e1a8891a8187000c02e88930006003cb6d884a80bb004400780030132027404d859700ba227c44780ff260615bc3f2877d01860b84133895b0c2208f4425405d869e004404c809d012e01744e1894d03fa06cc27b89b280bb00441a7805d25f61cb439a8791085607f4169405d80220d3c04c809d012e23ac49e93030fca1cdc06d40118022038c02e89d3133214544d9405d819e0044495835100ba003a071c0cf02a2038c477816081c7033c097800f0d8e0d4498d95550a8653ca067c0110006033c44f81511126222400185151119033e0678099012e038c0a88199034a004a071c0110132025c4cc80e30ef61cd40b8d30b121d038e00881b8819f033c97d872d231651d447a851511f1033e001834f0132025c07188868023000c1a780cf02e2221c0088f471226005449c401182e20d3c0678697125e4c9c30b87b90021069666d947482e3026404d80cf02e24bec396918b26561ccc3dc86a9001e000c04a809d012e211c0c58bd111b5062e0b4891682e30f44001818b019d03fe001835101fe05c40c5c885018622343be945e82e3026404d92fb0e5a462c995812f9236145448c40ff80060d3c04c809701fe221a067c00f00060d3c04c8097019e221c4a086cd0aba4c6c07fc91301c723aca3a877b0e6a036e9858932819f0f4400780cf02c20366b6d835e81af187407140cf8132026c0da40c380060d3c04c809b110a4cac443405d8aba5332008d33711d5003e008834f1292000c44d80970136003c46f861904b21d8c0e3873525f627340a889e113261a5c983400f80220d3c4a48003012a017400783d10c2e24944ba83e508b655fc3ba914b13c1003e008809d012e003c399872d0e6e1ee48c5869f07ca1a5c49289e11e8e05444ba88471399003e001889b0132025c007405d8cd62422008c9bf1326000c44d8099012e) (q (ReplayFast.packedGroup 6 0x48c44cb97b92542036c6ae41eb83d6185ca51940f1a3507ae9bd8997191101fe0d981b1037a01fc67a81eb17ba1864918860f04ae07d410c85ef00662dd210cc5b9043a4292100c5b712424f8a0f5cbdd0c3218740f58613040220249b885ef0b6e2484ac34201a4621da43ff86572ace2dd20f5cbdd04ae07ac0fac6572b4e07c6208908c83d72f7412b861d038748c4a8a407f836601fc0d88619038606f40f5821b0bf608944b983110c3a1d7c0f841eb8bd618640f581dd043a07d4326822083eb077410e86190d12470440d861d0eba07c613e8257055107ae0ef94c10e06070203fc1b303d6070c19381b1175a2e8c2f58b1303e253045ed8671296a54bc40d882110461da43a98793016a0e6410e81d70f020bc412a82ab008204341b7917700fd07c65dc8617067e1bfc5ec952f23821b24a2e41c3837a06c40f881c3016a2f7464486192b4e43a20e1c21d03ea2f74644919f0eda071c372908d04ae2dd430794eb0c3a070a0fac21d03ea185c30c8bb9172e53048cf8b13177a2f6a0fac21d03ea43a45cb41f5843a56d459985fb038219cc63e41f1975a06c40de8cf50c3203a410d822519cd07ae0d981b1037a07640748cf5175a186400c8c5d05ae07ac56e97bb19b907ae66895b503b907660ec81b283d32dc42918b5e83b30064892861d03b217ac0f48b3312e62e5a0f4d1250c3a17ac0f48555117a09720f4c32d0656206c3b4919f03bf087405a41d997ba2dd4892861d00323224b2b876d0dca00140e1c02b037f17d49b841b1837a302c025cc3d24622c842fd81b117fa012c60c8617037e066437f86c91d76274440d88230eba1e4c0e181dd156a08747648e13072a2fb45c4835d06a22ce20e1c4c511c506fe30b85fb067d012e61e958f0362012c3648c3d164206fc55a84dd21d506fe5fe81bf00961b2492841bf83fa0e643c6881d296a530461d41b191fa30f46128071033a148c0d841bdabaa337452796db0052145467841b98d8e19ec36082e32372296a0d9c1b91ac206cc67b940d150106e669c85191a9906d60a2852305e21bfc9bb41b39a72145c6a641a58c3255420d1c3a50595062e0c581192055062e38297c10b7d05f62dc91750c1105c61f9860882b305cc68d412fa6de2c9a07fc21d0181038ea068a66819f19fc303970c813b0f2cb56404780e2033c1bf809d01c60874a0191030ee2189c5428047019e0dfc038869b0cd60fbc50b40e381c62a1407f809d00e2033c1bf82d70d3609a2023c047148a1b4404e89f5019e0dfc03883551eea29b40648a7e81ff011c52286170c32298c8f28a1681c701c4067837f0d3619ac2cb80db14c63bf4acd409d80e2033c1bf869b008e29143358fed150a038c53189d919a2285c546861902de1f8c53680ff0b723bf42f7821309a24e1c30e809c81ff01c4067837f01c6298c4ec8a170c32011c5228cd10cd62a346dd91192b41038e0238a451fda2a1403880cf06fe0b5c34d866b0c2e1b7488c94f901b7133430b85bd0b720f2c2f791872aba4e1a067c0470032291205bc37706ae1b2c554826728da4c4405b834903d6529204ed4310c1a29fc22694aa80d3467c1bf404780d229fc34c8071072619ac04e8a63008e0c8c30b8f190d3e44643b280cf0b72087417582d5169e285c98c908d1e3e0d7412b820113e9033e2f78a0300d20274038866b14fe1a6453186170ffe20240238323006619047468a1681870b54100404780d202745318a7f0d3201c41c98a6d0192030c10e85bd0b720f2c2f78e8f0c2e4c1c04a87b90dca1e4c28f8a5529460f6472f93af064a00ac16f839529ca0e649b9804506c2011c4e540c3813a298c0b98070813b033c4fa809d06fe01a453f80710726030c96d944d14d9030e04e837f01862a34067868313ea01a453f80710d92093c53640cf93b2285c30c809d06fe01c4874821d1dfa496a061c07106c6033c3a380c2819f0d8c0348a7f00e227d40c194032ff1030e50b966d1405027604e835300d229fc0388a6d0186033c4ec8a16819f1a64335939302de0d743f183490302512497c40c380d229fc04e83530d3201c4335887704ae099c50b8619214a4e4c10e835d0b7a2eac1ed8fce813b29b44fa8071028a01a453f869910ee0c7c6378a1680d301a454681510bbd025e0a0805680d3027404b83230d5201a434b80710cd6552c455409d812e0c8c03889f50d2e1aa40348a6d280630fa04dc3cb0b79025e501836300e20b5cbf88a17012e298c3a389f5072a1e2c3b496cb14d9025e30b80710cd65efa04ac6690d3d01a643b86190c2e285c4548a62806317bc9f34011983e2ae40568b8c801f01b403482528007000c00780110f16202440d85eb065619c4325809504e602741ca835d15ca025c1cc95d10061025e04e80030022206c007832b0ce2192c04a878b072a0d745728653012e026c20f82251166148c456409d8006004440d809c812b000c008881b065619cc0fa80c31366000c008881b065619c4325866d012a53ac8b98265019e180c4d194c101f2371485f92c6819f000c008881b0656316c00180111036003c19586710c9618ac3c580cf2a3625e2067c0030022206c293832b0ce6267a061c0030022206c06d832a8023030c0088003019e23bc04ec1f5013a0caa067c0110eea000c195867311f251d448d40c38eba) (ReplayFast.packedGroup 6 0x2cf49f581fa85a70d4ca66423985c20afc65a867f126a08e215fc2b9196e57841ae82bf05c2572c4ad8b9e857f0ae46278cb70bd62fe4496821d0b82030215cc93517f20ae430b8619194a2e7c4ec8efb11de2b340c28c4f195e0aec65a82111032391411e42b9857632d433882bb057232d215dc20b2baa58e215cc5eb23810ac61a98fce85531da4b2b8bf8854b1b1caf9428b8c320c3a141c20b14750a0632982eb20d1081e07c91d282cf18641314125a27a4bcc0b340e581ca0b8409286851db6081c5e1823986a2099c7b68301063e54449634207824a081c10888210dca206c3ae85eb00ca08945ae416782ce4672072c125040e084440d876901ca077410e823881cb0494103821110461e4c3438281290e2d741128bc323ca58ac1ca835d15ca0392140c125040e084440d87690473467c4c741258422206c3338769016a087410382eb0cae1ffc092919f29823b6c059861718ca146463341258422206c3b480b5043a081c17582d50cae199c4ed87ff0c0603e434282070422206c3b480b5043a467ca6085eb2c8604948e9855129d6183c11c94ff0c3a36f441842758cde070211dc62b05c20e1c13a89da840f420c10386030e39081e38e823b040e0d7434285eb00020be42f3861d1062481211cc619103d081e11d92050472081c5c185ec840f081c11d82390443084440d87df1032425c11082638422206c2f586670ffe525c34c81b28443185c60b8c1901023082103c221047208ec342821110461e4c2ae8263278e081c47688e9237a2442103c1dd045608843428207128606b438e426385c239ac1318039040d09fe10888230f2646f48e58bec84f7475424b423b8c6a0544342827b15c908e6a60871c84230cac33686730ce208ec11c8c330c5608444bc81510c6a09ee38e94c104bd08e613d823b04fe18d431597ad1f6e08e408186c90502158c27085ae850309fc11d827b15ca18d40a8832b0cda097e315860d04be0c14963427f847609ec364832b0ce219cc329864d062a39cc0768d2d0a4a00a4781925115ea509c688427b865619c433982111a9e09a62918d2c842308ec315832b0cda1a1ca7594872bfe02d4a60860305624ea4ba0821104d108ee2f5832b0ce6469461b823b0bd6469442a832b0ce219cc6ab89b5016a530410e8d150166185c8748c84847717ac8d28855065619cc5eb81ed186d08861168efb03b907b60bd80b480cf1e14033417b843a186409cc5eb0243088432686572311000e0019258821f000c11d408b80061b52036c0030fed019e00187068003180c2db860321b21a1400085eb2946308c76d860300ce0f641ef894313b609040908fda80cf1a14a518c2307b2000476d83df1286276c2f5860329820fe486c8121123e588c2bf93830422019ca4d9517062607b41ae82c302065d9cb2193f71e7e151499e806d07220e741ff406d803251e4165968905b900060008603011616e2000c0030272180c34285c107ee1784000929b00da3b6c2dc943501f20ac4b11896f23a6418c70481252c86406c087854b0aa20a949e9906723d63e6a09cc60320f6019c1fb860329823b6c30680f912de057c8624121827234340bd80468117180cb54808b20b60904a6084050d0a111c2248edb07b20f7c4d1896f123e081c0908139027a38ac7a58f9b2e56417a134c44b1db618341ef89a3040e431212ccb812c5a24b45c842539c3e18e425b90112ca5090e2c38242847b462c8908183132a4c0211acbd50d2e1a6434d86571ab2352c64181511aa208d457b81fd07321e2c3b4956716dd01265ea80490c3219ac38581c7047a17bc49085b91a26087478f823721d20cdc1428af71aa2320c0a080a73059012600186190f5219ac34f87930732075c38586e5038e05bc3f189a90052094c32393e718920444264861d055e344c380860f0c1a50c437b8257089a352c846946700924be46974253805217f45b7423d80662dba11ac35317aa18644d78d51046a0a542b38d4b0d3230d43d4866b06ba1c2c3728047029a3f4c7ea8fcf0c3a190c26284d1223a00a211ac2350cd630d211acd511a2613345ea82370d2e08d46ac4237899a1864949870b01b618740e3821d046d08d6341838705c2555c3328d4b04ea1a64a1b42298dca53920f4c45d092506c633585fd09a25d5a08dc11b21821c142de4159889a590a03fca3f03fa29ea03ed6db00ae29c428b8a6680af06cc03f815911de015c0d881e913b201f442841e98362015c0de923103d203a4678821b19a617ec85541e983ba08740f485eb0656206c41087690dca467c0b094e518d107a6114870280fb07a403e8703298208a6301889883d317ec0f4407d816a08740fa4057837a06c419686c911de015c16780b5052e087419681f50bde17ec2f8807d16e507d6344881b0ed2467c56281b518e5015e62e821b05ae17ec75d8dd9103605043b4877505d608740ee805708e107ae07680ef1261076e2918c7282b301fc0d9815903d5067e00c8c8882b306f40d8815919e902de1bb80b70736076a0acc9c12462067c95081592946503c68d80db207235720accd3702b20a5c9e44159833e322410e815883d706cc0de8cf500fe06c466281eb043a34dc0fa8d1b0c2e43a44778c8883eb270418f89d9052e322457f8fe51ab907ae0f58d37028a2bfc0a18df51a36))))) (q (q (q (ReplayFast.packedGroup 6 0x1400d808901fe084440d8769000a2b4c1784189811200140cc8189003608444118793011206641cc81fd0a462aca103c68701821824103431585ce39a215dc56706a63fda00dc01b10ea09b4aab88ef06a655543418343057635a40ee42bb90ea09bc1a9955503220b841c597a7070e1a0c2b38c09131a026408180b906565a8c7e982b080370224108881b0576276418a8325016a006c30c8bae864b0aec108881b011208744ec8325062b0224009821110421b9440d87690eba17ac33383150d361ffc30c8b85233e08747d685b8862b2e54abc831518b10c963b481d485770224108881b0ed20aec0ee821d03a90aee108881b0ed20c9434d865717d20aec17543258422206c3b486670ffe07ac68e919f057708740ee41eb8c2e30520eac52300b1022604481d506b24de44778fb702a207ac73941d581121b240a8821110361f7c0ea838729e60d4caaa856b03020aec34186c90d7e187410888210dca17ac9b842bb8d520aec02b8bc50a2e2f3a15dd5310a710756108881b0112054433381d52a0a1ffc0ba8b8283ab02240ab81759db639cc27088e2826f251c9e240898d061b24002808902ea42841ad83870d7e187410888210dca206c2f581510cce0aec0ea813726e22f120eac1d516050aee0ea80890c322f0a0eac00501121b240ba90a106b6054434180b507ba1b5cab7916282eb05d40ee80890422207440d85eb043a05443338b8302421b7411d86990c9a07520bac08903ba1a0c0ba82e102a235a433241758112055e15d81dd043a199c3b482eb0632195c3ff40898d92054434386830bd608447db881b0ed223bc19e81dd043a3b6c73980ef02ae03b43608ae50ad60c94175919f02ea0b544c789010112578c0b88448864b077410e87df0242185c5588be7182e5b3c60c41579db6055a0bac1dd043a1da48cf910682af0cf40ee821d0422206c3b48e7302ae138c0ba814105e21c720bac33d1ce6055c271916101de36dc7a741579ce603bc19e81dd043a084440d87690d920544341815725aa0a3c30994fb1be24a0496382d505e60bac0ba807082af39cc19e81dd043a054434383b7000a23bc3648683247a084440d87691f6e17ac0728df1067e00b419281571d8e0b5417581210c2e2ac219fc38d11de0014343833f0b6e18240448f4e867f1b240a8833b0d7616b219ecedb1ce613843648e7a8243199c3ff81212a09017618f805c83ab30ec0ea8b8886771834ba393e325761b0a143c3532f710a06330895b0d724c42057cd0f1fe5012e30b9420800b00140258edb2071012e00283551a0e5dbc02581dd0d964e2c1be80af0d0e155487f8de50756492c1438ecb0c2616dc862817080974e2c1be86830d9600141aa80af0d0e03942aa906b01e20eac10b940f050e05ac9479622800b0cec0578687000a17ac10880192716449440d856b0c66503c3b487df043a4e949799369089a0a045f282d51f720bac30495050096435429b86192a610cee00c80af0d06077419ccdc7272a44f4821432d8d82130c35f432ba3de4f32191c959058e16244b343199706467ca7f40af86321a1c05781dd016a289c30440af82a20c6410e85b5015e17bc8418d0f0c2e048218cc1510d0e420ca4385b90b6e0f7410e8d0f0c2e3f5c09043159dfa248410e85ef00c90c4e6e48336842b085483c430fa1d23142182c0290ae2340202cc05903310b8e8cf8ac8857f149c2908d368577206c10842a9964a467c59a4269874603fa111c4f70479058e15d81630056077410e8c3304d2269c108881b0ed2467c0598c8082c7088c65e8c33057634441348163043a08ac5b682bf0c0e00a430b96131012204c3b48793233e0e54640835d05510b7617482670c2626ac9e042bf857634441348163043a30cc30b90e919020afc16e869902d2352216ec26902c608746198223197a43a464083510f520d7403042bf84d2058c10e8c33044632f415d8d110c2e43a46408351221e355c34b87a906ba19fca3282e123cd058e2dc82dd15ea0afc1118c330cd60aec68885ef0c0e00a42658c491b32058c6d142dd857634446968c33028a16e430380290c2e0f345bd42bf8b7209a41ac8c330cd60aec68885ef0c0e1a2c01494111a921a6462442bb986634b415f82bb1a9d0afe16e86a31a5a09a44ec8af5134e477445488db057e320216ecd2d0576353c53a925100521494b6d802a8577148c2908a7500565034014426994ea2f4c13496db057509a65e9826905770b7401542699a9e2f4c1118b6d281a0c840148c33059619ac2fe84d11b325d5a111d131005630cc15d8bd306aa09a46a7950f1a921a645b685fb23ca077410e82231a210b7615d8c3284d309a401542bf8192352215dc619027208945b642b985c20172154c35105c219fc03095c528c903fe11c8cb501fe0394659423981fe32cc15c86050e9a28ea07fc2390c3a187c65b8bf901fe2e7c1548cb5203a0e1c59e828b189d0aa607f8b9f0c3208e45fc861d0bd619c40bd81dd286221cc65740ff8472187c65b8bf90b8223bc62782a9196a084440d876901fe467a154c2390c3e0aec65b42398b8224d415f8cb504720aa49d082dd0c0e26aa16ec2bf196a0ae664b82b90026146c65642b9adb628ea154c2bf196a0c8451d4239973e08e46278b3d0bea4dc4154880884730ae465b8239173e) (q (ReplayFast.packedGroup 6 0x1fc06a8bd913760b8402e40d581aa19ac033800b00fe06cc170816717ba07f434b83990f161e443ff87f504b2595401484d1247e168206ac067001601fc17088fd00ba2e2203fc1b30d2e005c03f819917fa06943348c2480ff005c34b866b01aa18643ff880900fe07d46618607005206c45a041f58bde186434b81a52b6255aa06accc5034a357203fc6190cd61ffc3c5801701aa0e643a6807e81ab005c0ff823880171aa402b838700ce002c6ae819915f6407430e8b710bfa03544778bd881ab08940ad81f68017019c06a86a900ae0e1c0fa800b03fa09dc9188c3d23962f740d2851b046909de354805709a20e1ca6d856b0b4248743fc400b8ed21aa402b8387156a472c54c8aab0bfa002c01941f58d52015c26883870f162024477839903fa2bfc555901d0c3209da06ac6a900ae0e1c00b8cc519864074268861d168217f406a88090c89035600b8bfd0cd61da48e58ba300165d5a033c0d511de035419386a900ae005c03381d98a4e2f62033c6a900ae019c2938cc280cf015c10888230f26208437285eb21264dc41cc83952af2128c26982af03ae0dbc4db806681ab0b8406a81679cd6017206ac16717b214745e74017a26248c40ec8005042206cc40e86970556005c06a919517b103560fa80172262076400281b30d2e084440e85eb24620b040ee821d125a006463480d5172d0b062b18e33058207d600b913103b2084400281b30d2e207491891951711005e00c80172262076400281b30d2e084440e923123ca07d49948c1883eb44c40ec801723ca077410e8005036619bc2f581f4802f0aac89881d90422206c3b4819915f600640b096cb002d0aae00c82ab058344c40ec8005036619bc2f581f5043a077415dc0e5281d0aae898958f03b30aec61e82ab19120b5c95081d915fe34dcbdd861723ca346a15dcd5d055632240ec8aff057606cc00a8d4a85770d54683804685570dd40eccc3d055606cc02b81d92ede0624015938b1a9649f430483e720b60c7402342ab96ea2f7430c92311b76446461e9657033d0a760a28d3684b3186430b8bb8849b1a5cb1f42318be246ba109c87518120aec8e941ef9be2001a0dcc01b0db6187c79641898be617e40154165883600a20aec50326f503a6204802881bb0984b43829c8083159416940298052084c020402980520104300874d22b500a60148cf90d5e338203cd6db0cf60e1c0dc80dd12a900a601481650b82062402080d918c603a4609807919b20cac1098cfc80f3036463189d92c2e2b8402b80c919c900a60c481650b8207bc30b807901b200a44ec8c9527b2315a014c18903de01e42e0816501b2185c014823102ba506a118c041042632720aec04106c60574109d6db042500a60148231283500a66268029159508c62cb85c106c62af462b83992c2e1e24a8f8c5c81b33b6c1a8947701b100a600a8028843719ac9c242099db60d4406c41ef849a17d430f93bb03dd06262e080e903120e4c10482310cea187c12682cb03f6086c0df9351100e366c84b8ef90d5908c6104816501d209342fa80331825086e2fa93e705963682104c18902ca084c0208bb30c3e0e4c2e0941b05960d741b18b910cfe0c84a32902d26e60b04021418980f22fd45ce8165194619ac0fd824c82cb010410582128187553485a40b7a72657349f3408b821a000a044d04523e2210a03cd1310083022402082111036199c074939680830224020821d00db039406040418112030c05b8165176619bc12688cb0422208c3c988210ea6206c3b485eb05d60bc412c82d905b600645ce82cb0f020e541cc825504620aac1b38079021a598402086e901ca00a42e3808b00da18241f4824a82cb006c04440c3816e022476d801b0422206c3b480e50182182410e85b7233e030c88688a9131d030e76d81650166263a05bc0891702006c60980e50112199c108881d016e030c5fa83551032425c60780290c3e5704ab281992a1e302a061c3930112084441187932c4a0e5205bcedb01d20c7c9948c04811330440448adf041202dc65080e901860d640c487a92c4e5ee4a43418981122b7ca3b80c3976206240448adf041202dc650866b01d21a7c8749393214a1dc4630835d04ae030c1754189844a086a044c089031202dc65083272c4e0e543c5876906490626044830519f605440c4430581120c9c0d380b7194219ac4b280e9034a2ec4182832b1252335a195c66b114d0c16044818999ea0324671408998c2062404485bd0796042c67141878d9253cc7db8683030d06260748089043a0e8c6714089811218645d840b79822062456f80b71762338c0a2861901d24dec99b8c61038e02dc5d88c11128a095c4ab824c816f02dc00c8c60816f02dc67d8c1103122b7c33580e919c65b2c88c932923ca335a05bcc110cd6259407483051a0202dc630832b114e335a195c965060a340405b8c610d9630440c48adf078a33d4341824f19c50c16354818915be30443358029060a19dc00a8c6101123a343734325ad96338a0c4cfed290d02264b28617063e335a00dc01b0422208c3c9881b0ed202240728683018208740c4919f02720bac16a8665064a0cac009833d11de2ed46b4855f286203dc35a8848867b23dc560432b8422206c3b480e5018208740c4801b05e205140448fc2864b062407280c1043a) (ReplayFast.packedGroup 6 0x874108881b0ed20bac8cf86570ca658fc634407f80ba0844411879310361da4002817317462c4c1ca835d011601fc0058b891db60bac8cf82d5172e28441a9834504de3f4c117819a8117017410888230f2600145d183950732075c46a88210dca1d4c2f5800b034e07745dc8259043a5394323864104aa131c157808a82e7017410888210dca206c3ae85eb02e6077410e806482e7017410888210dca206c3ae85eb00ca01fe10e82ba800b05cc002801917d9001603f805d03da001203fc07f02e600645cb400580163fb403f805d0052076402e8005005206cc2fc91a882e7002c7f6805d02e652b402e8005036601fc0b985eb234a2084372881b0eba02d410e8065171105ce02e85eb00163fb402e8005036624b409ac21d016a3fd203fc05d001627640ee821d000a06cca3b8fed00fe469441086e5026a24b463481610c7e560430f83cb190e4ea42938028826b2084372800b13b206cc0cc8c19099a560430b9561079630ec9d494ac80ff002ca3b805d13b2077410e85fb16aa2c840b98b3280bb01fc005947700b904962fe9334810717bc9c2405d80ba346c30b808281a7584c02b4083987a3224950923100fe002c1ac805d1a360cac6ae85652c7a491466297bf036501fe918807f1912020c0d9800b01a63fb46628bdd254201744de8d1b024a132c014813527b200aa09ac1ad0c060b7c12b8218824b2f7400580d31fda331404181b300fe322402e89bd2c16424c32185ef081a16dca61813481a7020c0d9807f254201744de8d1b1aba48c4a3980db0f721b9470c844d10060f2c2db85ef29c9020e03f92a117ba017468d9231010608dc6ae408380fe017468d86a900ae132c91892a1137a270473980ef0106062499a40838d06097c572407f97ba01fc02e8d1b0d52015c26584052462002c143823b1aba13940c482370c1236ba03fcbdd00fe48c402e8d1b0052132c9ad8b750bfa5d5a03fc05d004a01fc9d494a307be474a03fc05d004a095c0d9935b17ba00ac30f81c2804b184c16f83bf08c2009406985bc80bb002c4ec8bdd0c3201fc4e0805d1dfa53041ee8921043a00ac26f81db0bde187c32088090ed20634644919f18790176005807f0d5227040418099024a322402e819f0da60216042818d86a60b847a183452dde09b40c68102833f067c092c0830b6e17bc2de821d0052002c4ec8bdd024a0d5cb038d5d09a230f430c8f33233d049604185bd043a073403f40838052002c4ec8bdd00fe049464480831fda30f4ad381cd839a30f2092c00b07c227041ed82b106ba04940fa802a824b07fc00589d907c227041ed89230d0a04920ffc07f001627645ee96971a6e19a430c869710ae58520facd370cd2002c4ec8bdd0c3207d403f41db89ae13620e6d699198905d6342896f1a1a04f40e6407f80ae01fc041c2bf1ab901fe0d98175001501769ee800a802f132c014400b80fe1a5c02e808315fe002c00b8d3703472c7c085407f80ae017404181a2801701fc02e800b2db630f20dac69704d1005e005807f002e5b6c02e861917b9005e02e800b002e06d436486cd03662bfc6628c3d1382185c68d831f053a2e9c64441b580ba002c0da81330106185c68d41b580fe01740058017036a5b6c66241b580ba020c644805d036a00ac61e8aff0016185c0448d1b0366015c14e91dd080a17cca0786830c120a4c6f88eee836b017430b8d1b298200a40d1cd4b0a2e34da041c07f2db6002a03fc05d0016005c0238071147e27bc4378083142201fc30b8a5d063e0d7c03e969901120874b968a7c80ff299c00b807100160174023808314220e7c01486cd13de0514085937b079a01fa041c9ef01062974056827302aa288c0668006810727bc00582731446299c0aa85630c3201c40d180830136042a0d1c05d001641640234083843a0cdc0d18d7480ff0dfc0998a5c80bb01740418211003606cc03f8aab0dc60d741b191cb158901fe00585eb003606cc34b85970dfe47a202ec0830422207403f801b03661a5c3338ee7036a260c63982e100ba46545e241b58bd601fc0da8525043a02d40144083802e03fc28c8cb880ff005c5fe88fd003606cc1318619009e185c5c4836318320c7c5f64067843a185c09c400b80ce005c03f800b0366006c66282830a2a32e2005c06700fe005c0058c5315a2005465c407f80ce002c03f8ab517da30bc00a851b00ad01fe005806703b62b1403f93f915e101fe005806703b606cc03f801b15fd01fe005806703b6019c02b84d1036627bc03f86c70cf61014448801715fa0c8457895ef07ce408c041905683b7076c0d980570a4e07fc2688dd10bde07f447b878f0f221b943fa86452ba616820ffcc89053a07f4b6a41db83fa07fc11a81db191108d616b83631ec61dac10e8857235a0a720ffc1fd03fe185c11a82d706c602247b1876b028a0874b968d34846b31a4b2a80290a4231ca0ffc66b0d2e554206ac78b11ed019e0cc8017001605846618afb00ce06cc53d8683054a006c6ae407f8d8e0c844ef406781123b9c6ad821114f61a146ae83212ad9002e033800b03661a5c03f8aff15f603548e58aab15322ad4335823715ce59540d8802881ab0d7403f8afb002e2b4400581b3072a1e2484b86b115e101fe005801700ce0b8403f80d5127e01745d141f58cea20da06ac0670016))) (q (ReplayFast.packedGroup 6 0x4168688321059903de8dc823f279502ae2de80919ba201cc33d92f3227a16d4048811501ee55641289164812301cc6e895d5005244c416585b50d9a052c89e90d325660e9a039c6cd01560414039809f022e497a039c07301560414a8685a30d9a1a9c146860e80e7041404880ab21a237440a8867b0d9a12dc03985a30d76052caea82cf0b6a1a9cafd802906da0a343098edb2c0a1384963813106420492039c6cd0b5204146e890d10cf6514495b975f0aca054403980ab012257542da80291be2081419097cc820b041408ac6cd0296575490c4105812203dc05585b51ba103de70684450051024605595d52db60242055c0f70156045408e811901de03ac6e888e30c0e1b3473d8105243249740944105805245943668e7b1c1a4434a0a9761112a101c0bb97cc815703dc055913105a103de33d80f7053656b4082964f020f05442c48242820b03dcad686cd1bf65b6c89580ef01d603b40a888ef1262054c27180f7053656b407680eb21a2593c083913102d257ec4779373020a054433d86cd247a06242de802d05fe0b34184848913d906260a886bb067616f20b4c6cd1e820bcc572415381ee047a083c0f709c2047a07bcfb70cf603dcb25889481ef03dc35285630aca0a6496a815302d24dcc0bb82cd10da57542e381071ced05a6b6d8154822f19ec08b85a328a2543425b94d2825358840148dd102a255d470640f7a25603da092c405060e4b640838dbe81ef1b342d781171ce501e6244812910da27b40a2807080832fec0208acf00f224ec07b831f18a21a6c07f8145033503de0208acf174218640cf80f71976062413440f7833e049430c866b00f2595401490e918a205a466086c71aa619ec07b8163000a17cc34c961482d3049403c965500521a5c0d84041824a01e4b2a802913b22e840b48041052a32ec6fc93d717f606c60d88b3e82d32fec03c89d9174205a40cfc225167d05a6628807913b208345d04079824a329c30b816910122fec03c8acf033e08740d98cbb00820c3a0d9cca702d220245fd8079159e067c10e81b319821a5c335861706564dfc6dd833718a21f8c88c814105d6194ca0b8005075203fa0d9c169101201e40cf821d159e2fec6538617036651dc18741b3824a19ec0b4880900f2067c56781b31976054402083388367329c0b488092cc604920cfc125194e067c66085b90c0e16f456780ff2b3206d433d972f02a201049ca8eca80f305a44048bfb024a329c0d985b9033e181c03c8cc0836708740d98cc117f60494aea807981fe04943638079036b524465d41b3994e2fec30b81b4833f5cb42dc81630c0e0acc014416997f605a465d81890cd65b3465341698cd61edc3b48125194e185c2668de30ffe314434b86990cae330400282eb0d8e05a410e9239174216f456783cb04b5049609282ef0051025e8cf91a1043a025a092ccbf024a006c6604125967e2fec0d9819f159e049407f419f833e2e8465f866f0d2e2764b1f8ca6836717b465f419f997e2fec112819f194e04e630d8138833f5304ae5816280f3006c3418151197e00141278c51029601e20cdc125187d062634b8699198205ce0a88004824b24ec30b8619194e2e8418f8efb18a20324b6580050ece0bdc8c5825704ca3e1c98040e383322ae45f896e918690366a5382ec81a750cc2e3408b8abe001203ec1c11631018e2c281970429002e35186a123aa072c0aa4005800a44c4005800500c6330cb6d8a3e80c7018c01480050016148411c4063800a4b74002800b197208e403185151985018e06780048017002c0318029000a01f4b6d9641033101f6005807080c7002c002940d2baa018a02bc5f30051002e002805700fa5b6c508807d000a5cbc005407f86c61ea203ec05700fa01fc04580d901a600a206cc005281a29ea069c00b13b2022c68b81b30d2e19ac5b885fd1891022e0d9808b0052002c4ec84e52c8a1a5c335800501a60c8452e82b50c2e0492069c00b13b206cc34b800501a6180406c80e31a320cac64340e383660e4c30f90652e4a409a069d0630bfa2d7c28b8b6881170014a06808b14cd01fe5ec8bc50a2a2f3a03ec005037a01f400985171a8d01f600281bd080a40a4105800480af015c03e807e816f0b8402e407f80fe00a4002940d01c629ec045c51514e101fe03f85fd16e2146c5b4407f83661a5c33588b700fe06cc34b8273000a19fc1c9800b059640d41b180b706a63b3417096ef068a16dc2dc819104de263203fc1b30d2e00142f786070c0200a403f835d01160d8c05bc16103622cca045c0050c0219fc00582e10bb65bbc18d8c032d0501fe30c95f10e56134430f8d5a80fb0014b6d800b0aca015c0d9807d0bde180430c800b059a29f4112861f2b625a640fb880906fe05043ae83530c6d01f603b800480af015c00282730cd60e4c16582cd0d8e57f419085ef0115015e00286a900ae09cc33583930bfa0b2c03e807f0642022e6cc80b680ff1aa402b85fd044a18640058a7b2af220243ae876904fa595c12b887506fd01f6354807d00090176112866b12950016005807f00ba084440d876913b251dc0ee821d011600145fe919f18a5022e02e821110361da400589d903ba08740458b21233e2cca045c05d0422208c3c9839506ba002c4ec88210dca022c60c827f0c2e034a045c05d03ba) (q (ReplayFast.packedGroup 6 0x13c9ee81e907ba026426f86d306e60ac48e881b904b9013e027804d016a1a1c00794771db60394012826f04da44f497991d3123e0eb402a8e2d0c1a45a431c84c102e1013e02680b5001e51dc029404d801e0d4c072868728ee013c10386090086183c07c82c312bd003e00780e50036082402681dd043a0194005926501022a74aa0881b0ed2467c171824d157d020600d80e524ca003c104804d00ca002c00d81dd043a199c75d831110361da48cf82e305e21a5c0a2932918c9013676d8065001e039404080b512420f7410e85ef063e006c1648005011a550440d8769233e058402680a30ade527463b408d810202d40078edb00360f74164831f124217bc10e806501ca1b5c14795410c1e206c30e8769233e0b8c178883d1a520514561408181ca1a1c304800b005217fc032800f01ca16e410e801b1fea479410496172a82206c41185250ed21e4c07f919f27fa05a4694949c80cb019400c801b01ca002c8348081011a2fcca918c20811b0204032800f06aa006c110950f03320394834800b0d2e1474b1f8c168103003c03280190036084440d87df01ca585c8f2800505ea06640a580a3293a30a2032c01b0422206484b881b0bd6003c072820900a2585c00292051032425c40d87df010201045f583630dc501460288617023d014660e8c2117ce41145fb400f8036003c046809b001617ec07295411032425c41086e510361f7c3ae80c12c2e0874002806501022e1a007c08d0136003c1c9800b0bf60394aa088210dca1fec3a9881b0ed21d740609617043a0014496806505d619640288019173101462fd8231293a187c2d381e50ae60144119836b23be0954a028644811b026c3378697001e002c2fd80e52a822084372881b0eba077410e808d125a0194b1f80c4811b002c04d85fb0119031600c8b928137002c2fd80e52a822084372881b0ed21d74060821d00ca026a007c00b0bf60394aa088210dca206c3b4875d01820874032800f01372abc5c782f1028a2f32007c00b0bf60394aa0881b0eba208437280c1043a01943b485ed0c2e003c5c18aa505e205145da400f8bda185c00585fb01ca550440d875d10421b94060821d00ca1da4b0b800501361014249844d001e2dfc5cf94b91545003e411879310421d4c40d87df001617ec072839507320d940078255021a031430f86ab255e2f22062c819212e2084372883d2ec619142ba810f2451026e34380e501824bcc00585fb2a82206484b80290c12081c7dc96430c1e010c92b80fd0a4a0d345e48b9f208a2e5203ec6651eda0c04b3a83510602099ca8840678422206c3b481dd043a0c642f58157023d013e89e8ce8809b148c63d400b8016148c026801b16cd0136026804f07a2013c026800b000a15bc9888f6d0602187441e85ef0a4e080401440538ac20654062404f801617b430c8b10809b002c2918b1d165e17ac00d800b0a462d9c293802903be24b2005cb1d0422206c3b4800b009e0394343804d1526014c033404d809a084440d8769009e1f2417891a1043a2cbc036c09b26250136027801b1776084440d8769001601b4333881d232a17ac0a29329165e2d9c5878b53009a479407f406d83322a6c0ad812a809f002c108881d0cce006c027806710fe2a846dd861911522a3a033c00b152207740338a94809f006c2f5806d03ba3b6c0598b0d009e575a036c01b0bd63b6c454806d043a01f4027c21110361da410e817b05e20514587400b826a3fb40279477009e27641ac81350aca4914108881d0bd6199c00580051e322d6c59d804d1659002e0278359026a159492289d903ba08b411591e316ba002cb11891f0791002e3ed83590aca491417281931dca169400581c8809f0394027407d965209d4583404f826a013c58681dd0272077410e8b0d0422206c3b482a90242054403e8b1a8243084440d85eb024104e609a85650422207433380c5032a054a062c3531b82442a027c1350d0e006c027835316ba530426e9499281e08bc8e980c50085013e5dd86670422207436e861916162c64912804e826b17ac34388b5026a2d0c0c481390336058400d804d16f1066e109959c8273062458a819903ba2d5c10e81388313084440d876913b2077410e947700b104d60cc821110361da400c8161026a467a03ec2111032425c41086e50bd601f4822861f26e22c2203ec6710bd601f2096c299025a0a7a0b4cc77237a350a0afc26505ed054ebb6800482972aec5f996e9186d018e010845f02be018c9e780bb08ad04c62a9800482531b249f0412586c20e5c0e9832e823f199c3ff94972d39047620c8413208d045e1e68028822b1a843a587a8820b041413c81b6820b5b4ca5d87350f220e6207bd25101a3145c01440aba82e0012048c66b105101e60a7969e80e717d4a72402d81563744016800d077a10c4068402da1a23edc190867b005a01cc8988dd121a2045416594db01560c84b0c8fb70122165c082811d022e158c2d18541276a055486883211ba21a1c08f80f7048e01e208ec565022d03de80e95eb0baa03da08bc105022a40748688dd101560c84b0c8091226201cc0a886cd0b5e4b9494c90bb005201c46ee82250296283c24493730c2504566e8860721a20be46e880ab06420bec1ae8091226201cc01496190bde0b2c16682470912131402095f1141d) (ReplayFast.packedGroup 6 0xaa634b9293098a0b849c9835d265a0d1a108c33501c601641088173011a1a5c152871f25250a9630e82690c1908460a580e300b20cd42b18699054a02340c2821105590a9636482a38b56131434195ab2525081604582690009038e0298185040a018c0a880e302a63b243c582a50546546c0f142a580c600240cd8053040a054434d80e302a6550c890856b009606640b981832f5606d2151c8f70331038e071806302e60cd2071c06303aa40e410281510d360614414912101c5002610281510d36018c02981851052448400490f90116052c0c197b5268d00261028151030a00240298ec90f16066447b81528013018c102815100a606140ea85630d9205cc0da84f7133a15ac3418fb70012251c2d54029899200a214fc40f00510a7620b80288537108c0144295884e00a2149c41500510a462688028851b10a4014428387ce00a213fc51b005109f6290802884f317f401442778a6615a213ac5330a01068629981a0800b155c002426d8ab20012134c45f0009063e0c7800484c7152c002425f88ca00120cbc197000909762a28004832b0654002425b89fa001212cc4ff000909562b0800484a31574002424792aa163a121c66924e108e61729036842f3b6c7ea42159db60c7a025c1fd0095081647780628167520c0a5406380c608140ea80b3132d08462b981b4840b08140a8808d030a526c19a855d278e0842102d49b000a023434b818510561f8c102861d0c1a1134a7181b484235efc0a94205800a0614a4d92710369018e4ec8053011a075418f815100c608540cc406393b2075418f81511df6014c04691e500c6054c1218004830b075412681a7040a185c0cd831f1df606140468239048e018c0cc4185836a1a0c12681a71be2052c128862b0056185c0cd820503aa0c7c77d8185042218cca4181991f6e47742b18e3f03420a44b0480290c12085c7b28fa484a3185c0cd820503aa0c7c0a8824d2862183c123821104ae023412887e50efa0cc41ae81290669094630b819b040a075418f824d286218342268211000a14f427b81b4849b014c125c2050c2e27640cd4247800a054430b8205033608e44ec819900a647940a9824386c63c5c0da40638ac6117cb0b845b2882018a11cc20503aa0c7c0a889d9047108fe266819a8473014c10ac0150369032e029801102a607f406595d91cf10416112813881b3066c0b88ed302f60854082865701b1057e28a818880c7057c031803a80ff01fc0404203840600a211acedb05b908ce85a817a84631dd43b4919f1d8249ba0c9c193000908be0fe81048017002cbc440e38016038a110c00b2879086600593b28023002c008404980160122097c00b025d011e0058046842b002c1e1421380160ada108c00b0775044e0058112818f002c063403d801600f2015c00b0055083600584628417002ca67420780163b3a102c00b28890806005935e83ff002ca3441f7801652a20fac00b211507b600593f683d7002c79141e98016500a0a1c00b0285079600586de83bf002cbf541dd801659420edc00b2a550766005954483ab002c48541d3801624120e6c00b112d072e005889c8387002c4e741c1801627720dec00b1a5d06e60058c82836f002c6a841b5801630d20d9c00b18a906c60058d08833f002c5df419b8016307a0c4c00b1a2505ee0058caa82e3002c690416980162a7a0adc00b1601055e0058aac82a7002c600415180162fc20a5c00b185504e60058b76826b002c5be412180162f2a08fc00b17bd04760058ba4821f002c5f1410d80162382081c00b199903f60058d2681cb002c64940c580163562060c00b1acd02d60058d448147002c636409b80162e6a04cc00b18f1025e0058926811b002c625408580162b52040c00b158d01be0058b3680cf002c582406580162d6202fc00b17a9016e0058b6e80b3002c5c6405580162c5a029c00b157101460058b26809f002c5a2404d80162bda021c00b16c900960058aee80471b7441491192316025a00dd6590009003e17086648017008c005801b008630b401282111032425c41086e501ca30a42f58be9001e276460a81eb0c3e527482295610c7e15ac07f84c52dba0662005c00b0086003c01189d903ba087401280e50bd624b463b8d1d2b91002e0218023001e27640ee821d00360094072800b0bf6550440d876927f9010e007802313b2077410e80250422206c3b481d50422206484b881b0bd6008c00789d9003600940728fed00a2084440d8769001e008c4ec81dd043a3fb400d85a5051e15941ac946b039d008e00d8025001e039476d80c11c3201342b38d2308b24bcc0118357009e46c40e791d5008603f489d81c8809f0d5c45e88c102060de4b4397108047039406092f3003600940268d23001e013c011805f00b64a7407e913b0389013e01282cb01ca0304979801b009a348c64580051c32116445d844d043a176c76d82111032425c40d87df0ed217ac007800b0d0e199c194894323a6183c021861d1c3e0b0c07e82a31e521654b948dc7009e0164848976327ce2f5a027c1a70b2e58cc01486090e0a16dcb448f9704963f0423f83031ebe01bc08e83691c2e3874001404d8036019c012c01b001e013405a804f06a61594a3b805300aa0094137826a80ab3b6c1ee80990109013e0268687001e51dc76d80e50bee)))) (q (q (ReplayFast.packedGroup 6 0x3ac03980ff0e960e52039c6a10aca095434c80dd01e603aca4d8829224202e400292af089a45cc0158073027207fc99a4073855a060434c870b0dca03d4039806e81eb4dec0ae8141115e4ef2079c683029606641d8815281d7159c2b282550d32526c38581c71052448405c80dd01d64abc226846d01e611ac8b9860d1db618cc31886dd0f965ab40a082ad03021a940e2923b013e3dc4309816b04ca0a3c0be40f383ca03ec30940f1847e0662075c4cd002503762b282550d32526c34f87930e161b9400285670d42066c051817b21d208748de80fd0d061ea408a835d03ea1afc30e8065043617d405fd4a30055029634c8829212e43bc32880a4817302e42b282550ace02fc0b8856d031102fe30b86a10ad61a0c360835d2936159412a8699017e15b485a8cc8817f06d43d48040817315940ec8254814b01d4aae86b2808709e400b8646800b0d4c17080a50696095c1a3835d2a0e001402186690d3200bc9c986990c321c2c0e380f0814b060400280430d3251dc06e802f017200640758049055a15cc04680a5020502e605c9477020102e6a3b80190302001402186690d3200bc05c8153009e186401994c90bde056205ccedb017206040028043005e02fc052824a817f19a434c94c9216a11341ae80bf056102e60c88181000a010c33486991db600bc05c80eb01f217bc38594c90dca1134692860c81e3054c4ab804e81cf1a6441587e301cd02e601d826f0c1e184c25e85e480930124020402f800a0b8407a8107070a51dc079819f01e20d4c0178565021a0e0c4ed89472932063484f85ad01720c3410b410786a60d1c0c880f513b651dc079819f04ea040689e951281eb51dc079819f06a603c400c91dd021e0474015861f28360d7417083470302468c02f40f385c2185ca3b8019023a03cc01580f10aca0d4c02c866b13b613c4143810f0d2e001404887a922420d741a38345030209bc29f826b10ae4e12079c46928ee015407881ed00b203cc143810e81e719ac2fa828881e351dc0219085023d03aea3b81ec81cf193c1d440a586a6001417086690d3205bc9c987e306ba0d1c1a2818104ae4be4226860d0c3a5452021c04301ba02d4a3b8121000a0294015861f037e201c84b941d0ae606f2052c043014a09e4a3b8121000a1a64019814a814b02947f680ff28ee048430c8043000a1a6476d8353035a4ea41ef892300ba052a052c14b01ba02d400280130ade51dc09086190d320d4c3358829212e0294226860d0c3a1acc7b7835d0302511a052d4770242186433580dd000a1a6434f8771016a004c2b780750cb6559c0214005832a037412a80eb014a039c07880f301ea007c0028fed0b2103ae1a9825501c20c546eb803b029a011a070c25b04be09b2024c04903690376a3b83530d060b8433295550322065413a91ef0909027e04f916e818b02d428a80c4800b065412a8004800f0874904800703da0a92013d63d06aa479407082af03d2009c08090751db6430c06e80eb1201040607080270b7210ec2de402783d20abc07091e506aa58f40138101034216f430683d90bc90406013835503960a64341938b0202041a0e5c355004e46ec15789590da2009c87b81e9055e16f407585890a8245a2080c2c70da221c418e8046804f1b4401381cb0b5a0abc08041e984a24f1a080d63d06aa47940d086d1076619549a5887107560bf408041cb8d0605cc0f4821d007a4e2c17881db0ece448476d81ca855f038426d85ad0b0e12ec84040e18056182402b80e08557588c0be40eb81d603c4b1e835523ca4e2c0d086d10766183478985e5006e05f43a7837a8343459c1d940e1a3ca58f401e86d101c205cc34182af05661b04ab886bd0702068415584bd298a1792159c0e1055e00f42c485871dde3b6c4ac42af8d0658f46f840e1a3ca0d54b1e83b304c203848b38639098616b2155cf0b1e1e14d476840e18da243dc12885b70c1a049c07041e9ac7a0676a4d80e282f3055c04d8f2100bd046e30c810e807b3fb489881e902361b449289131007a3fb40128141063a1adc0bc817f25a64b54738412f8ec2384a01ecfed226207a436886b71fda046c89886d103d249440ce803d063a3fb40a081790dc24b4c763403d9fda046c898812f0da249440ce803d00a63b4c040822515f1067633491311fda067407141cb82e60d54368856b0b0e14dc191844d2a020eaa0cec2ab22623fb48f281451da6185c0f481cb0cd236ec0ce8066855705143349119023644c47f691e51da6185c09781e903961b44155821d294600ac2fa819d0512019a155c1e9233e1adc040411b8556050418e86d102fe0abc352811b0b5d0abe36883af219e5f0c2de412f825e05a2155d1311fda07a2154c14b0242089402142a5866e00420ecc1d9018215b406242a384d2022c941826d026200d4b9d42118356054c108938b036a02340c2867729c20a9477042118356054c9c580e30b5a00440cd84c5040a06140468829277a425c9a9802b0796066c0a593a9022d06ae0718059066a08149c980e300b206140d58011066a0814a33825706ba078c046836302a20b8440b8344840b1a5c34c8173011906ae19a856301c601640d586c902e61a6415141ab81c601641088181066a158c0298185011a1a5c34f8793040a060c0a882a9081a095ca3381ab0731) (q (ReplayFast.packedGroup 6 0x1a9a02dc683019a07ba025c657025e0baa010c021012e012c0cf819b00ca016c34c865702e6559c00281710ed23b4c3c588f7003205ea02dc04b033e016c00c817b06a601940cd80f5016d016e025819b0cd6067c032820d01ea3b4c00c817b04660c5c85281a506ba00ac12b817105c2078c4ed901f2a59012e00c800505960e1c04e805b00b2054c0da805103a6014c008821f017202b40cc804b03fa361a056c0b901ea05cc09481e309ee18742b580ad019a35b2056d0b526b24a4c65484cf098e1d5a02dc09d070e0b2c07a866b015a0894027805b02d2082c05c81a526b204e412b817303c654b427b856b030232a205cc0cd1add02b604e821d01ea047402a8157015a1a640b98857017102b60ab866b2f4e0e1c385869f0dca1e4c02188f7023e3edc0c3812925ee529204ec2cb01ea02b46c98d9101b60cdc10082cb1b26364406d870b0dca071c78f828502d2029c04e80bf0085036e02c8f1f00a502b61c382cb0476542c01580db00b2014c0088d6d0159036e33580db00aa02b40b440db81ea17d404e811d02ae02e40b981290d3203ca05cc11f03ca422204ec5f50cd602b418b86990cae05cc175809d02b5025e01080f50146054404d806f044a025c01585f5062e1a6432b817305d6058404ec2290ed9025e0a8809b00de0894335862b0c1e095c0f88657214900de12c89ab264500864778097006e40e4010803721f2041c13b403781ea05440108683006e058436482cf021a027201bc0990d06054433580f50042028c34c8097099a09f403e80db013a01bc116822b021a4cd41ac85f51fb640cc015909f12dd00860b980f51db604b4051815102c201bc266866b004200e401b825f22e61834015817d0c3a17d410e863f10121da4ac9938680433b6c05c861322e6099401082aa817304b40b981611db604dc010c02104b202e209bc44d0146133476d80f52c4616f42dc83cb0bde11dc3dd881129c904b676d816706020e6c17482e704be0aaa07ac61701e902f61ac87432fe6073c0c9818f29b202f43068f1304be00ea07ac1b101ea05cc0af810081eb061430b812d1da604dc07a80e6826f23bc0f6412d83da0d64bdc81158c2e02ba083c16d008d040630b817081e3022c87c40eb842a0ae206ec08b04d2124206cc28d1c0502b605682cb1ade3c7a065c4690c3a0c9c306860f0d921a0c09486bd1e7e5d0a03ac059066a1b242b1869b03aa01d42b5949b0d061af4360861d05860d74108813729e2359203ac33502e6076c341949b064e22ec03a844d2506390c01a827480eb05cc0c28074814b5ee419a404b82a6014c0d5856b009501f6052809f0182032c042817b02a6332433580dd0d3e036c06c8771023a01f4ada81b281bb1a6c08340d98e16036c3dc821d08f2515c22140cb8182027c06c819b033203c40ce80cd00b200440658d6d1ade08da06cc0c1013e1a9435080dd02020364075808082030584075d4f32aaa554c341977e81b3027c06080eb014a07f434180d90d420e6408087910ad64e2206cc1e5099a06c40a280d882031af4360861d06ba332a06ec0a501821a6c16b809f01b903ae06080a5013e040434d82d701bb03acbdd80dc8203030476d809f04ee040417489970602097cb114101818207da03ec28100f9030612880c1020e076c0804107813e1a0c6f8808503be05ec0d982b9019a078408e4101820203043418251014a041c34c949b013e1a7c3b8809d00fa04360408145013101f603e95bb132d0276a4d86990dba1f2c34f8771224e0bc416a821d00fa16f404e8098820f040406080a5013e526c12886990d0637c435081070d820d749c986a129e6026a083c09f019a094434c86a50ad6430c03a844d0c26183412b861d2a2a067c0ab812104025f9c085410184a21a64a4d80a5013e038c0a981ab03b60164008856b28ce515c03a40c1a9360944052809f0182014c0a981ab01f7076c9a240c184a21a64052809f01820214874821d0b7217bc3d4835d025203ce30e821a8183094434c949b014a20a40ed823c814b027c0f680c1030a029413380e701e6094430b8ed301eb03240d840f3830a1a7407580dd2d961da43c5861711ee05c205cc683017103ae0ad832b1da502960f686a5025a07b405282b901cd02960f6822d043a1a0c309844d030a030476d809f0d42029412e825f0173250c33240a5a33e1da43c5876722421a0c052856b2a361b02052d2af0a76060c012409f834e09542b38005017201cc052824d01ce030404f860f0c2618c42268ef30b7a08748cf81db2419030630b817a813f029403985670d421a0c2b281a7049a07b412b800501ce26841ae86bf0c5600ac30e82610c2e06c40b88047013e08748cf80650eda1da42fa86e50f1619142cf8398813f001412a86a50b7216f41e58e8f0282027c15090a9259a05da04fc6830d420cb435280c1013d039e30b80a281bb004c19581b0818341f41388176814b01cc30b856700e600140d380a3049a03f40bd836303da169412b814f24dd01ce2b282550d32526c414800500e6029427a80c10206054c0d98cc905ae43a4073865d043a09f433a80be818309542b2949b01ba01cc00280eb03ee1a641b180c106560232075c69921690296a4d80b9000a095404c80ff016a0d8c052407384aa1a64a4d869f0f261c2c37286a10d06) (ReplayFast.packedGroup 6 0x6c06880831355010e34b93070dca0d6404f85a500de010c30181ad294626ac07c828f02e901160118011013e018c1ac804f008a0d8c3bb404f808a00a40178023013e066c051819f06c60d6488a8370808b00a401780230022007408e81b302a600d69bd8141013e42c436981f3030241c412b85a4805300140148153012e06ca014c005005219ac00e869700461ea41b1809f03ba028c01a83cb022e01bc0fd93a9005500d600e86970f520d8c01a869702de1f34335801d0d3e1dc498981410f520d8c3b282eb050a0b5405381c5010e01bc0fd802b13b607dc2a685a8805300140a8814b237a1e4c34b801d0129008e002804503d6016ca4d80230052054c046805906c64e4a014c05b05ae008ca4d8005008a07ac0d3801d1bc643a4414878b101208748c585b91dfa17bc02781030382043c09283991b0600a2027c05b003a378c3c5949b004601cc14591bd009d01cebdf811c80470114a4d805b003a008c031405b800a026402289d9000a026c0a881eb00b601bca6082790065016e33480e5005607ec0374045800a069c02281b300b60d64bdc800503ed016e04c949b0d52007404d807302a211a43ff93930f160e6401a80548053424c08882910052000a02ac1d70e16071c19b90a5050a051c153810901620dbc3bf86f4808b011403a835901490116022801d21d1011600e949b0046027402d86a3043a1a6ca4d804527260d749f0861d10ae4f9a022d49b003a1a6c3ff878b00b61a8c011821d015a01541ca827906ba2cac022405b803a027c02d40ada946503a02dd37b028208740e481cf030241c412b805b0c25027604b811c80471a6c01140738d3205cc0fb4065844a05a2013c0270a2a013202fc5bd0b720d5418e827102fd015e09e8274809309a43068613057a022c2de80dd092e4d2400282c4807709a4309808b07ba09ec77e4035844a01ba013c145045d007676d80270b2e012402b821513b200d40c2801d03ee521c0ed903f1dfa08f410e87670071007677d808b04d201cc3068613013a00ec12c813b032e04c4332801d0d063d4202bc0270b2e045201cd19f021a0bc201acefb006a00e411582650c2609a413a896f281d012601385970c3207b488882191241009e30c869d004e001402b81ed023e04847f6818500be1b2407b804880bf186408e809b0236053c30c80c7013649bc08d8257081a1864063811d19de55a202dc4870b79015e002861713b203d408080fd01ce58f40bd85a506c6095c02b926f0309015e0a7817a804f3b6c02b805b06aa061402f818500b6015c30b81b102023b4c0f480270192028c11a8603040d017e10a96070166004a02dc0570c3207b408f85631c66186404d818503da04840ab805f019209a490a80d080af186434e805b03da048402b94c101a2012202bc61900b6047c015861903da089c0c282010d3a0124032810f0d0637c48cb80570b8e0a0c3048f0480cb19e4354861f22d2113413494e30ae6210202dc1851db6016c07580af00ca02b4059c15b02c201e603c80c9011502be075861701fa06c40738ed302f62584b6540ad9db603ac04880650ac602b404080850286019c16b80b3015e1834309861d04ae37bc2b9804c81670874b4c40af86c63bf42de93310462452a056c0eb1db601e407280af0c2610342268145016e51f405640af9db601e40a284f5015e113405b821d0b7a0f2c28280b30f8d02de178876701674484a7181b8815f3b6c03c860d0c3a02b41e5939d0b7902b60a284f50a0a1f1c3e790970ee20bb40dc86532ab502761ed939d2a2502462b18efb04d22d2c306861304ca01cc0488e3704b600ea048c56304b2065c09893cf0176007203ccefb2d9603243b382692316184c12b826526020604039c0e104da096401d406581d602d407f80250132077416b839500f21e2c0c1877504d23bac9c8405b80221a0c10a805b02e6158c92281db0286019404880ff013208f43b38789233e01cc1ca409182e61b24127807d81a206e2039c35d043a2b94a074065852e3bf202dc011042a3b6c00981b70016056c032816109e61dbc06487cd04d214148b986130796099402d825904b60aaa032c00b0255016e04582690b7a0a8c1248496806300442b186c9261d00860ab828b02d100460088597015e008434d8011065602cc008c05b033200c407a802126f6050403281c3002201f405e805b0042066407a800b26f50196008803100b6008434d8cc9033219ac0b89543231603d49bd814121d20874032802b0f520d74341813900421a6c07a85f5043618742de860d2e921b12032c02103320b5c07a862b0c1e095c199830b0302056c039874280b71b2400882cf033a00440188065028600840b9869b01ea076c11e8090806300441aa8d07008d00460188011015a008419380f502e600f48d0876d0ece1dbc0e386e522421cd4bb7802b1fda44949c5861d0ad6016c0bc887902d2013411285f50c8a5524236828480b73b4c11181888023066401e8fed0022016a018c03103aa0664010832700ca0d6c73980ed013a03046da860901a60912018c031015b047c082802101ea43a204ec1730d9216e42db93a51de6049c2c393c4812f0a2c027403181ea025c33580210d3643a410e820d0b72032c018409780421a6c07a819f019643a410e85b90bde086a032c6c90182))) (q (q (ReplayFast.packedGroup 6 0x28e201dc00913cd00e60048a40806f002452340358012290a019c601000100c600482ca805f1a4c000402b8d220002014c009140d009e1908000804b181c00040239ba2000200cc0770001005686680ef24b9004e00486a901fe006400980150046002c4458aeb0c2e18645718aa7042a2b04048857323c1008e00c80230025005600080190026456400a4023a2b2000200ac0010032004c00a866b0d2e008c06782792669008e0058a968033000400a869700060c8400c835d0042002407f866b27261ea4506861713b2296200cc00100060c8400a80190043002c4f5401980120004190867f01fe1a5c166886b0032181c532868d27f21a8c1bf89a3068e091c4ed8195035a015a00cc66b04f20014bab8a5913b2283200ac00100060c84038400f80162aca001c00121a2000400c80030c0e418a001c001002a028400c85ef220a19fc3a6800f0006248401b89a30cc9005600080150e9a00043038018803b19fc0004015802a0b84007931d002b006c00a90270012000433f91b5238a08e200dd0d100010056008800300120044007837f1f92006c51e89f7002a0d8c81381e72099005600489e7002a290200dc35904aa577a00cc0011932006c00e80191c09007600e8119204d007600d9235011d006e82b8293053a3814074906320a64b348134019853644fc829401799320002001c0070005004682c8000801f0024884400b8016003c00096db002609fca068000801f0044005800f00260024000866b01fe23dc3c587930ed209fc30396550b72296410e95932c99003e0048001002219ac07f800b005a21ac1668a6f0d2e033c0028a59001e1864506821506fe02441b18f16801f002400080ff0cd600b45378697000a09e485a938501ae003a002c2790c2e0012008c07100025b6c009940d2909003e004800101fe3dac5378a6b14b20d8c0fd803f06fe0d44506400b8002002c00996db14c9002e004800101fe23dc3c786e5001617bc303860120520a440b183210c8a434430f8d30801700043a68a64801344c40004007800e3b8c54340078ae615bc5394005802e4cd2001c13f20c1000600280010016023434b805102960164a4d8003003a06d427980111b7607ec00780090f9600ac01e8505210e0f2c00395908023000c7f68008801f0004068814a801700140008003002201d40a88031066900260008334800b000403180010006004487c949b0ace0022000c00b00320004086800f0009006600c8002801f000c01e800b0002007400c80810132003c08581eb079600ba007c00300160044018908700fa0262005c66b003a1a6c16b800f0d3e1dc41768001000600f4005400f801e0074000869b05ae031400d85152f76013200dc025002a06f2007c0010cd60074007856b0006004400d80f10b2e076c4ce903e8037000401080010cd6007434d869f0ee20b5c19380392f760aa2007d38b0005000600181070006003c000801b003a43a4023821d0282017a00dc003000258f4a3b81f6801f000c000963d28ee001600e937b03ed0006002800f0002043c09a828b01c90006001803d03d619ac9fd801b013607ec0238033005609e418e800080374fec1458220801f07aca4d801d0425001ea8580068007000c007801b010a03fc00e802302061a5c0d1402380220104011869902e614546644023874600d406840038036003c335801d005200ec00180eb03d61a7c3b88038800700ec0148023001e006c00e800300ce043c08583a307961a64025804901f9000e00d803b003a003c011866b0d2e1a7c1d187930eca07340ab8399211a009c9c981d704ae0a141b28313081a02a400184c7252500ee00e801b001e008c10e803b0b7a0f2c0858065022500ee014800f0036007407581eb007601fc033403b801e19ac00e802901d607ac34f87710046051441587cd00d900a600d802900761a640b9903e8077006c014800f002211a435480230cd6007434f87930076055c9c9839900ca19ac34f8771233e015201dc8ef0052006c008814323ba056c007866b003a1a7c3b88023007209f401ac21d1df900a60078023003a05140858731079600a4017d463066d00a60a280110d3205cc134808b092e029ca5d81b700760342011c029004603ac15440298046003c00d80250cd6007401480b501d61a5c090869f0f52069478f87930eca0d9c1898398805319ac00e88ef024200a434f83370f261d943c3839880531a6432b817305d6004c3b480d48047006c007802501321a6c01180b50d3619ac00e87a92d720d7400981e301f605ca007c14b0036014c0a98669003600740d5856b005e003c0da84f30052553ca9482050669003e33480e300b206ac2b5801d011a1a5ca94878b107650740158685073246f40d481af02a20ab4a33800f04c63baa017c669003606ac2b5801d005e023434b8dbb2a521f2c3c5883b283a00ac34291bd02a2003c0da84f101a214141e593a8805f19a400d80e300221a0c03a8151036a0cd400881d50d92158c06883891b6900a60fe8199035232a40b9402381fe006c012801d2936048c0a5401b8046004400d801d0052043c00280e5011a0a2c09a402981d6039401a808c803700a4017801d2936006c039809a8037013ca4d8029005e008c008801d1db6011404c8043005606e434b87ff107650742b5861f0486) (ReplayFast.packedGroup 5 0x539c4f84015801e013cbe7400ba8360d8c00a4009803a001400d800f002258ec00881a70b820224104837e800b001c00b8019002e001400d89e4800b003c00b800b006200742e0866b028a006c0088155001235d450c861f000a3bc4505935100d63bb414e8dbe8013002476b40178022006c00b8a19003a001c1128619003e00743b682eb0cae4cda00fc0030bde071c0dd4017802e187c34b801d0cd6007c00185ef0036037c1b1837f27ba4fcc9c2401f800617bc30f8697003a19ac00d93e70051005e00b8002803b006c038401980360032007c0250005001e00d82cc8007006c00c801100062a1c537851514f1000e00e8031001e001c008800327e6014c8ad40039ed6008c34b80712f7e1ea41bf835d05c20d4c00f800307820d14b7796430b6e16e42bf81d12801007600380710b720874b4c801581d60dfa003c007002203ac01b807106fe00740268041007e005401e89d900f200ea00ac0390d2e0caa003c0290c32004401b86971ed601c438588290d3e071c8908771059a08940fc89572ace003414280150282095c32d82d5014e0d4c1a580ab25be06040038538804f010c099400380c2000a011c05b0005006e0138002802f0114001400b80162a9a00ac06900e1004e0098a6e8023000c0138023004a00048ad400f8006009c0aa800d0012281476b400d80e209cc00682cd02aa00c46ba81f8801b003400889f313c601c41128273001e00c495485f503f652bc0368d9300e200444f989e3001e083c0fd828b295e019c1bf40118006278c426827300b64aa4038822500a244f4979803300c601246e28fb9295e263434b969904820dfc02386a300b9003602a8070800700740178025003a00ac008800d00b2015c00a800300ee4974037401580b2017a006c00d002e13940018295053e062c00d80152045006e00b84e5000605948104017801a429c00b80730036408a039d0e52271006e0749020802f4304039400d802e006c001800d0405006e00d95fb09ca01d423f82530c19017e08c90cf214e017a006c077053e003406c407782ca0a34700407580ea380c14d905080eb03a414e8e0080e75f04be1801701de493c001829f2045003e334866b001d01be146829f1c0500b63358004800300b4000406d81860002030c061000101ae049800080130024035406780f60002032c1490001018e6a9800080bf002449b405b801250aa02cc00923fd015e004966e80ab00248b84053acaa0002028d72d0001013eb978000809b5c34000401f8012007a025c0092c710126a5b8000808f438400040458d160002021c6cd00010106004885e807f002407f403d8012)) (q (ReplayFast.packedGroup 2 0x2a2c005800714c2009c4ec837f13e62e9a003c00500120004001803315161a5c00e802d000d002e002800115161a5c00e80030bde19ac50a8619001a15940324009800600cc002801b1506006c814400580360014007804a800b006c0088009000a003c00a801713b2297c272801304fa002c54340178042) (ReplayFast.packedGroup 0 0x1e006c0048001000600cc00e8005006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42237 : (runProg 6 (evenMask 217) (s42237,get4 s42237 0) p42237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R Z7592 u28 28),(R u1 Z3 1)⟩,⟨(R Z780 u12 12),(R (R Z4761 u12 12) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1816 u107 107),(R Z5350 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u114 Z2694 114),(R Z6840 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z164,Z4055,Z7831,Z164⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4882 u12 12),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1952,(R Z5554 u107 107),Z1952,Z1952⟩,⟨(R u121 Z3055 121),(R Z6972 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4294 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1376 91),Z5040,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5707,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3384,Z7152,Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4559 u106 106),Z599,Z599⟩,⟨Z1589,(R Z5196 u90 90),Z1589,Z1589⟩,⟨Z2429,Z6269,Z2429,Z2429⟩,⟨Z3609,(R Z7333 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3862,(R (R Z7689 u24 24) u28 28),(R u65 Z21 65)⟩,⟨Z866,(R (R (R Z4790 u12 12) u90 90) u107 107),Z866,Z866⟩,⟨(R u44 Z1832 44),(R Z5372 u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2832 56),Z6884,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),(R Z4920 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),Z5596,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3202 126),Z7002,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z387,Z4403,Z387,Z387⟩,⟨(R u91 Z1430 91),(R (R Z5080 u84 84) u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2253 44),Z5736,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3430,(R (R Z7192 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z649,(R Z4596 u107 107),Z649,Z649⟩,⟨Z1641,(R Z5238 u107 107),Z1641,Z1641⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6529 u24 24),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3642,Z7378,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z7717 u24 24),(R u1 Z37 1)⟩,⟨(R u91 Z958 91),(R Z4831 u12 12),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1863,(R Z5398 u90 90),Z1863,Z1863⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z6905,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨Z292,(R Z4186 u84 84),Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z4969 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5624 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3260 u125 125),Z7054,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z440,Z4443,Z440,Z440⟩,⟨Z1487,(R Z5119 u84 84),Z1487,Z1487⟩,⟨Z2323,(R Z5781 u106 106),Z2323,Z2323⟩,⟨Z3475,(R Z7245 u24 24),Z3475,Z3475⟩⟩,⟨⟨Z695,Z4644,Z695,Z695⟩,⟨(R u65 Z1694 65),Z5267,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6738 u28 28),Z2613,Z2613⟩,⟨Z3691,(R (R Z7442 u24 24) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4002 u12 12),(R Z7760 u28 28),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),(R Z4854 u12 12),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z5530,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4248,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5001,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2071,(R Z5667 u106 106),Z2071,Z2071⟩,⟨Z3328,(R Z7077 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z515 u12 12),Z4495,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1556,(R (R Z5150 u84 84) u106 106),Z1556,Z1556⟩,⟨(R u126 Z2384 126),Z5837,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,Z7292,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),Z4731,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1757 114),Z5305,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2658,Z6799,Z2658,Z2658⟩,⟨Z3738,(R Z7502 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3827,Z7613,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4772 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1820 44),(R (R Z5354 u90 90) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6846 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z185,(R Z4083 u106 106),Z7852,Z185⟩,⟨Z1104,(R Z4896 u12 12),Z1104,Z1104⟩,⟨Z1961,Z5564,Z1961,Z1961⟩,⟨(R (R Z3093 u28 28) u64 64),Z6979,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4307 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1381 91),(R Z5059 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2194 44),(R Z5715 u106 106),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3390,Z7158,Z3390,Z3390⟩⟩,⟨⟨Z625,(R Z4563 u106 106),Z625,Z625⟩,⟨Z1594,(R Z5200 u90 90),Z1594,Z1594⟩,⟨Z2437,(R (R Z6307 u24 24) u80 80),Z2437,Z2437⟩,⟨Z3614,Z7338,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7694 u24 24) u28 28),(R u65 Z25 65)⟩,⟨(R Z887 u50 50),(R (R Z4797 u12 12) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u44 Z1836 44),(R (R Z5377 u90 90) u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2851 u53 53),Z6888,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z263,(R Z4146 u84 84),Z263,Z263⟩,⟨(R u7 Z1145 7),(R Z4928 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5601,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,Z7017,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z401 1),Z4418,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1459,(R (R Z5087 u84 84) u90 90),Z1459,Z1459⟩,⟨(R u44 Z2263 44),(R (R Z5753 u106 106) u107 107),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3446,(R Z7199 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4613 u107 107),Z653,Z653⟩,⟨(R Z1655 u80 80),(R Z5248 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6653,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3649,Z7385,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3974 u12 12),(R Z7726 u24 24),(R u1 Z41 1)⟩,⟨Z974,(R Z4838 u12 12),Z974,Z974⟩,⟨(R Z1869 u108 108),(R Z5411 u90 90),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2936 57),Z6911,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z296,Z4203,Z296,Z296⟩,⟨(R Z1229 u84 84),Z4978,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2036 56),Z5636,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3293 126),Z7059,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4463,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1497 u125 125),(R (R Z5129 u84 84) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2330,(R Z5791 u107 107),Z2330,Z2330⟩,⟨Z3501,(R Z7254 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z701 u80 80),Z4665,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1706 u113 113),(R Z5272 u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2630,(R Z6754 u28 28),Z2630,Z2630⟩,⟨Z3708,(R (R Z7448 u28 28) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4011 u12 12) u106 106),Z7777,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R (R Z4861 u12 12) u106 106),Z1060,Z1060⟩,⟨Z1924,Z5534,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6932 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4260 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),Z5010,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),(R Z5673 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z525 91),(R Z4515 u106 106),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1569,(R (R Z5157 u84 84) u107 107),Z1569,Z1569⟩,⟨(R Z2396 u106 106),Z5868,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3564,(R (R Z7296 u24 24) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R Z4739 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1776,(R (R Z5330 u90 90) u106 106),Z1776,Z1776⟩,⟨(R Z2662 u113 113),Z6811,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3752,(R Z7526 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R Z7636 u24 24),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4776 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R Z5361 u90 90),Z1824,Z1824⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6860,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z191 u84 84),Z4092,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1110,(R (R Z4905 u84 84) u90 90),Z1110,Z1110⟩,⟨(R Z1971 u118 118),Z5579,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6986 u24 24),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4312 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1388 91),(R (R Z5064 u84 84) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,(R Z5720 u107 107),Z2207,Z2207⟩,⟨Z3415,Z7172,Z3415,Z3415⟩⟩,⟨⟨Z631,(R Z4582 u106 106),Z631,Z631⟩,⟨Z1603,Z5223,Z1603,Z1603⟩,⟨Z2451,(R Z6357 u24 24),Z2451,Z2451⟩,⟨Z3618,(R Z7347 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7698 u24 24),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4817 u12 12) u107 107),Z917,Z917⟩,⟨Z1847,(R (R Z5383 u90 90) u107 107),Z1847,Z1847⟩,⟨(R u117 Z2865 117),Z6892,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z269,(R Z4162 u84 84),Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z4941 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z5610 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3234 u64 64),Z7024,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4430 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R (R Z5106 u84 84) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5760 u106 106) u107 107),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3454,Z7224,Z3454,Z3454⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4618 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,Z5256,Z1659,Z1659⟩,⟨(R u57 Z2521 57),Z6713,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3665,(R (R Z7413 u28 28) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3982 u12 12),(R Z7741 u28 28),(R u65 Z62 65)⟩,⟨(R Z994 u28 28),(R Z4842 u12 12),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1893,(R Z5512 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z6917 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4218 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4983,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2047 56),(R Z5654 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3306 126),Z7066,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4474 u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u126 Z1535 126),(R Z5136 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,(R Z5800 u107 107),Z2339,Z2339⟩,⟨Z3510,Z7267,Z3510,Z3510⟩⟩,⟨⟨Z705,Z4670,Z705,Z705⟩,⟨(R Z1735 u50 50),(R Z5278 u107 107),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2638,(R Z6768 u24 24),Z2638,Z2638⟩,⟨Z3718,(R Z7463 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u12 12),Z7809,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R (R Z4868 u12 12) u107 107),Z1070,Z1070⟩,⟨Z1934,(R (R Z5542 u106 106) u107 107),Z1934,Z1934⟩,⟨(R u57 Z3020 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4271 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5021 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2083,Z5680,Z2083,Z2083⟩,⟨Z3357,(R Z7127 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z580,Z4527,Z580,Z580⟩,⟨(R u91 Z1580 91),(R Z5165 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2407,Z6097,Z2407,Z2407⟩,⟨Z3570,(R Z7300 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R Z4744 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R Z5338 u90 90),Z1790,Z1790⟩,⟨(R u56 Z2671 56),(R (R Z6829 u24 24) u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3757,(R (R Z7578 u24 24) u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z7649 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z4783 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z5365 u90 90),Z1828,Z1828⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6867,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4114,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),(R Z4913 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1976 u118 118),(R Z5589 u107 107),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4383 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1392 91),(R Z5072 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2245 44),Z5727,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3424,(R Z7178 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z641,(R Z4587 u106 106),Z641,Z641⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5230,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2459 44),(R (R Z6495 u24 24) u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3633,(R Z7356 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R Z7707 u24 24),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),(R Z4827 u12 12),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1854,(R Z5390 u90 90),Z1854,Z1854⟩,⟨(R Z2876 u120 120),Z6896,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z288,(R Z4171 u84 84),Z288,Z288⟩,⟨(R u71 Z1167 71),(R Z4950 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z5617 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3255,Z7037,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z428 65),(R Z4435 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1478,(R Z5114 u84 84),Z1478,Z1478⟩,⟨(R Z2318 u46 46),(R Z5767 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3469,(R Z7240 u24 24),Z3469,Z3469⟩⟩,⟨⟨Z683,Z4623,Z683,Z683⟩,⟨(R u1 Z1674 1),Z5260,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6721 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3675,(R (R Z7436 u24 24) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3994 u12 12),(R Z7751 u28 28),(R u65 Z66 65)⟩,⟨Z1024,(R (R Z4849 u12 12) u106 106),Z1024,Z1024⟩,⟨(R u117 Z1900 117),(R Z5522 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4227,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1244 57),(R Z4992 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2058,Z5662,Z2058,Z2058⟩,⟨Z3319,(R (R Z7072 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4483,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R Z5146 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u125 125),(R Z5816 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3524,Z7278,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),Z4704,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1741 114),Z5285,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2648,(R Z6786 u80 80),Z2648,Z2648⟩,⟨Z3729,(R Z7474 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z141,(R Z4046 u12 12),Z7824,Z141⟩,⟨Z1095,(R (R Z4875 u12 12) u107 107),Z1095,Z1095⟩,⟨(R Z1948 u46 46),(R Z5549 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3032 57),(R Z6941 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4279 u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1372 91),(R Z5028 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2097 57),Z5688,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,(R Z7132 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4554 u106 106) u107 107),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u91 Z1584 91),(R Z5177 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2422,Z6209,Z2422,Z2422⟩,⟨Z3594,Z7320,Z3594,Z3594⟩⟩,⟨⟨Z772,(R (R (R Z4752 u12 12) u84 84) u90 90),Z772,Z772⟩,⟨Z1797,(R (R Z5342 u90 90) u106 106),Z1797,Z1797⟩,⟨(R u56 Z2683 56),(R Z6833 u24 24),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3764,(R Z7588 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨(R Z783 u12 12),(R (R Z4766 u12 12) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u107 107),(R Z5351 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u114 Z2695 114),(R Z6841 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4059 u90 90),Z7832,(R Z165 u12 12)⟩,⟨(R Z1101 u30 30),(R Z4884 u12 12),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1954,(R Z5557 u107 107),Z1954,Z1954⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6973,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4295 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1377 91),Z5049,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 Z2151 44),(R (R Z5708 u106 106) u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3385,Z7153,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4560 u106 106),Z609,Z609⟩,⟨(R u91 Z1590 91),(R Z5197 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2430,Z6271,Z2430,Z2430⟩,⟨Z3610,Z7334,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3864,(R (R Z7690 u24 24) u28 28),(R u65 Z22 65)⟩,⟨Z869,(R (R Z4791 u12 12) u90 90),Z869,Z869⟩,⟨(R u44 Z1833 44),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2833 56),Z6885,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z4924,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z5597,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3203 126),Z7003,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4414,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1439,(R (R Z5081 u84 84) u90 90),Z1439,Z1439⟩,⟨(R u44 Z2254 44),Z5737,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3441,(R Z7193 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z650,(R Z4602 u107 107),Z650,Z650⟩,⟨Z1643,Z5239,Z1643,Z1643⟩,⟨Z2482,(R Z6551 u28 28),Z2482,Z2482⟩,⟨Z3644,Z7380,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z7718 u24 24),(R u1 Z38 1)⟩,⟨(R u91 Z961 91),(R Z4833 u12 12),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1865 u108 108),(R Z5401 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z6906 u24 24),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4187 u84 84),Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z4970 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5625,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3261 u125 125),Z7055,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z450,Z4450,Z450,Z450⟩,⟨Z1490,(R Z5120 u84 84),Z1490,Z1490⟩,⟨Z2325,(R Z5782 u106 106),Z2325,Z2325⟩,⟨Z3495,(R Z7247 u24 24),Z3495,Z3495⟩⟩,⟨⟨Z696,Z4647,Z696,Z696⟩,⟨(R u65 Z1698 65),(R (R Z5268 u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6740,Z2619,Z2619⟩,⟨Z3692,(R (R Z7443 u24 24) u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u12 12),(R Z7761 u28 28),(R u65 Z71 65)⟩,⟨Z1054,(R Z4857 u12 12),Z1054,Z1054⟩,⟨(R u117 Z1911 117),Z5531,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2963 121),Z6927,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4250,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5002 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2074,(R Z5670 u106 106),Z2074,Z2074⟩,⟨Z3333,(R Z7079 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4506,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1557,(R (R Z5152 u84 84) u106 106),Z1557,Z1557⟩,⟨(R u126 Z2388 126),Z5845,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3533,(R Z7293 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4733 u12 12) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u106 106),Z5312,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,Z6801,Z2659,Z2659⟩,⟨Z3739,(R (R Z7512 u24 24) u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,Z7615,(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z4773 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z5355 u90 90),Z1821,Z1821⟩,⟨(R u117 Z2761 117),(R Z6847 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4084 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1105,(R Z4897 u12 12),Z1105,Z1105⟩,⟨Z1963,Z5565,Z1963,Z1963⟩,⟨Z3115,Z6981,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z338 7),(R Z4308 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1384 91),(R Z5060 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2196 44),(R Z5716 u106 106),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3405,Z7161,Z3405,Z3405⟩⟩,⟨⟨Z626,(R Z4564 u106 106),Z626,Z626⟩,⟨Z1595,(R Z5201 u90 90),Z1595,Z1595⟩,⟨(R Z2448 u107 107),(R Z6325 u80 80),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3615,Z7340,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R (R Z7695 u24 24) u28 28),(R u65 Z26 65)⟩,⟨(R u114 Z897 114),(R (R Z4798 u12 12) u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1837,(R (R Z5380 u90 90) u106 106),Z1837,Z1837⟩,⟨(R u117 Z2862 117),Z6889,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z265,(R (R Z4150 u84 84) u106 106),Z265,Z265⟩,⟨(R u7 Z1146 7),Z4929,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5606,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z7019,Z3231,Z3231⟩⟩,⟨⟨Z410,Z4419,Z410,Z410⟩,⟨Z1461,(R Z5102 u84 84),Z1461,Z1461⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5754 u106 106) u107 107),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3449,(R Z7204 u24 24),Z3449,Z3449⟩⟩,⟨⟨Z654,(R Z4614 u107 107),Z654,Z654⟩,⟨(R Z1656 u80 80),(R Z5249 u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2504 u80 80),Z6661,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3651,Z7389,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3975 u12 12),(R Z7735 u28 28),(R u1 Z42 1)⟩,⟨Z980,(R (R Z4839 u12 12) u106 106),Z980,Z980⟩,⟨(R Z1870 u108 108),(R Z5417 u90 90),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2937 57),Z6912,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z297,Z4205,Z297,Z297⟩,⟨(R (R Z1230 u84 84) u120 120),Z4979,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2042 56),Z5645,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3294 126),Z7060,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4466,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1498 u125 125),(R Z5130 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,(R Z5794 u107 107),Z2332,Z2332⟩,⟨Z3503,(R Z7255 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z702 u80 80),Z4666,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1712,(R Z5275 u106 106),Z1712,Z1712⟩,⟨Z2632,Z6757,Z2632,Z2632⟩,⟨Z3710,(R (R Z7450 u28 28) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4012 u12 12) u106 106),Z7798,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z4863 u12 12) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,Z5535,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6933 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4263 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5012 u106 106) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2080 u120 120),(R Z5675 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3352,(R Z7119 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z531 91),(R Z4519 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1574 u27 27),(R (R Z5158 u84 84) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2401,Z6031,Z2401,Z2401⟩,⟨Z3566,(R (R Z7297 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4741 u12 12) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R (R Z5331 u90 90) u107 107),Z1787,Z1787⟩,⟨(R Z2663 u113 113),Z6813,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3753,(R Z7529 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R Z7637 u24 24),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4777 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5362 u90 90),Z1825,Z1825⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6861,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z192 u84 84),Z4095,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1113,(R Z4907 u84 84),Z1113,Z1113⟩,⟨(R Z1973 u118 118),Z5586,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6987 u24 24),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4371,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1389 91),(R Z5065 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2215,(R Z5723 u107 107),Z2215,Z2215⟩,⟨Z3417,(R Z7173 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z632,(R Z4583 u106 106),Z632,Z632⟩,⟨Z1606,Z5224,Z1606,Z1606⟩,⟨(R Z2452 u107 107),(R Z6359 u24 24),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3619,(R Z7348 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7700 u24 24),(R u65 Z30 65)⟩,⟨Z924,(R Z4819 u12 12),Z924,Z924⟩,⟨Z1848,(R (R Z5385 u90 90) u107 107),Z1848,Z1848⟩,⟨(R u117 Z2866 117),Z6893,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z270,(R Z4163 u84 84),Z270,Z270⟩,⟨(R u71 Z1161 71),(R (R Z4942 u90 90) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z5612 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3235 u64 64),Z7026,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4431 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R Z5107 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z5761 u106 106),Z2295,Z2295⟩,⟨Z3455,(R Z7227 u24 24),Z3455,Z3455⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4619 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5257,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z6715,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3670,(R Z7418 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3983 u12 12),(R Z7743 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4844 u12 12),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z1894 u53 53),Z5513,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2941 57),Z6918,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4219 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4984,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),Z5655,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3315 u120 120),(R Z7068 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4478 u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u126 Z1536 126),(R (R Z5138 u84 84) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2342 u125 125),(R Z5801 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3512,Z7273,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),Z4671,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1736 u50 50),(R Z5280 u107 107),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2645,Z6773,Z2645,Z2645⟩,⟨Z3725,(R Z7465 u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u12 12),Z7810,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z4869 u12 12) u107 107),Z1076,Z1076⟩,⟨Z1937,(R Z5543 u106 106),Z1937,Z1937⟩,⟨(R u57 Z3021 57),(R Z6937 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4274 u90 90) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1368 91),(R Z5022 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2086 57),Z5682,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,(R Z7128 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z586,Z4535,Z586,Z586⟩,⟨Z1581,(R Z5167 u84 84),Z1581,Z1581⟩,⟨Z2413,Z6099,Z2413,Z2413⟩,⟨Z3589,(R Z7302 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z754 u80 80),(R Z4746 u12 12),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1791,(R Z5339 u90 90),Z1791,Z1791⟩,⟨(R u56 Z2672 56),(R Z6830 u24 24),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3759,(R Z7581 u24 24),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7650 u28 28),(R u1 Z18 1)⟩,⟨(R Z859 u113 113),(R (R Z4787 u12 12) u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u44 Z1829 44),(R Z5366 u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2792 62),Z6875,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4115,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),(R Z4914 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z5590,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4387 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1393 91),(R (R Z5075 u84 84) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2247 44),Z5730,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3425,Z7179,Z3425,Z3425⟩⟩,⟨⟨Z644,(R Z4591 u107 107),Z644,Z644⟩,⟨Z1633,Z5233,Z1633,Z1633⟩,⟨(R u44 Z2461 44),(R Z6505 u24 24),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3635,(R Z7360 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7713 u24 24),(R u65 Z34 65)⟩,⟨(R Z942 u27 27),(R (R Z4828 u12 12) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1856,(R Z5392 u90 90),Z1856,Z1856⟩,⟨(R u56 Z2881 56),Z6898,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z289,(R Z4172 u84 84),Z289,Z289⟩,⟨(R u71 Z1169 71),(R Z4951 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z5618 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3257,(R Z7038 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z430 65),(R Z4436 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R Z5116 u84 84),Z1479,Z1479⟩,⟨(R Z2319 u46 46),(R Z5769 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3470,(R Z7241 u24 24),Z3470,Z3470⟩⟩,⟨⟨Z684,Z4624,Z684,Z684⟩,⟨(R u1 Z1675 1),Z5261,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6732,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3677,(R (R Z7437 u24 24) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3995 u12 12),(R Z7752 u28 28),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z4850 u12 12) u107 107),Z1044,Z1044⟩,⟨Z1902,(R Z5523 u107 107),Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4234,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),(R Z4993 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2061,(R (R Z5663 u106 106) u107 107),Z2061,Z2061⟩,⟨Z3322,(R Z7073 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4486,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R Z5147 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2347 u125 125),Z5818,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3527,Z7284,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),Z4707,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1744 114),Z5287,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2649,(R Z6788 u80 80),Z2649,Z2649⟩,⟨Z3732,(R Z7480 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z160,(R Z4047 u12 12),Z7825,Z160⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4876 u12 12),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z1949 u46 46),(R Z5550 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z3045 121),(R Z6943 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4283 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1373 91),Z5029,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2099 57),Z5691,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,(R Z7134 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4555 u106 106) u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u91 Z1585 91),(R Z5185 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2423,Z6213,Z2423,Z2423⟩,⟨Z3595,(R Z7322 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z773,(R (R Z4756 u12 12) u84 84),Z773,Z773⟩,⟨(R Z1813 u107 107),(R (R Z5343 u90 90) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2684 56),(R Z6834 u24 24),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3784,(R Z7589 u28 28),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R Z7595 u28 28),(R u1 Z5 1)⟩,⟨Z811,(R (R Z4768 u12 12) u90 90),Z811,Z811⟩,⟨Z1818,(R Z5352 u90 90),Z1818,Z1818⟩,⟨Z2700,(R Z6843 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R Z166 u12 12),Z4067,Z7846,(R Z166 u12 12)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4887 u12 12),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z1955,(R Z5558 u107 107),Z1955,Z1955⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6975,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z334,(R Z4305 u90 90),Z334,Z334⟩,⟨(R u91 Z1378 91),Z5056,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2161 u46 46),(R Z5710 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3386,Z7156,Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z4561 u106 106),Z620,Z620⟩,⟨(R u91 Z1591 91),(R (R Z5198 u90 90) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2431,Z6273,Z2431,Z2431⟩,⟨Z3611,Z7335,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R (R Z7691 u24 24) u28 28),(R u65 Z23 65)⟩,⟨Z875,(R (R Z4792 u12 12) u90 90),Z875,Z875⟩,⟨Z1834,(R (R Z5374 u90 90) u106 106),Z1834,Z1834⟩,⟨(R u56 Z2834 56),(R Z6886 u80 80),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4139 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z4926,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5598 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z7006,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4415,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2256 44),Z5745,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3443,(R Z7195 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z651,(R Z4603 u107 107),Z651,Z651⟩,⟨Z1650,Z5245,Z1650,Z1650⟩,⟨Z2488,Z6633,Z2488,Z2488⟩,⟨Z3645,Z7381,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3898,(R Z7724 u24 24),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4836 u12 12),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u108 108),(R Z5402 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z6907 u28 28),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨Z294,(R Z4191 u90 90),Z294,Z294⟩,⟨Z1210,Z4971,Z1210,Z1210⟩,⟨Z2030,Z5630,Z2030,Z2030⟩,⟨(R Z3263 u125 125),Z7056,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z459,Z4451,Z459,Z459⟩,⟨(R Z1495 u125 125),(R Z5125 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2326,(R Z5788 u106 106),Z2326,Z2326⟩,⟨Z3498,(R Z7250 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z699 u80 80),Z4654,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5269 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6741,Z2620,Z2620⟩,⟨Z3696,(R (R Z7445 u28 28) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R Z4006 u12 12),(R Z7762 u28 28),Z87⟩,⟨(R u117 Z1056 117),(R (R (R Z4859 u12 12) u106 106) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z5532 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z6929,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4251,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5003 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2077 u120 120),(R Z5671 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3335,(R Z7084 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R Z519 u27 27),Z4508,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1562,(R (R Z5155 u84 84) u106 106),Z1562,Z1562⟩,⟨(R u126 Z2390 126),Z5846,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,(R Z7294 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R Z4734 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5328 u90 90),Z1765,Z1765⟩,⟨(R Z2660 u113 113),(R Z6807 u24 24),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3741,(R Z7515 u24 24),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,Z7630,(R u1 Z11 1)⟩,⟨(R u1 Z828 1),(R (R Z4774 u12 12) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1822,(R Z5356 u90 90),Z1822,Z1822⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6856,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z189,(R Z4087 u107 107),Z189,Z189⟩,⟨Z1107,(R Z4903 u12 12),Z1107,Z1107⟩,⟨Z1965,Z5570,Z1965,Z1965⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6983 u24 24),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4310 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1385 91),(R Z5062 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2197 44),(R Z5717 u107 107),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3412,Z7164,Z3412,Z3412⟩⟩,⟨⟨Z628,(R Z4570 u106 106),Z628,Z628⟩,⟨(R u91 Z1597 91),(R Z5206 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2449 u107 107),(R Z6329 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3616,(R (R Z7343 u24 24) u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R (R Z7696 u24 24) u28 28),(R u65 Z27 65)⟩,⟨(R u114 Z909 114),(R Z4814 u12 12),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u44 Z1838 44),(R (R Z5381 u90 90) u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u117 Z2863 117),(R Z6890 u24 24),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z267,(R (R Z4151 u84 84) u106 106),Z267,Z267⟩,⟨(R u7 Z1148 7),Z4935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R (R Z5608 u106 106) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3232 u64 64),Z7021,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4422,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R Z5104 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5756 u106 106) u107 107),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3451,(R Z7216 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z657,(R Z4615 u107 107),Z657,Z657⟩,⟨(R Z1657 u80 80),Z5250,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6677,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3661,(R (R Z7400 u24 24) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u12 12),(R Z7736 u28 28),(R u1 Z44 1)⟩,⟨Z986,(R (R Z4840 u12 12) u107 107),Z986,Z986⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨(R u57 Z2938 57),Z6914,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z298,Z4211,Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4981 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2044 56),Z5652,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3302 126),Z7061,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z467,Z4467,Z467,Z467⟩,⟨(R Z1499 u125 125),(R Z5131 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,(R Z5795 u107 107),Z2334,Z2334⟩,⟨Z3505,Z7258,Z3505,Z3505⟩⟩,⟨⟨Z703,Z4667,Z703,Z703⟩,⟨Z1723,(R Z5276 u106 106),Z1723,Z1723⟩,⟨Z2634,Z6761,Z2634,Z2634⟩,⟨Z3713,(R (R Z7452 u28 28) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4014 u12 12) u107 107),Z7800,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z4866 u12 12) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z5540,Z1928,Z1928⟩,⟨Z3018,(R Z6934 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4264 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5014 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2081 u120 120),(R Z5678 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3353,(R Z7121 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R Z541 u107 107),Z4523,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1578 u27 27),(R (R Z5160 u84 84) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2402,(R Z6057 u24 24),Z2402,Z2402⟩,⟨Z3568,(R Z7298 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4742 u12 12) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z5332 u90 90),Z1788,Z1788⟩,⟨(R Z2665 u113 113),(R Z6818 u24 24),(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3754,Z7547,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7646 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4779 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1826 44),(R (R Z5363 u90 90) u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z6864,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z194,Z4103,Z194,Z194⟩,⟨Z1114,(R Z4910 u84 84),Z1114,Z1114⟩,⟨(R Z1974 u118 118),Z5587,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6989 u24 24),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z4374,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1390 91),(R Z5066 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2243 44),(R Z5724 u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3420,Z7176,Z3420,Z3420⟩⟩,⟨⟨Z635,(R Z4584 u106 106),Z635,Z635⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5225 u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z6409 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3620,(R Z7350 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7703 u24 24),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R Z4824 u12 12),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1850,(R (R Z5388 u90 90) u107 107),Z1850,Z1850⟩,⟨Z2868,Z6894,Z2868,Z2868⟩⟩,⟨⟨Z284,(R Z4164 u84 84),Z284,Z284⟩,⟨(R u71 Z1163 71),(R Z4944 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R Z5615 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3245,Z7028,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z424 65),(R Z4432 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,(R Z5110 u84 84),Z1475,Z1475⟩,⟨Z2310,(R Z5763 u106 106),Z2310,Z2310⟩,⟨Z3456,Z7233,Z3456,Z3456⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4620 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5258 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2602 114),(R Z6716 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3671,(R (R Z7424 u28 28) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3986 u12 12) u90 90),(R Z7745 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4847 u12 12),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z1897 u53 53),Z5519,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2943 57),Z6919,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4221,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,Z4989,Z1235,Z1235⟩,⟨Z2052,Z5658,Z2052,Z2052⟩,⟨Z3317,(R Z7069 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4480 u107 107),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u126 Z1541 126),(R Z5140 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u125 125),(R Z5809 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,Z7275,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),Z4702,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1738 u50 50),(R Z5283 u107 107),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2646,Z6776,Z2646,Z2646⟩,⟨Z3726,(R Z7468 u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4042 u12 12),Z7811,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z4871 u12 12) u107 107),Z1082,Z1082⟩,⟨Z1940,(R Z5544 u106 106),Z1940,Z1940⟩,⟨(R u57 Z3029 57),(R Z6938 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4275 u90 90) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1369 91),(R Z5024 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2089 57),Z5685,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R Z7129 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z593 u80 80),Z4547,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1582,(R Z5170 u84 84),Z1582,Z1582⟩,⟨Z2415,(R Z6127 u24 24),Z2415,Z2415⟩,⟨Z3591,(R Z7304 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z761,(R Z4749 u12 12),Z761,Z761⟩,⟨Z1792,(R Z5340 u90 90),Z1792,Z1792⟩,⟨(R u56 Z2673 56),(R Z6831 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3762,(R Z7582 u24 24),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7662,(R u65 Z19 65)⟩,⟨Z864,(R (R Z4788 u12 12) u90 90),Z864,Z864⟩,⟨Z1830,(R Z5368 u90 90),Z1830,Z1830⟩,⟨Z2825,Z6876,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),(R Z4916 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),Z5591,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3181 62),(R Z6998 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4391,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1426 91),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2248 44),Z5731,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3427,Z7183,Z3427,Z3427⟩⟩,⟨⟨Z646,(R Z4594 u107 107),Z646,Z646⟩,⟨Z1634,Z5235,Z1634,Z1634⟩,⟨Z2463,(R Z6521 u24 24),Z2463,Z2463⟩,⟨Z3637,Z7365,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7715 u24 24),Z35⟩,⟨(R Z943 u27 27),(R (R Z4829 u12 12) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1857,(R Z5395 u90 90),Z1857,Z1857⟩,⟨(R u56 Z2884 56),Z6899,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z290,(R Z4182 u84 84),Z290,Z290⟩,⟨(R u71 Z1171 71),Z4967,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z5620 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3258 u125 125),(R Z7042 u24 24),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4439,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R (R Z5117 u84 84) u106 106),Z1481,Z1481⟩,⟨(R Z2320 u46 46),(R Z5772 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3471,(R Z7242 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z686,Z4631,Z686,Z686⟩,⟨(R u65 Z1689 65),Z5263,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z6733 u80 80),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3689,(R (R Z7438 u24 24) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3999 u12 12),(R Z7753 u28 28),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),(R Z4851 u12 12),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1903 117),Z5524,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2948 57),Z6924,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4235,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1253 57),Z4994,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2067,(R Z5664 u106 106),Z2067,Z2067⟩,⟨Z3323,(R Z7074 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z493,Z4487,Z493,Z493⟩,⟨Z1553,(R (R (R Z5148 u84 84) u106 106) u107 107),Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z5821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,Z7286,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),Z4729,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1750 114),Z5290,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2656,(R Z6795 u24 24),Z2656,Z2656⟩,⟨Z3733,(R Z7482 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4051 u84 84),Z7826,(R Z162 u12 12)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4878 u12 12),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z1950 u46 46),(R Z5551 u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4284 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1374 91),Z5031,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,(R Z7136 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4556 u106 106) u107 107),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u91 Z1586 91),(R Z5192 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2425,Z6245,Z2425,Z2425⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩,⟨⟨Z774,(R (R (R Z4758 u12 12) u84 84) u106 106),Z774,Z774⟩,⟨Z1814,(R Z5344 u90 90),Z1814,Z1814⟩,⟨(R u56 Z2685 56),(R Z6836 u24 24),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R Z7596 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4771 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R (R Z5353 u90 90) u106 106),Z1819,Z1819⟩,⟨(R u114 Z2706 114),(R Z6845 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z182,Z4071,Z7847,Z182⟩,⟨Z1103,(R Z4888 u12 12),Z1103,Z1103⟩,⟨Z1957,Z5561,Z1957,Z1957⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4306 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1379 91),(R (R Z5057 u84 84) u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2191 44),(R Z5712 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3388,Z7157,Z3388,Z3388⟩⟩,⟨⟨Z621,(R Z4562 u106 106),Z621,Z621⟩,⟨(R u91 Z1592 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2435,(R (R Z6305 u24 24) u80 80),Z2435,Z2435⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R (R Z7692 u24 24) u28 28),(R u65 Z24 65)⟩,⟨Z878,(R (R Z4794 u12 12) u90 90),Z878,Z878⟩,⟨(R u44 Z1835 44),(R (R Z5375 u90 90) u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2842,Z6887,Z2842,Z2842⟩⟩,⟨⟨Z247,(R Z4142 u84 84),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z4927 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5599 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7016,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4416,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z5086 u84 84) u90 90),Z1447,Z1447⟩,⟨(R u44 Z2259 44),Z5752,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3445,(R Z7197 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z652,(R Z4604 u107 107),Z652,Z652⟩,⟨(R Z1653 u80 80),Z5247,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6641,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3647,Z7383,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3955,(R Z7725 u24 24),(R u1 Z40 1)⟩,⟨Z973,(R Z4837 u12 12),Z973,Z973⟩,⟨(R Z1868 u108 108),(R Z5410 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z6908,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨Z295,Z4199,Z295,Z295⟩,⟨Z1222,Z4977,Z1222,Z1222⟩,⟨(R u56 Z2033 56),Z5633,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3291 126),(R Z7058 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z460,Z4462,Z460,Z460⟩,⟨(R Z1496 u125 125),(R (R Z5128 u84 84) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2328,(R Z5789 u107 107),Z2328,Z2328⟩,⟨Z3500,(R Z7251 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z700 u80 80),Z4655,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5270 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z6753 u24 24),Z2623,Z2623⟩,⟨Z3707,(R (R Z7446 u28 28) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4010 u12 12) u106 106),(R Z7766 u28 28),Z88⟩,⟨(R u117 Z1058 117),(R (R Z4860 u12 12) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1919,(R Z5533 u107 107),Z1919,Z1919⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6931,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4259 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z5004,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R Z5672 u107 107),Z2078,Z2078⟩,⟨Z3341,(R Z7096 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z522 91),Z4510,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1563,(R (R Z5156 u84 84) u106 106),Z1563,Z1563⟩,⟨(R u126 Z2394 126),Z5852,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,(R Z7295 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R Z4738 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z5329 u90 90),Z1773,Z1773⟩,⟨(R Z2661 u113 113),(R Z6808 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3750,(R Z7516 u24 24),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7631,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4775 u12 12) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1823 44),(R Z5358 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6858,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z190 u84 84),Z4091,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R Z4904 u84 84),Z1108,Z1108⟩,⟨Z1968,Z5571,Z1968,Z1968⟩,⟨(R Z3119 u122 122),(R Z6985 u24 24),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4311 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1386 91),(R (R Z5063 u84 84) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 Z2198 44),(R Z5718 u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3413,Z7170,Z3413,Z3413⟩⟩,⟨⟨Z629,(R Z4571 u106 106),Z629,Z629⟩,⟨(R u91 Z1598 91),(R Z5207 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2450 u107 107),(R Z6337 u80 80),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3617,(R Z7346 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R Z7697 u24 24),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4816 u12 12) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,(R (R Z5382 u90 90) u107 107),Z1845,Z1845⟩,⟨(R u117 Z2864 117),(R Z6891 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z268,(R (R Z4154 u84 84) u107 107),Z268,Z268⟩,⟨(R u7 Z1149 7),Z4936,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5609 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3233 u64 64),Z7022,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4427,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R (R Z5105 u84 84) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5759 u106 106) u107 107),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3452,(R Z7217 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z663,(R Z4616 u107 107),Z663,Z663⟩,⟨(R Z1658 u80 80),Z5251,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6683,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3663,(R (R Z7412 u24 24) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3979 u12 12) u84 84),(R Z7740 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4841 u12 12),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1873,(R Z5511 u106 106),Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z6916,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4215 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u120 120),(R Z4982 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 Z2046 56),(R Z5653 u106 106),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3303 126),Z7063,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z477,(R Z4473 u106 106),Z477,Z477⟩,⟨(R u126 Z1530 126),(R Z5133 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R Z5797 u107 107),Z2336,Z2336⟩,⟨Z3506,Z7260,Z3506,Z3506⟩⟩,⟨⟨(R Z704 u80 80),Z4668,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1734,(R Z5277 u107 107),Z1734,Z1734⟩,⟨Z2635,(R Z6764 u80 80),Z2635,Z2635⟩,⟨Z3715,(R Z7456 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4020 u12 12),Z7802,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z4867 u12 12) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z5541,Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R (R Z6935 u24 24) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4266 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1312 u28 28),(R Z5019 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2082 u120 120),(R Z5679 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3355,(R Z7126 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z574,Z4526,Z574,Z574⟩,⟨(R Z1579 u27 27),(R (R Z5163 u84 84) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2404,(R Z6059 u24 24),Z2404,Z2404⟩,⟨Z3569,(R Z7299 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R Z4743 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,(R Z5333 u90 90),Z1789,Z1789⟩,⟨Z2666,Z6824,Z2666,Z2666⟩,⟨Z3756,(R Z7568 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7647 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4782 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1827 44),(R (R Z5364 u90 90) u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6866,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4113,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R (R Z4911 u84 84) u106 106),Z1119,Z1119⟩,⟨(R Z1975 u118 118),(R Z5588 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4379,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1391 91),(R Z5071 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2244 44),Z5725,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3422,(R Z7177 u24 24),Z3422,Z3422⟩⟩,⟨⟨Z638,(R Z4586 u106 106),Z638,Z638⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5227,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6411 u28 28),Z2454,Z2454⟩,⟨Z3632,(R Z7351 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7705 u24 24),(R u65 Z32 65)⟩,⟨Z940,(R Z4826 u12 12),Z940,Z940⟩,⟨Z1851,(R (R Z5389 u90 90) u107 107),Z1851,Z1851⟩,⟨Z2869,Z6895,Z2869,Z2869⟩⟩,⟨⟨Z287,(R Z4170 u84 84),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z4945 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R Z5616 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3254,Z7030,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z427 65),(R Z4434 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,(R Z5113 u84 84),Z1476,Z1476⟩,⟨(R Z2316 u46 46),(R Z5766 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3458,(R Z7239 u24 24),Z3458,Z3458⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4621,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5259 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6720 u24 24),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3672,(R (R Z7435 u24 24) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3988 u12 12) u90 90),(R Z7749 u28 28),(R u65 Z65 65)⟩,⟨Z1023,(R Z4848 u12 12),Z1023,Z1023⟩,⟨Z1899,Z5521,Z1899,Z1899⟩,⟨(R u57 Z2944 57),Z6920,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z307 7),Z4223,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u57 Z1242 57),Z4991,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2057,Z5661,Z2057,Z2057⟩,⟨Z3318,(R (R Z7071 u24 24) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4481,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R Z5141 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2345 u125 125),(R Z5810 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,Z7277,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),Z4703,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R Z5284 u107 107),Z1739,Z1739⟩,⟨Z2647,(R (R Z6782 u24 24) u80 80),Z2647,Z2647⟩,⟨Z3727,(R Z7469 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u12 12),Z7818,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,(R (R Z4874 u12 12) u107 107),Z1083,Z1083⟩,⟨(R Z1945 u46 46),(R Z5546 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3030 57),(R Z6939 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4278 u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1370 91),(R Z5027 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2095 57),Z5686,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,(R Z7130 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4551,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1583,(R Z5176 u84 84),Z1583,Z1583⟩,⟨Z2420,Z6145,Z2420,Z2420⟩,⟨Z3593,Z7314,Z3593,Z3593⟩⟩,⟨⟨Z762,(R Z4750 u12 12),Z762,Z762⟩,⟨Z1794,(R Z5341 u90 90),Z1794,Z1794⟩,⟨Z2675,(R Z6832 u24 24),Z2675,Z2675⟩,⟨Z3763,(R Z7586 u24 24),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7668,(R u65 Z20 65)⟩,⟨Z865,(R (R (R Z4789 u12 12) u90 90) u106 106),Z865,Z865⟩,⟨Z1831,(R Z5371 u90 90),Z1831,Z1831⟩,⟨(R u56 Z2830 56),Z6881,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4119,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),(R Z4919 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),Z5593,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7000 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),Z4402,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1427 91),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2250 44),Z5733,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3428,(R (R Z7191 u24 24) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z647,(R Z4595 u107 107),Z647,Z647⟩,⟨Z1637,(R Z5237 u106 106),Z1637,Z1637⟩,⟨(R u44 Z2472 44),(R Z6525 u24 24),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3641,Z7377,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R Z7716 u24 24),(R u1 Z36 1)⟩,⟨(R u91 Z954 91),(R Z4830 u12 12),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1860,(R Z5396 u90 90),Z1860,Z1860⟩,⟨(R (R u56 Z2899 56) u64 64),Z6900,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z291,(R Z4183 u84 84),Z291,Z291⟩,⟨(R u71 Z1172 71),Z4968,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z5623 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3259 u125 125),Z7048,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z436,Z4440,Z436,Z436⟩,⟨Z1485,(R (R Z5118 u84 84) u107 107),Z1485,Z1485⟩,⟨Z2321,(R Z5773 u106 106),Z2321,Z2321⟩,⟨Z3472,(R Z7243 u24 24),Z3472,Z3472⟩⟩,⟨⟨Z687,Z4643,Z687,Z687⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6737 u24 24),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3690,(R (R Z7439 u24 24) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4000 u12 12),(R Z7757 u28 28),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R Z4852 u12 12),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1905 117),Z5525,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2956 121),Z6925,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4247,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1254 57),Z5000,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2069,(R Z5665 u106 106),Z2069,Z2069⟩,⟨Z3326,(R Z7075 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4494,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1555,(R (R Z5149 u84 84) u106 106),Z1555,Z1555⟩,⟨(R u126 Z2382 126),Z5830,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,Z7290,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),Z4730,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1754 114),Z5296,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2657,(R Z6796 u28 28),Z2657,Z2657⟩,⟨Z3735,(R Z7491 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4052 u84 84),Z7830,(R Z163 u12 12)⟩,⟨(R Z1099 u24 24),(R Z4881 u12 12),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z1951,(R Z5552 u107 107),Z1951,Z1951⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6971 u24 24),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4288 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1375 91),Z5034,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7145,Z3382,Z3382⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4557 u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1588,(R Z5195 u90 90),Z1588,Z1588⟩,⟨Z2426,Z6247,Z2426,Z2426⟩,⟨Z3606,(R Z7332 u24 24),Z3606,Z3606⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4759 u12 12) u84 84) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1815 u107 107),(R Z5345 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2686,(R Z6837 u24 24),Z2686,Z2686⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42237 ok42237)
