import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929035) (lf 1071964475802632260) (lf 90117)) (node (lf 26940786647049) (lf 8412535047308448284716) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 114357061681160) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 999876089398607884) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 125351036878859) (lf 352267) (lf 352267)) (node (lf 11363716796102272647188) (lf 1008916274136809524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135254830104774) (lf 134701314867238) (lf 135254830104774) (lf 135254830104774)) (node (lf 1153061708313116862) (lf 7231871355800711905300) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 5570224147) (lf 1035951068658057312) (lf 5570224147) (lf 5570224147)) (node (lf 106115624304824) (lf 119860189937736) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114587355) (lf 693635708220506120) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 111055640854550) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 1144008871808172072) (lf 4228112411) (lf 4228112411)) (node (lf 1477220814650114056) (lf 9371927884122838220872) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9076870067985174806694) (lf 93461709930504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 7305658340891777351716) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 11068262641749675245580) (lf 7527172396562072010796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858317001) (lf 1103473178103300116) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800631) (lf 882782497342226444) (lf 8523800631) (lf 8523800631))) (node (node (lf 13758734477) (lf 14228185172) (lf 13758734477) (lf 13758734477)) (node (lf 105015642841255) (lf 1144030862041055284) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867118911640) (lf 134703462531120) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3252619) (lf 936849887495585812) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 7379472332187444281368) (lf 14295408787) (lf 14295408787)) (node (lf 14161600707) (lf 136353669906516) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 91262015422472) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 936857579513495574) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 8412724216084984234060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973564586) (lf 108863999754248) (lf 15973564586) (lf 15973564586)) (node (lf 3490145) (lf 7674728330355460833316) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 105562176487464) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 9150566939844758159404) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 16443179030) (lf 5704933443) (lf 5704933443)) (node (lf 25233924212) (lf 882806691430170636) (lf 25233924212) (lf 25233924212))) (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (node (lf 1116998273120780440) (lf 123157516910646) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810525) (lf 1071961173174108222) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8191291198819703324692) (lf 3195149) (lf 3195149))) (node (node (lf 1261025489527685140) (lf 125354526933016) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 97926681115943860034904068) (lf 139654620758136) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 936833390257324040) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 891802890870751264) (lf 3522871) (lf 3522871))) (node (node (lf 55528894341157) (lf 954875276826345512) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 9371972926716181774420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 936857579513495560) (lf 1958063) (lf 1958063)) (node (lf 3342703) (lf 7305766428382346068006) (lf 3342703) (lf 3342703)))) (node (node (node (lf 319495) (lf 954857688331354156) (lf 319495) (lf 319495)) (node (lf 35737416605737) (lf 15033172020) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308434414017740820) (lf 134703328296992) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753864720572) (lf 891794094777614356) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 5435957261) (lf 1144024265575612488) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117039) (lf 9371900852629469298742) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810637) (lf 666609712007053320) (lf 1810637) (lf 1810637)) (node (lf 3277079) (lf 101166075904022) (lf 3277079) (lf 3277079))) (node (node (lf 12684845197) (lf 9371864807339775852568) (lf 12684845197) (lf 12684845197)) (node (lf 8412670172895966150788) (lf 8265123235300205346880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65427854647335) (lf 765702099425329160) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 114361557975072) (lf 3342663) (lf 3342663))) (node (node (lf 30239724199971) (lf 1144050653250650152) (lf 30239724199971) (lf 30239724199971)) (node (lf 990906280989769868) (lf 81372115009544) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899)) (node (lf 3375485) (lf 130854232637488) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548871) (lf 83571943735320) (lf 1071965575314260038) (lf 548871)) (node (lf 10994466657705893576714) (lf 116559775957036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 134706147213320) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 6272586616372495335436) (lf 991349) (lf 991349))) (node (node (lf 1400971) (lf 12214919222) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 954875276826345524) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745049) (lf 1103489671985922086) (lf 1745049) (lf 1745049)) (node (lf 17249067233) (lf 8781397857995132813332) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013756563) (lf 1144039658134208523) (lf 12013756563) (lf 12013756563)) (node (lf 140750441906360) (lf 136352864600136) (lf 140750441906360) (lf 140750441906360)) (node (lf 17114587343) (lf 81367081844744) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 104465953177622) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 112155286732840) (lf 12819095707) (lf 12819095707)) (node (lf 13490512069) (lf 9371972920119112007752) (lf 13490512069) (lf 13490512069)) (node (lf 2040039) (lf 909820588183601160) (lf 2040039) (lf 2040039)) (node (lf 3490133) (lf 7010528450110397169700) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 1026904284635267083) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 9150485875051465343020) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 1103489670777962516) (lf 15101206735) (lf 15101206735)) (node (lf 2040055) (lf 6125057699778824273932) (lf 2040055) (lf 2040055))) (node (node (lf 385041) (lf 14630469643) (lf 385041) (lf 385041)) (node (lf 1107989974287311026) (lf 1144034160575987764) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 104576584825608357357961242) (lf 134704133701680) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 7674701299961603538964) (lf 3326211) (lf 3326211))) (node (node (lf 954846693886673028) (lf 10200973336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8338874188302428700867) (lf 126458467762266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 107756703105032) (lf 15101305041) (lf 15101305041)) (node (lf 3522861) (lf 882790193923620890) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 15033172008) (lf 15235063971) (lf 15235063971)) (node (lf 14698520779) (lf 9371972922318135263308) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 130854232637448) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 101166210220070) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 119855827861544) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 9371954890327439704108) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 134704133701654) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 7305766414088694906892) (lf 1040507) (lf 1040507))) (node (node (lf 1695883) (lf 918839886160166976) (lf 1695883) (lf 1695883)) (node (lf 1548461) (lf 139650191573046) (lf 1548461) (lf 1548461)) (node (lf 6510321749) (lf 1103496271069052996) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 936833390257324054) (lf 3211535) (lf 3211535))) (node (node (lf 12349284500) (lf 8265006119719660945432) (lf 12349284500) (lf 12349284500)) (node (lf 125908377182403) (lf 8412616123096857378880) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382426180) (lf 91262015504392) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3350935) (lf 882796790993436704) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 981901273039798312) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114897932) (lf 9150593986731289870426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 1071967769371164680) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 8191237165519779430438) (lf 3424627) (lf 3424627)))) (node (node (node (lf 22541666164741) (lf 1026915282100977708) (lf 22541666164741) (lf 22541666164741)) (node (lf 11215908654132681342992) (lf 17046683700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916693) (lf 134706147213344) (lf 14295916693) (lf 14295916693)) (node (lf 14093884496544902529086) (lf 8191048004439824875540) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288604689) (lf 981896874993221643) (lf 3288604689) (lf 3288604689)) (node (lf 864796144030826654) (lf 9371981917422762115126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701903) (lf 738667307118723080) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424537) (lf 999889283538255894) (lf 3424537) (lf 3424537))) (node (node (lf 103364428988556) (lf 9371972893730832941080) (lf 103364428988556) (lf 103364428988556)) (node (lf 56630151028807) (lf 9150593972437638709312) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400238163494748198) (lf 909817289648668680) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 891820483057057824) (lf 3195211) (lf 3195211))) (node (node (lf 88858040197222780681601030) (lf 900814488306352172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 16441933832) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 999906875724562480) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 1071971072872398928) (lf 286739)) (node (lf 11745452195) (lf 126455380754476) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 1103489670241091596) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 7305604284502109274124) (lf 2040053) (lf 2040053))) (node (node (lf 9887797105876965343236) (lf 954863185621057590) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578646) (lf 1035940071326974004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040009) (lf 1103503965637296166) (lf 2040009) (lf 2040009)) (node (lf 2105569) (lf 101165002260500) (lf 2105569) (lf 2105569))) (node (node (lf 46732801122323) (lf 10200875032) (lf 46732801122323) (lf 46732801122323)) (node (lf 5033746499) (lf 123158993305676) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 891794094777597960) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309863) (lf 122058139484182) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293657) (lf 125351036878888) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646791) (lf 8412670172889455689804) (lf 1646791) (lf 1646791)) (node (lf 2040009) (lf 107756703318024) (lf 2040009) (lf 2040009)) (node (lf 3440987) (lf 891802890870849572) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 1143997876691730443) (lf 1597587) (lf 1597587)) (node (lf 103365704237220) (lf 9150503889449974857772) (lf 103365704237220) (lf 103365704237220)) (node (lf 123709085556881) (lf 1103512760522489876) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783927) (lf 7231871351402665394188) (lf 17114783927) (lf 17114783927))) (node (node (lf 647179) (lf 15301640203) (lf 647179) (lf 647179)) (node (lf 106115288719513) (lf 1117018059967332404) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066955) (lf 134702926594110) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 8191237155624174780436) (lf 3383707) (lf 3383707))) (node (node (lf 10256524826167014998022) (lf 8043600154838469885976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042021443) (lf 126458870415456) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 122052099096584) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 101165404913690) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 918839882200645672) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 8412697198885266473044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291503) (lf 999903577189629960) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539301) (lf 855785095410728998) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 136348502523944) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 918834384642424884) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 134700509560858) (lf 1728659) (lf 1728659)) (node (lf 893021) (lf 8191264172823892541452) (lf 893021) (lf 893021))) (node (node (lf 1433759) (lf 918844284206678088) (lf 1433759) (lf 1433759)) (node (lf 69823350956079) (lf 8412616117599299239990) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853205) (lf 1103492972668338246) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 12348293142) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 7822320290746845429784) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377247941) (lf 8265060184905422045248) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382180388) (lf 104457765650440) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522881) (lf 891806189405683744) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 1008926169741606952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 9371972933313251541088) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105583) (lf 5682263784414951669772) (lf 2105583) (lf 2105583)) (node (lf 3408249) (lf 8191291208715307974694) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926082057) (lf 1105972) (lf 40134926082057) (lf 40134926082057)) (node (lf 3557187619) (lf 981890277923356724) (lf 3557187619) (lf 3557187619)) (node (lf 9003002017000365523092) (lf 134702523777060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358887615) (lf 936830091722489876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 13959831692) (lf 1026937272333533268) (lf 13959831692) (lf 13959831692)) (node (lf 9371810785588483047582) (lf 119859653066816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913288357382577569822) (lf 101164465094664) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 891803990382395414) (lf 3244315) (lf 3244315))) (node (node (lf 990895282450497676) (lf 864785690750451752) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12027736546106338197510) (lf 8265060189303468556360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007335) (lf 101166210138120) (lf 15504007335) (lf 15504007335)) (node (lf 3342667) (lf 1071964470836232224) (lf 3342667) (lf 3342667))) (node (node (lf 819750800901554310) (lf 1008900880973856812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 16442064904) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 738667307118805004) (lf 2023669) (lf 2023669)) (node (lf 3383707) (lf 891817192172601406) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 900803497418096664) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 1103503963892465676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 8781343810401557757964) (lf 8523817079) (lf 8523817079))) (node (node (lf 13758505101) (lf 13422878792) (lf 13758505101) (lf 13758505101)) (node (lf 101717107957927) (lf 1008922871206674484) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950549) (lf 1103512761998884906) (lf 16711950549) (lf 16711950549)) (node (lf 3187075) (lf 855785094202769428) (lf 3187075) (lf 3187075))) (node (node (lf 10182981044251920580612) (lf 1116976278524985368) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624713411) (lf 119860995244116) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348640) (lf 1071938082556772360) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457321) (lf 891820483057057814) (lf 3457321) (lf 3457321))) (node (node (lf 87046201075363972919787536) (lf 981884780365135912) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1712329) (lf 8412697194487219961932) (lf 1712329) (lf 1712329)) (node (lf 16040681643) (lf 122052099309576) (lf 16040681643) (lf 16040681643)) (node (lf 3342687) (lf 891813892295540772) (lf 3342687) (lf 3342687)))) (node (node (node (lf 872488965) (lf 100059182333963) (lf 872488965) (lf 872488965)) (node (lf 103365704188044) (lf 8412670155297269645356) (lf 103365704188044) (lf 103365704188044)) (node (lf 15101206673) (lf 134701314785302) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 16643981319) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105565532897432) (lf 109963377180726) (lf 105565532897432) (lf 105565532897432)) (node (lf 999920078253867210) (lf 134706147819630) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 8191246162823429537812) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042086981) (lf 136354743648356) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 101165404733448) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 747687700647411744) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275619) (lf 954873077803057192) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 8412724220483030745172) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 936856480001851400) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3162479) (lf 936849888703545382) (lf 3162479) (lf 3162479)))) (node (node (node (lf 882795696851353733) (lf 11543085067) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16040452263) (lf 13422362676) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 134701314785312) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105533) (lf 747678904554274836) (lf 2105533) (lf 2105533))) (node (node (lf 1187857) (lf 1008916276754251848) (lf 1187857) (lf 1187857)) (node (lf 11732696719070564040734) (lf 9371864823832450269238) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305037) (lf 1103496271471706186) (lf 15101305037) (lf 15101305037)) (node (lf 3293461) (lf 114354578259990) (lf 3293461) (lf 3293461))) (node (node (lf 981871590588432522) (lf 9150485864056349065240) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 114354578259976) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 114354578391072) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 1117015860944044072) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 134703328747588) (lf 114912724033677) (lf 114912724033677)) (node (lf 17181819088) (lf 6272559594774731063308) (lf 17181819088) (lf 17181819088)) (node (lf 3506553) (lf 107764488110128) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605869320014209030) (lf 109955995041803) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100067571941522) (lf 1116998268757737524) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023647) (lf 1103490771363348516) (lf 2023647) (lf 2023647)) (node (lf 140203773386943) (lf 7305649324896429572116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3422724115) (lf 1026940568519524363) (lf 3422724115) (lf 3422724115)) (node (lf 175926223028272) (lf 136352327729216) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 936825693675814920) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 882798990016725014) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 981879282806915112) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 9150539933640156676168) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 909818389160312840) (lf 15503777959) (lf 15503777959)) (node (lf 3178833) (lf 1071965570347876384) (lf 3178833) (lf 3178833))) (node (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 134702925594632) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 882782497342144524) (lf 2023651) (lf 2023651)) (node (lf 83571943604235) (lf 891820490707484740) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 155653) (lf 119855827861515) (lf 909835988728627270) (lf 155653)) (node (lf 1333091880732508196) (lf 105564659515436) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040730831) (lf 134704133701640) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 1071933684510277644) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 136348502523956) (lf 614411) (lf 614411)) (node (lf 1387172460461588500) (lf 1035937872303685684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843413) (lf 91267719888934) (lf 1843413) (lf 1843413)) (node (lf 1148553160883421374) (lf 7305658332095684329492) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151800) (lf 123158724870216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967070879) (lf 81366008102920) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 114354578391062) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 100059182432296) (lf 4228112407) (lf 4228112407)) (node (lf 1477224663142154248) (lf 8412724213885960978504) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1892581) (lf 101166478606344) (lf 1892581) (lf 1892581)) (node (lf 3391829) (lf 7674593222366639472676) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 1008889885857349643) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292772) (lf 7822320301741961707564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 134700106907668) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 891789696731185164) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046280383705464964) (lf 14227767307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505322663) (lf 1008926169741606964) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 108859906113584) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 999900282278887444) (lf 3260675) (lf 3260675))) (node (node (lf 10268876933) (lf 8043555118842196099096) (lf 10268876933) (lf 10268876933)) (node (lf 15235342531) (lf 139652204838996) (lf 15235342531) (lf 15235342531)) (node (lf 15101321425) (lf 93461307113480) (lf 15101321425) (lf 15101321425)) (node (lf 3326251) (lf 999907975236206614) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 13690830888) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 9150593979034708475980) (lf 120410416455883) (lf 120410416455883)) (node (lf 15168258218) (lf 111063023042568) (lf 15168258218) (lf 15168258218)) (node (lf 3514795) (lf 7674737337554715590692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 109960223064104) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 8412724198492798189612) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 134703328296982) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 891813890684928012) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 17046683659) (lf 1695889) (lf 1695889)) (node (lf 136352328261784) (lf 125356540198966) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321755) (lf 1103490773510832196) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 8781587009179482718228) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527685128) (lf 126454038577176) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 125907571876035) (lf 7527172407557188288576) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 999883785980035080) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 936838887815544864) (lf 3162431) (lf 3162431))) (node (node (lf 55528894275589) (lf 1026932871938015272) (lf 55528894275589) (lf 55528894275589)) (node (lf 100344827939109294114947140) (lf 9371981933915436531796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 999907975236206600) (lf 17114718439) (lf 17114718439)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 981879286095626284) (lf 581639) (lf 581639)) (node (lf 35737416605713) (lf 15301640244) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726246480931749908) (lf 134703462531104) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089087) (lf 936830091722407956) (lf 2089087) (lf 2089087))) (node (node (lf 2214731785) (lf 1144024264971190283) (lf 2214731785) (lf 2214731785)) (node (lf 140200686117023) (lf 9150566945342316298294) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 76967290437640) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 882795691481792534) (lf 3293463) (lf 3293463))) (node (node (lf 14832328845) (lf 8043735262827291246616) (lf 14832328845) (lf 14832328845)) (node (lf 8412670172896167501956) (lf 9150566950839874437184) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219142) (lf 90163174998024) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457353) (lf 122058139484192) (lf 3457353) (lf 3457353))) (node (node (lf 56628003266595) (lf 819749693805723692) (lf 56628003266595) (lf 56628003266595)) (node (lf 990904631520952460) (lf 16441851912) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007715) (lf 7305577262904345001996) (lf 1007715) (lf 1007715)) (node (lf 3391869) (lf 891820483057057840) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155659) (lf 83571943833624) (lf 936859785516154954) (lf 155659)) (node (lf 1342097980609806346) (lf 119858310889516) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14966972615) (lf 1103463281961631756) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 828747003226963980) (lf 958565) (lf 958565))) (node (node (lf 1663115) (lf 12214255627) (lf 1663115) (lf 1663115)) (node (lf 65424633159703) (lf 981896874993221684) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843401) (lf 1103490771497566246) (lf 1843401) (lf 1843401)) (node (lf 17249067201) (lf 828755799856988180) (lf 17249067201) (lf 17249067201))) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 139651399532616) (lf 1597507) (lf 1597507)) (node (lf 17114587295) (lf 101165002031112) (lf 17114587295) (lf 17114587295)) (node (lf 3211559) (lf 107764488110102) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 116553870114856) (lf 14966579355) (lf 14966579355)) (node (lf 13490512069) (lf 9372062992111659581512) (lf 13490512069) (lf 13490512069)) (node (lf 1892553) (lf 936842186350477320) (lf 1892553) (lf 1892553)) (node (lf 3539285) (lf 101166076002340) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 1035911486239457304) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 9371846803936382615596) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432137) (lf 936830094205911060) (lf 14027432137) (lf 14027432137)) (node (lf 16712130743) (lf 738667307924226060) (lf 16712130743) (lf 16712130743))) (node (node (lf 647185) (lf 14630871130) (lf 647185) (lf 647185)) (node (lf 1107986675685277862) (lf 1026943867054456884) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357895706) (lf 134705073340464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251))) (node (node (lf 30238247673875) (lf 900803493190074392) (lf 30238247673875) (lf 30238247673875)) (node (lf 1613893) (lf 136354072559706) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 108856348950536) (lf 17248821457) (lf 17248821457)) (node (lf 3178801) (lf 891797393312579610) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 15301640232) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 9371981929517390020684) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 882809985133166600) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 882796790993518630) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 123154362794024) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 134705073340438) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 7453340366678639755276) (lf 1007707) (lf 1007707))) (node (node (lf 1302663) (lf 1026926274868150283) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 936856482887630916) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 90162369658902) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 8412580072309605793816) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 9150485886046581620800) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134604257418382426148) (lf 93461307195400) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375425) (lf 891803990382395424) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565637) (lf 1026937269984591912) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 9371954915616207143002) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 999913472794427400) (lf 17114718439) (lf 17114718439)) (node (lf 3162487) (lf 8781532975879558823974) (lf 3162487) (lf 3162487)))) (node (node (node (lf 40133852209157) (lf 1026915279751708683) (lf 40133852209157) (lf 40133852209157)) (node (lf 11215908654132681310224) (lf 900825483422728244) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832804037) (lf 1103473179177041956) (lf 14832804037) (lf 14832804037)) (node (lf 14093884496544902398014) (lf 101165002129428) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5436088337) (lf 1026932874287022156) (lf 5436088337) (lf 5436088337)) (node (lf 1144019871287656622) (lf 109964048269376) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701855) (lf 747674506507681800) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 91262686642198) (lf 3490073) (lf 3490073))) (node (node (lf 120956615032972) (lf 94561490010152) (lf 120956615032972) (lf 120956615032972)) (node (lf 12027628456416746422278) (lf 9371981922920320254016) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13208400242012120989734) (lf 936838887815544840) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244363) (lf 909834881834975264) (lf 3244363) (lf 3244363))) (node (node (lf 88859811084653856798556166) (lf 918828887084269612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 8254652424) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059)) (node (lf 3506557) (lf 1071964470836232240) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548883) (lf 10200743947) (lf 7674737355146901635140) (lf 548883)) (node (lf 783720904639398026) (lf 136350985551916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412361) (lf 1103490769752735756) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 7453178237092054122508) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017446539126980612) (lf 1035927978913873974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512780695877238806) (lf 1117004865827602484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1646745) (lf 1103512761730449446) (lf 1646745) (lf 1646745)) (node (lf 2105537) (lf 882786895388868628) (lf 2105537) (lf 2105537))) (node (node (lf 46732801155093) (lf 900803493189976088) (lf 46732801155093) (lf 46732801155093)) (node (lf 5570617411) (lf 125358016593996) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 909808493555515400) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 891817184522125334) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293649) (lf 136347495333928) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027399365) (lf 9150539935839179931724) (lf 14027399365) (lf 14027399365)) (node (lf 136354878750920) (lf 108856349163528) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490139) (lf 936838887815643172) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 9060122664) (lf 1597603) (lf 1597603)) (node (lf 95119165653132) (lf 9371864818334892130348) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027432081) (lf 16441933846) (lf 14027432081) (lf 14027432081)) (node (lf 2023655) (lf 7305658327697637818380) (lf 2023655) (lf 2023655))) (node (node (lf 385055) (lf 15301959780) (lf 385055) (lf 385055)) (node (lf 136902151184567) (lf 1144039658134208564) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 134703329247300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 8781532965983954173972) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856673923078) (lf 8412535036313332006936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 46734412161093) (lf 136354475212896) (lf 46734412161093) (lf 46734412161093)) (node (lf 13060754226330580041762) (lf 130849265860616) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3375413) (lf 891813891624452122) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 1026926274868150312) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 8486484175180238897236) (lf 1679437) (lf 1679437)) (node (lf 1648386740300070958) (lf 1071961172301299720) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3359079) (lf 882806693175001126) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 139647037456424) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 954863182198259764) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 1103489671180615706) (lf 14698569923) (lf 14698569923)) (node (lf 1711434936395595868) (lf 8781559983183671934988) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695903) (lf 954873077803057159) (lf 1695903) (lf 1695903)) (node (lf 69823350956063) (lf 9150485880549023481910) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853197) (lf 1103496271203270726) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 104457765650454) (lf 3178773) (lf 3178773))) (node (node (lf 14698143899) (lf 8043681219631762702360) (lf 14698143899) (lf 14698143899)) (node (lf 117111747289221) (lf 9150503900445091135552) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 107756703186952) (lf 15369789637) (lf 15369789637)) (node (lf 3547567) (lf 12348424224) (lf 3547567) (lf 3547567))) (node (node (lf 125355399856260) (lf 1117012562409111592) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 9150621011627589025888) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958097) (lf 666609712812425228) (lf 1958097) (lf 1958097)) (node (lf 3424633) (lf 101166478655530) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79790579942186610048679940) (lf 425995) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3557187603) (lf 1008911876090232884) (lf 3557187603) (lf 3557187603)) (node (lf 1827027) (lf 101166076616740) (lf 1827027) (lf 1827027)) (node (lf 141304358756543) (lf 999880487445200916) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1204243) (lf 1026937269984591883) (lf 1204243) (lf 1204243)) (node (lf 1144019320927797406) (lf 123158187999296) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321435) (lf 882782497342062600) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 936839987327189014) (lf 3277083) (lf 3277083))) (node (node (lf 120958896734348) (lf 900814488306286632) (lf 120958896734348) (lf 120958896734348)) (node (lf 8486430125394151096454) (lf 9150503904843137646664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 855775192826560520) (lf 16040911047) (lf 16040911047)) (node (lf 3391821) (lf 909835981346619424) (lf 3391821) (lf 3391821))) (node (node (lf 1035923583015338118) (lf 1026915279751774252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 12348989448) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 747674506507763724) (lf 2007267) (lf 2007267)) (node (lf 3408255) (lf 936853188446388286) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 918817895927611416) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 8043645201829859950636) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 134700106694676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 738667307118886924) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 13422362635) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091751) (lf 1026937269984591924) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239449) (lf 16443179056) (lf 15101239449) (lf 15101239449)) (node (lf 3195139) (lf 882806691967041556) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840614172431630340) (lf 774702702281457688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14161584323) (lf 123159530176596) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 84664140349448) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522857) (lf 936856480001851414) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 1008906378532012072) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8486484170782192386124) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 130849266073608) (lf 15235375275) (lf 15235375275)) (node (lf 3375457) (lf 936849888569327652) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 1105960) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 93466743095318) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307161204) (lf 882782497342357516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187979) (lf 16644104312) (lf 1187979) (lf 1187979)) (node (lf 136352328261814) (lf 112162400469046) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 1103490773108179006) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 8781541973183208931348) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021381) (lf 139653278580836) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892579) (lf 882790193923571720) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 90163174998048) (lf 3522869) (lf 3522869))) (node (node (lf 29140078370853) (lf 1026930672914726952) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958119) (lf 999906875724562440) (lf 1958119) (lf 1958119)) (node (lf 3244399) (lf 999900283486847014) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1105927) (lf 11543863340) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 13690830900) (lf 16040583343) (lf 16040583343)) (node (lf 51132995510293) (lf 134701583253536) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007261) (lf 81367081861140) (lf 2007261) (lf 2007261))) (node (node (lf 1140957193) (lf 1026930675263766600) (lf 1140957193) (lf 1140957193)) (node (lf 106115691372719) (lf 8043735279319965663286) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843421) (lf 1103503968053215306) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 122052099178518) (lf 3162391) (lf 3162391))) (node (node (lf 10403094669) (lf 9371846792941266337816) (lf 10403094669) (lf 10403094669)) (node (lf 7822338331541218279556) (lf 8486457142587358347328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 122052099178504) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 104465953177632) (lf 3227975) (lf 3227975))) (node (node (lf 30239724216359) (lf 1144037459110920232) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510062301325) (lf 134699569741832) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007735) (lf 666609713886167052) (lf 1007735) (lf 1007735)) (node (lf 3539321) (lf 108863999754288) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 112155286732811) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 918844280247222324) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 1103492970386636836) (lf 2023623) (lf 2023623)) (node (lf 1153061708850118878) (lf 7674584206371291693076) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 5570207763) (lf 1035947770123173978) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028256) (lf 139650862661696) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114603743) (lf 999876089398525960) (lf 17114603743) (lf 17114603743)) (node (lf 3244321) (lf 12348424214) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 1008900880973791272) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 9371900862525073948744) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 936839987327189000) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 936859778536783904) (lf 3211601) (lf 3211601))) (node (node (lf 26940786663461) (lf 7379517379178834346028) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 134703328296968) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 891789696731103244) (lf 2023635) (lf 2023635)) (node (lf 9060024331) (lf 909834889216999492) (lf 9060024331) (lf 9060024331)))))) (node (node (node (node (node (lf 286725) (lf 123154362793995) (lf 936857586492899398) (lf 286725)) (node (lf 1333091880732491784) (lf 109962706092076) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893198023) (lf 114357464334344) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 693631310576697356) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1155211) (lf 139647037456436) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 1117002666804314164) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 134702523793446) (lf 1745097) (lf 1745097)) (node (lf 17249067257) (lf 7674593213570546450452) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013707411) (lf 1144037459715145824) (lf 12013707411) (lf 12013707411)) (node (lf 140750441922748) (lf 125357748158536) (lf 140750441922748) (lf 140750441922748)) (node (lf 140202699612367) (lf 738671705165299720) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 122052099309590) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 426024) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142137864) (lf 9150593976835685220424) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16711999717) (lf 882798990016725000) (lf 16711999717) (lf 16711999717)) (node (lf 3424597) (lf 765702099828031524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 1026904284635267079) (lf 1335431) (lf 1335431)) (node (lf 11068532857727317475340) (lf 8043681230626878980140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448525) (lf 134702523645972) (lf 14027448525) (lf 14027448525)) (node (lf 13798732086666477748278) (lf 909804095509102604) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 139275) (lf 14228217940) (lf 139275) (lf 139275)) (node (lf 855785096552530086) (lf 1026940568519524404) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232909840411) (lf 134703730999344) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 1071957876316946452) (lf 3285391) (lf 3285391))) (node (node (lf 14295441557) (lf 8412490000317058220056) (lf 14295441557) (lf 14295441557)) (node (lf 14161633475) (lf 123159932829786) (lf 14161633475) (lf 14161633475)) (node (lf 17248821471) (lf 3221405704) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 936859778536783894) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 14227767336) (lf 11476967587) (lf 11476967587)) (node (lf 13893214411) (lf 9371954907919625748556) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 114361557975048) (lf 130857051963562) (lf 130857051963562)) (node (lf 3162467) (lf 8191291207615796346916) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630618117) (lf 112159246352424) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8486511174787770613804) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 134703462531094) (lf 1745107) (lf 1745107)) (node (lf 2105593) (lf 936849886958714892) (lf 2105593) (lf 2105593))) (node (node (lf 1302667) (lf 17046790270) (lf 1302667) (lf 1302667)) (node (lf 12953559213) (lf 126456051843126) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 1103492972534120516) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 882790193923571734) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527668744) (lf 136349643374616) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 117111747289283) (lf 7822320312737077985344) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162520133) (lf 1071941381091704840) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244351) (lf 91262686642208) (lf 3244351) (lf 3244351))) (node (node (lf 88255274378863047984037892) (lf 1117004865827602472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947084) (lf 9372062998708729348180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 1071965570347876360) (lf 16040911023) (lf 16040911023)) (node (lf 3359091) (lf 7453367402570055188518) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 1008900883591462956) (lf 1368199) (lf 1368199)) (node (lf 91880723694654925561987088) (lf 15435874356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308438262509764628) (lf 134704133701664) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 69826438225983) (lf 999880487445118996) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473609) (lf 954875280248963148) (lf 3288473609) (lf 3288473609)) (node (lf 140200551833775) (lf 9150593966940080570422) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690034767) (lf 693631310173929480) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 891802890870751254) (lf 3326231) (lf 3326231))) (node (node (lf 12684796045) (lf 8412670144302153367576) (lf 12684796045) (lf 12684796045)) (node (lf 1630279) (lf 9371927879724791709760) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 101166075904008) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490121) (lf 130854232637472) (lf 3490121) (lf 3490121))) (node (node (lf 56628540137507) (lf 11543150636) (lf 56628540137507) (lf 56628540137507)) (node (lf 990906280989720716) (lf 134700509380616) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007699) (lf 7453151215494289850380) (lf 1007699) (lf 1007699)) (node (lf 3416479) (lf 909834881834975280) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 819738704125280280) (lf 999910180299456586) (lf 286731)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 1103473177566429196) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 7010456379322219577356) (lf 958549) (lf 958549))) (node (node (lf 1155085) (lf 12214951990) (lf 1155085) (lf 1155085)) (node (lf 11437260579116744491030) (lf 1008918473160097844) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2040033) (lf 1103492970520854566) (lf 2040033) (lf 2040033)) (node (lf 2105593) (lf 7231889370199221420052) (lf 2105593) (lf 2105593))) (node (node (lf 945853788618653843) (lf 774702701744554008) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4765294659) (lf 116561923440716) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161129118) (lf 855765297221763080) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227943) (lf 108863999754262) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 119852807651368) (lf 14966841503) (lf 14966841503)) (node (lf 14027399367) (lf 8043735291414593568844) (lf 14027399367) (lf 14027399367)) (node (lf 2040037) (lf 12348424200) (lf 2040037) (lf 2040037)) (node (lf 3359067) (lf 855774093315014692) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 1116976279532273688) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 7822338316140471222316) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724066449) (lf 1103496267847827476) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783975) (lf 747674507178983436) (lf 17114783975) (lf 17114783975))) (node (node (lf 253963) (lf 15033491552) (lf 253963) (lf 253963)) (node (lf 1107989974287311014) (lf 1117015860944044084) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 104576584816600607743361050) (lf 134706147213360) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 1026904284635496472) (lf 30238650343447) (lf 30238650343447)) (node (lf 46734143692867) (lf 139652607492186) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214564942032) (lf 111055640641544) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 828752501724708890) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 16643981352) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 9372062994310682837068) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 909831583300042760) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 891803990382477350) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 125353386082344) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 9371972904725949218860) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 134706147213334) (lf 1794259) (lf 1794259)) (node (lf 1007725) (lf 7453376395475658784780) (lf 1007725) (lf 1007725))) (node (node (lf 1433735) (lf 1144019866924613643) (lf 1433735) (lf 1433735)) (node (lf 35738356211759) (lf 8412580088802280210486) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 1103503967650562116) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 91262015504406) (lf 3260687) (lf 3260687))) (node (node (lf 1270031589404983306) (lf 9150449835259330035736) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125907840344261) (lf 7822338327135587500096) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134604253569890156580) (lf 3221487624) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408193) (lf 936839987327189024) (lf 3408193) (lf 3408193))) (node (node (lf 94569074278532) (lf 1117009263874179112) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301387) (lf 9150621008329054142554) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718415) (lf 1071978764487606280) (lf 17114718415) (lf 17114718415)) (node (lf 3252619) (lf 7674737338654227218470) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134925950981) (lf 1116987274648551468) (lf 40134925950981) (lf 40134925950981)) (node (lf 1466419) (lf 918839882200645684) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 1103475378200330276) (lf 14832803989) (lf 14832803989)) (node (lf 14093884496544365527102) (lf 882786895388737556) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5436219409) (lf 1144026463994478603) (lf 5436219409) (lf 5436219409)) (node (lf 1144019871287656606) (lf 112163071557696) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12913153249393756454942) (lf 765688905285599240) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 101166210138134) (lf 3162395) (lf 3162395))) (node (node (lf 120958896783508) (lf 819749693805658152) (lf 120958896783508) (lf 120958896783508)) (node (lf 98531217785703672605851654) (lf 9372062987713613070400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911075) (lf 999889283538255880) (lf 16040911075) (lf 16040911075)) (node (lf 3260747) (lf 936856480001851424) (lf 3260747) (lf 3260747))) (node (node (lf 88859811120685952419553286) (lf 954857684640104492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 134701180551176) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 693631310174011404) (lf 679987) (lf 679987)) (node (lf 3539325) (lf 936857579513495600) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548899) (lf 10201686040) (lf 8191246189211708604484) (lf 548899)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1103492968776024076) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 7674539165976971395084) (lf 2007253) (lf 2007253))) (node (node (lf 9887797121270329483274) (lf 12886007872) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11437512784544503480342) (lf 1144026463994478644) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2039961) (lf 134701583302698) (lf 2039961) (lf 2039961)) (node (lf 17248821441) (lf 891794094777827348) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801122309) (lf 918817891967893528) (lf 46732801122309) (lf 46732801122309)) (node (lf 6644359235) (lf 136353133035596) (lf 6644359235) (lf 6644359235)) (node (lf 53332555735073) (lf 936830091722391560) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408169) (lf 936853181466918934) (lf 3408169) (lf 3408169))) (node (node (lf 10625612834976808763408) (lf 139646432870440) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14027399365) (lf 9371900864724097204300) (lf 14027399365) (lf 14027399365)) (node (lf 16040878283) (lf 111055640854536) (lf 16040878283) (lf 16040878283)) (node (lf 3162463) (lf 855785095276511268) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7158066364012550996100) (lf 3489988619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365704237196) (lf 8043735273822407524396) (lf 103365704237196) (lf 103365704237196)) (node (lf 15101206729) (lf 134701180551190) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 7453232280287582666764) (lf 16577781943) (lf 16577781943))) (node (node (lf 647199) (lf 15435874315) (lf 647199) (lf 647199)) (node (lf 136901614297241) (lf 1144040757645852724) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 134703463465030) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7453376399873705295892) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 105563317338136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55530505183301) (lf 139653010145376) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 84664543035400) (lf 1876195) (lf 1876195)) (node (lf 3391797) (lf 936849887898239002) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 1116998268757737512) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 9150566961834990714964) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493358686254) (lf 891820483057057800) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 94567060111404) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 1026920777309929524) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1103492969715548186) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 81366008119316) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 954873081225707592) (lf 1695919) (lf 1695919)) (node (lf 11732417495893667069982) (lf 7822338321638029361206) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810651) (lf 1103503967784779846) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 107756703186966) (lf 3195157) (lf 3195157))) (node (node (lf 14698111123) (lf 8265042148516679974936) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311429) (lf 9371864829330008408128) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 108856349032456) (lf 15369789605) (lf 15369789605)) (node (lf 3195205) (lf 107756703318048) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 1144034160575987752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 9371981940512506298464) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248936145) (lf 6051198665889813790732) (lf 17248936145) (lf 17248936145)) (node (lf 3449251) (lf 855785095679164458) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 1138740) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388643) (lf 1026926274868150324) (lf 12282388643) (lf 12282388643)) (node (lf 1728711) (lf 1103486373316771876) (lf 1728711) (lf 1728711)) (node (lf 140204310388959) (lf 738671705970737172) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1543675923) (lf 1035944471588290644) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 125357211287616) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 891789696731021320) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 999890383049900054) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 918828887084204072) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 8043735289215570313288) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 882796790993436680) (lf 16040911015) (lf 16040911015)) (node (lf 3457357) (lf 936857579513495584) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981061849222) (lf 1116987273641361452) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 16443179016) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 76969035350028) (lf 2007251) (lf 2007251)) (node (lf 3441023) (lf 999903583229689918) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 954846692946640920) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 8265006130714777223212) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 134700106776596) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 747674506507845644) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988677) (lf 13690830855) (lf 11610988677) (lf 11610988677)) (node (lf 135802505339063) (lf 1035944469373550644) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295834777) (lf 134702925594672) (lf 14295834777) (lf 14295834777)) (node (lf 3219847) (lf 891813891221798932) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645284720644) (lf 94568200896536) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 15235326147) (lf 125358553464916) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401323032608) (lf 2147663880) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162411) (lf 999906875724562454) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 1026920777309929512) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973761226) (lf 104465953177608) (lf 15973761226) (lf 15973761226)) (node (lf 3408225) (lf 999900283352629284) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 327691) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 8265123224305089069100) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 16442064918) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 891789696731316236) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187975) (lf 16643981323) (lf 1187975) (lf 1187975)) (node (lf 1116998273120780440) (lf 116560447045686) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 999920078253801626) (lf 909831586588475454) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 7674755343157132083220) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768329) (lf 119856968712216) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926090784102505085681668) (lf 136354877866086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 891797393312530440) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 101166075904032) (lf 3359031) (lf 3359031))) (node (node (lf 55528357437477) (lf 1117002666804314152) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140421) (lf 9371954912317672259668) (lf 51132727140421) (lf 51132727140421)) (node (lf 2089199) (lf 1071964470836232200) (lf 2089199) (lf 2089199)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 900814492534374444) (lf 73735) (lf 73735)) (node (lf 35737416622125) (lf 14227767348) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 16442064928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007229) (lf 101165002047508) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 1035937874518523976) (lf 2214731789) (lf 2214731789)) (node (lf 106115691372703) (lf 8412670160794827784246) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1103512764146368586) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 747687700647411734) (lf 3211543) (lf 3211543))) (node (node (lf 12684845205) (lf 7822338305145354944536) (lf 12684845205) (lf 12684845205)) (node (lf 8412634141899923931268) (lf 9150539929242110165056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 56631493189671) (lf 130849265942536) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 107764488110112) (lf 3260743) (lf 3260743))) (node (node (lf 56628003282983) (lf 1117018059967332392) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793800333) (lf 81371712356360) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947)) (node (lf 3187075) (lf 114361557975088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 119855827861556) (lf 106507) (lf 106507)) (node (lf 1387172460461703204) (lf 954873077803057204) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967005383) (lf 1103496268921569316) (lf 14967005383) (lf 14967005383)) (node (lf 1153061708850118846) (lf 8191093040436098662420) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1812127763) (lf 1144034160575987723) (lf 1812127763) (lf 1812127763)) (node (lf 175926222913568) (lf 112163608428616) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321375) (lf 1071933684510195720) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 107756703318038) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 1026915279751708712) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 8265123239698251857992) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 999890383049900040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 828753601907441700) (lf 3244369) (lf 3244369))) (node (node (lf 22542605918217) (lf 7527091331768779194412) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 134703462531080) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 909804095509020684) (lf 2023603) (lf 2023603)) (node (lf 100064618266635) (lf 936856486981271620) (lf 100064618266635) (lf 100064618266635)))))) (node (node (node (node (node (lf 548869) (lf 126452897726475) (lf 999907981276201030) (lf 548869)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 134705073340424) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 6125012663782550487052) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 139647305891892) (lf 1269899) (lf 1269899)) (node (lf 30239992635415) (lf 1144024264971190324) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040021) (lf 1103486373450989606) (lf 2040021) (lf 2040021)) (node (lf 2105599) (lf 8191102047635353419796) (lf 2105599) (lf 2105599))) (node (node (lf 14161191059) (lf 1144037459110920203) (lf 14161191059) (lf 14161191059)) (node (lf 140750441922744) (lf 126457259802696) (lf 140750441922744) (lf 140750441922744)) (node (lf 140202699612319) (lf 747678904554258440) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309861) (lf 130849266073622) (lf 3309861) (lf 3309861))) (node (node (lf 6375858207) (lf 105557411659816) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614661) (lf 9150611991234194735176) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023753) (lf 891806189405683720) (lf 15504023753) (lf 15504023753)) (node (lf 3473749) (lf 828755800930730020) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 1026904286984699928) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786243596) (lf 8265042159511796252716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448521) (lf 1103486372243030036) (lf 14027448521) (lf 14027448521)) (node (lf 17114800375) (lf 936825693675978764) (lf 17114800375) (lf 17114800375))) (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (node (lf 9076653869361651925158) (lf 1117012562409111604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 111058929401904) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 7305766418486741418004) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 9371720692151699734552) (lf 14295408773) (lf 14295408773)) (node (lf 15235375299) (lf 125358956118106) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 12348211208) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 999913472794427414) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 14630469672) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 9150611993433217990732) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 122058139484168) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 828755801064947750) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 116557292929064) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 9150593961442522431532) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 134703730999318) (lf 14698586323) (lf 14698586323)) (node (lf 2039993) (lf 999900281742016524) (lf 2039993) (lf 2039993))) (node (node (lf 1433739) (lf 900825487650652224) (lf 1433739) (lf 1433739)) (node (lf 1581245) (lf 136351656640566) (lf 1581245) (lf 1581245)) (node (lf 6241869901) (lf 936856482484977732) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 891797393312530454) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 139648178307096) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 8043681241621995257920) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162274341) (lf 90162369658888) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 101166210138144) (lf 3309887) (lf 3309887))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939107644646129676) (lf 8412724223781565628506) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 936859778536783880) (lf 17114718415) (lf 17114718415)) (node (lf 3391859) (lf 7674728331454972461094) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 1008900883859898412) (lf 1630343) (lf 1630343)) (node (lf 11215841098488869093392) (lf 16643981364) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916741) (lf 134705073340448) (lf 14295916741) (lf 14295916741)) (node (lf 14093884496544902529118) (lf 7674539170375017906196) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5435957257) (lf 981896874993221639) (lf 5435957257) (lf 5435957257)) (node (lf 140200551833759) (lf 9371972910223507357750) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701915) (lf 76967961526280) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 936838887815544854) (lf 3408153) (lf 3408153))) (node (node (lf 14832279693) (lf 8486484142194890063896) (lf 14832279693) (lf 14832279693)) (node (lf 56629748359235) (lf 8412724209487914467392) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208364209366475784230) (lf 855774093314916360) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3162443) (lf 882809985133166624) (lf 3162443) (lf 3162443))) (node (node (lf 56628540203047) (lf 864785690750517292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 7851999240) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 7674512144379207122956) (lf 1007667) (lf 1007667)) (node (lf 3441021) (lf 936856480001851440) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548875) (lf 10200743943) (lf 999913478834339920) (lf 548875)) (node (lf 11611234467) (lf 125355869110316) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 134699570036748) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 7231817308207136849932) (lf 958517) (lf 958517))) (node (node (lf 9887652990688889487364) (lf 900819990092513334) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578662) (lf 1026932871938015284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843353) (lf 1103496269055787046) (lf 1843353) (lf 1843353)) (node (lf 17249018049) (lf 7305676346494193844244) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220629) (lf 83566373699608) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 119860458373196) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 882786895388639240) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 114361557975062) (lf 3260711) (lf 3260711))) (node (node (lf 122058542669978) (lf 123151745187880) (lf 122058542669978) (lf 122058542669978)) (node (lf 14027399367) (lf 8265096220299510841420) (lf 14027399367) (lf 14027399367)) (node (lf 1876169) (lf 104457765781512) (lf 1876169) (lf 1876169)) (node (lf 3391835) (lf 882795691481890852) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 1143997877296545816) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 8265060173910305767468) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 936830094608564244) (lf 15101206733) (lf 15101206733)) (node (lf 2089207) (lf 828753600296828940) (lf 2089207) (lf 2089207))) (node (node (lf 385035) (lf 15033524320) (lf 385035) (lf 385035)) (node (lf 1107989974220161190) (lf 1144037459110920244) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733373595) (lf 130850138996784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 7674728321559367811092) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 100065759117336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 46734412128323) (lf 125359358771296) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 114354578178056) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 828753601236353050) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 17046683688) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 8265123246295321624660) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291535) (lf 936853181466918920) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506533) (lf 936839987327270950) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 126452897726504) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 9372062976718496792620) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 1103473178505953306) (lf 1728707) (lf 1728707)) (node (lf 1007709) (lf 7674755338759085572108) (lf 1007709) (lf 1007709))) (node (node (lf 1695879) (lf 918844280247222279) (lf 1695879) (lf 1695879)) (node (lf 69823350956087) (lf 9371810780636921724982) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 1103512763743715396) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 3221487638) (lf 3293455) (lf 3293455))) (node (node (lf 10404368998033136959498) (lf 7527172385566955733016) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 112713432342661) (lf 8043699256020504772672) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076771388835266596) (lf 12348293128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 101166478606368) (lf 3440961) (lf 3440961))) (node (node (lf 125355869642914) (lf 1144030862041055272) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 9372063002007264231514) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 666609712141336588) (lf 17114718383) (lf 17114718383)) (node (lf 3375481) (lf 8781559997477323096102) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134926016521) (lf 1144008872681259052) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691421747) (lf 954868679756480564) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 134701180649508) (lf 14295802005) (lf 14295802005)) (node (lf 141304358887647) (lf 891794094777696276) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14026940557) (lf 981901273039798283) (lf 14026940557) (lf 14026940557)) (node (lf 1144019871287591070) (lf 116561118134336) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913288357932668928030) (lf 76969035268104) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195163) (lf 882796790993436694) (lf 3195163) (lf 3195163))) (node (node (lf 120958896783500) (lf 11543085096) (lf 120958896783500) (lf 120958896783500)) (node (lf 12027736546106405347334) (lf 7822338331533634011208) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007367) (lf 91262686642184) (lf 15504007367) (lf 15504007367)) (node (lf 3293515) (lf 999906875724562464) (lf 3293515) (lf 3293515))) (node (node (lf 88859811120685952352403462) (lf 981879282806980652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 134701314785288) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 76967961608204) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3359103) (lf 882809992917844030) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774700399067160) (lf 8191291225207982391364) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 7379562415175108132908) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 1103496267310956556) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 8191048000041778364428) (lf 2023543) (lf 2023543))) (node (node (lf 11611021453) (lf 12885426187) (lf 11611021453) (lf 11611021453)) (node (lf 105015777091763) (lf 981901273039798324) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101239497) (lf 93466743144490) (lf 15101239497) (lf 15101239497)) (node (lf 3162371) (lf 936830091722620948) (lf 3162371) (lf 3162371))) (node (node (lf 10182836929063844724740) (lf 1026904284635398168) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13356277955) (lf 139651667968076) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348688) (lf 999880487445102600) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424553) (lf 999903577189629974) (lf 3424553) (lf 3424553))) (node (node (lf 10625756950164884619280) (lf 12214255656) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646789) (lf 8265123241897275113548) (lf 1646789) (lf 1646789)) (node (lf 16040878251) (lf 114354578391048) (lf 16040878251) (lf 16040878251)) (node (lf 3318163) (lf 882806693040783396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 100064618266664) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 8265096202707324796972) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027399313) (lf 90168208162838) (lf 14027399313) (lf 14027399313)) (node (lf 2023607) (lf 8781397853597086302220) (lf 2023607) (lf 2023607))) (node (node (lf 647215) (lf 15436177510) (lf 647215) (lf 647215)) (node (lf 136902151184537) (lf 1144050653250650164) (lf 136902151184537) (lf 136902151184537)) (node (lf 120410684874907) (lf 134705074077790) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 7674737328758622568468) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 747682203089190920) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 999900282681540634) (lf 3424565) (lf 3424565))) (node (node (lf 29139809902627) (lf 918844280247222312) (lf 29139809902627) (lf 29139809902627)) (node (lf 59928820162635) (lf 9371927890719907987540) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648386740299874350) (lf 909834881834975240) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 819749699509993516) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 1116992771199516724) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 134701180551200) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 738671705165316116) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574581133446) (lf 981894678989979720) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96114251527134608588390430) (lf 9150503894947532996662) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305045) (lf 1103512763877933126) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 108856349032470) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 8412616101106624823320) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377182341) (lf 8043735284817523802176) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 111055640723464) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 108856349163552) (lf 3162439) (lf 3162439))) (node (node (lf 125355869642884) (lf 1026943867054456872) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301381) (lf 9372063005305799114848) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105553) (lf 6124985642184786214924) (lf 2105553) (lf 2105553)) (node (lf 3473785) (lf 104465953177648) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 109960223064116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 1035933474257109044) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 1103489671851704356) (lf 1827015) (lf 1827015)) (node (lf 140204310388927) (lf 828752501322055700) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1812111379) (lf 1144030862645379156) (lf 1812111379) (lf 1812111379)) (node (lf 35738356162593) (lf 126456722931776) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 909804095508938760) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 93461709930518) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 954857684640038952) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 891803990382395400) (lf 16577781959) (lf 16577781959)) (node (lf 3490125) (lf 999907975236206624) (lf 3490125) (lf 3490125))) (node (node (lf 1035927981531652230) (lf 1144008871808237612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 12349038600) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 101164465176588) (lf 2007219) (lf 2007219)) (node (lf 3539327) (lf 1071961177267748926) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 981868290710913048) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 8412580083304722071596) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 1103472078591655956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 76969035431948) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758472325) (lf 13690830859) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 1117009263874179124) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711852185) (lf 134703328297008) (lf 16711852185) (lf 16711852185)) (node (lf 3227907) (lf 909828289731313684) (lf 3227907) (lf 3227907))) (node (node (lf 10268876947) (lf 7084324427007554584600) (lf 10268876947) (lf 10268876947)) (node (lf 13624729795) (lf 126458065109076) (lf 13624729795) (lf 13624729795)) (node (lf 15101321437) (lf 90162369576968) (lf 15101321437) (lf 15101321437)) (node (lf 3195179) (lf 1071964470836232214) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 12885426216) (lf 2885984291) (lf 2885984291)) (node (lf 12175202411205714526218) (lf 9371927886321861476428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973761194) (lf 107764488110088) (lf 15973761194) (lf 15973761194)) (node (lf 3440993) (lf 1071957877390688292) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 1138728) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 8412697176895033917484) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 8254783510) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 855785093665898508) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302673) (lf 16644137080) (lf 1302673) (lf 1302673)) (node (lf 136351858475160) (lf 119858981978166) (lf 136351858475160) (lf 136351858475160)) (node (lf 990912328639266970) (lf 1103496270666399806) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 8191264177221939052564) (lf 3178765) (lf 3178765))) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681079912863791333380) (lf 139653412798566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 909811792090447880) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 882795691481792544) (lf 3424567) (lf 3424567))) (node (node (lf 55528894308389) (lf 1144024264971190312) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928820162629) (lf 9150611997831264501844) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958095) (lf 909835981346619400) (lf 1958095) (lf 1958095)) (node (lf 3309935) (lf 7231979452087373643814) (lf 3309935) (lf 3309935)))) (node (node (node (lf 188423) (lf 954857688062918700) (lf 188423) (lf 188423)) (node (lf 35737416622121) (lf 14630469684) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 16443179040) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1810621) (lf 882786895388655636) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117047) (lf 9150539923744552026166) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810645) (lf 1103512765488545886) (lf 1810645) (lf 1810645)) (node (lf 3227927) (lf 90163174998038) (lf 3227927) (lf 3227927))) (node (node (lf 14832328853) (lf 8412634115505134338072) (lf 14832328853) (lf 14832328853)) (node (lf 8412670170696942895236) (lf 9371900858127027437632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 747687700647411720) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 108863999754272) (lf 3293511) (lf 3293511))) (node (node (lf 56628540153895) (lf 1144039658134208552) (lf 56628540153895) (lf 56628540153895)) (node (lf 990906280989769924) (lf 134700106678280) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 122058139484208) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 125353386082356) (lf 221195) (lf 221195)) (node (lf 1387172460461703188) (lf 981894675969933364) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16577716423) (lf 1103475378334548006) (lf 16577716423) (lf 16577716423)) (node (lf 1153061708849987774) (lf 828753600833699860) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 3422740499) (lf 1026943867054456843) (lf 3422740499) (lf 3422740499)) (node (lf 106115691421881) (lf 116561655005256) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070927) (lf 81365337014280) (lf 14967070927) (lf 14967070927)) (node (lf 3326241) (lf 108856349163542) (lf 3326241) (lf 3326241))) (node (node (lf 2080595991) (lf 1116987273641295912) (lf 2080595991) (lf 2080595991)) (node (lf 1477224663142154308) (lf 9150566955237920948296) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 135805189808295) (lf 1071947978161569800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 7231871364596804927524) (lf 3342673) (lf 3342673))) (node (node (lf 26940786663433) (lf 7822239236948668891180) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 134703730999304) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 936825693675896844) (lf 1859795) (lf 1859795)) (node (lf 112159246352395) (lf 999906881764573252) (lf 112159246352395) (lf 112159246352395)))))))
set_option maxRecDepth 524288 in
private def p32261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43bc0395165842a07320a6c07f0299458e29f80348d6f1adc3e6872f04d5439e07290e6a2c30b14118416b8ba219820b4c16b0cbe05a28afc24101d20bdc132515d8ef210728adc50d22b3113425f51578b7a1d1e3438680860f1e5c3a34301860e196418047718e921dc2376c7dd0dd9455603e80df043a010c04750ad80be42b28a9c0f5027204ba8a8c1a3229f09648a6c0650aea07ca8a5c1a303a51b360c780d681731b3405c414d81ee0532384c7090125452617b8194a28f03bc0b9514581021a82899c7570d651b1e05c91330d8d450e07e817f0d411f1e02e87c6a197432c05c50a1848a42828a0c7590ed31f7c3b450b580ba02e436387dd0d6601dc00281d68db742d436d50db830201fc86d513f851242aa86dc0fd0eb70a2435046cb81721b2c3e6875b21b544f62af86cea2770ecc20d51398072024a367c0b90d9e1e5c3df85b88f8f07fc3e3513780ba0dec1b65135812e08e23e3c7c7214144b689680b8a2671f743bc841aa26310cc06b512f81de08e2896c6cb21da01da368c6d1017104c602e813d026144ae36380b8a0b7085413341d783ae07aa3e3d05b04d51c463f287c70bdd1b163628710a25301740fe803d00e5449e876872ea24b04f407181ff047e42aa891c2f704d54486289841ea1af028411b50ab80ba435c3cb871103d2004400290aaa1af017435d86e321ad432e86581eca23f017409e8132a23b1b7c378469d802e02e434e869a8e431e5c390511b839e074c88cc1a504691d863a487608e131c2405c5117809e08ac88ac1a503991b2636480b88d4b02e4352814ca1df43bc0ca510d827a4432889c05d01b6023c03a9111a1da1b0a104c08104111c6638c90ff8c1243fa38cc7190fad443e13082fca0f3014c02781728e2f41e438b510d80ba038c0bc8195025e442e36f86faa213191c16146c58f2e1b12883c7d30e9d18f631e91058ca61f443f287e2a15b065485686fa8e331f0c38c8202a2071f0c38c46ad8d5a1e22880c2bf060543fe30c863ca1fb1fcc3c7c7e50f1d1f4e3ea87d2a1f71b3c05c463f8c12186431f843f098a1f4422f87838fca1e0a87cc42f0bb143de0c482f28fdf1fc43f79086a1eb103c28650f3828e05b238ec7dd0e3943c60c680d68e1b1f3438650ef8df643b63e686b6a1cf01840ff90e6a1d7017c09850e9827a0652350c05f0d41434606982f28d831b048688266a1cf00ec03950e58fbe1b0284fd09f04cd40be2f78653205e1f1238fc7df0e3d432e865870ca1bb018486e50c782ee02e404887098d8e1f7435f46a781be087413346998e121c4434c86a70d661d7c86350e38d9602e2863d0c700ed43863e6875aa1bf1cc413350dd834207aa86dc55f21b30c441b850d780e6000c09750d5811e0994869c6c121a31f7c39650cf81160ff406b50cda19a02e2864d0c901711b7e3e686dea19b1b7c865c7cd0d9543263669051025d1a8605c86cb0d421b7c09a47318d4e1cc2863c00706d943163ee86daa163017c85850c380be00f4071813d218301cc84ec0b9213a1aca379c7bd0de5429e8538708a17f05fc09750bd84ae0aaa85dc7dd0e1142e60c4816e8ddf1f7c37747578fba1d5a3b6c0b90d961a843ad836a829f053c05c86a58dde1a763ef86c88013053c37786f30d3a1a94364876d017200241ce50b78de61ef43b650b58d3242ce37b8196a16303f4857c0b90d9642b635086df02611b8637087bd0e1d42ae097807321531b6c853c7dd0d65429637c86d58fbe1b52851c6a70e21075e38880b90d4e1b3a0e7c1cf003e075a850c1a103d1427e05c872b213b1f74363509b81960334179509980ca095c0d181f0a12f11bc09450958c321ac4334509380421f8601981cc85db1f843294159810e0562175c2ed01a20baa848c0d305dd1d0634385c30cf91abe3578740a10b06b40d78604a0d70b1c270906a8d5b1ab43ec46b18fde1ac4842508f858e423630a8660a11702641f250898c3618ea843c61920f51cd63f287348d571f4c355874f05f142163e7863aa10706a401a5081809e0742335c6210cd541fe0c882fa8e971d2c39ec7f10e7941f628b87830fca1e7283dc6490cd541e6355874ea0ef1fbc3f88732a0eb137c330507389a61982838c4330bb11e163ea8784a0df189c33e46eb8d5a1baa836c7810f1b1fc43c647c98bde1e443ea87c88e6f1f5439b506b813205ba819c5f3206541a61638660a0cf094c109506589a60ea41ef50638a2e41863e987d50f3d417e31082cf051d417600e803106b508a60d282290425410618f9040a0b71c243ee872a8e871f743a150598d16415e1628660a0ab019c3198372a0a71d74828c7bd0dc1413e06480cf0069413630585512097194c3d587d50fcd06a60d381a90c09412620780d6a08f13641f0504587d210723cac7dd0f29410e26c83e4a083022c20283b08a4f149c2908660a07b022c18c903ca07f0ffc0338387062e0dca81ec3cb07fa0ec281dc65305f21f8c3f2874ca073138481bc2c90cc140d62fa9033858e40c62708660a05f1fc43f0502d8356084a815c6090c7a152c814c7d10f531f943d450278c96131c2d587278446194c39387c30fd1409626c8660a04715f480c5021898612a280fc7cf203b1fc43f746418c12190280dc6090c3a18fa225c449089600d280cc1ab04a207e231dc6090c75) (ReplayFast.packedGroup 6 0xd6a92bc4e1014205ca3d9c5310a951e9e3d987a6a4ab1a3c330525389ae1982928c255045149263089248a49f0c7c1b9524d814208e2925c28106c717ac2a7435986b200841b152498d1a1982923c0ef0145491602883d306320d6a921c26f0e7609f2920c7890f9548fe27384c30a3148f63e890fea4771e0c3d48549247317a422e5237899a0ce41e35235888e11c2919c35108e148c631b8480a45f09bc1678290a45b0d442ac522b87524762914c6910cc147ee8fd8790a44f18dc154522582ba1982911c5350b39488626983a9097112ae27384aaa43f47ec3cf521d8f121f6431d521b887e1e443c2845ea433094c17752178fa218ea90ac6930cc1484e3ce879f0f061f4c22f85df0c7548460c8851ca41f049c238520d8a7214dc01a520b8822145a904c45f021e05ca903c44d09754816217852ca3ef13148fb44398b92171c06b84390a59480e2e480d6a20f441c17d52018ca6176c31d51ff8a0219fa8fec5bd0cf947ee3e9863aa3f3100421c80d6a3ef10fc25650f784a643da8fac0610ebe438485190e3001a07aa8f9c08307ea1e8a8f8c01d039947be26984bea3db014c0e95133a1ca1d621b6c36d226601da3efc05f0fbe414c09a51eb8082017c06e808f0faa431435f51e98c26074a8f3c53b0b39479606f83bb008a1c228f1c03f06f20db48f0d13300e93936729855f1c9913fe27f844d097146b604791ad032d477e17b817b21dd47760c18289025d476e2ab839706b9476622684cf09e612e286fc0df21be1b8a8ebc03d00ed475601c8090a2c715048b1432186460c8430246a58102091c35251d387fe0dca8e8c129239f137c0b751cd887e129a8e5c70d03d1429e0ce9129214e07a21c5c38b06e5472630981ce878300e41be83c100ea471e8888090a38b173433d51c38b7a16828e0c0d5087546fe345867ca37b063417451bb89ba19828dcc647094141260c69048a36f14ec2d151b5861a0daa8d9c5bf01ad46c61648236a35f065c04891ada1ca1be28d5c4cd0ca5412612d9048a35314d42d151a78dae1b0a8d2c6d502311b8637081eca34700cc0e951a18da61bdc08b8195233f09f439a874d05f14676875919ba0a21a8a8ccc3ff0875465e0b38165230946561178660a32716340e75169a2d21aca8c8c2850575463e019835ca3131e8c36886b30ec246228c6c2610329462e35c86fd032d462603b800706d5442e88590eaa1671e8c859511da1d644740a851138232444c3695187804a07328c2c5d70cc1460e10a80a2a3030a14174517fa1da01da8bec31706e545ee317867aa2f305fc07e90eaa2ef01040475175a0a243aa8b9c67904b60bc28b8d04b0a9d45be2ab835ea2db1b7c098516b85ea0ba28b4d0c50261459e07783d90145454e18b835ea2731b0c89bc6df21d544ae8548072a24b0c7418d8604a24701cc85490bea2431a2431784fb0cf5444e86290eaa1b71cf439947f181be010c10e87f0a1b31ddc3e550d5887e0ccc22e50cba1ca023a863c70f20a204d2861c13d217d425631b82ae854b0a942fe82aca04303f409a4009810600223f8c07d21a91c2603e870883af01840eb47ed80c2432a3f5c0dd218d1f1e11f87c68d33018c34c47e982f2430a3f3c3ed22411f9612091228fc7092c86d47df87e643623eec07d22251f560bc9152826305e409847cd82f244923e2c3eb226d1f0e03e91388f83014c0e647bf8c924252335c6490cd501de02e807680e70174039407580ba01d203cc05d00f112ae32584aa894f192c253454d8c1615322a7c60b0a9d07a603081e8812701f4049415180fe05421b6c06306d9023e03e808e873f020c1cf436b80c60daa1b8c06306e10dbe031836e83df01840f741eb80c207aa0f6c06103d904d602f81348267017c099412f80be04ba1cec0830739024603e8090812b01f404a42818c1e0a0213fc60f04fd0a0e307828288c3183423044658c1a1192231c60d08c5117e306845e84fb183c13e420b8102082a1d0c0830741199e3248666895b192c25644a98c9612a23dec64b20411176306845c8cd31924334466d8c9219b22a8c60b0aa1152630585488a97182c2a547b58faa1ed239fc7d50e7d1ba63ea86e88f571f543d547b98fca1f123b9c7e50ee51c963f287248d3f1f3434f47058f9a1c1236bc7cd0dad18963ee86248a671f7429947a38fba44aa34bc7dd0d2d1d9e3ee87b88ea71f743b347518ea61d4239dc7530e751ca63a987288e371d4c38d47a18f461e823c9c7a30f251e263d187888eef1e8c3bb47658f461d923dbc7c30f6d1dd63e187748ec71f0c3b147ad8f861eb22f7c7f10bdd1ece3f887b28e931d243e047998e921e623bfc7490efd1e5e3cb87be8e0f1e5c38346fd8f7a1bf234dc7df0d351d563ef87548e071f7c38146538fda194a3e5c7eb0ca51f163f186528f4b1fa432946a98fce194a312c7cb0c4917be3e285ee8a671e9429940178d52005a351c6a3002d1a7e34f80168d371a6c00b46978d2e005a877c0e300ba43ba16ac181048e0b52850c061214142fe07e805f217d05360bb814ca0cf02248334229811208a21d8c08b0761028e04280a2a047019481141f180ca07c20fcc06503f107d603281f483e701940f941f780ca07da109c089042540b6044902c86e7019c1b945598c261562238c61508e140660329018a1df)) (q (ReplayFast.packedGroup 6 0x9c00c8495103a16341af9363104d4d9e094934ea6cb019c9b2837b06fa3aaa9b2c0671a220ddc6875363866e367a095c12d02561a729b0c37b06fa3fe2899d13301214d7e0898464a6bb44a435981e70f454d6e264845ca33f09bc8cf51e3861a478a7d7c06700ca35dc7c082011f593e0e0328d7b1f0608047d75359a5c609f29abd12704cd4d564198113108d4d16404934510190ab61569353826e121c3239351a69a4d3e9a793511a1604e469353519a9e4d3e9a7813d027e39729a7ce6b02763b42863d0c703dd4d36011801902514d2e2699184a0f704ec09e8e72908334c46ad81391a2d1e6e69882891b610ab6248934b0c86191c4208065004e006424a8487104220bc40c881d0c3e132428b879b203a41ec16582ad101a1634404882706be077c19b8fb2a69712542c4882aa4af0b2492b48d991b220640c888c6a69303d48575347827a04fc73148418c8e21029a2c1df105521fe270835a90ab21fc42a81bb037e21a29a1c4d50cc12106248848710814cfe0338f0d1b4204f47af4841892a019c0328027003200942c6835f03a621048028fb91b4a3ff47cd837903fa210a420c019004a189c2c681d30b121a1430885d320de19ec239933f05be21049a0933b1aca07ec6c6534180ca35c47d482011ef94cfe06780bd08760094011933d04f240cc302533d819a032c17448419082202299dc1ff03fa3e2a427c01506e121360ff88089083009c00c835f00ce01944258843108e21344278841066e06447b88f490abe3da299ccf0f1b4a04f47b0533780ce36840fe8f98a66b019c6d0933383fe3f6a998c019004a074a997c06505be0a92996c0cf004e0f3425783b0a6571ae43ae837b06d6001c03a5329a15204ca993c23f23e94c9611f81d68d331a640f55323821204140b65321833a4c7e12681eaa2ff45fc3be531da09e0dca98dc40d06e54c662bc9296a62f1a1c8e2531587a64c4e18c83b0a62318c433e530f8486037c87144b3896605623b7c39f0b6a1e5c3b7502182fe4082986c05f030a43ea985c44f064e1812984c4b520814c1e0c181348747134c1d184fea23b05fc07e813922394b5696a85b4a60b0644981d1070c8121fe981884d037621fa981c1c1037a20ca980c06503e600ac06b52ff8fa21ea42a452fd8b8618b433d52fb8b560f0a97cc44525ef18dc30252ef8b4e4bba82bc69520ad492e19b924b08c217a42f6854f25c609fa925c7870f161eb439d924aa5eb18dc24992f0a597177c2f092caa5e7136c29652f1889a12e49278480a5df0cd42a452ed8bd211642a752518a6a46a4928859ca5d70ea41f152e98a62169c2a483c30eef1ddc3d752e78a6a08342cf52d98986139c25352d38592028411a52c58b5206f41308226a36f0b3c17d48c5811602248db48bfa00236a41bc9008916f35c47d983791f6922ce3d8871b04052296354888d8e6e09f242bc857117e1824446885b25b24abc457901b114a1f443dc864925722312452c4c909862294455d2c51155215e42d888d10ae006c01592d30b1222dc2c688b303a220fc0de81df1ef91d063168740a5bb0ee47fe52db837a1542969c0c7005607c2968c4d925a54a8e3c4845c90c7137c1638862a3a313841f051cf810a021c8e74867899e4b4242bd1d1117e4b6c970885690c7185490a4861a54609fa42bc8570c3a0b1c95792dd10ce2184264863b0fa21e0c042808702de05a426a810f259e218a11bc0850036022401581d3046d4b962a592e38f5a1ce2970c2c525754b7e137827ea5b7474445f888d058e4abc457901b25ba1f4496d88a4a5bb021404384df02e2049415f52af858e4aba96dc783058e4b6430484c90f720214043864b0bca22ac22f84d5021e05c296cc08b011216a48d488b2a5af0fd436752d58f2e43ea969c08b010a10bc1f052d18116021c27b84bca3a30adc16391d0a59f10fc22f52c58116021c26892c4a59b043c0b452cb88be4b2613f92c78e761e2a8e8c0850052006c04391d102d14b1622384bea58702140448236a58300e4039456d8ada181295fc7a50f5a152295ec01b0056074a95dc085011208d295cc08b0112470a95bc61d256d4ace9598290a5471cec95152b785224ad631d92b38d5e1f6a958c4e709514abe042808709b605ba956c2c506114aae920845ca55316f42ec52a78c1218ec3e892a58f521ee42f1854aa5471f6c31d52a184a206ac0f9529fa15204ba94ec051014526e64e589c1066a26e294dc1b10366181294cc081047a43ea94bc1a303e54a56164924687430fc4188837122820e82949c061033a1a5a1c5c31707154a461fa8311251f157c1b8528d81060fcc3d1528b81be03a4673528981ca039c7c952878c3e19a2942c1a504251fbe3f787ce91d74a14468833711d54a1619c833311b54a0e1dc83b51bc14a063049105203547868f0836a852b103433d428d851a178414a4e89847e090c744527f80720ee4048527d80a604a293dc57d03f149e68728090a4ef1e843e552759f563f2c07283f5215d49ce044825301ad49c607a80fd1ba149be0848158a4db1a6c35a50cba1961ad2857c05f215d49ae02b855703a549a602b8034a4cf08f40cf82170411499610e86c10125493e202924ea4c7399423b8e60a4c305e492fd0cd026549760c4925b84a60ba2909c4c92426145a92cc4830916) (ReplayFast.packedGroup 6 0x19c0328d6da6ca3c647e180f51ed204c482886b921ce3f8a6afc06700ca155c6af8ef11e963a0c01d80f50262414435c8faf00e5359e26986ee9abf155c2a9861300ce008c0128d5f1dae3c8c772847908e607f489486050d66359c789829704f1359e02d817b04961fec3d14d5f8c26150c0338d5f1ace08546b6806700b61acc35a90c50e0643ac099800b0006004407a87a31cf2076c0e24d6780ce359c3598d6da25239e48738f909acf019c02d8025218a43ac099800b01ea0a243d18ea7048a419c7474d5f80ce008c01280b302f23d047bb81fd08f211cc85386051a8b0a1413c48c986fa02bc20a837526a620b440d86410fa21f5c3e787a90f6e40744648827094234f622284dd2465232669e882b119216b42e1882f1a8718643334d3d8c3614c42b4854d1a6f07f440448c980ce0194319853b0b0114be32884c10992130c40e881f088a11c41a888270a9214bc298882b0b76224e1d4859c906f051c408479b8512092c9304781815e019c6e188370826105c3c08137028e34446aa80671a5605e407a80651aee1e6c857483780ce020c03f8dbf1a7a201e25a86ee8f03019c0578d55015e019c695817926a60dd425080651aee104c20a841708221e0468880f502724dbc3cdc23f1b251e060338bfd08de11b43c0881b03224dd4464478180ce34ac0bc935307ca01940338d771a562ff40b2815b0cc234f434985d100fe03f415e8dc5050a093435041e381420f920a7c14708de1282057c417082a104c1bd80af0d2617441ba86570d0e1e040a788070f36078a403c4a300ca016c6be8d211afe35bc25a82431af2020c188839d0ee21b440bc8d488f371134251879b096a201c69988371a591e6e06680cb00ce3734240855f0c6e18cc178879b1125201e0138019100e122447dc35f0aa61672403c4a326a6128423788071aba355c41bc311252245041ce4807902204e468c8d13100709342af876f86221dba0f1c37706f6104c20a841708224d4c6cf8dbb03c612d424483df103623240c88d52829f0dd420b841306f60ddc05786570d0e17443c084a3019e032c032920722b6053c6ba8d291b7a34ec12688fa829f128c02d880308de201c41b824d1a6e347467f8d1b01ee01fc0bb814e9a6f23ec69a8d0102f203d409c936e91f7016c03f80fd02fe053a41bcd331a8a346488e8d5c900f01946908d371a0e44746a44803804e00641d4835a8f03033c065806500b614346be8d311b9a09342af86ef1a8601fc0bf92d4815f0ddc1bd8413082a105c9a980cf0196008c0578d9f1b76078c401850d0f02198c69480651aea016c03f817f0fc636ac33c8dbd049a44f2401cbfb1b7634a40328d75019a032c22384d108e214044018d3b0fc636ac9c1866090072fec91241e386ee0dec6948375094204dc0a38d5326ca05e407a90eb0dba1da40f184a3223a34ec25a8db70f930c441ce41e39a5205e40328d75019e032c011850d03c61e060ac8d3a8a2b157c2dc41e380fe1f8c8588dab049a19e46de40af86f6104c20a841708220dd49a98065211e128409b8db1015e35c46d38d2726e24db428086ef1a72046e0bf90b0815f423c1ba93530822105c20a841306f636c431784a1026e009c00c835f0aae160c2a9861300ca051c6b684730a02181413686ef023602bc6838cff1a021f240bc87e32162343412686791a31046e0328d491a3a34d43e4817f0fc642c46a8824d0cf23572057c26d004e00641ba835f0aae160c1bb837b0826105c0328515015e348468f87c9008e06740f18d1b01ee046c11f8d248ddf032c011815883c7032c011817702b2346a08dc05b0d921b4434d876106ce200a057c37500ca016c07a817921d61b9436f876110060d9c0f18d5f015e438c03e808319d649146bc40af808e05e407a90eb0dba1b5437790510196019402d8023015e1a8c08d84a9223a056469b411b808e211c0db811a895310fc22e87810f1a053425441e381ea43ac828826d0f92078c857480391ea242c1b8864106221f3c3c691cd11f5078e125805b06ce079c0ee81e30d4620dc02382971acd1f26041807f100e200440191f70aba1584306864b087e1f226b6c06500b635f46988d5b1a2e05e407a8d991ada43ac11f87fb219936c69a984a1026e009c00c835f0c260d6c033806524be369c6be8d311ab6138433093851b621ff431b9387855e180c2405385819a032c9c1c2ff05dd497e9a9802700320d7c309835b019e0334065850d09a6198492f82c705dd497e25081372706019402d8d711a4e4dc46ce936d03060a2492f5383819e032c28684730942009c00c835b028e4e0425a924502d14e0626991ef02c20f829bdc0cd01960bfc17847fd80b60a2412587fd24c14dce16381250579423e2359373211e4dea9bfc7d126fb1cd413e537ba6a612241614d6d80ca35f46b681fb1b314de614490c8a6ef07042d48550a6e70ddc1bd8d9f08de4dca9bac69320d14dce2098417269e01946b8936d1a4e342c07a936f02f2353a8d3c091234e04629b8c07d01061ffc67883d31b454dbe85784890ff14db611f8d8ca6d74d846d05363899214621b6c015000a0db29a9c647090e4d4c0118019092a04a296dc5a925b54d4e9b1849526a60ab42488067004e006440c837b06fa16341af8ff8a6c712449a9936326d3052440c5363a6a6))) (q (q (ReplayFast.packedGroup 6 0x200c145855b1a120194683884b0b2607ec2ab8d04851720141458900900703ac681456d99fe05e4681428b862a2f840328d0719fe2f745ef805b10660a2c68c826d0ad90c560328d07047e3422145d0e321c20dc4009831506261a8414588029067157c12690e321c20dc4009831506261a841458287100718ec2f787ce8203143c057880326a6040468a86cb1a0604dc68a87c199fe05e40328d0700ce344402d85d31a12346474480e907f2157c3ae8371001e004c857475d8eba438482890e3001643aa365c375019e02f421d80651a0e33fc0338d1100b6128426e844508e2340c1e583d902f2344c670808307e203742e98d091a323a2436541018a1e4d4c401837500ce04045fe8da1028e1284374c46d26ea0b0a0a2cee50cc104063748145015e200c080837526a6008c0128833180635ac93e846d0f8120ce9a980cf017a10ec9a6861509ba3cfa374c14526a602bc401810106ea00640128bf51b4a3594250846d230a0b240e64145a6a602bc401810100ca04dc0a38da51ae235942e98da90abe21b42c193308203200c05793530202146c3cf87d30dd205143b281471a9d1d96320882c8ac3051c161410186ea033c05e8803020210ec1d993530ba61c2c0a7814709421854236856123091c2e0328d711a4e36a46c6819d02f20fe42af81fb01d21fec992456182ba059416382c300ca016c6b8936d1b52367c69c8cf107f2012c795455d8c820e14095c7650fb104060578dcb1b4a0dd49a9814f028e36e4186804b0202365c697817900ca35ec0ce8c01180a07ec074870b01fd040603e807f19f2056c6a040ff847e016c36490fb264a1a6c85185610aba03fc08081e90bde04ac3e7863b10591c2e0328d7b047e34bc065805b004602c41b483f103d6371c385869b01fa350425a8158900702bc1ba935300ca200c419814f028e12842368ead1d860de47108f791f8e3acc78d4f798c2a4d4c79f4f2b80fe1faa710d353028e12842368615029e01947b685d3230a3dc47a48f551daa0fe412680e502ca4dcc0ae8e21050a3ca403e91429d874d4c0a384a108da3b0c0338f7526a6051c250846d0c2a019c03285d3230a3de476b8f4b1eae09340fe816526e6057471182851e56087486f90209d8718549a98ec31e7f4614772c2c705853b0e03380651f9a3c84759c1fd027a2022756c83306ea4d4c4018147094211b430a80af004a3ab41bc87c126a6051c250846d0c2a019c0328ee51f463e048c28f911d663d02756c83306ea4d4c4018147094211b40a780af1d5a3b0c79f4ead90660dd49a98803028e128423686151d593b0e30a935300ca3b8c7d08f7f230a3e3c759c7cd050a4dca756d353004a1f063e08ea985863a7e16292149b3314c42a4490b849644fa436c90b1056484c09288f4908b1cd41414833815e0dd49a980cf017a019c4228eb70876174c75d80671d6e3a540728833036a3a7c6cc865f07b6378c11c821d10d936660338e9500ca3a0c0ff8d989d3f00f403280671d0609341d98e611d6e016c32087d90f42146c09e817922521acc35a91f321ca3ad40488e8d879e378a6ccc8510c821f5c3ec87630f420dfc28b832b0992130c4239235109120ce03280671d063a540ff8e6110a219043e887d90e6a1e8428d87cd050e09f44194845815e0dd41bc876f0d8a3abc6cc88451d1a4cc473d4e8d9d2e019474281fd007a3b0473193531d1a0bd442886410fb21e8428d934702f243ba746c0651d0a08fc072819d03fa398c0658e71268e05e43e69129227e0a143598ea9217645cc0f5855f1d8521160328e8526a60d442ab8e7b03fa214442286410996418a6ccc37506f21dbc3628eaf00ca3a149a98dc31cf607f46cc476f804e006430a861306be30a2362c0cf017a10ec2e98e9f00ca3a04759855f049a0fe41d986c50ede3ab2362c0651d023a4c0ff80e51d6609341d980cd004a0f341e791851bc20b241098e8d0432437436287c29d3f0f2c1eb8e9f23093dde6e98ea782f2373a74fc2c9019a009410985a0906f00e48604803815e0dd406780bd00ce019441b8ea11d3a39fc21d837907663a6c1e585d31d3e3a941f88802906f0dd49a98837026e4cfc1bc84a108de3a3e785813d1eb920de41b88109b9b0ecc033806500b60de401f8fb51e1a3d7c12680e302f201cc35986b523e6439480183cf0122390a6e2d0051b630de47fe4837815e0dd4244883706f20dd40328db11b7a370c7d981ff1fb1370e013801922dd36f699d93409b6302bc9a98d9990a2484c4234d45a64e003c1b84837819e02f403390051e1a3d7c21d80e3106e3ccc07e813120a21ae44648073007200fc72183d91ff123260338065266a3ed241bc15d0dde033c05e843b00ce32d49a540af86ea4d4c0338065004e008c00c8025082e02bc41b8cb51b423ed4786900726c2232474e846f09420d7c09b847908e63d7c2a9855702f218147cc91290d6643146a28132919320dc0878149015e019c41b8da11e1a04ec08788c89adb155c99841db80fa00e404886c30d7e43b436f87a300e6076c09748378f020df4057837526a6019c41b8d6d029e364e78c813d1ed135f630986609adb20dc3c080af1abe04fc09e92629abf019c76b813b1cdd20de3c0837d015e104c20b837500ce01940138019106e23242448d5f06be35b26afcd5f06fa) (ReplayFast.packedGroup 6 0x1fa4737490180ce34445ee83ed1cc201947418375004e0064737813d18020d744808557100a39e40fe87e89803019c7308d11027a2f740c280e700ca3a0c271805b0766134c6008de307a63ad425c928d088e1acc6e191291cf130060338e611a222f740c283ed01ce016c03e8bf78da21dfc20e4bf3833a07a25eec06500ce3a0c11f8e9490ff033c033807d0106378c98a8eb4908f364c38546ad8d5a1902419c0670bfe17e424043d78e160dd41eb8529051614ac3308027003210bc1ad849b09323b921ebc37500ce1c2c08084e3019e02f421d83d70796364c7308eb5030a0fcc4198467097212240338e611a22138c7378481027a18bc40f882109ce20ba419c067019e02f421d8d9307b2378c32380671a2201f473080651d06016c25081371d623a52385c375051604040338027003221fc4198bf306b60f2c3858e9d108e21260ae9184908f019c464900309c63ccc25e84a510911c2e419837517e6211c6e185d31aca1c2c6a7484797ee0dd4013801917e60d7c1958dc3180216346de884710a2212c32084c917b93006247934c97ef20cc1ba802700322fcc1ad83d907660404032805b1cba39fc6ee81850072036c6e18e7703fa0da47484bf38202019c2378e9d1cba0fdc0c28e6b00ca39fc72e8d0b00b604f40a487f91d623a42419c067106611bc6858e9d06f63a82419c10106ea019402d8c0107ee20cc6d28f0f1f7206146e18f9b26723d8401e81fd01c601cc3598757218a04cc098800b00264d741b84833820230041ba801910fe008c1bd8d0b1a9e03ac2898833091e04a2419cd4f1a4e0614013801906b60ecc9b88bf717e601946b883f70516016c75c8661269a057409b84951a721e6c48180fd106643ac3df86e50f3213ba75ccd2717ee2fcc0328d7100b619142508903026e20cc3cd8da90f7e367433889049803040403390051ebe144c0338da1267e30047af487f86ea009c00c846b10fd3ace30185fd09013ac607281ff047e1e8c85786b3000601ca756c8330f7d3a26669837d19853a1e2af93209cfb06840eb4e69a31601ca122c24521b9391e0fe90a69b9708743e1911100e535860ff8fae8fdf1fbc87f4d0189b20d6a475c019252a19821b4c23f033a0874384809306d21b0c3f1c70d03d515860fd93248a3f033401282150426147c674821719d9147e10c821d1ac1086e10d8d808517009c00c86150c260d7a080cd010516040428f85230a52369c60393750c8e158228fc10105161f8c28f8dcb1b4e0ddc0a38e471b75147e1458d0102021f8c032851f0a4a23ac1bb8e69026e051c24d8d711a4e2fd46a7866102ba34e407e936d06ee367c1ba802700320d6c1d9937101d6349c0bc83eb215d39a67348e471b3d39a647886611b0b191c77248f1804600644784d3b819a00949a6846f0592084c6c24d17848a020401180190252185423786611a5205749b98d3b050a450a478c615025123ae080828b1a02076c6d248e591d6239419a88f08fc7040468087e30515341626292ce8fc7019c6d081db828e39c2080cd0105160404241837906fa0cac03381db0a46345c80341db80ce008c00c8d0d1b890406680828b02020dd40338065004e006468281db0a46147c2928e6901c639f40a3849b1d0e0d7c309866102ba30047878f351f7203f46e187e31f3530061ba80e300ce01941bd8f0d1f6a05e46e18c011f313a1e9b08ffc9cfb0a2c6808e7189064d32734c0671c42364c733cf6106f63d7a710cf6906f63db20edc1db1ede3884723c46f269938860a38f629b2711bc68b41db80ce008c00c81db202a401c69bc46f1a1b051c09441db9a0a0dd41bd8d0d0a5214ac24181db1ffe345e0a3934c83b7038c032805b004e00641af835b0c260ecc1e583d9269a19840a3815d1e6e3eec788900d1c8e03f40bf81da9a1b038c03290171e4e3f4423781791b8630047d24d058046006409b909700ce34141bd8d929a0b341478d813d1ed934162918f1d027a3dba680c101115930162c1835e97c307f47cd486585922192436c5e104fd200e3e8873525bd0a2e401828b00ce34444368eb706fa039c9b28e6100ca3a0c08083751cde05e409e8be10936370c73c8c01a31644a25f0c0671a22398475c8e6f027a3a74323882d0906207427d84f3105e207c87f84c517bb1f443c184649203019c688936500ca3a0c1ba802700320d6c1ae849b0aae34dc73c486d80ce0a2c75c85231007040414580671a22019474189011d290a2e145837902020dd4401886d0ede1b12480c1ff109521b61bc837b1d5e21b46b68e7a90db019474281fd1095200e1ba828b06f20dec40141db87e2076a401c06500b6009c00c848310063b047438e651d62123c92c8dc31ce641ec1e58e7d01c644a43fc91d91d7e00f40ce86b50dde0c4473480fd0d35200e241806509e6148c7318e851d5e370c73d86ef1ce2399c071934701fa1f8e8b491288adb1bbc0b4428b851612349a9428b8202345c145848f1206201409b8be100ca341c67f8bdd019a032c02d83150ada34541f58d0302f203ac3cd9261106634341428d190d9719e4179456d826e1f04681428b80ca341c67f8bdf1a1611cc23c828b09f613cc28f85230a4a340c68a817901d60fac18a86ef0cc2340403f80fd0fc61a84686828526f50a2e1ba89030d9634549b283eb0ada)) (q (ReplayFast.packedGroup 6 0x40400c8bfd1a5603d46aa813902f243ac36f86fb0f8224046e0852917ba037467a851f10bd2f7628780671a5605e409c81969203143c0338d2b02f203d409c90eb0dbe1bec07581968f83019c69581011aaa05e407a813921d61b7c37d86dd06ea1f046e080eb032e02be28980ae8f83033c05e843b076643940338d2b1aaa03d40328d77021e033402d802524ae135c67a83d9079e36d46df8049061e1dbc1098d868edf02040d0869a89af010418ac0dd012108be013801909ae34020f2c019004a46540e641db808203748d341458bfe11c2080c10103ca05140ed822f062a0dd406780bd0876138c32389011a061f0409b84a108db1374234c44508e10c56117814503ca0404033806500b62fd46858da11ae2349c6cf83f7030a0c342e988bf1b1a157c1b8876110d2465c678422f828a0794033822f1b42367c1bb8da4845f07940a28315045e051c323837508da0404271806703b61284234876e91e3019c6a98d5906ee3552472c3771af51ba667c837719e511866c883771b2d076e0a281db08c2340c11786e890d301f411f80df0da111860ed81451a9d076e230814503ca0404033817d03b62fd46858da11b3e0fdc1bb830d1b4a14a443488e519e2059442f48e580b601f406e936d0da121a60338da107ee1d841b8855f0ba636a20edc14500ce08bc0ed86e91a21217e295866083b7136c0ed421b9a520ddc69741db820207940a2822f08c2086c330852b03b60c52362c37511c90c569b28d14845f008c00c86151a1a2f7a10dc21b19fe051c6c2421b87ee05f410d822f0cbe197402d8019004a191c3748ce1062a073403e80dd20ae02e416182bb20a204dc1428132845f0064012822f0399086e271865f0cb214b41fb80190436147e21792948437191c28f80cd004a36446b18cef05921b14109821a8a3f197c32c80e90a3e217c68781471a2e34ea42fc2c90d8b20cc241855910be0cdc4344461828a01946b881db1a0d051603380650d8a05147da8e8300ca019c64586e8828b118401f86c50202019c6178bdd0a1e14a42958cc702fa051465a866100ce3c340718019004a0b2460081cd266d0516071852b0a52143c03381451cc23a540ff8c00828b191c0a388f10289331e0338e6f1ebe318c3744bdd8d8a0404271837517ba331c03389011cdd331e36280671ebd2f760678c2f017a0dd421d8461007e1b14080806717ba232499f85d31b9a40225eec17d01c6033c05e843b00ce016c6638e61027a2f742e98ebb1d2a0fec0ff80730d664a343d18eb500fa3a32663c4e31203051c4804c2f88c20df436281e500ce401475b8e890dd130ae14487cc980304f4734446d88da136c25046e98c8e051c01180190dd204a23fec6330901024e10e809288c31b140f2810100ce3fe475587fd18023da40338ff920260fb475581471e3204f42304c0180ce404c0a38f191c42144c09e88208ffb079436280671e323da409e84111ff23aac0a3837f0c8e1c2e3b1882d0fae1902362c6c506f207943858e5f027a39b2385c70b0d8a04dc738470b8d8a04dc1bd837903ca0404271837518023a3a362c70b06f60de408083f703ca0dd4033806500b61ff40c286c51b8a3ecc2e988bf1fb2157c07281ff1a8a3ac2362c37503ca0de41bd8c2b028e123c3624c2b82020dd40f2837906f61c2c2718c01085e39c47574c018d8a240647880670c8e1284234846d0edf12049ba863705791b163b786c51d5d11860c2850f091a120c416881d0c821f443c18461088610fc875887f89da1e6437247fd9e163c6c72f81470c8e310c21784a108da3cfa385c37b06f207940808375019e02f403387fd0e16051c247843b1b891ff61fb806500b61dbc7578e5f1d021b142eb81850a5223ac7368e931bc204f403e8eb08e170404271837b06f20fdc0f2837500ce01943858ffd1e36332c6638fc70c8e061473884a108d2120431b862f1eda016c071813d0ff220b43fe8ead105d1c2e06780bd1ce210ea0f2c375004e00640f2835b091200641ba802703ca1c2c323835b08ce04042718067090218dc15f41e58e16008c00c8d3703c9211e0be81851a390f5e0328d7b01d635220f2c84710fe07942178d1483cb1c2c323810107ae211c43f8901030a0fdc0328c011a260f641e98e85185e30ac0f24d1380ca016c6f38dd71bb60f2c6f28dd3010604f47584c0187ee0ecc4808185085e3002480c3b307ee398c1ec8dcf1caa05f472d8cff01b600e40328e5900b6006401281ff047e0da438489011cad21fe423810107ae0fdc385837505160cac032887f0c8e1b147318e85185e30ac0c28d131bce0f4c0f2cebd06223a5c041823f03fe039402d8eb121c604dc03590e101fe0dc400881e50d41344e1ba828b06561b141d98c019d2e036c01c80651d0a016c00c802503fe08fc1b487091cf6240610a855703a121fe1fb8d1519fe21fc1e583d9030a344c67080651a0e016c2e98d191a124a44870930e90ff01f40418ce107a6344a423c3d706f604041d983f7108e0c5467f8185019e016c68180eb083a1de43ca928d0f4613b4689807d09464c54670484787ae0dec08085131a050f5e080806707ae211c75b887f0a2639ba43fc0671a222f74730818507da039c0328e8306ea016c0138019120221fc368877f18020d746c9c3b3083930062ab8e7903fa) (q (ReplayFast.packedGroup 6 0x47743f78f6f1ece214c33c8f7107f21452143c0e319ea07941bc8101007604dc1ba88fb1202332c6178375019e02f421d83cf045e05e408080f503ca016c7f285d301060fc41888feb049a432436487a305120a1c34d819d234130be4808379007603d46178e3b1a7634dc7c74c2f86ea033c05e843b07662404071803b185e1b7482890e50d720c548948d6d1c55332e0718137004e0064287852309361b6c217835a8db705e407a86db1a323fa2117c28b045d23ee67a81e506f2040409b8375091e05e4071803b19fe351406780bd08760f2c1d98179007603d403285d31ac223ec6658e2c91f701946af80e3007623ec6aa4d6187f20fc47e74d5f80fa020c71a48fb80ca009c00c82431c6e469c22b88fa9aab038c01d806500b61b2487190e521da0c546b68073040238a26a2c0cf017a10ec1d9806500b638c42e9807d062a3f2c7d586bf07f2090c3d14cff819e02f421d817901ea01941ec83cf1f8a174c0418fcb1f56090c93a4cf583ca0dec1bc8101007604dc03286d901c633d47e38cff00e635b47c14cf581c60dec4808cf519fe44a47c94cf586f20dec07a8d6d19ea3f9a69dc0e3007600640128c2f0dba43948b2808e8db30dd41bc837b007603d403380651c423d3436c8e271ada34dc7a146d98db235b47a146d980ca3d3401d805b03fa067436c83d31ef63d64041831124da439a69bc19d03fa01f406d91290d66431485d929321d60d9c05981ea9a571e0c22e4d15a34a1b72688c23f1a0703a485747078d0e1982156c101021e4d3c15687071b4a040469380f51a9e05e407580af226e349c0bc86fb032d1c1e15687071a061b943b081e51b3e0c340328d7100ce174c45f83f9251d340e15681011a4e03d46a7817921d51c1e08082ad1a4e01946b88bf503ca0dd402d822f19e21c1c1d983cb1b460fc41888d4f025f010403e80f502f20c5406e86c30d7e1b7c34f87a303c204ba475c17922720c52383c375019e02f401380191a2108be06780bd00320f6421d92950d2208bc33042ad855a038c0728f528db302f4013801906ba028c6818543042a1b6438381c487bb009c00c83dd11d50ab608082ad03ca0de40328d151f66439c7ec4d15820200ec15680731ada36f2156cd15055a040435990c503ca0dec7b08f0f1a2f05e4297c0f521d50ab6080810f02920dd435a90e503ca0dec1bc803b019e02f4695843b10420ecc1ec8d371a2e138c15687650fa21f643d487a10a5e145a69bced1062a37da695c6b90dfa143c2918d171da23c440be81969a2f040435990c501ea345c7b18d19830a43aa68bccff020134560f2837900ca3ecc1bd8ffd0d661d9c03385d3117e3f641fc855f048616d2689c03b24f1340e01380191a060d6a688c43b09060d6a687c19d047e1fc468682f50d861c340f482850579343610e808e9a0f061409747c189be11a236bc1831215079603381e51eae04040f287c100ce3b5c07a810f1abe01947a590e70d661ad438186d521ca039401d837500b6046422b86d71eea341c7b48333065a02443b78e231ea2445c7a0929301061ffc1e78f729a0f019c013801906b60ecc1ec80911c451b5e03280671e9607fc1ba80cd004e0064012841106fa38846e1835f1e82150c0ce81c5042a085c1098f5083cb04043e0803b06ea019c03280e3027e079436b80b3016a05e40bd8f0d1de23c8477f837d015e439c0ff8f190d661ad435e864721761b543bf8d0708ae046400880f903d24adc481849b1059341e01380191b260d6a36bc7c1020204fc03380650dae3f347908fed120303d467a46d78f82040409f80e300760dd4033806506fa02bc0cb86fb21da1b5c03989011a1a439c7788d071f8534360338fe31dfe341e6e180f51a07115c08c40af8a1e02ba67fc0f522d133d68b490e691d711ac1ad48c989a60f82293d0e7047e42720f2c7c102020dd406780cd019602f4033806503ca05e40bb817b02fa3c347788ec71e263c8c29386ef05fe0bbc27b816108760ecc464452783ca05e4033817d1e4605dc7638c450a4e019c6228375019e02f421d86f99ace46120f2c7c102020dd406780bd11d610ec0f286f919ea33fc27091849a030c5488890e699ff043c32d817299eb033c05e8375087604fc033805b079e0f6c8c28c4519a2020c2e98ca119ae0fd475846f9819e02f41ba843b0f82019c080806519161be47198cc787b6461237cc06700ca3bc407a80cf017a10ec1d9803b199507961ba80cf017a23ac21d83b30f82040409f80e300760334065806700ca016c0f286f911923bc47198fad062a065436182f505ee1b7c7e091810fa923260338cf5119207fc0fe89011c7a3bfc6639331042a0b142c6919123d533d609f80e300760334065806700b601cc35986b50d7643148728731062a37ec71e87d50fca08fc135828522d63922665c31522da1b0a663c06718023e42617c0f5026107963e0883b0cbe197432c81e5120335840338faf03fa3e42475c7c10202240437d86f921da04fc033806511d63bc45eec0f5226d23ae09f80e322522f7421784db0d2223aa42fc52910bd2f760338019004a47a463c46f98f82040409f80e300761bec87680730df243940338bdd011e08546008d611f5e44a47c84c018032461a5eec06700ca38cc8738e3c9203143c3e08101027e038c0cb47c180ce) (ReplayFast.packedGroup 6 0xd6a00bc1e502020a1c097846103c21044032801707ae352405780651a9205e409b8852802f123c0f28101050e04bc23081e107d604dc07a805b0912125400b817901d602bc875880512061b7c3cd90af0df608fc0cc86c58d56190200bc375004e00641ad83b307d603d402d8d5701060c446e18d47008e067400b84a98ee20e7a0f0c13701ea0dd4032805b004e0064362807d008212a46e38d7b1ab20fc4188817901ba1be41d9835b08ae04649a486d3218a1a5c0f087d489531b141ba832b026e23ec1d984a88ddb49dc28e44a9808203d403287091a9235e40bc80dd062a0fc418891af234e1b0c35f84c90dbe1bb43a98d1909520e72384c041011a1be46a68d57251649e43ac92911a811be602080f511d51b1609b80f506ea0194362822f19ee339c675808307e2340c67746c59ab2365c6e383f1010601946bd81371a2511860978375004e0064230848906b5118609783d306ea118414380650d8a01f467c8ce719d633bc05788050936370c67481fb0ff51b1609783d307660dd4230828703ca04043628d591a9a339c1f580ed0df206140bf8d5b100e34d237cc04100ca352411f805b0e1208746b68d468d8b04bc1e983b306ea11841438137020203d40f280650d8a33e46758cef07d6340a362c179026e040407a88e488c30f2c47d412f850e0ab409b810101ea07941ba80cf017a11843ff86f9199605e4362843b07660f3c0978cf311cb44e426b412f86ea033c05e843b079e0ecc0bc80f5061a012409783f9185e439418a85d319f904be06780bd08760f3c0bc8065025e33ac677823f01d24d22097c0cf017a10ec1d9817900ca016c06e812f269235bc1218d3a8edf17d42f884808d8b04dc3ff8ccb0ede03d42878523093634dc186804911ca1b1467a861310bd23960bc83b3079e239405583f7235e33ea472c06500b623946b7812f19dd23960bc80f500ca03a48d78ceb11ca33ea67ac019252a33d269bc17900ca35d46c88dbb047e03a41fb90ae99eb033c01383b105fe197436292cd0a6a4cf425b829d853a0a5c3024ccb8ede03d41ba806500322fa46a48d4d047e33d466585231ab606141fb90af25160f3c94a4ccb97d233d417f8659019e033406580bd0876174c1e78d5d07f2332c377933d096a0bbc14e867a99eb033c05e885f08760f348c2476f81ea33d4186876f016a02ac1fc910b1a6e34fc8a48d418ba6357269fc5d31b3534ee2e98d7e9a6f174c6d94cf581ea354c6c88dab02f203a417b90ac8df3079414384610ffe04dc08080f500ca016c37c8cf507e20c443b78d751aa636446d5823f02f203a49bc476f81ea019402d80491a6e35246a68d51047e060c8ee828921921b74945869b0ede06746a591171a8d34de02480f500ca016c0bc8d371b1e35bc8ee828904961b74864869b0ede03740ce8d8119de445c6b14d3781ea01946898d73048233fa689c0f51a0533d6032805b1aae35e46ca8dad02f203a411f828921920fe42e98dc88df3079414384610ffe04dc08080f5019a019402d80250df2355c6bc8db71b2a05e4186804901d230bc872869b0ede06746c48d6904260854115808f19ed1be615681e5050e118409b8101019a032c02d801907e20c4437c82ff19ea058494a83b305d20a1468886dd0faa42fc69a4d118ed20e7a681c1791a2133d632f87ff026e03d41ba80cf017a01941f1843b0a46126c67a8d751b2208fc6a98cff82f2340a67ac65f07c6006401286c5259a1bbc25c85ff059220060e685588df3079414384610ffe04dc0808375019e02f437c8801087633b627083e2999701946a48d4d1a6a4a2c11f817f26912006294852b093619843098bfb07c61b1237cc3f101ea019440086f90a46217c6038be917de2fc4472c1851a211be61ba80cf017a10ec1ed8ccb02f233b447280e917e21be2676c065230a2fbc11f8bf099972fa437c48e587e242ba400c10f06ea033c05e880108760f6c0b6480180ca148c42f8c0717d22fbc5f88be5030a03a411f90b08fff239428a80830ffe0f6c1e78bff23091ffe28a8375019e02f421d87ff0936217c400833317f5239628a807f010601f45ed8ce519ee4cb48c2451580fa020406680250a2a33b416482128a2b01fc041801902c24a541e78d3e88c307941438461055a23c40748179026e040407a88e5215a0334065802305ea0bdc6d78515010601fc6e38d4102b20ba417784b50b7a0a74374c6870cf514566dc8049061a05e428a80f500b630bc87286d50ede1a6c6c5819d1ad604641998315222e1ba2617c6dd21d523960f2828708c223c40748179026e04040578853832e05e407a910a90a30a1492e451580ca23946ba4287826e0794080837506f233d41438515045e3d54032822f1e92318407a80cf017a016c07290e7047e1acc8628d191ede148c21d85d307b60f3c8c28f711ed605848f9817f1e5114561438cf503ca0de4080803b026e0dd403285151e9238746b688fb01b63ce41d98f450402372a28ac28719ea0794080851510a2036c0728e1e90a30dd447d83cb076604dc428885291f7033c05e8027003210ec24d835a90a700ec07a8e1f1a6e35b479d4851807603d487386b310a238946b6808306224a4c70d4851a1ce344c35a4515850e07941bc8101055a04dc07a8f550c8e439c0ff823f0d6643143b388511a32))))) (q (q (q (ReplayFast.packedGroup 6 0x86c6908d1d08c210ec2e983b31a4a34cc074823f07f2157c1178161079e346c69680f702ee002425292d7094634c4331850c845f01946908d25047e347407483b308c2197c02d8ce307c61fac28f8d1b108e1bbc25a8d30825b029c00b81e502020dd406780bd025a347469482871a5e10ec11783b30796338c696804107e20c4418a85158d7e13b63a9839e850f005c0328d2103ca04041f580eb1ada347c023819d1a4a08fc1438ce3059213b2143c0af043a2192096c10f00ca00ec1bd812d01fe3bcc6b68ee703fa3b649a380e322521acc35a90e5050e3c0a145c215011d0a1e85d80651de6067411f81eb06ce34346ff81611d9201fc07b9292825b00ec1ba80cf017a019421d83b3025a08bc1458ecd1bde35b406d8ecf1d96080410e823f050d0a2e1ba822f019e02f421d83b300ca35b42e9828b0a2a07f41008eea8a2b04fc071803b00ca01cc35986b52176439418a8df31d0e380a145c13f007601946f88edd1a023b7a096c0cd00ca3b54777813f0ba63bf478f81ff047e439c2af86b3217643749908ef904523b8a053c017055a07940808375025a14541bc80a710be02ce1458c42814f0de401d852306ea033406580650a4e02cc0538529027e05ec0be8f1d1e2e3bd46b682ff05d23c14774828503fe429a294c0a70166033406580651daa3b3476d822f0c8e35b40c38def1d9e3b2c76981ff05fe0ba414290a7026e343a293c3790076148c1ba806500b6149c76a8ecd1db608bc1fb8def1d9e01f406d823f0d9243946b68d0d1d95149e1bc852306ea019402d80e3027e14a429585271e3a3bbc6fc83f702c23bf4762823f21ce01fc84e452780ca016c11783cb1be638046fe83f70106149c6fa452b804e006494a92591bf114a609f80e30076143c03291af032e46b41d986fb042a43b40398c010a5207fc1008edc8a530de4013801924b23bf228ac12d0a46005c0f2810106ea2f8c698884710be14ac28a852919c514ae1fb8019045e4a540b08d2907660f3c68d830d1a5a03dc252839d216e0542294c017025a07942918d31108e0fdc68e81010082037428fc0651a42016c692823f0d924394686808f1a3e085460044ed88c202f402d801902c2028c68d83d301ee34b468e831102ee1a72230c0cd004a020403e8d2319c608b4109412d802e04b40f280ff08c235b468f4461802e04b4080848f1a4a019469081fb1012120c9aa412d86ea079400b80ff0202043c0328027003200ec1bd8ef31db24d1c071812d09360d6c6e183b31dce44a435986b50ea6439418a8dff248a3c941f88311073d04b600b81e506f63c0c00b81e506f601944268ef281ff086c1bc837b1e35005e0f2806701fe04b41bc80171c420794096837906f603fc00b80651f8e040409d89011fcd005e00b810101fe0ab40878375019e02f4230843b08da46e2230c017020204b409d87f903ca0de407f80650a1e148c230817901c613b47e489010db513b62878101025a04ec0f28379002e03d41fb8d1909061b94246881d0f3220b4276841d0c811186032805b1ede3d240c283f71d623d52096c0ff002e040407a82ad03ca043c00c812d027215742b0852b0a522fa46a686610a3e2fa42304561820203fc096813911e11186673928b08c1157608783750c8e1f0425043d789be11c2096c017102103fe00b82ad02020cac07f8647025a04e4416855d055a191c00b8101025a04e40bc80f506ea00ec1eb84a108ae444a1ebc50f025a038c08082ad0c8e005c09c817901ea43ac36f86fb03320bd4161412d86ea009c00c8561180a0ab432380170202079407f812d06560f5c385838487af040401d848302020794156801701fe04b4323837507ae41843b24561855a191c07f832b002e07940808375004e0064096882d1056186c31d87d10fae1f643c187630f420e1401d83d70906496436c881d0796476440f8525898a10fc22e43d781ea2084250851b08ae345468c412d8c8e0dd414580f5021e033c05e806500b604ec6a48d59045e339c6a6804125161184250843b07660d4409683d688c301946a4823f00fa016c287885f0a4621040c283f710d21a843cc8285051213bc6a8866326f510763e884c5087e34aa1e8c6b10ccd0da602091ae81ff040407f8139015e03ac0bc8852825f06742b040ff83ca0dec1ba801702020ab4087812f06d2339c32384a11a9a03b41e883b307a634f46ab8083062203fc1ebd3311a8d03fe0f2837b00ca352407682ad0c8e2f9c5f583eb002e040407a8047033a07ec94980ff0ef206143c0841c87a301946a4823f017a009c00c835d0146150c2ab82151a8e011c0ce81fb038a1c0438290bb0e5e07a4132828505ea0af21b4c12f03ca009c00c925906f6339c1e98d5706220ecc1f58d4d01da143c20e81e19a221dea097c10103ca0ab400b812f01c201041bd806503c20ecc1a88d49266235346a3823f03f64992143c6c1012507861ba80270202079402080f500320d742a1807d06f601946a485571a8e35340ce823f03f608740e2870121764a4c1b381ea825b067411f81fb01260da4361812d239504be0708041011a0dec208837500ca016c013801906b60ecc09781e11b8635246a382870a4a356c6a6818503f60da2143c3d1021e14b4279856c83c30dd48dc412f86ea009c00c835b08221384013801907c2) (ReplayFast.packedGroup 6 0x4bea72ac41525f5392609281729c7b06ec13e4e3b8b56201271bc14b095938ce0dd8d7a9b6b192c6da4d878d0a361a436c86d0bb6179c4304e31a1fe38b681587d10bd64df2714c5e126b11f2e2d387ca9c4f192430c8e238b4e3602710ccf50c81387e16586aa8f674b8c3d94b998996130c5cc4e1d838206fc4bd4e1b95c62d8c1678bce8a7b18d429e86049c0f07040df897e95472a342638aa29c07137404f835307c91ffe30487fe9c031a4c979486d8c1221b25d2cba50986132c5cf4ba5974a131c5e54dff882a145a5b0cdff16a2131c5b04dff8986132c5a74bc79742131c5e34dfb838225e24ebc1bb13ad1446167901b1a6e1f3c288901d0cd537e6268844700ae014c2384df7859e1fba6bac60f1ae937d6130903a946f28d42618a369be7183c3dc46ab8d5618ea6f8d06321fd37be167919e9b9b16a43dc4dcba5461eba6e4c1c1037e25c26e3c4e12115371626284cd1731370e26284cd151537060e0904c88bf044c22f4dbf8226352a6dec5a70672362a6ddc33708b936e63d5874e9b6f015c1af4db5887e362a6d9c339247536be21581e29b5b13142648aa2972f131426684c9172d36ae08988089b47028468f4d9ba6b21eca452c60f1149365e0dd89ca9b2b06fc4c04d93899a1e926c8c5310c3640aa2f7c26f0c4617ba6c7c6490c32357a376c1910dd9362e30692aa9b1307046accd592035361e313867a9b0b10442d685d89b03182431e4d7f838235ee137827c9af307041414d73806600846b94d778d521eac0574d75a486194a6b9c327063220026b7c5590b1e0d6a6b6c4151ff9202696588089ad748ec91e4d6987fa10242ec4d67837e1eca6b0c4150fbd201e2d380a688c7201c2314d5f8c1e18f26aed24108c9356e825854a9ab309bc9bf4d5780fa01fc70c8e110b0a01fc03e88b52542157c7034d558c6618126a9c2f70cca23326a8c27f04de2b0a6a5ccf50c75351690f85189a8318bc3024d3f89ba0d4c9074d3d8c12182c55848218d0a208269dc00911c1237e00488de918f00244634d37859e23ea441c6090c1e220a699c18905dd34c60188021025134be0508d2d859234864268d20850309bc1404d2b885a035a694c11304fd347e68f86409a47188416786689a43184c05082c909c2300268fc4e10fa21e0c9044d158d1619ea689c6330b01343e3c487ae9a1b18b42c048098c761f4439a87831011340e9bf86409a031f44320486d8f721aa43e8873710da18ea67ed21b19e533ee3238d4e99f31ccc13e4cf79fba3d4c2898fde99eb21143e84cf3887e4b62677c43f25b218648fd4ceb88a21812674c627262d339e21f91f720da1172671c4512461332e91d87d0985f11440864c0589ce1fba600d18507c92fde01081d297d71a442964be78be219824dbc61124a924168308640819b033401a4903a43a1172480c05707c923f61a783e49007200c80d48fba20e406a478ce991d4a199475148eb8c12183454f48e586aa0f92434c05f24c12196004887690bf18a4302484d8aae08e2425c465258e0a0a423c00911a92086313867e9013117c403c5ed04fd201632486190c791ffe88286408ff318cc94d47eb80ae476a352c0dd235906060c086a486d303741b447e781ce4caa3f2c07d261d1f7e19a92e88f8f06143ef409381ca1f1a021c04301251f7626992ea8fab185497c44ab898612aa1e0c0e10781082612382088f8703ac3f3479b81d21f923c0c0390fb907160c581c483c713840f147798d264ab23b8c25924f51d96167866a8eb3017c3ea470b81b61f0a34cc68b0d310c560c583148e131a1c97e47058d0a41ba380c25120591be62af836c8ddf103c12a80d68db7080429346d98c92192c47e46c183820892358c1a303e11a760de88348d330b7c9884673837a16a43d9456d805e00740e945618c5e46fa2aec1a303e914ae30182aa8a5342a403a4527827e00ec8ef451f842e457a1b6c36d0d3112de207818d0cf21432259c6890cfd118631b82aa87a30ce419b89b6843700e410d439d905e1efc4164315821612ca156c61907a10a1e34985d8845f15cc98d421b81b6432c03941e5821612dc0ac41c5880e12d428641018a7e0e9c2ce40ff89b60b2491440b3a1c20daa057c5a70a91029e30d853125fe18ea02dc5a72055005e2af931e8013005c0f280a70012016c68e8375019e02f41bd80af08763b62057c37506f202cc270918506f63b6202dc009014e005c0f28101021e02bc0e2812d038a0dd402d83dd07b603fa02dc37506f202cc8c283b306ea0de4059813f01c60dec06780cb00ca016c07f8ef307a619847928f0301060fc4188823f21ce1acc3a987a3073a05ec0be84a31e2a3c9c339850c838b0dd409f80e306f600ec06780bd00ca009c00c843b01fe3bcc1ae85430aae3b9c78181fd033a44a435a90e50e0634340e291831bfd02be00480a7002e0794080810f06ea033c05e8027003202bc10d843b01fe0d6c2358172843704040578009021e04b62708172815f005c0328d2117c6002405382ad03ca0dd409680ff1a5e0f741f580af0c8e240c692823f043601946908375004e00641ae85571a3e07ec425421b8766198440280eb00b61a1c5fb8905108e05ec3f7412d97c60dd406780bd198e10ea004c0a7002e07940808375019e032c05e806500b604b419583790092)) (q (ReplayFast.packedGroup 6 0x2cd467b89af15bf08040fd8d70955b491404b82c9010a4c547b684df01ae054c237816c9553054c0b64a6f8592184c04a84d502d502562c78094933718dc22882770c0902562c680948cdb19b433344b79332139c4cd40958c260b2404a84df02d50f765cb8b5316d10ca627182ac82c712dc84a40958c260b242e8866109b613047ab820d041e16ec0f985d30b7e166404485ad0a6a08542508163047206d40e5855706520f74722809514de3d02553caad154e139c5544a6f855a43fc3df87cf059640741528f6d0d9a052c5c0866d14de2bbc5a384e71ecd19b66918ac109ce2afa04ac1f315be18dc1558f5104ee00d41858094883b19b49438bcd09ce2f4a04ace411ff63f647ff841d01be0fcc04a4e458942051c15d81690c6e052c69982af04da2e065c08e451e832c8458a8333161139166818bcb94ba296c1998a5897032e045cfcb2116662cac2738ece970343fc3e887831a0629742928a5e87bb0f745cf8b1717022ef65c5833317892e0632087d10f1e2c5c5c085ed04da11841758b2d1eda1b340a584ad07760ed472246cd81e21b325cfc4a1028e0aec0b48637168234cc157826d17032c5c6818f4306662a1a20ece4125ba3fea1eecb4107ba240c59143dd8c823d0420e8f428653143423b84730196062c1948169023e00d20b1c6130592174433084db098216fc2dd8f57041a02242d68535012e027411581630ab235bc195838b07ba0c6c06b8b9f09c63dd45c04b9f831e48c41754b81970219045c58bcf178a2eb475f8bd697031f443ec87830f422e042928b7b172a37fc5de4b8197962e7c5c085169f1f02848e84adf95be3dc47c78f6f8fe62c843c18f6e9f1f348c5634f719ee243fa7c1c78316d72cb42928b2296a73dcc5a94adf95be3dcc5b2caef21fe1f443c1852515e12d7e5b68b6b16be2d9420e90889f033a447a9813f1b193dfe7d4933b1b193dee02a81289ef30b3c5634f75972e138c1568b2116562c545998ebf16113dce5b184e716d12b7e5cb8f7295a72b8c56b8adf15a63afc5724f73855a2d4c5b44f719e6e1f443c18abd0a4a2afa7b7c52516551d4e08281070c0902561cf875301293db600488989ed705640b442b589aa12e2153c2b5054d3d9e1378ac0959335ec5644ed99db2348a7abc2c90462160c2ab81c9036a3d5c29a85a30812022c1cd85ad0592184c2e0858d0b1e17442e9924f0cc2078c11a84c109aa137c0b180970762009c018832501ae3d9c175818d24613d9e29a8613031e138c7b386370c0a09b45548f6b1eda0ab413e8733203a1e3433385df0c3e4b645e64b5396a62d8c5ae8ebf16953db66818bcf175a2e2c75f8bc49ed73da41568b329ed3340c5eb4aa99ed22aa41568a85153e2a4c75f8aa695532a1c5548a951d7e2a827b4caad055a2aba7b3c5350c2609e4539c4790c0929be5398a6b14e229b453784e71d7d3d6631d87d10e6a35ec5608abf159233bc55e4afb95e62bc45778cef15f53d5e16486131eab136c9144f5181960bbc1524f4b812e05ba7a4c45509753d0e6818aa09e83340c5544f3f8e3a1bda79bc2cf0f7d3cd626d9056924f12244934f33801221721b6c37b06d93cae16182a49e53030405f82f09e4f35947708f7d1f163e546158f3c9e4b2ba431d4f238b162a42790c2cf05f12dce19c8b729e2f043c78b4f1f89b6492276bced7044d3c762718bea96e70cdc5b94439866a4b6a218c68909b610e433d44238862108c06b4f1b8322146278cc69306093c5e04681729e0b139c7824f158d260c22714ce290a953bf62d48efc9de7182c7794f1381d61b1a782c6930f9e407484382cb220138c630c85a9038238c277ec60b03821aa476fc7ab0e6e0a0c13e810f0bd63b7c2384ef980e2359277ac4c909ce3a0487e866a9de7070431e47538ea61afa778c6870cf93bbe34393109dd303b4121909e9dcf027c0964d2984de34a26cac1c11b2937ee0df8dfa8f3f1eac3cf4d959b2a27da772c5310e213b8e0dd8261204d2e0620a8b809dbf0cac2a74edd899228da76cd0771af53b5e39487b09dab13242618b749da717b44464ed18992130c54b490f837a243a695c3370a4915960ef8564884310846954ecf9d7a1ef2766c33714f53b2e19c85251a1e154275ac26f1d693b26069843a9d8f09542b04ec5889e3502761c60910093b0622786049d7f0ccc20a907d0a493af63c887850a493aee2f68e3c9d7306ec1308f929d6f01440b84eb582264b2468246ed882a1bb2757c4d524913ab61998d8a8fc3015c3f0835a9d5713849244ea5899613245444ea38376340a74ec4cb10093a5e20884e30a2d3a560898d049d27138c33f4e8d84de0a425d7c19105f92e5e5cb8bae9d130ccc20a845d07861dd43c34e878c3a48742924e8586661492741d0630c751ef621f87bc969f007c019835a968f2d1c1998b4e975f2ebc26584c317192ebe5c784c7175d39862ef8d8a8c7b398439d827d0bce178431e4e81887e4ac273dc5e704f939e69a7800926d1240e2f685e112052396270809f11c939c6137861d051d2f2626484c517912ad630d8ab49cdf098417c4e6d86f626f2735c0091031339e2628ce695d3186430e861b15d1200601980210a6e2002734c4070812361a731c4cb09862a2a730c7db2401397e08c90a5032d397630987069cb318644304e57a1b2) (ReplayFast.packedGroup 6 0x46a492784810c2e2004793caa70fa218ec5a04aa78f062c8c5968b0b21aa2c5a400c7bf154e10743f9873510013be606a825b08760a1a5afc04f039a14e45af4e1b8d260b1c6be4ad381ee1a4c16386130bfe40d433084d516be1de456984a099ef0c941d84b5fa22e013c0e6803316be168a569c04f0d2602141588ad301460724182844f08a2426c01a4ad3818202fc1798304900309f41378ac681ef200407b8ad31c352ad62658d03156a33da77ac94516662c240c889d89c37137c04285590bfe14dc29c8471024a049c09082c3006a1bb603286ec95a7445c56985351ead2b4e88b804f15a6200426f8613039a14e40b5859e95cb3c9c25d4ad39002137c07b816508d10f761ee8b971c360b3c57284e715a5200607b880117d714d42ac48eb8c1e23aa48ccf411b15200640084db1232184c02781cd1dea3c9c5f54ef5885e491a745c461244e39b612b81f29003200448c80f70c2614d42ac804f09aa073488b859f0ba219840b08e679e4e481a5e2c621245d265e0c6850d01aa0bba336d0950cd92006400891901ee160c30985350ab2013c5a5839b16be138404c83a517891ef687f87db0ea21f443c7866d0f7a39bc4cb89a9134e3bd44d24abf941a282c6778a088f7b0b3c3328abf157a1ef45604bc5809e06d404281cd222e00942cf85ad0ba2170433080d702c22f141658a6f15f62be2537ca6f0f7e10743f987f70e6a1e3c3a88e6704fa17b459592d91665399e4fa8e6f132529be53787db0ea20be44d7826114292f16793818e96bf028c06183b0969714d491185a3034a0db2400c91901ee2002539c3af244519b630c90ff203e19b24ecce671a9d27161648230923314d448c49bd9af6436c917494d82a612ea48cc0f70ab208ac7ab48439086340c5304843855a340c2738a5e8ddb002456f88428db71fcc3fa87830fa643fc5af44fd8c324acc87f44b793b2139c4e940f78b0603da1e3c6351ed218120c0c6410fa21cd45648a6882c72adc4258bc481ef155c0b182151efe184c1e384db0d2217642d684b7249e49141e9929d01b23e942cc8f5517d605840b284e309360b0c07b82ad030229e45a589b5129a06ec77c4181928a26b41308f8081ef0b0c7d084fd0db6085c7cd8d651f323cb473b805d07d603dc0c046db9f02251a27ecf871fa6360c7a786db1d1512de0b182151efe0f1c34885d90aa646a426d8163042a3dfc5f5840f00a202147718255004a00cc241835b013213f406b43c78aae154c0b182150656023425b839b248a0c641e9929d018229cc15d81f715be26bc3248489078e24644ec8993136a26f44e2860f0b56132c37643c7a1fe1f443b983c694e708547d143c7934626a42d584cb078d27567b28996896f058c53983510aae275415d8215253a03040fb8adf135e0d240618373017e137c1758f7f0c26488c2d6816b02c2456c7c88b53096e3d947f987bf1b3a39b47f84a7394e646a27bccf7915f13e867ea8f95042e3f5a7b8cf830fa129ce4ea82bb0aae154c0b1832b25422b7c4d682151dc606c415d92a115be26bc3098f7112f211345394f7196ca16b49114b659ee22d92771c36d24452b7e56f8d6526763df24eac9d5010a01440b1821506a24a7405e855306923e825e7cbad16da2adc4f08bcf0c1e3b8a7c8c447056927560b1821513aa1c048d44ea38376080a5aec6410fa21e0c1568b5d16c72c6c2928b2496bb139c9ad8b1893ab3a8c0b18637042a3dfc0288fa501460d1c16585570aa60cac10a86132446168c2d6836d26364a6c22689d50f7e10743f987f70f061d445af8e6f16ba14945b14b5f93a614944e649d596be27543208b8b156e278413081bb1f2127563e887db0f061d4417c8261139e14944ea4fa5818202fc1774ea382c60144042909504da3e941a38f6910ca237c7518f629f4b09d410a929d0182084c8d44f9394ce06ec4d64f919f263e441bd8d629e4f11cc23c81a899d718dc675436d8b461704109416386da154c2ab8163248a0c641e9929d018202fc7d182bb03ee0bbc7934fa3a53a02f402880851f431f547b4c2751ed13dfe02891669e4f3c9c56f896e9eeb03d48864979889a0ad20b1c5570aa60db404286132446168c2e885d30b7e1704109802512f2138491680990cc2035c0b0816503624a840b184fd17d5058e2d68163097a063c1658a151eea1efc52384e714813dd61568a1282c7140c0b182bb029212824bcc21300664a84028929d06b602fc26f82ef0cc2058426f8489088a120c16184bf0a1a3c9c5a98adf12f625e4273898095bf2b7c7bf436d8aae0db27abcf570b3d3da613b80349ecf100421d4f65859e267a7b1c00910853d4612c81f29e87199c30f8b3c9d6301847584f119ed22aba722c5df08b933de31d8d030fb22a1c3d08dfe97a7186431d87cf0fb240743d08765125e2aec5608ab91703064426584150a392da60aa84be968f13242658b0c955b40443328ff294df19045a048f18c821f643d08b170996145c293c41516150db602880a114de0b2430985352446167c9738f55249e491418c92a1041e137c8c28aad01a60f9c203904f243204845a3848905863c9c4788b5306da3ef46d48fe11fee3d940fd852686db19947f88ff31fae3ec46ce8f5b01d6090c2af81fb06d92d4e7888fbb1fbe369c7fa8c2b1ec52d1e24482c31e4e))) (q (q (ReplayFast.packedGroup 6 0x26b45338b15082a3ae2336c53504522f3407b866d11cb0d4491687bd87ca174c2cf9115088a34fa336c53504522f3407b86130cda15647b681539696022c3de83ad1bf244540e6859f0ba617040a98e668f7b2d2c5af8ad3034a2e1236dc55904522f3430987bc8cdb08a429a88e50db646a49118ee3254216b40d882ad0f7e138c1658f910cd91b6e5d180f7179a08a47b686db11ca26d432c8f27075a111c0458357069214d45d180f70c26155c4e9859f0b5a174c2e082ad09c6054c25d49d38116166450c8a1d13a629840dd89a8943b296c0dd89a293a718244e94a1989123e8c16182eb17a63e7c3328f9493a716ac74e49b581ee2f34114846f02e5239619580f717462f3411486db21fe1f443e986090c9223941cd92230b5a0ab42718f9116c21aa44b8c5ab15d923963b98aed15e62bac2658e548db714d430986db0ab2239432c8f81088e37e423881cd123f057457248e582d6167c88a8801824e05ca3dec6610ba2167c88a812708d11b6e87f87d70ec60cac36d83570692200479985352352488c04485ad0f7a1efa400d0ff0fae1d8c19586db06ae0d24799853501161ef44008a0c8f7b27e47b487bc90034c14244891c8f7b1f544fc46db9432285c4b88a1d082a0e140388489123d1b3632c8172896f048c02c42298f7a08a45a0441d82964b321aac41509923a241e185e521b108a629a8bcd01ee184c4e988e506aa155c1f285d3230a167c1148afa86ab274c29a855906aa2f343de8583174603dc30983a9074a0f2c25b865916d617642d685c102d20e6c0878a3b01160cac46f84a1028e047c5b2841d09c611cc23c8f43210a2b7c36d441d91be1b344da82cb14de10744004a3b9476291c5208bc919f926d653c8f73136a06ec7ce4b6b875214d42ac832b02962e7a25bc3a902d6167c950816f038a04b408181291eca051c56f84b716a5274e2c185350f7a2f3407b89d3021e2d740da8b4b00a63dbc88a83ad0b3e16b42e985c1177a481c2718f430fe61cd41418a6696bb14d45b58bba93a72f3429a87bd01ee2d745a581730cb23dfc4e98fbf0ba617040b48bbd8116237c0a94b9d9fde3ffc332900096bb2f3429a87bd11be03dc5dd8b5d0116007c0b986591efe3e4c4e94b6b8ab201545ae4b6581163cb25aecbbd1add27e616789f8957f0564081812c956b268c26689a48f7b2f3407b8ab50f7a239691185d307c11ef655a86410fa21e0c29a8bcd01ee0ea43de88e5157e2dac19583e50ab2174c57d859e957f0ea43c182290ba60f941958b6a91cb1ef432c8583249e2ad41d48ba3179a03dc55f8b5d0b5a174c15683e509c623925aec5350bb2167c1e5855915f7445402981689593132428e4abf8f7a160c9278ab507522e8c5e680f7038a08a42d685d307ca23961958b6516ba10f491842298cb20ea429a85d90b3e0f2c2ac8f4f045203440ac47bd8b062ad41d48ba30c821f4429a8bcd01ee184c0b591850b3e0f94472832b1f0619043e8878307520cac56492a1249e0e9c0b7808b0736052c0e28afb157e1ef47b48ce31eca4252564c8470012149446b4ab5956a00cc0108d73039a2eea55acbcd0c262ad4911816b24a22eea55ac6410fa21cd42c18535179a03dc3098fab15a62e747d681b51f8219647df85d30b822c5c5648fc31f8a3c4455a84e3240d3f161368fa09f8734ec04581529f8305ac0b9859f00a644527d6cd3b15a6022c29a8bcd01ee15646b7801f00aa05cc32c8f939f26174c2e0815302d12e767d58ad30a6a2f3407b8fad0cb22e747df85ad0ba6170415684e3240e022c7e081cd004a054a7e0c01902a53efe7c981a50b3d2e7632c8ad3011614d46b7801f00323e4c2d685d30b820ab4271920702a7054c5ce4fad8a6a2f3407b861302d6167c7d691151f5f014c0b94fad979a03dc2ac8d6f00aa05ca7d5c0d50b7e14d42cf92851ade007c1094ac994d228544d781bb15913e8e7b48fa09e9305547a44fa1889a4bda7b8d15b09792ed67b8864093a73e045da441d883a1fcc3fb878f0ea239bc4e68cf313a53e4e2ec859f087603041094ec9817e3b225e6c4e109aa195c7c084df09c2135432b8bb59efe2b4c5dd4b9d81e2035a571cb7f179a274c5da8b9d15c60ccc0ef8fbe9747184c1638f550d260b1c30990750d260b1c3098ba30cc13e065a58ad31eff16fc6b49222974703dc5d184a1058e08d434983050ef20ac487b814702d13d960c481589747138426a8ba31e9e3d9493e81231edf44545af4f6597463d3c26a8693058e03dc0b4815903120c127a7c02f23e12e8e34982c70c262e8c3304f2d863200d2793c3191df335a41d84bbd863215625ddcbbd24452e8e07b82c7047213542708ba317762ef629a836d003e00cc6b74bbb81ee0b1c11c84d509c2488c5d1cd730a6a2d7c6b783b1003e2e1606a821296bf14d42cf85a30b7e2b4e6b983b08cd32ef45d6429d97762e8c1998b8481ef03dc34982c70c2641d407b8693058e184c14e8e1b098213542708beb06560144922835b20ba00cc013853706363b8c04b8231060a488c16585ad0b7e49cc16e82790c0a185c79387bf1ede19a2400cf93148d0a7607b82c70c263d542c19117036a03dc34982c70c262b4c70d84c109aa13845af80970ef20c142aa8801053a0afa400cef905961de415882f301a6063421d82870b5a) (ReplayFast.packedGroup 6 0x23dc74a882e948f0b1c2f884d5242923d631d87d10e6a002447a88dd092634a44154a418c5e019c2268501090128ee03286010bf20aaa50ecd710abe368250cd26d00ed27862de922293a7196411c47e787d61f9a4dac1391a2d037e0508cec8087037c02149b181ba45da1c2c4cf0709265e26a8f4892e3192447249278c1e34f248fc05f21911d7602f875c92330df401f80748e1f1c3c35c8073000a07aa481c13d0fce0dec82881310026000c8f0411b80fe046a478c60b1b9921363068d5c8f7b182c952468989b61ef434484fb0a59201626386a88f7b174c8904719a20e18ea2e3c5c724051a7e17182e101ad19ae273866a8cd3167c38085808aab021404583e2897f3da467544798c06489a1eec09907c10d1e7318aa282a713540a942b5898a36d2066c0c70199060609f81391a49058e0c682ee82a70ad425f84ff0316035a07bc3fd087502562c181530592184c7aa80f71746054c16480950302137c0b1823525420a9485c92188303137c72482c282c73db40a980f705921c6411c81c903ea2e8c04a91cf039606d426f8613089611c40878121024a00d413c85370cc218142eb85d108f611e417582bb16a6058c77a8af882c70bac79287d10e6a0a0c0c08aad14b222fc9b086651b3902562c18153059203dc690816302a60b2407b809504720a760b9816f020649f204acba302c6054c07b84d509b6210c32b8805012a00c42ec927d1d923daa0b1c0f702a634b40b1420784ee05620b1c61301ee054c16481630472072c11a81a50112081c46f8661053a1744481429d82c6184c0a982c90cc203dc11a820d1eaa08e40d292a1040e2e8c34f8095249e1ef42eb8557068e0f7414e8bad17ae2e2c3348d6c87bb48c43018e8a853b0bac14e4347838a05ba0b1c0f702a60b2411c81b5046a4a841038ba30cae130426a84db100a1a7c7bf809500620c949278f270bb23b2490c81590a1a05a4087816324620a7615d829c82c719a40b1429d87ba2e745718ff509ce0a72103c555109a054c0e481cb09c20b245d180f70a6a3d5c1038089068e3db401a811f24ad15560a980f705922e8c2aa8239046a4a8404485570392072c0da8613041a3d5433085d124463db4478890394e6113401a8155023e4c8c08648f1a49e1ef447884610c6e0a943018997090123c632087d1172e2a9c30c839b05d63d640b781c517962e723dec2bb02de18dc69981c5270d15562aa8ba309aa054c426869f098213543de924f073618645d184d509b606d432b81530a6a3d5c04a88050bb20c6422783ab1d92143490c9231173a3d645e5484d82a603dc421c2c9047115565d184c109aa03dc0a982c904721ef42aa82bb0a6e06d426d84d50c2618dc22787e104da210c2d684db09aa195c34f924f1ad217642408ec90a1915565d180f702a60b2411c82bb0aaa0b2411c81c90396184c4cd84d5028e05a40438159019600d2402c4d50cae3be434f47e18c6e3b023decaa71a011c660a982c901ee213236dce1f21291a7e04a92228a4f3af467944f38b8217621c2c4f3240d08a66e18a97098e2a22103c6131801054e1c2822902a603dc103842f2086411c19583a9176a2d02103c22902a62e8c29382070cd1149e29387e1040e2db452789e104c210747ec4527840e2db452789e1156e09840dd8f8b083b123c1614207942a23ac58b8a69164626bc2d584cd040d08a611483858906054a114c53502a603dc20e8559045210bc821422982a606d4475850f174608a47a083850a4e2f2c87f87db0ea21f5c88186191a96340c38c804904e609c440285ab161a268c44f8afd113a044c1308e6f221e0cb434f820505a61bec03781968a4f149c4b88804870b28245038333140908a6475822911d6240a114c50f04520e1436d88f10e33194487f87db0ea21f5c88187d10e6a1c9430c8d4b04fa2ad41388261221e39bc1138205044605ec16887bc883b054c5e680f706561c64217904707360ea448c8a1314ce2c8459589ad098a339c0dd841d1095246621786910bb216b478e82ac8e330cac0a98ba301ee1f845ae88eb0e32240e5098a670c922c8458a89ad0b5613340dd86a91da6246238cc50f21fe1f443ed87250ea208a41c286db0e3223c652e84cd14b51c663288ab504c2443c73781bb0e3238ac1118e751ac605ec16881a10f7b0374105813f1e7e065a36dc8050b56296c2d590ff0fa21cd45868a1d120609f21c2c3850a4f2bbc2668aec870b43fc3e88735100a16ac5a68a6d1362240c71e4229a1fe1f443c18a09140e133423289e50226123c48e4207837618f20a9c229179a03dc29a82070ab21ef411481531a7614d410385591e9e2f3430983850cb249447c0808b1ae6111c6fc8035123e11c21c2c5350db6081e0a9822906560d441038b41070a2c5c59a852707363e4427188f08a4f19043e887730b56132c29383c2870b293c5198a49130228ac32084150fae1d8c1c28071124d081e5d1822902a60d445af8ba5040e23944da8bcf149d26d630486410fa6285435485ab162d23963258b2c88930d24224847082a7160c0a9466d8b76167a0a9c229179a03dc29a88e50cda237c29a8229179a03dc30989b502a615624dac66d17462be44e992231696174c59989b51425274e195839b14262ccc3248b0914ce2c5420a860f0b56132c72b49b59612)) (q (ReplayFast.packedGroup 6 0x4a827c2cce101c603440d19319252e378c2ad85751bd60fe48f1926b1bc13e0e8618dd09f032dac6ea4f7f96a602046ec4f79850a07c27b9c5791bc53dc61208dda9edf08fc6ed4f6b8ba6379a370c6e1026516e66f583ef01da156c11d8dcf00be060c0f78dd704a2376494c87970b7219947adc4771bd107be0c1805f05123d6c87186a10e1a00440f74f5b801600348634f5984ae3c146eb4973810206847889324842f08cc10b820112e53d5e17b87a30dee3a7c6e74f4f847a085c1334f49827a373a7a1c23d042e45ac1324f4182fa374a79fc01103d53cce0bd82410f453cb6040824721c53c9e89292689ccf01946058b6b00e6375401b81a3007e00d48928de08f77376c10080ed04864a84133872d842e3762073c0e700ed1c8e7828dd701da1eec870879707f2018c169855b25424a5c6ec82572532377c38fc1831b9d0b4e1bd83f906dd09a611e808124ce085c391871f0e921cb43648e6705a609a278fc6b11ba93c7614d8ddc9cfb020473e4f19a4ba3742788c1ff19c13c1667086f981da09340ff837b0df1075e11f806103ae427c0cd81a1042a419c6ec4ef98402375277ac55f061a0fe41b84ee58592025c0b94ee38b52169c5194edb95ea0b3c5614ac595ee0b3c5624ed388f611d430249f9940627e450a447f88fa11fc8424ec19ef22d0275ed01b15cd3ae629885688a07140c4a64e9f81c643a274ecf69244d253626a894c9d331a1c33f43df89c20f7a749ce8f1b3d3a2e7458f8504823e22745c23d048e3e32744c0e722fe2ab273ac613229538ee2c085928837020471d430f861e39d20f0c1e10835348602886130c2a348273ac3b503c22ab2690c3191a412ab61da8aac98bf04f462f4e7382fe45d2733c2490b6d3996857875d1cc7004c1b543db81de0f6c7b34e5f8a1a031406b49b3859e2ae24c3c9871b9226ca72dc5ab0449395e3248b0a83ab0d7c01981d49cab007c019835e9aab11146aa4e4989ba0d442aa40c9810a02248d840c58192031404580871ee138ee123891e9c5b3d6c09e8f089c5704ec74c4e29818e031442b82e89c47022c04485a29c3f11bc1af4cf5837e33d487f4e1d806600c413c4df989be0b1c72e414589ba0d440a2922c9b9b19446004dc38112022c8d445398a7207249164db58a0245ea6b7c5790b251c2e888870a9ad735ac54f4d6d86f631e26b5c3391525358e3d48d5da6fa17ac2a64d4b8b4e2b4a555c0e701ca32a24c7c98f155606f44f84d4380ae468c1af4d3d83fe31624ebce1d13ae290a3bbc5a707921ddc2a84d3b8bd609f2696c42f06b133f62d48cfc9a4b093411f8cac9a430f4c1b0491981ce246268ec509262d159631185649a2f14ec2e5859e9a131854164907499fb07045694ceba476485a150c6050b0242141504ce3803e463a150c257054207c2600c1bf15a512fe25f80348cff18bc285867e97af0ccc26685a71ad52f4e207840723cd2f3e2268cf6979b05fc0bb8d1c8fe30bdc12087f084cb2dac10082649797185426886609793139c6a14bbd8082037404785ab09ad2eee07a81791cbd2ed632f8234975b283c4f281bf12dd19b629d866c97470f3c0269246956316ec8f349938cba196c0b646f987f21be24bfc9dd132607044bf4a01837606f455849e393c629540dd8a0093c706fc0de89e296d700f45b54b9f83fe1c3a5cec2c702dd2e2e94d8212863b0c741ae4b85a536419a132d12704c92db62b8860496d708040394b5f807201d2460c01d16bd060646081811a112d86040807f1c112d7e018835c96bb0b2478f4b53835609440f84015801e00540eb4afb87f60fbc28b429380be01841494aa385262a8c02f919a95cb0ea48f74ae384b207da569cad30bba38a2569ce2d0c752ad6072935700ed2ab61f4841a83ab015c0ea4aa78c164a9c2ee85db1ab52a8e1478293030643aa53cc62f0cf61404539c407076129be26e83e48b7f35a42df859c949f10cc8784a49875e12e2523c2c51e3126f602b8b648c4318844de48f780ba44b247ac579071523860c2852e91bb022412880d691a30fc4188836a8367084c0d9859c918f061409a48c1827e04f472d48a78a6a167a44cc5bd0b3d22261658e9290bb039403b48418ab2209a40bc4cb1c45185e42086171ce604f47324617827604fc76d42bd89922022013c0270c5222ea013c0270046006431c861710ba205c4638637090a0af49b3485d804e185c24988c68c2f22b400486170322204424988988c2f217430b863b0fb61d4417d82cb09c6455c4448d371181222631b88889123132c3dc48838fb61d443ec87a10326146c438c0ed05f9217601388950c6e18bc30b863b0f9e40744448765118111b61cd859c817b137c834402790e2009c314848511bd009e43886330012009c24288dc804f18dc43888910012185c242888f04de009c05e846d021e218205ec8710c5218bc4418009090a238445685f1019e02f421d88d1099638ec42e82c50d260a1c33085ad09a20ab427388d6804f18bc24286290be2229c0138019012a0d72453c32b00120d4426e88db014e16a474f885c9123121443248718c5222ec43888ad0c6e0024453888f1122124c2648dab1019229e30b88ad0c761f440048629110618bc319863704de23d41638a47114e192c47b849311aa025421f8ee511b523de3e887831e0a) (q (ReplayFast.packedGroup 6 0x376c6ec8f111eb209146f387130ec24a4477a8de5207a3782252c2a31bae373c3a280f304b609546ef8dd903060a248a242ff8546375c0a88de9002e37446e7874501e612d46f280830afe0bfc6f5825b1bbe060c3ad42ff802e37440a88de9096a379425182a31bae075c6f1855f07410a8e15180171ba2042c0848b6c85470a8c6ed8fc31b9e095c6ef818304a23764040884e8547005c6e8810b006200740118029005e302c0f881f30ae20f1a126c0230052018406c81dd01ae10046f34151805e05446eb824d04ae3de40a88dd7049a095c6e7818503ae378c00b8dd1021604243a280f3005e302c46386e50ec20bfc35080810106003c6ec8de506e2156c0fc859b0546181217fc02f0de2156c0f9424d9bbe075c6f180f31b9e093446386e50ec21b7c0a88dd7030a017c3a2857f0d423cb47c4424d82a2375c14281d709c6005c6e8810b005e1ff40fa41519bb6054467042098abe3c4400a41519f86373c0c281d71bc61d140ff80150abe37ac0a8817f8102020c6ec85991bc905466e78745030a03cc7e290ae802b47d400a8370802f005c6f58dcf02fe01fc0eb8de300be1d146ed8fc30af61b443b081510812100c6f28de706223dc41b541519bb63f0c6e7817f0e8a01fc02f857b0da21e641268dd7041237741448ddf050a054400b8deb00c21b2c6f482f31b9e005c6f5817f0062018460586630ce213c427784a3094a37941d882e905fe374c3308513079a379a2bdcdcf049a375c10482891bbe0a146ed8151002e37ac0eb8de300c20fdc3658de88413376c1268dd71b9e33843e68dd282a33f0c00b8deb049a375c6e7817f03ae378c3a280f300c2096c12a8ddf1bb20a24104857b02a20fdc1f584a31bd2379c2e7852321e9005e2bf81d71bc60fe41268dd70abe373c0bf807f00be1d1487d86d121461d846ed8f11002d1bc60eb8de31b9e03cc011802900c203640ee80d71bce10041fe8de90f8e3792126c57f02960934378802f0dea15ea378c1d71bc600bc1fc8deb04b21bc40fc424d8afe15c42ba824d03ae378c6f583f90af7373c03f817f01e61d14350424d850a2d4c2cf41d79b9e30bc3878dd71bb61d147e1824d1f06156c67081ff1cfa37646e7857b0512377c14281d70fc601fc17a8f188fc73f0c0eb826b001a1f8c397470f8af23e0a126cce11b9e1c3c7e2824c8e1f3e0c2bc8fc91bad093605580b51f06156c6e7874501e643ac828870f04993e4e6ef92731bb13e0e0188f8307220dca7c1cdcf0e8a03cc1f3840b080a0ffc6f48de51bce061404181dd215e3f14670457b9b9e1d14079857b07ce102c20283ff1bd237946f3818501060774350457b99c2376c018839108a20dcc6e780f308ee37a40c2813520a23f147e1855b1b9e1d146058b9f1bae15ec2be81091bd637441fd811a985f05e46e9484f8e8a03cc01786a10deb0a140fa46f184ee30ba104c6f5060e1c84378870d03420a2410481e904c20b5200bc84f002d3e063cd8dd28aff3f046e9457b8af615fc3024b6d981618cc5b647459f9e08ec01781f11f9e1d146f5824f1f253dc61bd8ce08e8b3f3c11d802f229906be33b85970c0906b660581ad035e3b4a16bc6631ba605e414280d91bb6096409e8ddd0536377c7b882f705ae1d142ba90ed252e3e027b9c13d02f2000c877485d87de093c871475d83fe21721cac75d06d509362bc8dd680c333840308375072a379c0ee8fd11bc63dcc6eb80d306fa37841c584770ab615cc6f48deb1b9e242c7d1824d03de046c6ef81891ba101861ca8de700c20fb46f48fd11edf11dc6f1406180c23382294c24b03dd01866e983951bce07747b98dd700c201fc000800b1ba206246e78ddf027a14a48ee40619ee6375c7b783951bce07740308f731bae05d47e490b483bb03ac6e9406199c2156c7e88de3072a379c7b98dd700c205d406981dd1fba0dcc92783171bca020c94186c683bb3dcc6eb824b03ce07746ef8fa31f8e3e0a7eecfd10722378a7e8cfd11b9d3f561bb91b49fa30e546f38dd307d603ac4818ce0872b0e54670490b87ee3f546f143959216377c0c48dd31b9e49c41ca8fcda0a204c21cac90b1bbe06346f48fa31b9e06249388dd301c60e547e68de31faa374403f8f731bae01840ba8fd101713f561fd83f31bd608bc6f24fd19ee63f3e7b78dd69f9b242c6ef81891ba201fc0c68de91b9e3e8c7b98dd702ea0fdc7588dda872b0dd41ca8de1007e14a468c422f863e08ba485cdcf1f46242a7e5c5d31bd5242e7b98dd712163f260ff8dda92173dcc6eb8175121603946ed4fc7a15201e27e1c0e91ba53eb6121826a9f5703945b54f838312374c7c18dce9f273c746ef4f858af207ca7b9cdcf1ba633847c980e3027a3dcc6f58fad034606ac6ea8dd9007a01cc35986bb218a1cc47c28fab1bbd3e160ba8fc29ee7338409e8f9d1ee600f47c28dd49ee704f47c98f7301c605d47e3807300164a7a7e3cfa300ba3e4c0ba80e31ee6448c8608dd1049e06246ef4fc5827a374a7c9cf931f4633827e1d0eb031249c27e0c0e91bb53efe1fc8dea9f273e4c6e94fad81a245327d5c51f1bb50dbe372876106dd3e8e7a48dd29f3b0fe41fd8f5b9eb6378a7b9c28516a63764124808101a207c40d18dd503ee33843f483f91ee53e4e6708f851f1b37541008dda9f13003c6ec83710ab6) (ReplayFast.packedGroup 6 0xa146e78ce11ba60bdc88640379b9e060c00380d919c201743d186f71b9e060c6708dd31bb60bdc74f4007800e00dc0598de2800f06b46f3817f006e378c0338ddb000e375c11f8ce103fe3f0c03081dd1bb2075c6f0803f06fa039c47b86b30106003485d8de503d2101493983e683af07746ec8089035a379c0bf80371bc6019c6ed80071bae08fc6708fc300ba018418b81d721c6020c6f2840524e6035c6ef82550b7200dc6f180831bca10141c541d783ba376404481ad1bce00dc6f180671bb601840eb81ef06e649cc06b8ddf04aa16e20f7cce100ba376c7e180071bae08fc01b8de3080a37940ff840b1bd24a34395826b05ea07746ec806103de377c1048663243108266ed80071bae08fc7e18ce100ba05fc01b8de3080a379404186d10e9210342db8dea83df376c0038dd7047e3f0c670805d006e378c2028de503fe102c6f4928d04d107760bf8ddb000e375c11f8ce11f8601740d092990e42082a0ebcce11bb6001c6eb81ff035a379c87680e71bc200dc1c48de281cf00fc1be80e6835b3ddc0d68de5010600dc6f183ff02fe019c6ed80071bae08fc67081ff1f8601840ee8e7d03ae3e4a0eecddb000e375c11f8fc3035a37940418ce100ba05fc01b8de303fe156c81f8de1007e0a8a0ebc17f1bb6001c6eb823f19c207fc7e182ff0fd906b601b8de3035a156c0038ddb03ae377c0bf8dd7047e3f0c0f78dce83af00dc6f183ff02fe019c6ed80071bae3f0c03092731bb20e3c927855b12e602ce23b80b2835b0e3c927417f806e378c03380611f3a37ac0bf8de907da0fcc6f38de5071a433c2e2924e82ff3dbc01bc0371b9d02ce7a08de8806f30bc6ed80071bae08fc7e180371bd60fe410440379ed60d946ed80071bae08fc67081ff1f86018437c81dd06f60fac6f580b31bb2022412a80d71b9e30bc3fd803681673ddc0038dd701020fac670837b1bb608fc0ff8fc3006f01748c440079bb63f0c6708007047609641288deb1bb206b46f383ef006e378c1bd82171baa1c8c059855b0b6902ce6708ddb1f86001c1288dd904ae377c0d68de7006e378c1bd82171baa05fc2ae4037806e06b46f3800704b237ac06a8ddb1f86338447a85791bc2493c14f8de4806f001c12c8deb1bb606b46f382511bb2020412b8ddf0476031c7e18ce106ea085c6ea80b306ea0fbc7e18ce1049a068c0328ce1002a00dc01f80351bc20d0c0e940b39bb60e446f182d31bc2338400382591bd60dd40d68de707de01741868dcf0166075a0d6c399035909a63958f80842f00f410080770d761cc47a741ad800e094412c81ad1bc615e48e9924f064616920d6c00704a2376412c8deb035a0fe412b8ddf1bb63f0c670805d042e09a46ea42d399c208046ea8217834649aa0d6cce11bc20de40d6800704a237646ed82d30aba085c6ea42d399c2001c1288dd904ae377c0bfc17f1ba5093638f88f6835b001c128866c800f019403080071bce433c6f2824d035a378a126c0071bce019403083ff01ae00b42bc838f23a506b60038de700ca01841cd81ad1bd2100446e85d30b4106b60038de71bb6174c6f58f4104860c441f880831f86338402e90e321c20dc41218fc319c201748f986b30ab64a5c6ea8fa316d5001e6ed8ce1035a378c1f5824d0ab615d46f5824305a6001c1008dd50e4616d2003cfc319c20b5401b8007007e00f43e28de11baa1d7c2ab81a30e62416c0e842d399c21acc3ab82d2849b06b46f18ddb19c2018494b8dd5007a080416a86bb0e621eec0f9824d26010f9e6ef82ff8512373a16bc03f06fa3a2216ac37b01cd0a8e7d190c0853f0fd41be830e84cb42140f942458486438a0eecde31bae08fc03181dd07ce3c146f58409081e37946f4808306223dc4122424d9bd610246f2840f1bd23dc4188808300c607741f381ab1bb208f4122cf410ed906b60d68f8483af077412b825104b2377c6ec8deb0306020442e417f9bb6091c0408f491d4e038c032805d002a05fc1008dd51eae068c6e783e703ae099403a82451bc2015c126426587ce019400a8037007e3784126cb6511ea37941f88de283af0bdc0eb424586ea0de44858f5a83af1ae437e8e9e82ff3d2475382851bb63f0c00a8f1d1bbe0bdc41f8ddd053e0a646e78e671ee64a7a0a8c38f249e474c191859c815705f494640179ba6338405580171bb502ae05580150056006c016808b1bca0fc46f18573071e4c7200bc01700c201940a88dd68157374c6708ddb002e0f9c03080d702fe375c0eb8ddf01560b5c8fc82851ba60bdc6708017016a0f9c0308c0b0a1a09146e8911f0dc60c1c16a8dd90b2e3e8414c8ddc8157377c17b8ce1002e04f405580b70d6237542ba826520321cb2122cc0b0489075e6e98ce102fe075c6eb4245838a37941f88de30afa11fc0f941d780c219e400b8f1d05e505fe00b806102a31f3461582850d96377a00bc25904b6375c6158dde802b01846058029004600c46e781d71bc6005c6e88109021600541f383f907ee0fc41f58deb1bd237946f384b5076216543028675038a374c211825904b6375c6ed8ddf1856338200acdcf0e8a03cc00a8deb02fe374c6ed8ce1027a33fa00acddb03ae378c1518dd70abe05446f48245049a373c3a28f11185e0052122c2a31bae075c6f18dcf0e8a0bfc2bf84a51bd6157c0f78ddf04a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11542298034883f0fbc20f436f87f20dba20dc18308350e063d687630f6e15341c081fd0ad134d602781d29a3719245a04bcd979a34d40bc8d1a9ba31504107859e9b9f38ac6ce410d88aa0432377c0890ddd36ee74b92209b6718548dd4d95940226b26b0cd951abf26546aac1bd037e27da6a6c16902e613547b24d49a0a645e26a3c03b01c604fc0394d1d810208f487142098b5209840de8208946328c45d385ab149528c62d485a7146133ae1d491e699c3139c3fe457f8afe0bea665c64b14bd30be2de8d8698570e6c5584c0b8c5e0c5c14a83728d4f010c86986a6936726cc58547458b4e1d12444c79d0e9a0644444907e8d5b1ab447a4889911214625e5d0c513692e7e20483b096db07fc1a94b6b84b60bba119d2a104652d862d3854a96bf08342d04aa988f2095c29540c7818e3da431b90bd1d3926ee06d92c0937318042d949738b36181248fc24b048e3e9a485cedb1675240e2de8db4852b142414a479982ee1e62371c5a70dc523de0bc911e91eb13246dd48dd8c2a3552463c2c722691f261f887c885a71a4c169487f87d63f52290c68723f90f6e29083da90bb036c5af48518c5e3472427c07d16c10d56306835482a711340a9463d8c1e18f241fc3ef1dd120e62d38eca8d8316a4360483785c23b1a3fec4c91d7d1fee16282388fdb135455447e38a1e3b723e6c4c51d0114f613a853c8f8f132c6b047c590fe14ba3ddc1cf03a606945da479b80a6420a3ccc0dd032d1db602f818321f51d9e028831907a60d723b0c18924e51d7e1c69041070a4662295c5fb0a551b3e0c386650d9d1d6e9b590048e97095c0fb474989960ce467547458c121aa46c087ab0bba4bba253c517094e10441cd83de8e5b332c320472b8596291a391cdf90129141628293168e43446c11c471f812e03c2389cd810c76178c97f470f8592492237cc6731b72443a37ac2c924991bc634a86e5858e0c22371c4cd1b651b362668eac8acb14c42b246cb8c1614c42d3904b25dd1aee29892ee83bb18540ee46b78d22136490246b180ae0752350c35906be014482346999c5a367233ac07d00ba036c41b467182a60eb428180d68b9f182c3068b768b73163c04a43e788de0f9a2dbc0551c3d0c8670e8320855318ac159869905be162415482a504ea3d422d9c2a90556095c13245a59e8e3bb409e8d708b2b095c0fc41ab8a6206aa2bfc74b051d152e0df854a8af7140422692208a97183c3d286530f5a1cec2a545718b5207043d487350a9734ec2a5451f806e17fc572414380be01740a144f98992357a277cc01134112be349800c894b458c2d1447f899637fa230c2b108c1108e1f58902882705e40cb440d882613a46f843ff8d3e3a642e3438f8aea2b8a1a9c353071e270a1f3c0551a620d7a1e8c33914f90e3e4dc8353066626ea1a9c3d113710d0e2de869886472c0c0c88aea863b08048ef42ff87fa0ec216ac05d03fe08fc86042d3858a2f2a151c5bd053f18bc778428989f22532134c03304260954080424d8c5a189c2c94245848a09346a681fd1e89093610081fb1a91091679d8d4703fe3ce210bc02f003a0742104ced70a9507c60c6874083df1a4481241dd8d22494a0ebc60f207506b62e091b283570ce4057417f8bc640aa073c2c902d902d61c88579249d02ce0c58158815b488c18e859c80c303a484f40378752168a00bc4df013e0d4c1f1401581d20912006c2c70609002e32b86cc800f06240b4400380a22d92000c001000e376c07882431f9500060008ddb19c207fc0058dd68003000400380f1001a37946e980151bc6373c67080171bae000c35990c5217610dc927855b1e7e04c2006cdcf07ea0fcc00640039ba6005c6eb8dcf19c204f400380f11bb6000400a8de301b201cc01b80031bc240fc2ad8fcd173d005e00b800701823c7c6e78ce1027a376c00b800701b203040308b6b0d761cc40568dd90a3e3d0c6ef40ad8d761cc435987671bb6005c00080151bc6001c06c90192046156c6f58fad0f360bd46ef8f290cc616ca005cddb000233840058ef8802f000414280171bae373c6708dd30f9a376a00bc285016a373c00380d919c2002c6ea8dd31bb604f49948b6a802b373c1f583f907ee379c006cdeb002e37a2005c1a3000e03040f993190aea3efc6f14001801600046eb800d1e3a338484c8f8c801b373c6708fc51b9e30bc00580011bae00346e7800701b2338402e90c1000600f448f8dd5050a06b2006c007002a0184040808300fe37646f28dd10356419c0ac84af1dc900066e78ce11f8a003400380d91bb602b417a86b7001a001c06c8ce100e63ddc00080b2815b00340058dcf015a30bc059cddb1b9e3ac467040ad9b9e001c06c8ce1010201fc0568dd91ba22144855400d9f923382005cddb00163384006820103fe039c6ea81a31bad003600380d919c201746e78ddf03060034871870d0dbe02cc6eb828902fe004498340b380163384059803d1baa06b60d18007018207c2059cdcf1bbe060c670805d000e036400682a2806f338401f80b2801b002c6ef8dcf000e03040408001001a376401b8dd5034a039c05986b3217605fc3588dd682ff0a240f440e7800e030467081ff03e2375a059c00701b233847d18072806f002c6e78ddf19c2080401b8dd7051220e201bcf7f0017377c6ed80370016) (ReplayFast.packedGroup 6 0x21f616490d690ef120c15a444b9b222a0a1ffc85107fd0026004844a8ddf002437744538012114a25fc009097d1e6e004879a818f00240634671801219c23b0c0090ec1129600484a4835b00240d643ff80120ffa433c009219d000e004800290cb00247934855801226f21e3c009078d211e004920c9077002472f469f80121a7a2e3c0090b8d054e0048152906700245b2482f80123da2210c009084120b60049272904f002482440d78012035a01ac0090069207e29f8ec48bf70ce44a7450584a6148215ac2b509aa18bc280870925e112ee00482c709aa1a1c2de92b90cc217c42f985050a4234542ce869f096a264c7a58b9d17461762259c5bd0d0e455c33d85fb0bf218c425d925d113110c6004863109660b9c21844f78012219c27b844d0c5e0a2421848119b16177c6c047ab960e170c6da474991e22812057c4cd06721d242ee85df1b9602ba2f7c6e3242d173e0df853104de17bc67c42b595fe204430882b50d0e173c81c8027160a2c045028589098a16a458386a90f5619cc4d044ef960a2c2450285a909de2962327c00925c216f440f828720b210cc21283cd0d3e193c2ce481190222ddc5bc8827144633f453e482b8a8e340a413c81d0569207e00492b90b7a1a1c2f885f30a4219ec44c85bf0bb206341299130903b0024164868720724aec96985f30be216f429085bf041a1764527867a90370b2405080df02e20e6c71b48199562164a334c53b0cd1204615a8b0516022c242628811140a16a47798a5890232c04262843f0592368a406c2c709c226da405c2530366161c5c24067a386019c44c42b5856a2bf2150c0090e121d040c685c30c5a1a1c29d8ab10cda2f4c8208587076249cc68686690542008473a865d225e1762327c5f90a410ad65828b0115fe0ce42d382b48c2f1b8c68045878bf633dc25891c48a8b1a84832439d8d0e240a186cb7916e62e1a140c00908a6292401a41cd8012458a067c3391689019e29f8a72804f29640138b090bce019c39a827d019e06ec4d040cf8c962c0426a8e570d0a184400c866080cf019c5818e57004e2c24342864f0f3a033c271851708224aa2067ce57004e30bc5844067804e123458440278c962c0472b85e70bb6019c57f844710c218ec08787d107ae1dcc1958501004d019e3258b010c9e17942ed864d0c7a18ec0da87d10f0611741958beb160a0ce47798afd140a02843ee4065891e24da013c64b1602111c72b864f0c9a3e44910839b15fa0f0c012c41100471a1c954401985922812004c065091a01942488027105601940128023003200244328f6311b606fc24384950252235473581131ced009e0138064804b01940338025004f121c0134067819e073441981b500ca019c24684870c5222b49a984e3090210f422680091032235444788771daa044c22f92c70501033e032848d00ca033c9a941cd89220192012c065003200945ae81cc86070c3419e406580ca20ea159c5a71009033e27188d881971a4c68440659eda124c06582b30916019426088ad057e20b42428303103a207c270881b019e20bc273861919de3b0c1db8e82819f0d0c2a240cb8566122c03285450046006409b82bf090a04a4181839d01960b7c32f8657060a1512065c87d115a033c065858711090e76242806509820e7445045878a1a139c30b439d8226202445d430389aa0192159c02300320acc09b848526cd0ace24580650cbe195c2a284850926202c40e882d09c2135440d881f06060b2c159880d20361f443e787830e7a14947388339268a161c41342b38a8a033c065932f0a1a2362032c48500c909160fd8bee8303241428c406580460064032849302520afc9a7881080cb124c1cc8019004604a41428545058e0bd400c80250d2635f40e9806510aa198460f8c5717da3dd461a40658a8a1a4c0328287148e0acc12286610b5a0b2c1ce806503020adc61c81ff17c50ade09e813917bd0ace2a285bd050d009e2a282b7056600240339353004e138c2488481108e223c4328e6b089a3ad446b45458a8a20cc88444d189a248d244ad0bb0d661d72420c4a30761146e0c8851a9067124c7b6482b8b1e3db2402c64b10091d262d387488ddb169c2988d768a8b237c2a2882b103a1214376482b89261bb22a2c54511be1bb4249880a8a8b237c3768dd7112a122c2498027115a019c032882d0a8a138c41986190c3a186c417880d10560a9451d86791a2520ce2648e830c761f443e787d90f061e3c80e87a11bb620bc520881f0c9610fc2928d8106560efc253881a8a8b1324306806711b21204419880d087a113430e826f1ab2406c40f81b50fa2192c74387b90e220cac2a288409bb701943f7876505960a9440648df8dda121409b935091b3019c032852b24611bb673c810f1bae237c011801910ca1bb44238ddb02511bb644a88651bae237c0048483091223646ee86ed111d377603282a505964c0a376cd59036a1bb26edc8090992123c4564dd988de3dea6ebc491003200942c681d30dd9375644985ff2441374e02a8eb684ab16742d1825517152f3e3238f8a870314c41c0484b8ca2212a4ebc2e71d310ffe1ff869f053d263e4eb898e872b10145e7436f85d23454179413386de04ca007ce65001e0e522b4c07d0106384a258c4b1080e33da225c44b08e112fe3f084be88a7)) (q (ReplayFast.packedGroup 6 0x387e34385bd0d071a0c33d4e1389922cba6ffcaf309922bba5d4c4cd163528be2d385a9145d0f7627083a907ba19c2537cba90b5629321a5c42b069629ba6dec4cd1b790a2614480d692a3493c6f4836d80660db22fdc9510bf6255a6f5c5db0e252af6485833715792efe55d82cf15d921366a78deb1eb914fe3d2884d1b161eb497644ff8a7e09a613484fe86db14fc1b64bb78c92192c5db4ba79bfe2e9c5df4abd96462bbc1678abc974f0ccc19b8ba69bff0cd419b8b929bf306b42d04deb86f23d7a6adc60b1ab537a61b9931b249e0354514436d86da16726f3c64b165517f62fe8603031a120227fc3a70b450eb61d684fe87230e442404dcf9b9e3c225dccbb906662e825c7c335066e2e3a6f2c66d249d254e4a9895b09ce25526f1c56f1da5378629d88dc9bbf00c41af4d4d801635341824ddd8b7619a21c7cb53071e229a6e4cdc91ae1376e02b835c9baf19b445385929b933ed41bd8fb88b43167c2d0808b03990f3602a835e81ef0f3407b4dc59f320dec7cd41d58aae07526d9c26b224e01ca6d8cfdb1fb20de46c64d91807600e4000419981c606623adc75b1b2236c46d24da380e20d4a6c8d36106ee367a6c4c0d521a135fe7cd8da503fa3ee26bec715040913ee30687a50f5a0cdc2a485e91b1510c627d8430949f13546be4759908e293a17bc2f70eb23baa6bbca0b098a28225acc2b5150d19f61008bba8a732d4419c8b5884b3096433e4145828a0d4429c81cb001104966828525021e0492067c335019d355e064913501ad27c64f684c913e1347e52e84c914c12f1e16480a1178d34360df8d7a9a07163c344809499f32b8c2ec4c2fa69e244255ac1ff15692f4e0ff8fd693cf37244c381bd13cd235628588d4902316ac266833310212f4615a8b7a883f03b420f417f8bb605fa211c0e308450a5631782948ad301fc2b444a78986129a5e3c4c91a3d2eee02e90c09433017450c42d581ca0b525d8c0fd1ce50d5619983548ce31134338431d807a0c720bfc64d02fd2e8e0748f32973b355c42743238c720c8a5cccb99178d2e4619b833512b92e2648585a913f12e1e19b8335161926ce5e084c917a1206e59784c3164d1f364d98b1909862c6a092c32b1035039e09284df01cd0536682923f029a1f32548ca91099a2a725c1c6590461100e200840306dd2de64b48933059e252a55ac23f15692dde285917a967f35ec5614ac5958a2cfa263cdc51722131c5d84a3b963a13345894921924228ec5d04b739d4a2a642668a8c96d7030405f82f3095d1b3e1fd86ce96cb397404a4b5d965e132c589481196922042399c7330e7a417a5a4c5e508b9018680d87db0ea23cdc1fd8d371e4205f403048618c3a09bc0898860946f4b7c5e281391a6d0abe39a8e32840f081c15747e38fc628dc2628a3c8b9b229c8d485cd07612c96950823085cb026c1f0411f85ca1724777410d823e0432568c4db0d2a41a2542c6130a6a266a541c18d0a192a060c48b6a949f20bc3ea4a498866109406b48178c32192440b48918b4e2242267c4cf0cc10746019802103a111e623c8264948311142404a3b899a2ee2281c44d0a0528a60d985a0942f0b1c78a49fb9bf626324dfc2c50e41109e213843701ad26f61188d35046926ce26284c91649264e00e809d1a99253e30c84c309ce3a0a493c4cd1b5513d627a83ad097104360aa810c9243132c2648b9092270b7406b490594fa131453f48df82722eea1e4cb0906470c8c43183c891b71a4c44cc4df21190f2619183c91572236c87f87cf203a0ad45828aff1606237c16587ef0cd6138c58084d5240e43dc0578afd25a6226246fca471131236e15a8b89150e35640df89be87930c8c1e4849b057e1bc21e4c323120a2c141e482cb148e28147188a5887932bfc26d82c721fe1fbc3e884e30ee61e0c70086b708222bf42d38339099a0f2478b84648e930ebc2ce4323856a235c55c874915d6120c2448937064623ea3a4c2b505d6235c55c8905160a2bfc46f8b03203613243e8874914b2363c15e85a7021e236a3a4c0270e91237e26d8a59122619442d385a91b562bf45028019126e028491488df02e5244e30e80270fde360427184cd0d6e2bf2482c2b51615240e16480a109c205ba46fc1471961236e92b8afc91b31a54006481b89c2206a46bc9b315d5228611a81a91a691eae30592be856b0ad424387aa8d071a1c2de86830a4122161298066817b1a1c05e47ab8f561a1c15a80bd8c2a02f23d5c7ab161121de3438d088f5722143d58687056a255c4958877124222842d3894f059236ca450cc01122521de4958cfd12ad202e165862f23fd1eae43b880b056a2c1458486871a122814328868714b22c0c0e084c31b221eac580480b90ee1a1c15a8d0910162c142d48a049017202c15a86871a12249c01388a10ca61ee439d87d1203628a46bf8a849143009c9408b8690170ad43438d0910161a1c58285a9142e27ec5148a270b7a4c44165930490170ad4493880b0d0e342426f80270c5e111446b88a11dfa1ffc54248d7804e285c77e8a6a9143009c4508a2690171a1c0138b4915a22e0c31888a08d07202c033462d8c5a172c34148d58a12035a45dcefb1dc2080469342df85be38a434f48ad821e495a450c7b91111226655c8a051b122962447ca81099629ea442c4890569) (ReplayFast.packedGroup 6 0x33f418448fd89c2027c480483789c2027c47e462d81ba46ba2a2c3a90a89172e1d380348a130b2493e8172895f172c31684770cd10c2653084c314bd0b7e0a39256852b20dc140c7e319fa36b47688a98825b13544cb828081cf039c257864f095e1a2c07384e1058e198431c8309057e2a4414a82df0132051c09642958a120a543b74a91895e2a36345800c92eb0f443cd495f8d2640ca34ac1231dcd12be34982c7061212bc07386932066388c5b5895f05e6062416384e10c7225d22e0ca091a56282a1e8c03317ed0a2667188c10005039e31c85430d26039c16e92bd001a0b8417184bb07a1039e34986390a860a2416e8a430ada0b4c0068f650ef2039c15f42898a862a3434982dd001a0b2c14485c10b5a1efc34a88da8b8315b41638dd103a602740298d4c851315b416382370d26136c07f90790bea17cc8f489bf0b7e00cc6e8820f012e170425282890761272e4e58baa951b150c5214a8b99fa2822521c1cf05b927de2d489e493db16a472b43a38656153204dc3a909a6031422683a322b248840c589ed07c2026c41d81ad16bd27b62ea8b5f1491147e2178691045b16ec2ec4157a5a210bc34884d907520b9483283e100a2026c11685d90a3e12940ab81ac93d727b469589ee92ef16a467e897685cb134c1d490730bea17cc25c91ef1126062c2e081ad14920b9241bc60b0f721ef466581c1106d11b65e4846d25b1276e2238329912648842d6832893972f540578bc2932b192459d49938b4e3b0c3a28b58878f14ec1e347138b4e0ce438949818ab6164a442c39d11091c4e30487130bba176c95f48df81d2237a365c64b0d9525de7618d5f154d257e06882531c55255e5d085ab14851d162d38745066a37aa46dcaaf154202bc54a46cf92be259419989568bf72e442fd45cf8b52169c4f544f58d2641c225ec24f0d9d10a61648992884f183c2e74281897a0a0216ecdb505ba18e495c84bb05460b8c17083d18542109a1bfc39d05410b76214837f07a20b1427a82dd11b61a5658b8695139e02bc4ed46f18b4e2c5a34ac5a718010b761e886391e6a17cc34a82c522c2291c37885bf041a0b746ab44f5885236d459d4289a55e136c27a828888530f443498d09085125ae266896a88530f4421489770d2643fc3e7901d132a26045cb8e270ec62c3a4cac3d1085225dc4ca8b971c4e2c424cac3d113034b84740497787a210a4970869321fe1f3c80e8db5165e1d8c7408b2692d7169c6f9437f86fe0f446da8ab3152a25ac55780af01962a824b5c37f1b6a2acc54a861709062a8246ccaa10672133439646f189b60b1437888d912ee08c21bfc3d108524b8434990ff0f9e40741bf8a8d1d022a2c3b1cbc91b0a253a1bfc3d112d61a4c6848429118e4b8487f87d90f421f5c3b187d10ee61ea430c82c513022654057837f14fa270c0d682dd0019270e1cc85d8932b17bc54c49818d2618e400682cb1b121efc2d683090bb20afc249843a88534584162898111b20b2c12982dd0fde355c27184291c01260626d82c50c724584523877912ef43dc4bad0f3057d25ae6da8a6287a336d44bb83d112d629bc67e8c01130125ae6da897707a229bc4ca8a951aaa25ac55784cb154d25ae1e88977090625ac67e8a1492d7265455089f7152a0ce496d87af0f12133419c8e450bdd0f4643183d086ff169c35d837e87a343fc3e8864912ee36d41e88e3112ea25f44b549759c622ee42d38a0687a3270c4ba90ff0fa21ea42d481bd07a219cc32488f10b162a424e1c61913d617bc4f649779b6a2cec6da86490c3239946c08b5d1b6a120c7328a3b1d850e8631c859286ff132c23f8415066a139c1e183a106fd25d64be864921fe1f444e1896b1c62262c371898892d725d44b58977099a37ca4e1c9c31396133472f43d18f5215c41e88550887335941bc8f9887a30f447668a8887a310e41e84e67867215425dccc011d8627b426689ea971f2e3c5dc497d9cce25f225ec087011612f2730c2c72685293e1648a4e969313341998b488a03135428044b7813a12da236c5ad08d90d266e18beb150a0d225a4c60916921f4431d85db1cc12d263c18b488a03140497a44b1896216722c3c6050b0e16724dcc0d521211d6616382b106110d5e2ff89b886930d5c1a487589003137c400452d88e614b26dace871b6a2faa743c6390b713a0e58c811312793a0646382c90ce2083411848a78b7a229a385c70b1375197e32f82389cfb062c06b4e73837635626dac5bd0d0e36d47394b4996921ee273cc691099d39ce2ec85d3207a488a735c5a70b5227f2733c5a70b5225d2732cb130b56283a72fc6190c9243fc6c087d112fa23c42d3897492fb25f42d589c28f8b06143e24e5da0822ac24bdc97b099225da213c5bd0d0e176421385929a2f16f42d0462d9a2e2e1431648858b7a1a1c31782a304b2221433d4e57837a356a376c3390dd938de15185bd05c20b8c716c427050d25362de91c30b3a17e428248378c96282a173c8372509063e06b88d505ce063a282c50504b10c365d3830c8b2b182c8b842598d0e16f4716852083f307e42ca82588d033d940ac818b0d01141e283894c9c5b46f433d4e2b835a167a537cee314dd09a60e6826900691d2601a83af094916862d08089039a1d2401a4e2987320e5c83246838d0e16f4317839d0d05))) (q (q (ReplayFast.packedGroup 6 0x46344d840f39e8e05f40778e2f00fa35c41fd80d91f52090c0e88fb300ba1f94876828b116e169419280bb190a014c776847508f633fc0d480f3006a0c7c7db91e5042a424a145cd710b4a2172104c6b31f52090c6b8805d01de38bc03e8f4701b208240778e2f1e8e0a2c35a90e5018602ec64283f907ea3ed47db831f26120ecc21684d7249e415473f847d0ade1d4c3cd428b85161ad2104c2090f450c9603e8d7100ba1b24145d0e51f5245547be41d19e8e0744104c1791dd907461048fb507f23ea41218d7100ba03bc717803900fa036436490e503a216945dd41d1872635c40778e2f00723d1c06c8adf0aae015c192828b03a10c961ae85b70766135c73f42099f52090c6b880ef1c5e00e403e8f4701b2030c05d8c85070e0c5c82a847708ea3eec77685a507f605f45dd8cff15be03cc0d4899683b735c47dc8dc906fa0e2c7d940c58e361f342bd87cd03b616e426080c50e360da410a84ff07521154558859308560d3c46484a508a60264108815283b716242c6832510ca1c6c1b483b30aaa37fc68f891b0cfe14c433981db041120066dc86728aab15544db83690982386c4908cfd16e50c961b482151002263c26483248aab219452589b712be2b4c1a189b31b9a1552569c9b701ce19fa4afc693206a1f344af8329136d292e2608e1a916722cc33949b789820b1c4db8a4a92372c7c2648b3090cb26a426489a48fc702843ee84551126374430085f30bf2219411c467f9c262c721b4c71b0cfe292c5a983690fc602845b4865115a6246c7684b69836a1bd248dc6412052246a5a9c67f14960da43f186511a3e2d1e60089a89237194448d85508fc71f8c6978b2e8fc713243f14a4b96421324599445388a62da401a4a39823e035a22ac15508aa2b92153c62b054d1f8e6978b1c8e372d1c5d48b108a0b0b2411c8231013a141233fc61109821a3433f870f26861f8a33fc2c906d328242648a0c83b71ec439d8e3d050609cc13087510e3639bc8878205027e05ec0ed84c906d10b8e171867e943f195c772442188423e3a500c0e32165212e089884b2495277676081091215264e2ab8358930f163415a451b896a29ca233c46706bd13d6208851a8763030c27a83b092ff25fc4c38a011c0e27d24c3c9dd1402292a460c2c70c261a2c818488f8992044c444845f8e6a1e0c13f85ed08bd1fe62c685b88cd303d468346338b06163c927453d80c6020c1f890e28a1308fc0fd8bf288e3263c0c883a78a12261c53a81bb143d0c9651c8d97153509e60288238810b021404583e0801309e431a853b1c4616ec55884df0c2a150c1d384710066008419283af063e0c64985858b0cd21604004826d1a1203fc14c810f0bae19043ad87d10e6a09fc53d888f132511c61d386350a76388c55884df0c2a18e4222853d0c0a0f1c13b812708e2215416e863306130b2418446338c6a18543368701170a122479543a78a76388c55883a7088a185469f83c684f319b430a844504f21fe409381210b7619b45a9853b1c462ac401a831f1a2509e62c585430212185429d844509be11c44608ce30c6609e43024b5f839e163c517c1a520ce464c0e782a30129255e5178956869b0d3404a48fd91fa074a5acc60d1b2511b63e887cf0f1e40742364ae3a18a1d5c1fb8e631a312abe01f80751232038c7a649d593aa26ba553c01d1bbd2a6698583b0952303048e0474b8e962b8c38249fb9c8633c41bc8e4093e301740318da093d73a3c09e83791e1910e621c8f9685573ed41fb8fba818f0aac06381f2855718dc15549e78c221a1481c454f889a184c29a854e894f0cac253499780ae00d24c8ca75032224b24c5c60f132125ee52483e49123182c448491b86561f72487c1e31f1e0cac1cd8526921b192450a490185923aba400c543131e132448081bd100124064bd81bf13e120664fd8dfb037a27ba29fc60b0a7d20060e0898a8a7f0cdc29f44798c56184423c82a48ddb200448681bf12350aae13b82aa8cd314ec12a90410cd10d3e1a7809f0fb91a5619b8a888bcb182c26686ec8a9316a42f242e5858e1a5204dc2c901360b92279c4f30a9117960e08d5a8a9f0ea412a453f8a7e178c2f28dcb0a9d13ce2f284f30f5d20060e0890e8b8316a46e04555955e132455045098a86279a282c20f025913ce3c488f4861302744004295835a38b2140c337066a2d32126c5f71ea900b600d802d06be1552116c6870b7a4aa4290867b031a2922084c1090a8608b405082c909c2174c2eb8dd10dea34242b681d302e6048c284422d8212150c05082c90dea06c647e911a8213042421581b10c72039c16085430c821f442e98dd716a6073c56f896f0ae226120d8c4890212174c07385430c7210ac2c9853b112606c42de824d0a0a375a0d8c971021210ac2a18323085e19043e88783050223c42e041098c72042434881b1045a0c220d8c48b0213206427082951202231433689770c2a380c2228de10c6606c45c5826909e60484084865902d925de31c84a0920318e4184c5430b250a562a181cf0c72039c40c82c1004638a407382eb0c821f441848f95090a0e5c14a85471fdd20662a184930c7224041d488189203039c0118543039e18e415d849306460bac32087d10f061224140829512ee2e244f5896f037e3e52184c97101ce150c5c489f90ffe) (ReplayFast.packedGroup 6 0x8ec06b818d1f62093c48f85991f7908261bb83eb00c63c4a0edc129020e040c1e78fb900ea3ecc1bb83eb1e8e03ac04585a50176062c06b823b1dda05e4007412982060f3c7dc80751f660ddc1f58f4701d60ecc7dd851306d1041e08183cf1f723d1c07585a5080e041a081c1031f723d1c03a8fb3005239fc09484771f6a3bb41f58377236a04c682989b482533d1c0818fb901d61694083cfbb02fa144c0cb80e10ded040e7a380bb190a028c1c6875f208246640b08e7881c301d47d98757218a21fc0708fb480eb041c03a8e2e81c311dc0228fba80ab3ee40148e7f008216946b883c11f66038402a83b900ea3eda070cfb90b4a35c41e08fb301c2372408184771f6e3eec93f86c30dbe01160148e7f0b4a0112083c0bb07a64a741648397248a0a24243846b16c901d60148e7f0b4a01d408184771f763bb40c2852f20a21ae420f407580ea3ee41e580a31e8d01d66b880e1020e3ed41f580291cfe010418c85a500ea1acc35e87570efe0dac0098eed0b4a1f9c82883eb22f234647978fbb2276146a083c4111b91040e23b8fbb06ea101492780bb0206410425181071f7210ec2c1848306b1041e0148e7f0b4a0fb477681db0f89040e1d983d31c5e3bb40148e7f0b4a061429786dd21ca135c7a340fd809a1b0c36f80291cfe26d477640a39ae2038c05186b90dfa0ff405d80fd073210ea07ec5a50a1e148c0cb817d1f75028e07180291cfe00ec2d28d4700ea22dc18c87eb15bd01360148e7f07660f3c26b8e2e808b23847764029990a00a40228e2f0176013405180451c5e00a40b28c8503dd028e07f80a2808b00a40228fb301fa3cbc081848f1bb103f67a38d71011a00a426d850f0b4a052c3cc816f0df6196487686df10ba041c01485a50a463eec77680fd1a31041e97984771b91011602280dd1e8d01160148eed008a143c2d28d711e8e05e420986a50df643b442e837507163ea202ac85d01b6471a014c02906ea169402a8e2f1ae23ea41b7878080ab0154642919680ab3ee402a8d70820b352443f40558b4a01547d989190d721bf47a380eb078238bc0ad8f2f02ee065c28983011f7501567a38eed00520e247da84231ae100a67a38d7100aa00a47d985a5020a3ee408383c11c5d041602a8d7101c60414083c16502ce4922082c0291f6635c401f80550b4a02ec717810501221b0c876885d116e16248cc924f19d9041605d83b307763b2454888671f6d01560148fb30b4a3d1c6b88eed01c600fc02a810500ea1acc86288f7050a0f22082cf471dda35c407180291f66169405d8c85064a22dc7dc84770ba646647dd8fbd1f520fec121811b1e5e138442440559dda35c47a380291f66150c02a8325116e3ee423d84770ba6175c33d809480ab00fc07185a5017601d435986b50d7a1d5c86287550efe04c4009833f076601547dc91991ece3ed415591b480ab0c043e18fba805709bc39992de805300a47da8303017635c402a8359005612547a38eed08463ee421d8851012900ae181802b1ef5015601580291f6a0c0c6b880551f7204a46b885a507b238bc1e58fb707e20c441d9810506e2156c08389bb034f13b43594129892a3dea083c2090b2504166b880db00720ecc899405580520d3c7da402b9dda040c79785a522f21b74872830320ba0ecc0148fb51e8e35c407184231f720f648ea8e2e80530c0c02a831722a6041401580290b064c72082c129060601548a98553020e041402a9153062e0d6c64287531a8218a41a64129860601548a98317006a211c0948f2f0b4a32146b88eed17620cf40d38ed2867b1ae42d28f7d1f563ea2094c30300aa454c18b835b020604a4270815d092a2d92181c48507263ee4181848709120ef2181c48907263ee42378fb3064a115c2d289551ae200fc48c86b30d6a43143aa8303067a0d047da80130a860ad423b895b1f7613ac8758eec877b11bc7d9810f0b4a0ef41df8d7106fa24ac43689588727169405d839308de1064242919908763d9c7dd8f91116e12244288952883f21746b84419872602ec1fe848508750fbe10e870a872713741d9845708de3ecc6b885a5190a3d1c0718393116e46142e98fbd1f52090c23b8fbb07f60574797811b1dd90e4e071803f0b4a01d435986b5218a1d5419e801302623bb21c5c215043208747d38a2f1ef90dbe10a8219043a3e9c5af8f7c81e74af44ba40bb81e63ee41b78fbb1e8e144c7d48d71017603640618eed0b4a104c37d86f70dfe43b4571877f155e3ed420f8fb3071615cc7de438788ee3ed21b7c0f31f7235c47a3830188ee0c047da436988321df4870887e869f3d1c180c4231dd908262ab8ade83b7144c7a341d1872e376a05dc1d101e6030c05d857303b502ee0e880c3190a08241a78fb307160c5c2ad8de30aee3bb47d4805f1f763ef406c80bf018202ec1b48e2f00a220bc7a3836f06023ec43a38d5309790da60798fb91f7a090c7dd83ef01b201f498687970b690d3e0798fb9064b0df46b8420988ee07466e480f381e6174c7de40f39ae203bc717803901b2074419288b701e6169403a40f3864a3ed41fc80f31f763ea41218d7100ba03bc717807d1e8e036435982090f4605dc797432581e60a2e23b8fba81e73ea41218d7100ba03bc717803900fa3d1c06c83fb02fa1b243d190e50dee16945dd80f31cfe)) (q (ReplayFast.packedGroup 6 0x24e400b81cd01461a341f689470c3e100c02d86490c2213841b3893d09ce199c3f98381128240dc478891c870316340514367872624e42708943039a0fb44a3864901461c3c494891d03ba153c4a041dd8a6215220e6c4030146121c0624017872624e4201805b102a16b40ee80c5098624f422a88930752005c0e641dd872607743ce87a90146250c2c68941072624e43468611122219cc81c891c83bb24e42d684050146164449b868d0806016c30885170a32104420b81dd112641cc1d485ff270107764a180a30b5a24e448883ed128e10142c689410b2224dc2d885af0806016c409880f127a077430f83370a4a149c767878702ee0e04368836709511016201805b07da251c27184e71baa24f21c9c9430806016c05184cb082624dc20a858d12821f7c35d839b0f5e0e4c20244138b22028a202c0a3090e24ec201805b07da251c248893719c225e449e4403891a028a1f6c3ed0d12016a1f6c0a30c4e0eec4a185210b1a0b2c4a0891107da20344f38935077e24721f6c0a30b7a361c2718591126e24e41ce8487127a1ff449d43bb8b12028a1c9c7a109c611fa0eec4871275028e1c981dd1282028c04a439383ba163c4a041dd928a028c4a389291c62247487f87d10f061cd41c983bb0ca2077449d83db06560cdc0f1842b126d0f6e456846283bb25141c980a3128e24a42a18e31123a028427082c921fe1f3c80e8815090a0774081805b127a2f244a785ad082204041f285b724ad0eee4a283bb12510e4e4a289291272169c1dd40a3928a24a4051894107260f6a1eec85113ae28e21edccfd1a96247440e89388147251405187d30c81028e1ed892f1252028c4a243db928a24a41ed893d09ee016c1ee89391b6a132c0da83ed123a16ac31e43ed8c260b24343934287bb0f6c2bd893c87b718bc40a811f045a25142c189430c3618ec3e8878304be016c26186870c96182449c81db123a342449d858f0a4a0ccc49b43d38a6234340df92e487833aec366425984c206f445942538b22189c34285bd054619ec2ec83db176a094c12c43bf900239ba1dec2c724910eee6008910877316345824393837e24421c7c5a70996152a1c5c7a9037e35721c4c61d1d190c6e18d846686af17e41ab435b81a60d6a0a2ce49028906260c4926e870f00f433e436f858e35321b5c68b25590d5e2f9835686d30b246ab435b81aa100a0eac05703a90d3e28f8592869b00f444a8508867f1e0c3c780e0867b184c34385350b7a161a192cdc51ac90c0e0628ec28407387440f405b8406016c2c88b3280b7016c2c5820280b72984101805b141a33f4192405b9662186c530820300b6163c1818b2e80b718ec3e887350f522984101827d0bd6016c192c58f165d016e101854d00b60cac6d78b10840726a419f834d16620c9419f8b3304060d34598861b0c761f443c1834f16360cf44578a61012a275c428811f01ae0d6c5b18dbf0a0224fa1adc20316362c0c457832b06662c445248dc6869f06d419e8db50b1a2cca101c33d067e2ccc1018301836a36d2101c20310ee0cfc04a833c8407298419f8b33160626a4180834d16620cf4506820304c21c8c57942038c3618ec3e88735141a38f413687d72206080c10281d900e224fc1a7846115e50d3e30d863b0fa21cd471e826d0db5051626e8144869b160c19e4301867e2ccc19e8ac10c3a18ec3e88735060236d2192c32514c10cfe2c6833d965e298419e833f16660d340878cfd24ae28321a6c3031c410cfe19e880d16062cbc530833d15e626a419f8b35092a24fc038834113ce283219fc487067d0d060df82610ae235f219fc6490c222c6c06283370b8228343469038867b0cf45998b03165e2c4419a8a61135206fc24a893f1096121c58d433d9622298459785a7168d0c961928b331582077c15d8d59005206fc1c78b2e864b2ccc56083251ce62832192cb331582077c30e92b50e5639c2181c1bf13510c060da8d7b14c10aae39a8d0c8517343c35d42898fba111c268815b15c909a62b287a71b31097e2c68d028477360c7e982011f0d08467f08f9f040236a2104c3f90abe4b520edc5ab0d5106565e98d9c8263278c4c1896d03822672094cd6113be29340dd8ab2809b1bb40264125832621c45644107887e11b2081c44708aa276c69f81cc81fb047c4eb8a4881d7077c014403788aa0ea44648f8f07ba027c0e68269042200da070c43f024902ee6d481ff1fc102a650e8da8814736d40da8d5880eb16243a5404d924a24b40dd8916808b39dc74882011a1500a67a3804d02fa00a473f85a51dda26d436f90510df61ae402280a9032a35c403a8d46808b013477680291cfe03d40228fb707e605f404185a5215e038c6b8407584be3ea202acbcb0d6501367dd8477009a37240268fbb08ee22dc7dd840100aa148c05d843b076601147db84771f6a0c441f880291cfe0f64717851509ad01367dd84771f6a01147db8029009a39fa02ac4771f6a01147db80291cfe0dd4026c8d102623bb2022c04d008a0a2a026c0751c5e3d1c02a80fd014501167a3817d00ea38bc0148e7f00aa0ff406e85a501760e340228eed0dba214c872850f009a10ea03ac103079e3ee47a380751f76144c1f680eb076603848ae4075870e3d1c0ed8f2f02ee01fc094810702060f3c7dc83b300ea3ecc04580bb0412) (q (ReplayFast.packedGroup 6 0xb2475581e681ef18a405f89010b32361c30880f724320b6c93781e512e50b6e05f8d8703da01fc03e8e171c32383414bc665118503de2cc80f702df0b2475540f7817e24043088cf720824c4c54c81e7017e361c0f6807f00fa2e74707807f00fa121c2fe92310922383455e88d6817f24040f682c900fe01f414b80bf031615a4481816f1c0a37b48208e11092203dc67284231c290a5e480862903da184403f807d01020c2416d840714e61434018930b040602cc7048e0b0b320a5c38242db8c5218442b4815924de0c5401786050606143443b868505b614d447f88cb110223cc24a888f10510c0e03e808301aa103c205853b060622d2184c9e70a1a101c20091d0860739340f98e3483db24040f6868501420aac68482db818a228c454807f0106192c8fb87930c161f2c44f42ab8b1a22c20f6c8c305923abc36c868d1a120314050805b03da0aac47488ef0c1a0bb42d3858d11f10aae44f88a319c2164444d420f831a20ea0f6c8a90f1a01fc04184ab1185079e82086110c523acc2408a9901a607920b6c16d117a125445481e7090e228a0f3c1e703da203443d41ed810601fc6738333092221e20f3c08300fe47dc3c887851d2a204a0b6c8bd058e1a3c3089342819f064491f4047808e00d406785a7004a011c007816d144e0cd40538009148905b6067800f0a860c8c2658744819f00940848a07006a011e02d81ed015e003c2a1832303da0cdc35685e90c821f443d4854d019e1f6c3a887d90f42031409287cf0e7a10fc2f68109004a281c55d804703ce05b458b41e782120b3c3df840d1bee13ac790905f0b5a138c0978dd1025a23a2023c3370d5a17a432087d10f5215343c18465008e1f3c39e8441088617b42ef81090526296c1558dab0372227c551816d03ce2c5c0308df683db04240f68ad520361f4456a8a89055627020f6c1ed001e150c19141ed818a1d12067c0c5001e042407381ed041e2d345658b450b4e033c30e8415014e18ec5ad87d10ee630ac1e1420f8212039c0578aec83db039c062810916a214e458d85a70e59003e0b6800f090a083c2c581ec841f169c403833906062c8a0f6c485001e05b408489cb018a016c2d38d8f015e2a72007c0e702122bb4242805b02da0dd40848025018a162c0078ad9175642243e88735152a34344e3400f8212281c586810915762ba479b85ad1ba243fc3e7901d0eca13ac27187d90f422bec167866b0fb61d4439e87d70f6e042447d81251e420644121812d173623a4473909f03be3ae4007828c825b0b2426a850520f204b20b6c0e702122212012c02519fa29a430c85a90c923604718816d00b6132c261887514b6040c52f416d818a00942d48cfd1d8629a2012ccfd00b600942658a5b02b70424093c631023e4ae4116409f89c20f7c1f2809f067900962d487ff0c96297c093805b0c8213543ec87a10966138c0128516824f0d0c07341218c2a1282065c2db122501ae5c0879f0d7501a60358069134102b60b881d2806b00d426f82c902da21dc04480ad01960baa056c0cb08de0b2424284df0912121c43b80890c2a0b043308b65079202b4760890b13ba00245628f250a621f443d492ef177e2c5a056cfef1b3a0df42eb8ff2806b02b40ad82c90472049c090808702ee00d444c868d090a137c5b283d0815b137c243844507ae21dc24282c90c2a19842dc925703da008418c85d1015907b622283d7090a0c241ae418f914208c20bbd119047105c60198541041e05c20b5c09d0471054e03987f882671de414b8a468117074c961408982ee1804044844502d60c5c13a8277011600d418f83af03da0b2426f816f0456167c6848637090219bc3fc83d08113111418b817704ee054c13a816b1066022c01a831f0912121c26f8485075e07b41d584830c02022430a8349068a167c1068ea9021e09b41648239012e10ec0c7875b12e224dc58281331d26151c58487ff174a39641a3434585921664118416b82ee18042ce84df059218540b5413392e22c145848e210266169c53d4089867a168c0448035068a037a19ec08b0b950c5e09381538612054a104ca731d6505c62cf8b9f0b45054e0bb827704ea1804164844502e24b0c01a87c110660c5c2d1820d09be342450f815302da07b613b80b3246105c60bb827704ea18040f682c9088a137c1eb8171106608ac2d141ed82ee09d413b8087006a137c22481d282ef121424387d51bc214d42c941339c420d1c3ff407388c20014428839d26262782002c0230b1e370c2308467114e0f7407780d90b0618c4309828525420a8c542839d067a16f47b282970d0600a410a81331342213445f8db10486099c39790ed0e1a07a40f68005015227ac0394133850a11ac1048d8d1e623d4c7ed8efb1fc205dc2af813d026508264f881ff047e34e45e68da11b5201fc104446b93e227ec45f8db100fa090c0ff8bcd04123682233c58310a2163c1b986330a6e008c231c5d30b3911866e18455823e275c524802288a7194c39d8283135a06ec509442d8a6227b220fcc250cc110660d18d3484f309e41af44178ada49f2209c60b13150fbe10083ee880b08047cc440397c236921ddc64715bd0e4e19b884a8703194c2ca873b1a750d9e2bc855c840b09840388191040a1c5c88741cd82fa0fec00a4017814618a41dd89430726) (ReplayFast.packedGroup 6 0x2cb431380c50d0a01d454b8b1b12c62b6c5ab88890e6a34344e4407580aa0314596807500b6020c27d85a913de023e1648253249101d602a8075066e03149af83930f1606fc39d8d29133101d659689310b12191c03a896701d62442041c3370bc61934279408190320e4a02acb2d00aa020415a8591165502062c7898716fd01ee42b83fe80ab0154580807b0b1e2c9a03dca5f161e33f4505858b165221dc40383391631015602a8a5f164e33f440e8a0a80ab163c58040418226117a009c31f064e1602008c13f0002023c041817d01ba351c35c86fd032e1ad487284d709962ef438186d50d6642ec10d804121de015408b811d0026004407a80fb01f2183403d8b591b7a1abc3db81c7014a020412e8bbb07ee13a40558291051a188c0f540aba17607a405540a58e3a477c0528726815702ac2b585dd0acd02ae29987ff0c4a40ba052c247041501560be80dd1a8e1ae437e81970a26029404780830d6a439426b84cb177a1b54359821b008243bc02e80ab00aa3c1a055c0010c1e1e943ba81db0e6e0374020821d04ba02c413e80ab022209c41e1832f0d2d0296000808f02fa03746a386b90dfa065c28986b521ca135c2658bbd0daa1acc10d804121de0174052821d04ba02ac058807b16b20d5439d877507860cbc05b8117143209c413e40b78222268424989288163046408e80f90c1e22340ed40a5808205f48778d470d6a1b5487284d7177a037435c86fd032e132c04780a50101015602a8d46814b05f406e8d470d721bf40cb85130d66431402090ef21da029405883f707e626d47818f011dfe0e346f240b1a18a017433a8f2d059a19a477b40a59a8e0374359805d014a092c36b80ab0b323c02052c17d1a8e1acc862821b042a010487780b107ee26d477f80a5050a408c77540b182fa03746a386b90dfa065c28986b3218a01048778675059a19a42e98f02814b1c0417b408f810605f406e8d470d661e543a1871d008243b402e86490c96023c8ef8caf014a166465383f309e102963248c97048e3cb416c820b07ee0a140cd81a119461dc4641408f8106351c0be80dd0d66431410d8215008243bc02e808f043a086412e80ab136a30dc61d80a5034a419c66040a5834a16648338cbc811f05f406e8d470436010487782f90e9e1cfc3a687250d6a43945de86b30f2a42ec862808f1796179c2ed864b0c920a4485082231c8e02dc278408f8bce176c1478669187d020e000817d01ba351c35c86fd032e1ad487284d709962ef436a86b30f2a010487790ed00ba0fec0e68675049e0204324864b09e1020617c875103ae01ec08e407f8d7e1b4c04784d7177a194c39d807f01f603e43668e3d023901fe08c83c1022d01f62008e7c80f718348d5406b867e243c3ce920a8003000468088730e4a000403e808100d6216436088b1016236d2035c0a500f601ac0da807f11620d445f5407f80f6029405e806b8766000422b878f0e6a1ea403f8083050609f408785eb0bda178403588b10a9a40ac1958651051212b445440a580f61cd444f80a510b202fc6bd8089111502fe00081b51b6a22c405ec1bf10790296392800100fa020436080bf060222c203dc0bd014a03dc085889f00f606d443983a90e6a1ea413e88b10bd60e8c06f410b8dea227a07bc0a51a5e227a052c10b01ee21640da8725014a01f4040822104c202c441a40f79b6a000205ec77300021824041807d017a228c26680f7028a36d443585ab078a1ee42088649004624220a2c725036a02fc42c40f7828a06d407b4145800236d445840f790e600044518735124e09f413688b1000218e40e581c9014601ec086858f1a2e025205fc07d0102396a05ec773017e228a052c897014a000405e80e721fe0d0c46140bd916202940008583211222d2052c8970fa2029405e80f705a6042e458872500fa020442c86c10b521a7411240f79162228c00080e706861a4c3b98e610bea17cc05f88c30652227a05fc08300fa169c91b40bd8fa2218c03dc78f00fe020c03d40a58fa202940008639068616e2058c8590f1e1cd4392807f010601f404081b5044a09f432885ab0bda227c2568b4b075222a2052c0a50c261e3c03f808311861a4c12f805b0956398445440a58e6a029442c8873111638cc41e40a58d161e3c03f8083017a293c03dc8a323ee22a2035c89f028a228a000c8bd02da1234000889710b2016c035874d107a09845d78495102501ae03e8725107a4b1415540018c22020c03e808103da240405f80f71c7215a400088211b0e3d940c4810b035d000603581ed01ee15a403e8083010238e40008e4b1f4a1d82000c08301ee01f40f680011ca602fc14b8e50800305bc035890103da03dc2b480bf010601f47288a811c9618a40008481092211440ac8ec91c4a393c289805a8003020c03e85691bfa3944164807b249216440af837300023894018813902b23b2424a8e4f0a26208a03dc0a50162020c03e855b0afa14a471a406b920207b407b8569017e01ec06a80d302b233a40358d2f0842037c2438aa680d701f404180811c7203542b480d302b2042c93786111a66392c035859710bd01ae041807d1ca2394c91191e70cca242445a8491092a241c46688ed11c601ac41840f7817e240407b80d501a639a420482ef05b60e940f340f781ee07b405f884f1202))))) (q (q (q (ReplayFast.packedGroup 6 0xfc01e8c7681c3014c73a40df826e184c30a813f027a306c20b8c3480d7310462f8bf480cb0fd433a40418c2618442c9402789ce01aa00cc019004e2c1a00cc5890031009e01380df1615009e07d89a100321a34070861120720104070855b004e041c535402780321634582804101c201942ad8027020e2d845a141078032458495083ba8083006434680e10c222684104810700321a340708611207200642c68b0500ca009c2a585a7119e2dc4243849516de24dc0c8804102261b9c3a6879d028241fc09293630a3a060c16884e902b1041e00c858d160a1a340708027020e29ec68485e514f9041e0b7801881f700642c681b5160a14c434680e100ca18440138d5b0b4e40e457e402b837e187c01081df04de0b3c07d86211bde00ac083857e81f70b3c137861f0a62182c9438ed90fe61fd43fb81c303721cd4388873f0f6a1d442b192df01f62f1417d8313027205e4000410781f616c42d78139032d03864d080e1160a041c4f48065004e10b2083c0190b1a01940138b0503ba2812070c58d0031037e4c3801880cb0194502801909821c3a032c06514b200642c68b05134219cc3d8873b037a13041418ab901be0ef457540df8ce61ec439d8e3d04da00641df83410df20964165813f03b20a9c49b4065934200641dc865107a6296200cc09507922c2404a810b056a006403284e101be00b408384ef05920484070822707521f8c2ea8f8e81c3031458486410fa21e3c3c180e102f62f42113c0c50c821f443c1873514fe2dd45be82bd178e11641ed417b818a0ecc58486410fb21e843e7901d0fa21e3c3c180e115de2c6c46984e7179248fc4a787ef1106093c57d817b02b1089621f84e7094e1492090c4e10592028481b86f502ee04840b9812323d1041e2708b090c821a4c8199035058e041c05087fb0eb20a72083ca2b1446289c19481071449037e04484ee80cb2c2404a8019021619043e88b05004e01940448a211122289a032cb09012a006432087d30fa22c143048027018a1aa42d380df14f50066582801900c9042e32087d1160a0ad410a80250b5215c400c8a8712523b0c24d8a7d120a133453d842f021508860ec8220812b022c04a409ba456026a111c1bf1cf6152a110c2cb2129086631786870b7a19ec27186410fb21e8434480c50046104428b805a8413136c81b408b800a019a010c4270c9a0f4a00dc0210406006a010c01b1182008203dc0f5032d008600d8db509760b9c84985cc80371a2c171801b148612ec00d8021068601ea010c2c720d6026455f401b858e12ec345808b151a0b8400d85f10bf22f9c33b90390b3a0bfc4338021012e1eec463401b951a0b840458343058e12ec1ad864f02e2006c06b82dd041647b404b836e8187418c320408b948e022c10480c30b8e0a1a105c56d05b9022e16382368037006c04542098e3e1a7a0afcdb704f103ae0c2815e800b34bc07585570b1e080c12f87f9114e0a8c10680231d92001417440eb82a6163410182bb1086163c2c682c916ca059c07542038ff21a4c52792e100e6184c1ff89e10b7a080c1d841f390ee019a0f8cd230eca0fec167826f0ea21cec35782f905f635ec82f80e902fa04ba0f6c50b0901019e03389e11ae616f434381ed06a229e20f6c8a70a6a2d7c2ac406780ce16f44538687054601cc5bb925a80cf2784453825f0b1e019c5f581ed0045019e6e1806683db0f2c5488b4f042507ae17085c90ac107a632087d10c121ee476188e481f30b6418380f883cf079458e40af940a07a450981e7015d07a619b89e50a862eb424a884b002d020e04184fa815f216c22b80c500b61ab40578641087a10fc50387d914161e846dd803683cf2794502833710b6115c2188a1517ae43fc50387d1085e123c3c18017006e35dc9af41e595162972060c65105fa0be4113817b0c59019e1ff80c10c5e16f41ce822d250a019c68a4001800246720ebc00114010736000838680c3000403041cb800242ca0e4c0010979071e000876c835f000416a41a580022e8a00ac001002906860008bba8337000441f412f800204ba0cbc00119fd06260008eb082db0004434415f800242ba0acc0010d8d055e00086a2828b000434d40b9800202e208ec0010f45045e00090e281f3000487d40f780021fa2075d34f0292028a06fc02715fa25ac57f40198032150c31c89a1037e06f40758a7d0c2e0d3c53d401981be33f407b861509b6006491440df81ee03ac00480de81ef150c15a80f7150e29f430b8a7b085e03e431f8a7f02ae042e1d4836d0a8903e62a182b5150e43fc3e887a914fa009c087925713d216a42a8845b0ffd03de07b90ff0fa221140898afe81ef150c15a8b7b02263882075c08913d1037e67e85a90895037604484a0819b097c2c940bf819a07ca03ac3350d29015605b80750a86015453889ef039e206405f898c80ab01d440c80550a86073c05b8bcf15e209844d3405580ea015424a892280ab191c3318075016e286c40c8543039e01541c98a3509323cf40c88a3c817f09845e740bd83e21c2205bc647142d01d64f380748163191c4ec40758162191c03a40b18c8e1de2055c43b1ece33a203ac66300aa0dd431385430c22162401185d31b0e11dc29184010876125424382c908e603bc03a823906ae16cc1e882090b390296323836a80eb) (ReplayFast.packedGroup 6 0x3022016c4770021005600884770032004427186130c22185400a802d06fa0de45d38cd30a4603140618b8e805b0064309861506b2004430881a3193e330c29185d318c21284667813704860fe46218197196603d40a38c28802b006400886110c2a0ecc00a802d06fa0de46698ca10a46174c2508cd70486311401c8c7904021a9c60983cf19a20fd407b8c6280730de430981cf05be32d2016c0190c2a184c32d802d002218440d18c9f1986148c21980e50ba61284667813704860fe4621811b18a601f401c820103fe31dc644825101f500e66218c9f0ba6333c121803918ee03dc63040398ba604dc0088039182202848e440398766196c3098655011a1c2c1f18215038a12d410b8680802b0ecc00886130c22185400a8ca10072148c1ec84a1182604dc01f870b042a08743588c78807f3284100805718f100e665086150c26196c01686550c2217646698039094204dc622803f07c2334402883e906be00cc8a78c8b031205e4631403f8c2a19542ec8ca100320044309803e807319542ec8ca10c2a184c32d802d0032004401c8cd1007f0c646908db701e204844138201020d00e62878cd319420394309861507660e6c1f490450d421dec1858d10802b184c30a865b005a006432a837b002a10bc87c8c6500721a8466c830b07e2019463e803f027a3122032c61307a100fe65483b3034e3eaa01ccc65195200443098615063234841e68db701e230b463e8827027e0c7465f40158c2a184c00c837b076618442508137002a32a4624803919b20c646908db7182e0fbc63e403980320dec65486550bb204dc30986150cb600b41cd83f107c201042ba8039191e05d40c440398022103c2e2809901ad005621980110c221854309865b005a17cc2f885d3002a0a7c46a82571c7500562e983d901b60f2c00884010c221854250813700320dec3098aa709c600542868a83016603440ba8039007e185406286130cba184402b823903663a2c4bf898f1be204a201fc31107e2184c30881bd0a7900e66528cdd188e315412183f9023500561ec80db0796184430a84a1026e0ecc2518015194a305401c80910d8643b47d5805718f50056309861107e20c443e481bd0ed500460ef806b02f6196c309865d0c221854008835907b210bc0a78172802305ec03581df00ca04ac0088015085e00fc00c8c5d06f2318c30986110c2a164c1a985791a7900fe00c83790c26184430a842f174e02e42e98da302fa0064287837900ba00fc66b824307f6075a01fc6130c2a00fc03f83fb07e6337405a8b6d192501fe0be81af019a090c11e8c9300fe3262066c17d01c6143c02e861101c102e60be80e30a1e01743088ca10ba632b461e83fb027a042c05c86fd02de0334362855b0391042e6568d250492320464a807f8af24a8200ac1df025605ec03580650cb617c432e86110c2a17d424084a1026e051c03f8015228e466203fc05d18ba30cc60e80e50ba606142978c690dbe090c1fd8116802b01ac0ef86110c2a12840a381370bea17c4240812b02f60194071817d002a306c61185d31862090c1fd81cd02da062460f828506ce308200ac06502fa077c3088615094204dc095817b00ba00546a386b321da43142978c3d0ba60774626401583be17d42f88611090204ac3098015187a07fc2c98579187100561d981df0c22185425081370bea17c4240812b0cb603d44da86dd0dbe439426b8015181e0f8c0ff80b51819005609580e300ca077c0bd86130c220f3c00a8ca50ba6164c1f9857901d63494640401580ca05f409580e303be0174309861103fe00546b78140802b184c88b841918fe32341f98d1c8023184c3088615193e318400883b3085e128409b8147188630a44da86dd20a2439435c84d71f56439c6088c7708323222008cc61193e03945ec80190be2184430a86070bea005406284810942466409b8147188603bc6148c111b2226d400890c500fd005600a810b07f60fcc667822f1989042e630810b0ba6333a085cc43027a143c0be8c9f01ca0174308824301c3047437b816f05ea107200acc6102fa327c02e8cc30ba60fdc66780150dbe310c085813d028e14bc614406583be01ac095817b189632ac309861100ca07fc2c98c910af21dba032cc67027a05e465585d319be090c07280190c220194666803f06f206840708cd507ea0bd466d924f016a156c64891910dc1019665582430c2618541ac83cb07b2336c0328c1883bf0e640bd40e181ca36ca035c17b025632dc6208c9b030a174c65c824307f601ac02e8c9b01ca047435980b920a2196c32e86551f5614bc0c48c71083e0384014412b980e05ec20886130c2218543b78365071a00640ef842f06b22fec186864102560e0a0efc38d17c6184430a84a117ea04dc0c2805f17e2051c5f48bdf0a5e1b7c2e98c0903bb0fec00a41bda1c226041b841b9990e07fc64e41a3998633241bd8bfa833332a45f882d7194905ee32a85d90c2617c430885f507221dbc2b9859282ef2aac0768bf082df05f40cc4141828205bc5f681ff18d505be100824482832fc463781fd190103ee309865d034603ea090cd6d18f9042e30886150942148c3b74107994232ec63187f11825036e07280db181d00f601e8bfb00962fb207dc9bd039d015e02b86130cba18540e783d123d20d841ec8176807b)) (q (ReplayFast.packedGroup 6 0x17600c80430036005402a821915de34ac3c487d921fe406c56740558086120c02340438036010c02a8acd14ea00d41d38d5880ab2b0c02e8055008621dc507405d8086122402a83ed0c3a006c31c805d0c761f643d0821500860154031806480d716f437440638582018a032c00f042a1a0a031c00f088a018c2bd862f00ca207c6f4848109c6016c40d8f1a80cb003c22280630c5e18040328a41249e0952032c4450af618bc271850b08ee003c30084df04aa49bc03284690ece05a2032c01908de016c27a875a80c7003c3178445095d015659d8ac30036010c167805d00c609bc02a8d3710064adc3e787db02721cf4030406380b634dc244899080bb120c021c01b00ba2bd40218a6280c3200c137861d05261d4469b8f37059e1fbc27e8f2107f6090c0be80e917ba045a021c1370432242c02a87d10f9e1f6c39a873d0ea22cfc6a8827b15860bec17c80e9043218741c48e71052605e411f8b1d1676010c79b87ef07f6072a02ec21900360174559801b00ba24a400d805d14aa006c00c805d043201543e7901d0fa21e0c03080631a6e1d940c884e300b62a6c4f988110d6e2a3a031c01b00ba29d2030c01b00ba29d4007801b0032017410c80550f9e40743e887831a4634dc3b285ad0322138c6e8812d002a2a6c2628525067e03fc5c7405d843201543e7873d0fa21cd402e8065042a01840318add146e2bba030c0550fb61d443e7873d203a1f4439a8933104a2de44a587651af639c4790823f03f60182032c21900ba186432480550fa21cd43ed87510f9e40740328933104a2de44b2892512961d946bd82f90f7e23ec0be821f04c609741fd84f90395019610c80550fb61d443e7873d0fa21cd40318aef15ba2f148db813925bd018e10c80550fa21cd46948ac280bb0864573896910c22f0202ad0ff1d79006e007801b09c24dd200dca4301ce015400d8b3a80ab015c02a803512ed0156244800f0032015c87f87cf203a1f443c1805d01ce1a4c02a8e6117422c6c742801480bb028402e82e5137d017631c82bf0ef1015e0078f3480ab003c16386930ec64d0c00a40419222275434c403b8eb6006201cc495002d00b6062845c802b297c01c8495005a00e42c48017002a070401c804100aa015c1c9803a80af2ecc33989c880ab1ec439d8e83050501062438038802b005c01c8057008200d401680551636164400c801513a101564d380390922006400b8041006a0b2402a8649002a0e3c7558b8c8083010451f8017007212442438019010228d202bc48d0071015601c8b2d00aa00b2020c58d007100b6016803996560104596821903e62c9c0208b2b165a086443b81f300ae120c01c405780822cac596821910ee33f4505404384de0b3c2888861101213f469b8f370fde04440c983fb01d501060218a0b165601047188a5e8083198c0204043806a010a028c0a10696164a021c00f01fe00140218b27018a2cac32087d10f061cd430c864914be016c58c83db09f22f1c2f6882a8087001459586410fa219245938a5f161e25ac58c40418b722c9a01fc53f003100f619b80188077164400c403993de0094552402d8b1a2c9a00ac1bf072500461f4830e801f005424580150caa270c008800f031a00e432d85ad081e010c33c825b0ba6456c2cc82f31f4a0bd4016801509260a1401c80f11a4200fc01d8ca91942327c6288c5d007a30f201fc039005a184c30a8bfd17c6300c5fd8be500ba2fa4082856d24fa0ada01dc03900a200b401d8c8b1912323c62c8c39189e00f609e8104807700541ba81ff069a024c48880df18b5003e00780510bee184401d9095008100ee0078c9d00a2321c11f8bf901ca06e400a83750c26185417a826b0e5e43b43ae91d700f200ec63a8137082e309a007c2a3002a122c02885f7212a005432e8655060a003a01cc0110072021c00a803d086e10d4215807d038a047c0f58884807b00e400880150916008c0e2403980ca01ac00a805700a2018c0a0803d06ea2aac03b86bd0efe00e432a85d90b5a08540288141002a00442718493122200fc06f8c5680d717cc2314063802a018c008818b0732445c00886550bb203c437740658022062c043802d002a0dd42f98bfd17fe0fc4188859d035a036421b8c0303c20ed41cb8bfa80c717cc2d1405d8022138c32e8bed046200fa02bc3970029003e30986111d82003c4854051802a0e64016801506ea004427186130cba195430a85d90b1645442d68f5119f24a84118801f006600fc5f68c7d18de31e49448c6d18e201741f5823d053630d463a81831a3a056487083b306c221fc63b403f8c26184430a897f043200fa021c67904b6083a020c2bb196100fe1568128807300541ba8039193e2ad46444039955600541ba8199156a32345568c8e802b00545fa801500221854308802d17fa006401c8bfb06ee300c2918be30ba630241fc8bf10486128409b814717d201ec5ef4039802a2f8c02086130c2a0d6400a802d17fa00fc01c8d4317b60ecc0318bf10022138c309865d0caa184430a8bed04720504021897f0d7e08642ba8129181243e43f7861907f203144c781a51a8900fe2ad86130c2a0d645f8865507b2014469085d918060d7c5ff857502ee0fa41e88bef17da04bc0bc8be8807318543098359076600546a18bdb17e22fb435382430b76) (ReplayFast.packedGroup 6 0x18d402e843d006201442c18219002a190429d810b12ae11b453740518a7601f446e807f0c6a01744628171014e14ec040809d00a20b74031c05306dd014604e85830012131c00a843d0c821f443c78ab10b160e6c1ca82ff06b212b40a58051024605a2028c0190c720b0c3ad40318a7601f431a805d0a762ac434885bf19ed0076017801d0062031a00dc00916b9004600489ab001f003c31c81f30b71003e10c8e868013002401a801a8013006c03180090166006a004c009001e06d432087d10f52004403b8219162e003c00880c50a864af432087d10f5206d403b87d90f421e3c3c187350012006c31c82c900b6296c6d5827d1ac62114051889d04da09cc138833b0662043c0ab86f3029a005426a810d0fda05cc83c8ee5045637e2008c6410fa2003c0da80cc801f19043e887830022006400780151a5600243e9860905662c32007c01100360b2431c80db01ba004400c8009170e006c00482c9015e004405c84d50a860d6432087d1042a01440078f0b1eba174403a805f02f23f648008ffd033608046cf400f80360b2426a854306b203248798147089a003c0aa84b71dca026c3a440af80360b2406d80c50022006405c86410fa21e0c19b8465021e287c00d82c9019208c404dc01b041a19c2008c48b0432031400480111d86026c60089cf0e26271a04dc21911b50046004821900221bc42d380af1346296c00d82c90172032432087d10e6a0e2c0df8cf5065609f4087826d0fda287c08681ad1ba212dc2d0401184320dd400486410fa6182400a82b3162e182432087d301360acc3ed87510fb21e843e88009161a296c4d1805b15da33bc1c58125002102be31c809b0432002432087d90f421f443c187d30c12033c00a80af0566341406181130145033e00d80090c72026c16180c50192033c38980d7059208e4118809715be094433840d7818a24546d58988819f18e404d82c30432006c00482c91636162c11892a115be273c40b89c0815f086400a8bb7015d030e54a805b1252033c53640af843219043ec87a10fa200245778b1b11222e54067895c8137002416e869300360b140048543013602bc2d380d70186042a06bc6410fa206d404d80cd815e05fc4488b1a815f0024586409b836a006c00486410fa2026c00c80af06721a4c16280df0982033410c8a950d260b1432087cf203a02e402b80150ec6016a066c0091b561d6449c40af8f52358c2a685510a62169c791409b80360b1432087d10f061ea400482dd036a037c2608b870a9a48e4028c7a91ac615442d38a888013006c92b801b001219043e8810f16d22112004c01b0166006c16486410fa2150c02d80510cc608dc0048a5d015e026c00a40098036150c31c800880a3016c00d86410fa2150c31c80cd002a02bc0ad8aa10013002402840cd903a0ea405088c9010e0b2444385d50fc502be261833e8037150c00d8a43010b1a4c023c2c709c2018201bc4b90029009626f80d9088e1344283816512f5006e01b801b008e0094680890d00b622445034037819a006e0238025003600dc04284551429021695c886e806f011c680878f0f0602bc21584850c821f643d084e1010a009402d8a09044a00dc00a40af808e009400d86410fb21e8431c805b10b602bc5018a090206005406784890145011e023801b25a210c421784ff091634042a180d70b5215c45348ec3090607942a284c50029035e05784831411011e2458019003634043d4804701f215c40578a0703ca1aec0048a10808f13dc31880d68037150c00d848b008d03e607c800914b6125c00c8335100e299207cc9f714b6236476184cd03c903b69089305175e064406780ed048206040a1818709ca03e2008c011129d01de2d38e66801f0b2431b8077001d042e10c80150c821f4c304880503d2131c11484c51b9a2702084c3330031041e34980fa820b2e0c106836881ff0b1c06f40fb859202e207bc4831a59003e007818e81e7003c19040f1801e40da075c00f04c903a600780f281cf003c1e340e1801e398206fc00f2429036e0078e7881b3003c38340d7801e387a066c00f0d05030e00784ce8173003c9a140b5801e2b42059c00f01fd029e00784be8133003c0f74093801e331a048c00f1709021e00790388103003c4cd407f801e1f8203ec00f1f4101ee007875280f3003c8424077801e4a6a03ac00f2309019600781a880c3003c330405d801e181202ac4d30029006e02180470032006c31c805500c204241ac807921fe1f443c1805d066e2f5c695806500290176007804300aa011c02e80ff00ed017631c80190086018403c90ff0f9e1cf43e8873500aa04241ac801b0582086402e80470a1e0b3c03d807505d63fba03dc2cf0c3235ec96f81c3178a1aac46f871880f3015402180610212086432087d116461cd43718ad912c234a454a406180aa017400c804300c2018e00780ff008d01860308077021239ac5a480631a0101de10c8a5315c238c44ff4061826e1874084806100ee17bc0f340778c3a18ec3ed87cf203a1f4410c8077066e029c52d857103e228ca03bca890ae228b2030c61d0c761f3c39e87db04323b8c03085ce80c729442b889fc80bb010c02384830032010c00d8aef066e011c02e84f700c618e408483590bde2d54247806589ee0b041758bbf1fdd018e30c861d159d))) (q (q (ReplayFast.packedGroup 6 0x223c01c400f801a049c006800f00e6013c059809b00b2014c00185e700ea01440638d9a80a700340078073009e02cc34480030a6202bc6ad84cb00b5003e3448687000a021c43b80fb0006027c0298b1b00c2003c03f40538d0e03ec04f8087000a000c02780b30bca0162016c02d01220d0c006402d8116029404588770d0e021c2c8801900a60a0416480b9002a2bbc21f870f0982013c344808d14ee29b4145802c811b023447a935f092a2522046c7870f5a2bdc0d58aec80a7022c43b8aef0d0e1634313868914ea2d9c24a80531295022e2c6800d05522bd400682a9133e1a2402d808f0b220034154808b0032280c33987af0f621e2439d808d1c79023e3448591001a047c154808b0b7a28a41cd92b90032016c3e3845514d902362f688f5090e2bba045c04f15ed01f63d8873b044501de2ff84b0801f0e3c00740678c8e3d7a029c88f15e900360298627009e1a1c2c88851011a019c00684730cf601dc00c858d0c8e174c03e875a80ef014c31380770d0e0234027859110a2019c00684730cf6113c00c808b0b1a0b2415c85d302be1d6a033c0f306e500360298077011e014c3138077011a0034343804f00ce164400c858d0d12191c0e7884d15be10e42388910801b014c2c8808b00ee189c2c6804f0d0e0d6460581ed0a4225341e5800c811b1254029408b890e014a03ec1cf00320f9c9a7804d064901de02986870c8e1b92033c07903f1018e137804680a7018c40e805280c7019c029804f0b2610ac011405380b2022c00180530026015e0df807480a7000c2d3804f01661ecc03a800300263434023404f86fe1d0405e85c30d0e17642128433105a19b2010c0050b4e000a006c2eb05d21a1c2e485d8800f015c3498087000e013c5488ec900421d640068203020e164c15082f2809f1a4c00382030bb216ec2c94021806a1284003c2c501be138402980630822162c05980cf009e083406880d701a64b84349800d01960b1406f80070ff6041c00a84e1006a02342608203000601dc02181bf087e008403e83390eed01de04e853100ee029c2d387aa80c7033c027820d01a2034c9708693001a032c16280df09c200d410180030b1602cc2ec85ad00b2169c05680c9014e09a403140c9815a080c00182c501be138402c8107002a00d402181bf107102b616280df09c2014e02c80350192003a003c0cf009e08340688693045602b4029800681af4b8471b4007800e0032068d2e1052902b6027822b040626fa027c2c501be4b8410182350462013c06881070159034602783d50ada1292067c4370e3d03362c580b28193080c00180c90f5a162c0d580b281930b1434980c90c9602e400a40c98406000c2d38b588007000c59c40c780063652061c00308a502ce0018b3c815f000c4bf40a7800635aa04fc0031bcd02760018d1a8137000c518409780063b02048c00315f101fe0018b9280fb000c56b407780062a4a03ac00314cd018e0018a5680c3000c54f405d80062d0202cc003162901460018a12808f000c563404380062c82018c0031171006e0018ab68027000c4d64011800627d2007c9cd0007003c00880030d26011c07082dd041602b404e806280070044164800309c2028411c8faf2235002605080870592274c2ea81b08007000c00a80130062016c0048b9900363014485828515ea006c32087db0ea21f643d086eb0c3200244ca8d8109ce2c4c076847f1282006424e8b1d19de0edc4a7403181660042009c00900362cea001c00900362cec00884d50006002430c8b3714c642243e887350062138c01a8013163a06d46df8b3f25ea2502018c00300122cdc84487d10e6a006c0088a6305921fbc15682cb121616b46e8803104fa09b484a92a1137900c600881b500270b2405c84d5075a140c0824011801e000c0048b37002600c40078011001242243e882af14c5004e007801300122b0a018c00f0012283a009c01b0c7216e4004801309c203fc32087db0ea21f5c88187d10e6a00445318a0f15ea38f473782611d4609b41104013803600244ca80130c821f4c3048b13141e28ec0ed4013890a18e400d85b90025006e00186390432022c242859280270e84001c0030b0600242c580428007000c018827704ea18d42c180130036073c6ee85bb0b161a4472e824d0b4217641c280f702ba058402c401b8166000a009c51f0007160c32087d10e6a00c4001801304da0024456827f14c5004e00185bb19d60054018827704ea2ac419e866d04da180c32087cf203a1f4439a86350b06004402d80910e02084c77780d1040e006c3b186570cb2004a00dc009149a38f4559401384ee09d403a8dd3013d000e01886030c821f4431a85830012182400d80030cda16ec0488eef132a39943dc400380620b2455885bb118a09d430186350b06014432b805d00060a64009816b01cd017683c81d280070b2455888c5006209dc13a8239012e0274001882f063e0eac2c5843b0075014601885830c6a19043e8873504da04cc004805105320b2455885bb04ee09d430185d91ad2162c2bc843b01de006411c81b501d2215402d827d029226444264051859201842dd853b0b02135472e401b8b06006a018c0310a76237403e863500ba10f4028805b09b21a44217852c80a314ec00a82190c82160c004846d167500c629d807d11ba) (ReplayFast.packedGroup 6 0x3c2c6cf8e9b0276052448840138046006c00f800f002600a402881cf07a20854684806703a20d4c0168f0b1b3e00347ec823f01ca099c398802f15223b248e98071008e01f47fc8ffb07e2071a017c0510065008e00d801f001e004c028802307a20744017803380764c6c2ec402f801a006c5488ec923a6174c023807a8047006c00f800f15be004e0fb81f501aa2a440198ce30025007e27083b3001a0144007802500ce073c00f8cf90045007e0068049001e073c03f81d903ea007c017803300aa00f48e9831b00fa005403a806100ba018c12c805880ff003400781cf004700a40248adf00ea3f5c7ca823f0d4e38fc0b28149004501f60468d9c80f700a40ca8061005202ec054855f266501062028fda8047008c0204079804611c203bc023137101d601189d4800711e400140738046058a033c70f0005018e011890a80c3008c562405d804627e202cc023074d015e315800280ab18a400140518d1a000a024c02305d5011e01182f08087191c001403f893e000a01ec079017d00e61648b248017000c2c8800a80631254001400b800612540018039006a00c499c803d0016244401f808706b2264c2c28403046600a201fc003267207547cd858d009900f601c8003006a00c499c8645007a3e6c01f82c9010e0d642c28911164a35fa01fc0030b1a4ce4026403d9326155c92b8e55210100e67b080311d424ce47fe8049011211dc787900f01ea26d436e87690daa046408480390042493c80583f3073d00c60018031267200ac7fe80350042493c2c683df002d00de1b980351a6100c601d802b9bb20f9c00186430aa601ea013c0030c8e019c67d80191eb900969248002804702dc00140218b12000a00dc48d000500567cc8f9700323592009c3730075004627380248013000c31484e309ce1204016924f006d001e2c88002800b36747ca82011fad000e01a804300ea004408980a300ea00ac00180050562018c006809d018a23ac00380090d521cdc010827c802301d40068005000e027401580c511d600240614003801a001400380030b72073a001c005000e0034009802b018a009c00d80110c9200c40118003085a033400a4027804e00c600280070041009e002808518e600ac0628023000a001c00480590086009c028402b816a0012013c003018e01f200ac061001200fa002c075000a009c062801511d60034004809d00860144329873b001a02746c585ed1c7a004a002c027018a0054004800d013a004c002800300ae01ca013c04300ea097c0018015004e1ce43d6807f00564ddc02840278122097c0018015001a002402e807f005601440e0802704fa1ec41b1402b8d2203c2013c7290ea2097c32480030a1e07046bc80730226045426680c104c2004a00ac091008601d4013802b00b20ce400a402b865634bc6d78076804f23ac0048027001e000c01e848b00b5009e028800d013a13243dc8715004235d4452804704da004c1308df5059642540ec8ea28043003c057400980120084007809a804300240108058802b001400140098012026416480808013008c00185a900a20034004802300ba010c02d84e1004e021c05082c9002a01541f185d50202057a004c00d00ba020400480070b1602cc01180030c9a00c40488013008e00ac03a40818046000c2d480508013008c00185a900a2008c0418081085600247c7883703c637444194083885615047c788fd0b3621f202ac05507c100d601a808b039e020a046cfef00323fc2041c4870116020c01a8489001a218c160809705d602bc7ca408b890a121c04a408382a6020a044cffd1b4a0064802408389be120c02d84870006020c2d484450912028c431807503823b7c3a780910322443c0094083890e0224028407f80461384001807f0b4e016203fc02d0982003404e80030c161e9403f87ad07362ac405980751ace004a03fc4db001a0274001860b09820bb43c684df00ba016c679804280fb0ce403940278986009a03bc03d0005005e00b86ce80e7182c1c0405780ae000a038c3fd108100661bc801880df0dec00c406d86fa0062035c06d0031014e0378018809f01c400c4039865a006200ac3a9002900b626a8014804b113400a4023801a16e2000c05f0001005e2a185fa801f1fe4006c023001e16340e78591003200b4027868912a20034046898f01620644029400d8046005c2de800d023e003c027862700d64ae42c681cf01fa25f403b80eb0775008e0078495004621dc007870f0d0e021c16485910b1a1a242e980ab01de1c1432f87210ada49f42144017801a1a2402d802d0072047c00785910032189c2c6804f0d121a1c03981cf00fa127c00b808300fe132c26180151156022c4b789851346070407e8025181602363238324811700b4007858d0b22006401c80730d12013c03e849f002e020c0c8808b13ca1be4532408b801e164400c8039005a01cc3438689009e163403e849f002e189c041807f0986005422384df037e3b7c3a7880b20fd020e50789ab14c606ec102407f832201fc0418a650df22612041c571111101fe5d687bd111101f60628a5d163a2c7c50489a500fa19ca039c00f0b2200642c6804f0d0e0b24043870f10ee3abc2608b0d163a2c7c365801480a712540264039801e164400c8689005a163422b80c500b6020c3438a630c4e)) (q (ReplayFast.packedGroup 4 0x40078007007635946a780790592024c42140058022007400780010062001c01a8dd906b2350c6b28005001201e46a74009806a003c003925706b1001692b804c800300c400380350012013c0358005001601bc036800f000200ec6a18f9903fa013401c8028800300c4494800708ee000c8be803706e63c2c7ff8e9b06160f440c280f51f2e06dc00040058012174c0078007006200d4009801f0082001400c83e70046005200fc01100ae007c0e7848100ca0b244de92a1041a01cc152400580a6013c008828504222b7c45d8045254203d411d824900820fe420d816d000a009c72a8e6c8027174c0a840098062001c01a80130012474c6988c2e8013004c003800b00da00ac23b8fff135e002402d402b806200ac48840138062001c00980691221004e003802d0032004c017813d1e1600ae0188007005500be0188007004e00ae015934e805b00441428f0d1ebe038c47b813d2255008e6cf82011fb1000e00880d500ee000a00fc01115524a5c295401180420042009c03112210046003801b003e00340078023082626bc3248013005a25f40178035018a0d4c3dc8f970fe6263c09880590eca00260088008805f003c0068359007e11bc488804900ea373a016c00f00a20854684806706b20d4c6cf802d02ce3a3c10d8e40805b) (q (ReplayFast.packedGroup 2 0xa1401b83730616367c6938da71a16012c02f818501ea04d436e8145033a067c01492a11b05002e1e8800306e50026007801f000a003c00080310012002c0268d648017003c0188007006a0b246cf803b004a005c049865e801300140078001000e00d40048d9f1aca0d4c56f8d4f2542271403c4009800a) (ReplayFast.packedGroup 0 0x21800d003600840008031000e003c002800908ee002c6b280030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32261 : (runProg 6 (evenMask 217) (s32261,get4 s32261 0) p32261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3935,(R Z7747 u28 28),(R u1 Z4 1)⟩,⟨Z982,Z5216,Z982,Z982⟩,⟨(R u71 Z2012 71),(R Z6009 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),(R Z6914 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1312 u28 28),(R Z5356 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6406 u88 88),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3261 u125 125),Z7099,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4654,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5524 u29 29) u93 93),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u107 Z2439 107),(R Z6732 u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3488,(R (R Z7242 u75 75) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),(R Z5072 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5686,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2665,(R (R Z6818 u68 68) u88 88),Z2665,Z2665⟩,⟨Z3707,Z7494,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1097 u30 30),Z5247,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2057,Z6118,Z2057,Z2057⟩,⟨(R u57 Z3031 57),(R Z6938 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4382 u29 29) u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1378,(R Z5381 u90 90),Z1378,Z1378⟩,⟨(R u108 Z2294 108),(R Z6506 u88 88),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3322,(R Z7132 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z473 78),Z4772,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u65 Z1700 65),(R (R Z5549 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,(R (R Z6751 u68 68) u75 75),Z2482,Z2482⟩,⟨Z3524,(R Z7273 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),Z5732,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6841 u28 28) u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3762,Z7541,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4138 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z5290,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),(R (R Z6194 u28 28) u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6993 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4418 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1445 u84 84),(R (R Z5424 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2348,Z6599,Z2348,Z2348⟩,⟨Z3373,Z7164,Z3373,Z3373⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4820 u29 29) u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1738,(R (R Z5586 u29 29) u93 93),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6774 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,(R Z7404 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z882,(R Z5138 u84 84),Z882,Z882⟩,⟨Z1937,Z5778,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6864 u68 68),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z3825,Z7598,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,(R (R (R Z5333 u29 29) u90 90) u93 93),Z1193,Z1193⟩,⟨(R Z2160 u44 44),(R Z6318 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7046 u75 75),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4510,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1588,Z5472,Z1588,Z1588⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6713 u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3427,(R (R Z7205 u28 28) u75 75),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z686 78),Z4858,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1763,Z5625,Z1763,Z1763⟩,⟨Z2633,(R Z6794 u68 68),Z2633,Z2633⟩,⟨Z3651,(R (R Z7448 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z928,(R Z5192 u84 84),Z928,Z928⟩,⟨(R Z1974 u118 118),(R Z5959 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3873,(R (R Z7696 u28 28) u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3978 u84 84),(R Z7753 u28 28),(R u1 Z11 1)⟩,⟨(R Z1044 u29 29),(R (R Z5225 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2019 71),(R Z6026 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6920,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4314 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,(R Z5363 u90 90),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6418,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3293 126),Z7106,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4691,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5530 u29 29) u93 93),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u107 Z2444 107),(R (R Z6737 u68 68) u88 88),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3498,(R (R Z7248 u28 28) u75 75),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5077 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1846 108),Z5697,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6823 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3713,Z7503,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4027,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z5256,Z1107,Z1107⟩,⟨(R u120 Z2064 120),Z6138,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6946,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4391 u29 29) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1390 u75 75),(R Z5396 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2318,(R Z6514 u88 88),Z2318,Z2318⟩,⟨Z3327,Z7140,Z3327,Z3327⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4785 u29 29) u90 90) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1706,(R (R Z5561 u29 29) u93 93),Z1706,Z1706⟩,⟨(R u108 Z2491 108),(R (R Z6756 u68 68) u75 75),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3534,(R Z7299 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1905 117),Z5742,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2790 62),(R (R Z6847 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R (R Z7578 u28 28) u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4158 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),Z5297,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6214 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7002,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4426,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5430 u29 29) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2360 62),Z6610,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R Z7183 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z4831,(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1746,Z5592,Z1746,Z1746⟩,⟨(R Z2581 u52 52),(R (R Z6780 u68 68) u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3613,(R Z7415 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z897,(R Z5149 u84 84),Z897,Z897⟩,⟨Z1950,Z5821,Z1950,Z1950⟩,⟨(R u120 Z2860 120),(R Z6873 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3837,Z7609,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z155,Z4230,Z155,Z155⟩,⟨(R Z1206 u56 56),(R (R (R Z5339 u29 29) u90 90) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2166 108),(R Z6346 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3233 u64 64),Z7065,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4523,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1600 u93 93),Z5502,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2409,(R Z6717 u68 68),Z2409,Z2409⟩,⟨Z3434,(R Z7212 u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4893,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1771,Z5636,Z1771,Z1771⟩,⟨(R Z2637 u52 52),(R Z6800 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R Z7461 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z938,(R Z5196 u90 90),Z938,Z938⟩,⟨(R u7 Z1981 7),(R (R Z5970 u68 68) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,(R Z7709 u88 88),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3994 u29 29) u93 93),(R Z7762 u28 28),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),(R (R Z5230 u29 29) u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6925,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4330,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1364 u28 28),(R Z5368 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6438,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7118 u28 28) u88 88),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z450,(R (R (R Z4754 u29 29) u84 84) u93 93),Z450,Z450⟩,⟨(R u1 Z1672 1),(R (R Z5535 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,(R Z6741 u68 68),Z2458,Z2458⟩,⟨Z3505,(R (R Z7254 u28 28) u75 75),Z3505,Z3505⟩⟩,⟨⟨Z777,(R (R Z5082 u84 84) u90 90),Z777,Z777⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5711,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6831 u68 68) u88 88),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3737,(R Z7515 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5266,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2071,Z6166,Z2071,Z2071⟩,⟨(R u121 Z3057 121),Z6963,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4399 u29 29) u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1426,(R Z5406 u90 90),Z1426,Z1426⟩,⟨Z2332,(R Z6534 u28 28),Z2332,Z2332⟩,⟨Z3341,Z7149,Z3341,Z3341⟩⟩,⟨⟨(R Z515 u43 43),Z4805,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1720,(R (R Z5567 u29 29) u93 93),Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R (R Z6761 u68 68) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R (R Z7343 u28 28) u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z5116 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z5762,Z1919,Z1919⟩,⟨Z2843,(R Z6853 u68 68),Z2843,Z2843⟩,⟨Z3783,(R Z7588 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4182 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z5316 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6250 u88 88),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3191 62),Z7024,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4470,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1562,Z5448,Z1562,Z1562⟩,⟨(R u126 Z2380 126),Z6630,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z625 u29 29),Z4839,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1755,Z5601,Z1755,Z1755⟩,⟨(R Z2586 u52 52),(R (R Z6784 u68 68) u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3619,(R Z7427 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z913 u84 84),(R Z5165 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1955,Z5842,Z1955,Z1955⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6885,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3859,Z7624,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4258 u29 29) u90 90) u93 93),Z161,Z161⟩,⟨(R u57 Z1244 57),(R Z5344 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2187,(R Z6362 u28 28),Z2187,Z2187⟩,⟨Z3246,(R Z7077 u80 80),Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),Z4566,(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨Z1604,(R (R Z5513 u29 29) u93 93),Z1604,Z1604⟩,⟨(R Z2427 u43 43),(R (R Z6721 u28 28) u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,(R Z7220 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z703 78),(R Z5060 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1791 u43 43),Z5656,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2643 116),(R (R Z6808 u28 28) u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3670,(R Z7467 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R Z964 u84 84),(R Z5201 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5986 u68 68) u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z6903 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3881,(R Z7734 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,Z5236,Z1079,Z1079⟩,⟨Z2052,Z6090,Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z6931,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4374 u29 29) u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1369,(R Z5375 u90 90),Z1369,Z1369⟩,⟨(R u108 Z2280 108),Z6490,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3318,(R Z7128 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z462 u14 14),(R Z4766 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1692 65),(R (R Z5543 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6747 u68 68),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3512,(R Z7265 u75 75),Z3512,Z3512⟩⟩,⟨⟨Z783,(R Z5094 u84 84),Z783,Z783⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5726,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u117 Z2761 117),(R (R Z6836 u68 68) u88 88),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3757,(R Z7524 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4131 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5271,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u120 Z2076 120),(R Z6182 u75 75),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4413 u29 29) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5419 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R Z6566 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,Z7155,Z3355,Z3355⟩⟩,⟨⟨Z547,(R (R Z4815 u29 29) u93 93),Z547,Z547⟩,⟨Z1729,(R (R Z5575 u29 29) u93 93),Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7398 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z873,(R Z5128 u84 84),Z873,Z873⟩,⟨Z1928,Z5768,Z1928,Z1928⟩,⟨(R Z2850 u56 56),(R Z6858 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3818,(R Z7592 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4199 u29 29) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1174 71),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,(R Z6298 u80 80),Z2145,Z2145⟩,⟨(R u126 Z3203 126),(R Z7040 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z334,Z4486,Z334,Z334⟩,⟨(R Z1579 u29 29),Z5463,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2388 126),Z6654,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3418,(R (R Z7197 u75 75) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R Z651 u93 93),Z4847,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨(R Z2611 u118 118),(R (R Z6788 u68 68) u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3644,(R (R Z7439 u80 80) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z917,(R Z5176 u84 84),Z917,Z917⟩,⟨Z1963,Z5923,Z1963,Z1963⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),Z6889,(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,⟨Z3863,(R (R Z7689 u28 28) u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z166,(R Z4267 u90 90),Z166,Z166⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5350 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6374,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3257,Z7088,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z395 1),Z4627,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5519 u29 29) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z6726 u68 68),Z2431,Z2431⟩,⟨Z3470,(R Z7230 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R Z5065 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z5670,Z1822,Z1822⟩,⟨(R u116 Z2649 116),(R Z6812 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3689,(R Z7473 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z969,(R (R Z5208 u29 29) u93 93),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z5994 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z6909 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3895,(R Z7741 u28 28),Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3943,(R Z7748 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5222 u29 29) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z6010 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),(R Z6916 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5358 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6407 u88 88),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3263 u125 125),Z7100,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1655 u80 80),(R (R Z5525 u29 29) u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2440 107),(R (R Z6733 u68 68) u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3489,(R (R Z7243 u75 75) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5073 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5687,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6819 u28 28) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3708,Z7496,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),Z5248,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,(R Z6126 u88 88),Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R Z6939 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z296,(R (R Z4383 u29 29) u93 93),Z296,Z296⟩,⟨Z1385,(R Z5390 u90 90),Z1385,Z1385⟩,⟨Z2295,(R Z6507 u88 88),Z2295,Z2295⟩,⟨Z3323,(R Z7134 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z477 78),Z4776,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u65 Z1701 65),(R (R Z5550 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2485 108),(R (R Z6752 u68 68) u75 75),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3525,(R Z7275 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z5736,Z1899,Z1899⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6842 u28 28) u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3763,Z7547,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z5292,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),(R Z6202 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6994 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4419 u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5425 u29 29) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6602,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z7166,Z3375,Z3375⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4821 u29 29) u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1741,Z5587,Z1741,Z1741⟩,⟨Z2560,(R Z6776 u68 68),Z2560,Z2560⟩,⟨Z3606,(R Z7406 u80 80),Z3606,Z3606⟩⟩,⟨⟨Z884,(R Z5142 u84 84),Z884,Z884⟩,⟨Z1945,Z5782,Z1945,Z1945⟩,⟨(R u120 Z2856 120),(R Z6866 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3830,Z7605,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4224,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1196,Z1196⟩,⟨Z2161,(R Z6322 u80 80),Z2161,Z2161⟩,⟨Z3211,(R Z7048 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z339 7),Z4511,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1589,Z5486,Z1589,Z1589⟩,⟨Z2401,(R (R Z6714 u68 68) u75 75),Z2401,Z2401⟩,⟨Z3428,(R Z7207 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z687 78),Z4860,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1764,Z5630,Z1764,Z1764⟩,⟨(R Z2634 u52 52),(R (R Z6795 u68 68) u88 88),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3656,(R (R Z7450 u28 28) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z930,(R Z5193 u90 90),Z930,Z930⟩,⟨(R Z1975 u118 118),(R (R Z5962 u68 68) u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2942 57),Z6894,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3874,(R Z7705 u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3986 u90 90),(R Z7754 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5227 u29 29) u93 93),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u71 Z2021 71),Z6030,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4315 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1361,(R Z5365 u90 90),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6422,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3294 126),(R Z7108 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4702,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R (R Z5531 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u107 Z2446 107),(R (R Z6738 u28 28) u68 68),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3500,(R (R Z7249 u28 28) u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5078 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1847 116),Z5707,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6824 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3715,(R (R Z7512 u28 28) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5257,Z1108,Z1108⟩,⟨(R u120 Z2068 120),Z6149,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3048 121),(R Z6948 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4392 u29 29) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1391 u75 75),(R Z5397 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2319,(R Z6522 u88 88),Z2319,Z2319⟩,⟨Z3333,Z7145,Z3333,Z3333⟩⟩,⟨⟨Z496,(R Z4787 u90 90),Z496,Z496⟩,⟨Z1712,(R (R Z5564 u29 29) u93 93),Z1712,Z1712⟩,⟨(R u108 Z2497 108),(R (R Z6757 u68 68) u75 75),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3545,(R Z7300 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1909 117),Z5746,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 Z2792 62),(R Z6848 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,(R Z7580 u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z6222 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7003,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4447,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z6611,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R (R Z7188 u75 75) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z599,Z4832,Z599,Z599⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨(R Z2582 u52 52),(R (R Z6781 u68 68) u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3614,(R Z7416 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z909,(R Z5151 u84 84),Z909,Z909⟩,⟨Z1951,Z5822,Z1951,Z1951⟩,⟨(R u117 Z2862 117),(R Z6875 u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3850,Z7611,Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z156,Z4231,Z156,Z156⟩,⟨(R Z1207 u56 56),(R Z5340 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2173 108),Z6350,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3234 u64 64),(R (R Z7072 u28 28) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4530,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1601 u93 93),(R (R Z5509 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2411,(R Z6718 u68 68),Z2411,Z2411⟩,⟨Z3437,(R (R Z7216 u75 75) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5057 u84 84) u90 90),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1787 u43 43),Z5646,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2638 u52 52),(R Z6801 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3665,(R Z7462 u80 80),Z3665,Z3665⟩⟩,⟨⟨Z940,(R Z5197 u90 90),Z940,Z940⟩,⟨(R u7 Z1984 7),(R (R Z5971 u68 68) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3878,(R Z7711 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3995 u29 29) u93 93),Z7798,(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),(R (R Z5233 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2035,Z6074,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6926,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z270,Z4350,Z270,Z270⟩,⟨(R Z1365 u28 28),(R Z5371 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6446,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7120 u88 88),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z456,(R Z4756 u84 84),Z456,Z456⟩,⟨(R u1 Z1674 1),(R (R Z5536 u29 29) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,(R Z6742 u68 68),Z2463,Z2463⟩,⟨Z3506,(R Z7258 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z778,(R (R Z5086 u84 84) u90 90),Z778,Z778⟩,⟨(R u108 Z1855 108),Z5715,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6832 u68 68) u88 88),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3739,(R Z7517 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4126 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5267,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u120 Z2072 120),(R (R Z6174 u75 75) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6964,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4400 u29 29) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1427,(R Z5407 u90 90),Z1427,Z1427⟩,⟨Z2334,(R Z6538 u28 28),Z2334,Z2334⟩,⟨Z3351,Z7151,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u43 43),Z4807,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1723,(R (R Z5570 u29 29) u93 93),Z1723,Z1723⟩,⟨(R Z2530 u53 53),(R (R Z6763 u68 68) u75 75),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3563,(R Z7355 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R Z5121 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z5763,Z1924,Z1924⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z6855 u68 68),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩,⟨Z3784,(R Z7589 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4186 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z5317 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6262,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7026,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4473,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1563,Z5452,Z1563,Z1563⟩,⟨(R u126 Z2382 126),Z6634,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,(R (R Z7193 u75 75) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z629 78),Z4841,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R u116 Z2589 116),(R (R Z6785 u68 68) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3620,(R (R (R Z7434 u28 28) u80 80) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5170 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,Z5845,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6886 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3860,(R (R Z7633 u28 28) u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4259 u29 29) u90 90) u93 93),Z162,Z162⟩,⟨(R u57 Z1245 57),(R Z5345 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6363 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3247,(R Z7079 u80 80),Z3247,Z3247⟩⟩,⟨⟨Z387,Z4567,Z387,Z387⟩,⟨(R Z1605 u93 93),(R (R Z5514 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2428 107),(R Z6723 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,(R Z7222 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5061 u84 84),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨(R u116 Z2645 116),(R Z6809 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3672,(R Z7468 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R Z966 u84 84),(R Z5202 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5989 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z6904 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3882,(R Z7736 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5239,Z1082,Z1082⟩,⟨(R Z2053 u56 56),(R Z6102 u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6932 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,(R (R Z4375 u29 29) u93 93),Z289,Z289⟩,⟨Z1372,(R Z5376 u90 90),Z1372,Z1372⟩,⟨(R u108 Z2281 108),(R (R Z6494 u28 28) u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3319,(R Z7129 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z464,(R Z4768 u90 90),Z464,Z464⟩,⟨(R u65 Z1694 65),(R (R Z5544 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6748 u68 68) u75 75),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3515,(R Z7267 u75 75),Z3515,Z3515⟩⟩,⟨⟨Z811,(R Z5095 u84 84),Z811,Z811⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R u117 Z2764 117),(R (R Z6838 u68 68) u88 88),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3758,(R Z7526 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4134 u29 29) u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨Z2078,(R Z6187 u75 75),Z2078,Z2078⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6984 u88 88),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4414 u29 29) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5420 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),Z6574,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,Z7157,Z3357,Z3357⟩⟩,⟨⟨Z548,(R (R Z4816 u29 29) u93 93),Z548,Z548⟩,⟨Z1732,(R (R Z5576 u29 29) u93 93),Z1732,Z1732⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6771 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,(R (R Z7400 u80 80) u88 88),Z3570,Z3570⟩⟩,⟨⟨Z875,(R Z5132 u84 84),Z875,Z875⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6860 u68 68),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3821,(R Z7594 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4200 u29 29) u93 93),Z88,Z88⟩,⟨(R u71 Z1175 71),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2154,(R Z6302 u80 80),Z2154,Z2154⟩,⟨(R u126 Z3205 126),(R (R Z7042 u75 75) u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4490,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1584,Z5465,Z1584,Z1584⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6662,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3422,(R (R Z7199 u75 75) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z683 78),Z4848,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1760,Z5612,Z1760,Z1760⟩,⟨Z2613,(R (R Z6790 u68 68) u80 80),Z2613,Z2613⟩,⟨Z3645,(R (R Z7444 u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z922,(R Z5177 u84 84),Z922,Z922⟩,⟨Z1965,(R Z5954 u68 68),Z1965,Z1965⟩,⟨(R u57 Z2938 57),(R Z6890 u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3864,(R (R Z7690 u28 28) u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,(R Z4271 u90 90),Z194,Z194⟩,⟨Z1296,(R Z5352 u90 90),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6378,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3258 u125 125),Z7090,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z4630,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5520 u29 29) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R Z6728 u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3471,(R (R (R Z7238 u28 28) u75 75) u88 88),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z5066 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,Z5671,Z1825,Z1825⟩,⟨Z2655,(R Z6813 u68 68),Z2655,Z2655⟩,⟨Z3690,(R Z7474 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z971,Z5210,Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z5998 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6910 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3903 u84 84),(R Z7742 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R Z7749 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5223 u29 29) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R Z6011 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6917 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4310 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R Z5361 u90 90),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3291 126),Z7102,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4670,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5526 u29 29) u93 93),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2441,(R Z6734 u68 68),Z2441,Z2441⟩,⟨Z3491,(R (R Z7245 u75 75) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5691,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2694 116),(R Z6821 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3710,(R Z7501 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1101 u30 30),Z5250,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2059 120),(R Z6130 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3043 u43 43),(R Z6940 u80 80),(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4384 u29 29) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1388 u75 75),(R Z5391 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2310,(R Z6510 u88 88),Z2310,Z2310⟩,⟨Z3324,(R Z7136 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z479 78),Z4778,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u65 Z1703 65),(R (R Z5559 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2486 108),(R (R (R Z6753 u68 68) u75 75) u88 88),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3528,(R Z7278 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1900 117),Z5737,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6843 u28 28) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3765,Z7558,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4146 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z5293,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6206 u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z6996 u28 28),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4420 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1541 126),(R (R Z5426 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z6606,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,(R Z7180 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4824 u29 29) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1743,Z5588,Z1743,Z1743⟩,⟨Z2566,(R Z6778 u68 68),Z2566,Z2566⟩,⟨Z3609,(R (R Z7412 u80 80) u88 88),Z3609,Z3609⟩⟩,⟨⟨Z887,(R Z5146 u84 84),Z887,Z887⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨(R u120 Z2858 120),(R Z6868 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3833,Z7606,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4226,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1203,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1203,Z1203⟩,⟨(R Z2162 u44 44),(R Z6330 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3231,(R Z7050 u75 75),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z340 7),Z4514,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1597,Z5492,Z1597,Z1597⟩,⟨Z2403,(R Z6715 u68 68),Z2403,Z2403⟩,⟨Z3430,(R Z7208 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z695 78),Z4862,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1765,Z5631,Z1765,Z1765⟩,⟨(R Z2635 u52 52),(R (R Z6796 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3658,(R (R Z7452 u28 28) u80 80),Z3658,Z3658⟩⟩,⟨⟨Z932,(R (R (R Z5194 u29 29) u90 90) u93 93),Z932,Z932⟩,⟨(R Z1976 u118 118),(R Z5966 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2943 57),Z6895,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3875,(R Z7706 u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3990,(R Z7756 u28 28),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R (R Z5228 u29 29) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2022 71),Z6050,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6923,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4316 u29 29) u93 93),Z247,Z247⟩,⟨(R Z1362 u28 28),(R Z5366 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6426,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7110,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4751 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u1 Z1663 1),(R (R Z5532 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2451,(R Z6739 u68 68),Z2451,Z2451⟩,⟨Z3501,(R (R Z7250 u28 28) u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5080 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1849 108),Z5709,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R (R Z6829 u28 28) u68 68) u88 88),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3733,(R Z7513 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z5258,Z1110,Z1110⟩,⟨Z2069,Z6150,Z2069,Z2069⟩,⟨(R u121 Z3055 121),(R Z6960 u88 88),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4394 u29 29) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1392 u75 75),(R Z5401 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2320,(R Z6530 u88 88),Z2320,Z2320⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩,⟨⟨Z499,(R Z4793 u90 90),Z499,Z499⟩,⟨Z1714,(R (R Z5565 u29 29) u93 93),Z1714,Z1714⟩,⟨(R Z2504 u80 80),(R (R Z6758 u68 68) u75 75),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3546,(R Z7310 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1911 117),Z5752,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2825,(R Z6850 u68 68),Z2825,Z2825⟩,⟨Z3780,(R Z7581 u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5302,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6230 u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3181 62),Z7016,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4467,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1558,Z5437,Z1558,Z1558⟩,⟨(R u62 Z2365 62),Z6618,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R (R Z7189 u75 75) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4836,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1750,Z5598,Z1750,Z1750⟩,⟨(R Z2584 u52 52),(R (R (R Z6782 u68 68) u80 80) u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3615,(R Z7418 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5155 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1952,Z5830,Z1952,Z1952⟩,⟨(R u117 Z2865 117),(R Z6882 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3854,Z7613,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z157,Z4246,Z157,Z157⟩,⟨Z1235,(R Z5341 u90 90),Z1235,Z1235⟩,⟨(R u108 Z2175 108),Z6354,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3235 u64 64),(R Z7074 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4551,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1602 u93 93),(R (R Z5510 u29 29) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2423 u43 43),(R Z6719 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,(R (R Z7217 u28 28) u75 75),Z3441,Z3441⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5058 u84 84),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1788,Z5652,Z1788,Z1788⟩,⟨(R u116 Z2640 116),(R Z6803 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3666,(R Z7463 u80 80),Z3666,Z3666⟩⟩,⟨⟨Z942,(R Z5198 u90 90),Z942,Z942⟩,⟨(R u7 Z1986 7),(R Z5974 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z6901 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3879,(R Z7713 u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3996 u29 29) u93 93),Z7800,(R u1 Z17 1)⟩,⟨Z1076,(R (R Z5234 u29 29) u93 93),Z1076,Z1076⟩,⟨Z2041,Z6078,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6927,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4370 u29 29) u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1366 u28 28),(R Z5372 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6450 u88 88),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3306 126),(R Z7121 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z460,(R Z4757 u84 84),Z460,Z460⟩,⟨(R u1 Z1675 1),(R (R Z5540 u29 29) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2469,(R Z6743 u68 68),Z2469,Z2469⟩,⟨Z3509,(R Z7260 u75 75),Z3509,Z3509⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5087 u84 84) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 Z1856 116),Z5716,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u117 Z2757 117),(R (R Z6833 u68 68) u88 88),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3750,(R Z7522 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4127 u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5269,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u120 Z2073 120),(R Z6178 u75 75),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3059 121),Z6965,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4403 u29 29) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1430,(R Z5411 u90 90),Z1430,Z1430⟩,⟨Z2336,(R Z6542 u28 28),Z2336,Z2336⟩,⟨Z3352,Z7152,Z3352,Z3352⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4813 u29 29) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1724,(R (R Z5571 u29 29) u93 93),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6764 u68 68) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3564,(R Z7357 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z864,(R Z5125 u84 84),Z864,Z864⟩,⟨Z1925,Z5766,Z1925,Z1925⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6856 u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4190 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z5321 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6270,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R (R Z7038 u75 75) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4474,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1574 u29 29),Z5454,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6642,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3413,(R (R Z7194 u75 75) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z632 78),Z4842,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1757,Z5607,Z1757,Z1757⟩,⟨(R u116 Z2590 116),(R (R Z6786 u68 68) u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3633,(R (R Z7436 u80 80) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z915 u90 90),(R Z5171 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1959,Z5846,Z1959,Z1959⟩,⟨(R u120 Z2912 120),Z6887,(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z3861,(R Z7643 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4260 u29 29) u90 90) u93 93),Z163,Z163⟩,⟨(R u121 Z1276 121),(R Z5346 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6366,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3254,(R Z7084 u88 88),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z389 1),Z4570,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R (R Z5515 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2429,(R Z6724 u68 68),Z2429,Z2429⟩,⟨Z3447,(R Z7224 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z705,(R Z5062 u84 84),Z705,Z705⟩,⟨Z1818,Z5664,Z1818,Z1818⟩,⟨(R u116 Z2646 116),(R Z6810 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3675,(R Z7469 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R Z967 u84 84),(R Z5206 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5990 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R (R Z6906 u75 75) u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3883,(R Z7738 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5240,Z1088,Z1088⟩,⟨(R Z2054 u56 56),(R Z6110 u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3022 57),(R Z6933 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4377 u29 29) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1374,(R Z5377 u90 90),Z1374,Z1374⟩,⟨(R u108 Z2283 108),(R Z6498 u88 88),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3320,(R Z7130 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4770 u29 29) u93 93),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u65 Z1695 65),(R (R Z5545 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R (R Z6749 u68 68) u75 75) u80 80),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3517,(R Z7269 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R Z5096 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6839 u28 28) u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3759,(R Z7528 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),Z5285,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z6190 u75 75) u88 88),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6985 u88 88),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4415 u29 29) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1443 u90 90),(R (R Z5421 u29 29) u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2345 u125 125),Z6579,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,Z7158,Z3359,Z3359⟩⟩,⟨⟨Z551,(R (R Z4818 u29 29) u93 93),Z551,Z551⟩,⟨Z1734,(R (R Z5579 u29 29) u93 93),Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R Z6772 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R (R Z7401 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z877,(R Z5136 u84 84),Z877,Z877⟩,⟨Z1935,Z5773,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6862 u68 68),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3823,(R Z7596 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4206,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1184,(R (R (R Z5330 u29 29) u90 90) u93 93),Z1184,Z1184⟩,⟨(R Z2157 u44 44),(R (R Z6306 u80 80) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3206 126),(R (R Z7043 u28 28) u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4494,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1585,Z5467,Z1585,Z1585⟩,⟨(R u126 Z2391 126),Z6670,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,(R Z7202 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z684 78),Z4849,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨Z2629,(R (R Z6792 u68 68) u80 80),Z2629,Z2629⟩,⟨Z3647,(R (R Z7445 u28 28) u80 80),Z3647,Z3647⟩⟩,⟨⟨Z924,(R Z5181 u84 84),Z924,Z924⟩,⟨Z1968,(R Z5957 u68 68),Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3866,(R (R Z7692 u28 28) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4282 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5353 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z6382,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3259 u125 125),Z7092,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4647,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5521 u29 29) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R Z6730 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3472,(R (R Z7240 u75 75) u88 88),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R Z5067 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,Z5680,Z1831,Z1831⟩,⟨Z2658,(R Z6815 u68 68),Z2658,Z2658⟩,⟨Z3691,(R Z7491 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z973,Z5211,Z973,Z973⟩,⟨(R u71 Z2007 71),(R Z6002 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z6911 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3915,(R Z7743 u28 28),Z3915,Z3915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3955,(R Z7751 u28 28),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5224 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z6018 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,Z6919,Z2965,Z2965⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4312 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1355,(R Z5362 u90 90),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6414,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7104,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4671,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5527 u29 29) u93 93),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2443,(R Z6735 u68 68),Z2443,Z2443⟩,⟨Z3495,(R (R Z7247 u75 75) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5075 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1845,Z5696,Z1845,Z1845⟩,⟨(R u116 Z2695 116),(R Z6822 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3712,(R Z7502 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1102 u30 30),Z5251,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2062 120),Z6134,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3045 121),(R Z6941 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4390 u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1389,(R Z5395 u90 90),Z1389,Z1389⟩,⟨Z2316,(R Z6511 u88 88),Z2316,Z2316⟩,⟨Z3326,Z7138,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z484 78),Z4783,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u65 Z1704 65),(R (R Z5560 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2488,Z2488⟩,⟨Z3531,(R Z7284 u75 75),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1903 117),Z5741,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2789 62),(R (R Z6845 u28 28) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,(R Z7568 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4150 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),Z5296,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R Z6210 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6998 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4422,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5429 u29 29) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2356 62),Z6609,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z7181 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4825 u29 29) u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1744,Z5590,Z1744,Z1744⟩,⟨Z2579,(R (R Z6779 u68 68) u80 80),Z2579,Z2579⟩,⟨Z3611,(R (R Z7413 u28 28) u80 80),Z3611,Z3611⟩⟩,⟨⟨Z888,(R Z5147 u84 84),Z888,Z888⟩,⟨Z1949,Z5817,Z1949,Z1949⟩,⟨(R u120 Z2859 120),(R Z6869 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3835,Z7607,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4228,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5338 u29 29) u90 90) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2164 108),(R Z6338 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3232 u64 64),Z7063,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4521,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1598,Z5498,Z1598,Z1598⟩,⟨Z2404,(R (R Z6716 u68 68) u80 80),Z2404,Z2404⟩,⟨Z3433,(R Z7210 u75 75),Z3433,Z3433⟩⟩,⟨⟨(R u78 Z696 78),Z4878,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1768,Z5632,Z1768,Z1768⟩,⟨(R Z2636 u52 52),(R Z6797 u68 68),(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3661,(R Z7453 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z935,(R Z5195 u90 90),Z935,Z935⟩,⟨Z1977,(R (R Z5969 u68 68) u80 80),Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z6896,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3876,(R Z7707 u88 88),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3993 u29 29) u93 93),(R Z7760 u28 28),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R (R Z5229 u29 29) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2023 71),(R Z6058 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6924,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z268 u14 14),Z4322,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1363 u28 28),(R Z5367 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6430,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3303 126),Z7111,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z440,(R (R Z4752 u84 84) u90 90),Z440,Z440⟩,⟨(R u1 Z1666 1),(R (R Z5534 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z6740 u68 68),Z2454,Z2454⟩,⟨Z3503,(R (R Z7252 u28 28) u75 75),Z3503,Z3503⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5081 u84 84) u90 90),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u116 Z1850 116),Z5710,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6830 u68 68) u88 88),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3735,(R Z7514 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5261,Z1119,Z1119⟩,⟨(R u120 Z2070 120),Z6151,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6961 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4396 u29 29) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1393 u75 75),(R Z5402 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2330,(R Z6531 u88 88),Z2330,Z2330⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩,⟨⟨Z514,(R (R Z4799 u29 29) u93 93),Z514,Z514⟩,⟨Z1717,(R (R Z5566 u29 29) u93 93),Z1717,Z1717⟩,⟨Z2507,(R (R Z6759 u68 68) u75 75),Z2507,Z2507⟩,⟨Z3547,(R Z7322 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1914 117),Z5761,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2842,(R Z6851 u68 68),Z2842,Z2842⟩,⟨Z3782,(R Z7583 u88 88),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4170 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5312,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6242,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3182 62),Z7022,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4469,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1560,Z5442,Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z6626,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R (R (R Z7191 u75 75) u80 80) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R Z621 u14 14),Z4838,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1751,Z5600,Z1751,Z1751⟩,⟨Z2585,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2585,Z2585⟩,⟨Z3616,(R (R Z7424 u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5156 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,Z5837,Z1954,Z1954⟩,⟨(R u117 Z2866 117),(R Z6884 u75 75),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3858,Z7622,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z160,Z4252,Z160,Z160⟩,⟨(R u57 Z1239 57),(R Z5342 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2177 108),(R Z6358 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3245,(R Z7075 u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u71 Z364 71),Z4559,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1603 u93 93),(R (R Z5511 u29 29) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2426 u43 43),(R (R Z6720 u68 68) u88 88),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3443,(R Z7219 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R (R Z5059 u29 29) u84 84) u93 93),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1790 u43 43),Z5653,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2642 116),(R (R Z6807 u68 68) u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3668,(R Z7465 u80 80),Z3668,Z3668⟩⟩,⟨⟨Z943,(R Z5200 u90 90),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z5978 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R (R Z6902 u75 75) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3880,(R Z7733 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3998,Z7809,(R u1 Z18 1)⟩,⟨Z1077,Z5235,Z1077,Z1077⟩,⟨Z2048,Z6082,Z2048,Z2048⟩,⟨Z3018,Z6929,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4371 u29 29) u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1368,(R Z5374 u90 90),Z1368,Z1368⟩,⟨(R u108 Z2279 108),(R Z6451 u88 88),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3317,(R Z7123 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z461 u14 14),(R Z4762 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u65 Z1689 65),(R (R Z5541 u29 29) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6745 u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3510,(R Z7262 u75 75),Z3510,Z3510⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5725,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u117 Z2758 117),(R (R Z6834 u68 68) u88 88),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3756,(R Z7523 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R Z4130 u84 84),Z35,Z35⟩,⟨(R Z1127 u118 118),Z5270,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2075 120),(R Z6179 u75 75),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6970,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4404 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1439,(R Z5417 u90 90),Z1439,Z1439⟩,⟨Z2339,(R Z6558 u28 28),Z2339,Z2339⟩,⟨Z3353,Z7153,Z3353,Z3353⟩⟩,⟨⟨Z546,(R (R Z4814 u29 29) u93 93),Z546,Z546⟩,⟨Z1726,(R (R Z5572 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z6766 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7359 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z866,(R Z5127 u84 84),Z866,Z866⟩,⟨Z1927,Z5767,Z1927,Z1927⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6857 u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z5325 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z6294 u80 80),Z2136,Z2136⟩,⟨(R u126 Z3202 126),(R Z7039 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4482,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1578,Z5462,Z1578,Z1578⟩,⟨(R u126 Z2386 126),Z6650,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R (R Z7195 u75 75) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z638,Z4843,Z638,Z638⟩,⟨Z1758,Z5609,Z1758,Z1758⟩,⟨(R u116 Z2602 116),(R (R Z6787 u68 68) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3642,(R (R Z7437 u80 80) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5172 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1961,Z5852,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6888,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3862,(R (R Z7688 u28 28) u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,(R Z4266 u90 90),Z164,Z164⟩,⟨(R u121 Z1277 121),(R Z5347 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6370,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3255,(R Z7085 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z392 1),Z4586,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1614,(R (R Z5516 u29 29) u93 93),Z1614,Z1614⟩,⟨Z2430,(R Z6725 u68 68),Z2430,Z2430⟩,⟨Z3469,(R (R Z7227 u75 75) u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R Z5063 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨(R u116 Z2647 116),(R Z6811 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3677,(R Z7471 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R Z968 u84 84),(R Z5207 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5991 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R (R Z6907 u28 28) u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3886,(R Z7740 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,Z5241,Z1089,Z1089⟩,⟨(R Z2055 u56 56),Z6114,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R (R Z6935 u80 80) u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4379 u29 29) u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1376,(R Z5380 u90 90),Z1376,Z1376⟩,⟨(R u108 Z2284 108),(R Z6502 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3321,(R Z7131 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z467 78),Z4771,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u65 Z1698 65),(R (R Z5546 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2481 108),(R (R Z6750 u68 68) u75 75),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3519,(R Z7271 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u53 53),Z5731,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6840 u28 28) u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3760,(R Z7530 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z5286,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R (R Z6191 u75 75) u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6992 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4416 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5423 u29 29) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2346 u125 125),Z6582,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,Z7160,Z3372,Z3372⟩⟩,⟨⟨Z557,(R (R Z4819 u29 29) u93 93),Z557,Z557⟩,⟨Z1735,(R (R Z5580 u29 29) u93 93),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6773 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,(R Z7403 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z879,(R Z5137 u84 84),Z879,Z879⟩,⟨Z1936,Z5777,Z1936,Z1936⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6863 u68 68),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3824,Z7597,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4214,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1187,(R (R (R Z5332 u29 29) u90 90) u93 93),Z1187,Z1187⟩,⟨(R Z2159 u44 44),(R (R Z6310 u28 28) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3209 126),(R Z7045 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1586,Z5471,Z1586,Z1586⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6706,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3425,(R (R Z7204 u75 75) u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z685 78),Z4853,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1762,Z5616,Z1762,Z1762⟩,⟨Z2632,(R Z6793 u68 68),Z2632,Z2632⟩,⟨Z3649,(R (R Z7446 u28 28) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z926,(R Z5182 u84 84),Z926,Z926⟩,⟨(R Z1971 u118 118),(R Z5958 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3868,(R (R Z7694 u28 28) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4290 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5355 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2232 107),Z6402,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3260 u125 125),(R Z7097 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),Z4651,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1633,(R (R Z5522 u29 29) u93 93),Z1633,Z1633⟩,⟨(R u107 Z2438 107),(R (R Z6731 u68 68) u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3475,(R (R Z7241 u75 75) u88 88),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z716 7),(R Z5071 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5685,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2659,(R Z6817 u68 68),Z2659,Z2659⟩,⟨Z3696,Z7493,Z3696,Z3696⟩⟩,⟨⟨Z976,Z5212,Z976,Z976⟩,⟨(R u71 Z2010 71),(R Z6006 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),(R Z6912 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3931,(R Z7745 u28 28),Z3931,Z3931⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32261 ok32261)
