import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s13606 : Store4 := (node (node (node (node (node (lf 155653) (lf 1859779) (lf 7986798679) (lf 7453151215494289850380)) (node (lf 14161191059) (lf 130305886871749) (lf 3490133) (lf 14161191059)) (node (lf 2886000675) (lf 8120967253) (lf 117659287601196) (lf 2886000675)) (node (lf 105564995961004) (lf 130307766132901) (lf 126459138850916) (lf 105564995961004))) (node (node (lf 10000375941) (lf 125908377215173) (lf 140754200477880) (lf 1044936278686892054)) (node (lf 118209782145171) (lf 14966989007) (lf 3457387) (lf 118209782145171)) (node (lf 125905692565637) (lf 6241820701) (lf 117661166649416) (lf 125905692565637)) (node (lf 135801968320663) (lf 7047274569) (lf 7822320307239519846454) (lf 135801968320663))) (node (node (lf 112710479093893) (lf 14430101699) (lf 141303889002688) (lf 1044936280431722544)) (node (lf 121506572230805) (lf 1008921229322158224) (lf 3391869) (lf 121506572230805)) (node (lf 26941055131685) (lf 123160269340830) (lf 136349911810076) (lf 26941055131685)) (node (lf 4362575917) (lf 199018181902378) (lf 8486421118188385828936) (lf 4362575917))) (node (node (lf 5435957261) (lf 7047028745) (lf 3293463) (lf 1071984268219842634)) (node (lf 14966579355) (lf 120960574963908) (lf 136349911810076) (lf 14966579355)) (node (lf 1062944631225090188) (lf 15369789635) (lf 116561655005256) (lf 1062944631225090188)) (node (lf 106115691389089) (lf 974931) (lf 5903588682303826657288) (lf 106115691389089)))) (node (node (node (lf 1335429) (lf 46734412161093) (lf 16577781975) (lf 8560054939110678544396)) (node (lf 1220629) (lf 130306155323533) (lf 3490139) (lf 1220629)) (node (lf 11476983971) (lf 1558297154291384394) (lf 105565330604086) (lf 11476983971)) (node (lf 12416491669) (lf 1044961022799544484) (lf 9150404810258172526636) (lf 12416491669))) (node (node (lf 13221666949) (lf 117111747289221) (lf 208914994659388) (lf 1071984264998617114)) (node (lf 1269787) (lf 1958095) (lf 3441009) (lf 1269787)) (node (lf 1324114368627269666) (lf 15101304989) (lf 125358016593996) (lf 1324114368627269666)) (node (lf 1107986675685179542) (lf 8121032777) (lf 8265105215404137693238) (lf 1107986675685179542))) (node (node (lf 253969) (lf 126458200129730) (lf 3178761) (lf 1071978768916791344)) (node (lf 990878240020267148) (lf 712787) (lf 3506557) (lf 990878240020267148)) (node (lf 24741897609229) (lf 141302345375905) (lf 116559775957036) (lf 24741897609229)) (node (lf 4362592311) (lf 130307430383788) (lf 8486529204579442917448) (lf 4362592311))) (node (node (lf 10805715085) (lf 1044949476249731208) (lf 3309863) (lf 10805715085)) (node (lf 53330676293661) (lf 120960574849172) (lf 1638472) (lf 53330676293661)) (node (lf 3154468903) (lf 1035953273856082082) (lf 126457259802696) (lf 3154468903)) (node (lf 141300197695665) (lf 1859795) (lf 5903651732698609958920) (lf 141300197695665)))) (node (node (node (lf 1597603) (lf 117111478853827) (lf 2039929) (lf 8560226075896518934540)) (node (lf 14295408787) (lf 8707800064226900869260) (lf 3391845) (lf 14295408787)) (node (lf 1351717) (lf 1558297153620230170) (lf 117659958689846) (lf 1351717)) (node (lf 1343636) (lf 1612353544764842082) (lf 9150485875051465343020) (lf 1343636))) (node (node (lf 1188989885118226436) (lf 7822338331541218279556) (lf 17181802716) (lf 1071984265401270304)) (node (lf 1286173) (lf 6510223433) (lf 3375481) (lf 1286173)) (node (lf 126455515504802) (lf 1826911) (lf 125358553464916) (lf 126455515504802)) (node (lf 136902151184567) (lf 136904835899593) (lf 8265042170506912530496) (lf 136902151184567))) (node (node (lf 1695889) (lf 57729796874309) (lf 3178765) (lf 1044942878038360132)) (node (lf 6375596055) (lf 14430134467) (lf 3408255) (lf 6375596055)) (node (lf 11068316686594672508940) (lf 9445746397716005126304) (lf 123157516910646) (lf 11068316686594672508940)) (node (lf 12953575583) (lf 131407076245678) (lf 8265105227498765598796) (lf 12953575583))) (node (node (lf 11879456905) (lf 113263389532354) (lf 3522861) (lf 11879456905)) (node (lf 123708011454621) (lf 1108007568553951382) (lf 1835104) (lf 123708011454621)) (node (lf 16040468655) (lf 13134604253569890156580) (lf 125358016593996) (lf 16040468655)) (node (lf 1153027620231053472) (lf 958549) (lf 1044936277747367944) (lf 1153027620231053472)))) (node (node (node (lf 2483101701) (lf 125908377182403) (lf 136905775456441) (lf 8560172037099036901396)) (node (lf 14295408773) (lf 6376005711) (lf 3457383) (lf 14295408773)) (node (lf 125905692565667) (lf 761885) (lf 117660629778496) (lf 125905692565667)) (node (lf 105015777091751) (lf 9076870068535266394278) (lf 9150539918246993887276) (lf 105015777091751))) (node (node (lf 1155085) (lf 14430052547) (lf 25636356158) (lf 1044936279760633894)) (node (lf 18143888187405) (lf 123709085556881) (lf 3473785) (lf 18143888187405)) (node (lf 11611234467) (lf 778327) (lf 136353804124246) (lf 11611234467)) (node (lf 1556650) (lf 136355080077512) (lf 8265096213702441074752) (lf 1556650))) (node (node (lf 113261375897744) (lf 57729259970569) (lf 3178773) (lf 8560199085085080240196)) (node (lf 12819112095) (lf 6241820741) (lf 1277980) (lf 12819112095)) (node (lf 95119232770189) (lf 6913040483) (lf 123158187999296) (lf 95119232770189)) (node (lf 1441187619047702576) (lf 202317119488048) (lf 936836691275677728) (lf 1441187619047702576))) (node (node (lf 1543675923) (lf 44535388921925) (lf 3473729) (lf 1543675923)) (node (lf 1008911880453079196) (lf 6510272585) (lf 100067101294636) (lf 1008911880453079196)) (node (lf 16040583343) (lf 128108474425509) (lf 126458065109076) (lf 16040583343)) (node (lf 14161584323) (lf 8121147447) (lf 8560226073697495678984) (lf 14161584323))))) (node (node (node (node (lf 286725) (lf 14161633475) (lf 16712130791) (lf 8191020978444014092300)) (node (lf 10403111059) (lf 121510062301381) (lf 3359067) (lf 10403111059)) (node (lf 11208532131) (lf 8120868937) (lf 123156845821996) (lf 11208532131)) (node (lf 97318457409680) (lf 128108474179749) (lf 136354743648356) (lf 97318457409680))) (node (node (lf 11074117765) (lf 117111478853765) (lf 136905708339384) (lf 8560226081394077073430)) (node (lf 100066162565266) (lf 1695947) (lf 3285391) (lf 100066162565266)) (node (lf 15369281669) (lf 6241755165) (lf 123158724870216) (lf 15369281669)) (node (lf 855785096552431766) (lf 8121032805) (lf 9150485880549023481910) (lf 855785096552431766))) (node (node (lf 112711552966797) (lf 15503909071) (lf 3318163) (lf 130854233178160)) (node (lf 88521223348365) (lf 1008921229187940496) (lf 3416479) (lf 88521223348365)) (node (lf 33538393350187) (lf 123160269275294) (lf 8486276978811053899804) (lf 33538393350187)) (node (lf 4362575901) (lf 15906676941) (lf 8265096218100487585864) (lf 4362575901))) (node (node (lf 2214731785) (lf 14027399365) (lf 3195173) (lf 2214731785)) (node (lf 12819095703) (lf 120960574963860) (lf 1409068) (lf 12819095703)) (node (lf 1062946280693858444) (lf 15369789603) (lf 117661166649416) (lf 1062946280693858444)) (node (lf 141300197744825) (lf 811091) (lf 5682263782215928414216) (lf 141300197744825)))) (node (node (node (lf 1597573) (lf 55530505183301) (lf 16577781943) (lf 8191147079233580695564)) (node (lf 1243008891726479364) (lf 130305886822541) (lf 3318163) (lf 1243008891726479364)) (node (lf 15235080355) (lf 1558297154291384346) (lf 109963377180726) (lf 15235080355)) (node (lf 1507492) (lf 1062975421309026468) (lf 8486367059599694495788) (lf 1507492))) (node (node (lf 13221798021) (lf 125907840311429) (lf 2105581) (lf 1044936279357980704)) (node (lf 10671595675) (lf 1712209) (lf 3457393) (lf 10671595675)) (node (lf 127005338427555) (lf 14832804045) (lf 136353133035596) (lf 127005338427555)) (node (lf 1107989974220062870) (lf 136904835916005) (lf 8412679167994082541622) (lf 1107989974220062870))) (node (node (lf 1216014783430770704) (lf 126458200178888) (lf 3227913) (lf 1071984266475012144)) (node (lf 990879889489035404) (lf 14430150867) (lf 3539325) (lf 990879889489035404)) (node (lf 33538393350181) (lf 1153045214564942032) (lf 123156845821996) (lf 33538393350181)) (node (lf 4228309039) (lf 16040902862) (lf 9150611991234194735176) (lf 4228309039))) (node (node (lf 11879456909) (lf 1663051) (lf 3244331) (lf 11879456909)) (node (lf 123705863954589) (lf 1761367) (lf 1671244) (lf 123705863954589)) (node (lf 11879702699) (lf 1876069) (lf 136352864600136) (lf 11879702699)) (node (lf 141300197695649) (lf 16510632146) (lf 8560081958509419560968) (lf 141300197695649)))) (node (node (node (lf 106663500726404) (lf 125907571876035) (lf 1693419988264583272) (lf 1071984264059093004)) (node (lf 10537312389) (lf 8707854109071898132620) (lf 3424613) (lf 10537312389)) (node (lf 1315075282931302404) (lf 794717) (lf 125356540198966) (lf 1315075282931302404)) (node (lf 12349374612) (lf 15638257891) (lf 8265060173910305767468) (lf 12349374612))) (node (node (lf 9664798852) (lf 8412634141899923931268) (lf 25636552798) (lf 8560054952304818077732)) (node (lf 18143888236565) (lf 123709085573325) (lf 3408249) (lf 18143888236565)) (node (lf 126456052433063) (lf 6510338135) (lf 136353669906516) (lf 126456052433063)) (node (lf 16711688377) (lf 136355080093924) (lf 8265060184905422045248) (lf 16711688377))) (node (node (lf 1433759) (lf 44535120437257) (lf 3244301) (lf 1044949475108126800)) (node (lf 6375858207) (lf 14430134419) (lf 3473791) (lf 6375858207)) (node (lf 11068316686594672459788) (lf 1153045214564843680) (lf 109964048269376) (lf 11068316686594672459788)) (node (lf 12819292335) (lf 24696914000) (lf 8265105231896812109908) (lf 12819292335))) (node (node (lf 11879587985) (lf 13826097355) (lf 3178801) (lf 11879587985)) (node (lf 123708011454609) (lf 6510272597) (lf 1867876) (lf 123708011454609)) (node (lf 11745452199) (lf 13134604255219358924836) (lf 126457528238156) (lf 11745452199)) (node (lf 1153027619828400288) (lf 2023543) (lf 7674728314962298044424) (lf 1153027619828400288)))) (node (node (node (lf 1409392645) (lf 117111747322053) (lf 141303956185273) (lf 8560226080294565445652)) (node (lf 954848892909928580) (lf 6375989323) (lf 3359083) (lf 954848892909928580)) (node (lf 15369281699) (lf 6510321741) (lf 123158187999296) (lf 15369281699)) (node (lf 105015777091735) (lf 1908841) (lf 8265105209906579554348) (lf 105015777091735))) (node (node (lf 9887652997286160605188) (lf 14430101705) (lf 17249018081) (lf 1071984265803923494)) (node (lf 88521223397525) (lf 123709085524113) (lf 3187075) (lf 88521223397525)) (node (lf 11745452195) (lf 123710025162959) (lf 136354475212896) (lf 11745452195)) (node (lf 1556634) (lf 24294211658) (lf 8412679173491640680512) (lf 1556634))) (node (node (lf 1187857) (lf 7047094345) (lf 3227925) (lf 1071967775142527044)) (node (lf 14966595743) (lf 5704818709) (lf 100066027552796) (lf 14966595743)) (node (lf 97318390243469) (lf 827491) (lf 125357211287616) (lf 97318390243469)) (node (lf 1441187619047702560) (lf 974965) (lf 999910175803162698) (lf 1441187619047702560))) (node (node (lf 1812127763) (lf 42336231399437) (lf 3522881) (lf 1812127763)) (node (lf 1008911880453079184) (lf 8120967255) (lf 109962706092076) (lf 1008911880453079184)) (node (lf 1450033) (lf 130307497681093) (lf 136353669906516) (lf 1450033)) (node (lf 15235326147) (lf 974951) (lf 1071984263790657544) (lf 15235326147))))) (node (node (node (node (lf 286739) (lf 15235375299) (lf 16712130775) (lf 7231799293808627335180)) (node (lf 14161207443) (lf 130306155323589) (lf 3391835) (lf 14161207443)) (node (lf 11476967587) (lf 8120967241) (lf 125355869110316) (lf 11476967587)) (node (lf 105564995960976) (lf 1062977070778040516) (lf 136354877866086) (lf 105564995960976))) (node (node (lf 13221601413) (lf 125907571875973) (lf 140754200363192) (lf 1071984264730181654)) (node (lf 117658348609682) (lf 14966972619) (lf 3375473) (lf 117658348609682)) (node (lf 1026915284114751620) (lf 15101305045) (lf 136352864600136) (lf 1026915284114751620)) (node (lf 1107989974287311014) (lf 7047258185) (lf 8265060179407863906358) (lf 1107989974287311014))) (node (node (lf 774704907479523460) (lf 117661570236610) (lf 3482023) (lf 8560172052492199690288)) (node (lf 990879889489084564) (lf 1728595) (lf 3441021) (lf 990879889489084564)) (node (lf 26941055131661) (lf 122609909481630) (lf 8486367050803601473564) (lf 26941055131661)) (node (lf 4094009373) (lf 15906676909) (lf 9150539933640156676168) (lf 4094009373))) (node (node (lf 3288473609) (lf 15638012101) (lf 3211559) (lf 3288473609)) (node (lf 14966841503) (lf 117112082825364) (lf 1490998) (lf 14966841503)) (node (lf 1433647) (lf 15504007363) (lf 123158724870216) (lf 1433647)) (node (lf 106115691323553) (lf 2023651) (lf 5903624711100845686792) (lf 106115691323553)))) (node (node (node (lf 1335443) (lf 55531042054213) (lf 16577650871) (lf 8560081960708442816524)) (node (lf 10537312403) (lf 8707854109071898132676) (lf 3514795) (lf 10537312403)) (node (lf 15235113123) (lf 1558297154291318810) (lf 112162400469046) (lf 15235113123)) (node (lf 1507476) (lf 1062977070777794724) (lf 9150449846254446313516) (lf 1507476))) (node (node (lf 145136608681988) (lf 125908377182341) (lf 2105565) (lf 8560172043696106668064)) (node (lf 10537361555) (lf 5436448841) (lf 3482023) (lf 10537361555)) (node (lf 127005875298467) (lf 14832803997) (lf 117661971955796) (lf 127005875298467)) (node (lf 12953526455) (lf 128108608659657) (lf 8486529194683838267446) (lf 12953526455))) (node (node (lf 1302673) (lf 126458200178882) (lf 3260681) (lf 1044939579503476798)) (node (lf 2214846487) (lf 14295916739) (lf 3359103) (lf 2214846487)) (node (lf 26941055082509) (lf 1013431976714698912) (lf 136350985551916) (lf 26941055082509)) (node (lf 12953575607) (lf 16040902830) (lf 9150620998433449492552) (lf 12953575607))) (node (node (lf 14026940557) (lf 630859) (lf 3440941) (lf 14026940557)) (node (lf 123708011454623) (lf 14967038163) (lf 1736788) (lf 123708011454623)) (node (lf 11879702695) (lf 13134604255219359170628) (lf 116561923440716) (lf 11879702695)) (node (lf 1153027620231119024) (lf 991349) (lf 882806691161735176) (lf 1153027620231119024)))) (node (node (node (lf 872488965) (lf 117111747289283) (lf 141303956300009) (lf 1071939184618553364)) (node (lf 117108525670533) (lf 8707854107422429315212) (lf 3457381) (lf 117108525670533)) (node (lf 1315106069256880132) (lf 761941) (lf 109964048269376) (lf 1315106069256880132)) (node (lf 1499191) (lf 16577798375) (lf 8412634126500250615852) (lf 1499191))) (node (node (lf 13422895236) (lf 8412670170696942895236) (lf 25636552766) (lf 8560081973902582349860)) (node (lf 18143888236557) (lf 123709085573321) (lf 3424633) (lf 18143888236557)) (node (lf 1400875) (lf 794719) (lf 123159664394326) (lf 1400875)) (node (lf 136352328261814) (lf 128108541542600) (lf 8412634137495366893632) (lf 136352328261814))) (node (node (lf 1695903) (lf 7047028805) (lf 3162383) (lf 1044957171689521246)) (node (lf 10805829787) (lf 963886882651390098) (lf 3506559) (lf 10805829787)) (node (lf 97318390292645) (lf 1153045214430625952) (lf 112163071557696) (lf 97318390292645)) (node (lf 12819292319) (lf 24696913968) (lf 8412679184486756958292) (lf 12819292319))) (node (node (lf 14027071633) (lf 13826089154) (lf 3408193) (lf 14027071633)) (node (lf 864779649745649808) (lf 5839167561) (lf 1884262) (lf 864779649745649808)) (node (lf 12819226795) (lf 130307766132963) (lf 123159530176596) (lf 12819226795)) (node (lf 1614019) (lf 991351) (lf 8560172030501967134728) (lf 1614019)))) (node (node (node (lf 10000343173) (lf 125907840344261) (lf 140754200477928) (lf 1071984264595963924)) (node (lf 1252030385236402194) (lf 14027448523) (lf 3391851) (lf 1252030385236402194)) (node (lf 11611185285) (lf 6510321693) (lf 112163608428616) (lf 11611185285)) (node (lf 135802505339063) (lf 7047274597) (lf 7896071254737473241142) (lf 135802505339063))) (node (node (lf 9887797112474236461060) (lf 15503843529) (lf 17249018049) (lf 8560081977201117233194)) (node (lf 88521223397517) (lf 1008921229322191048) (lf 3219847) (lf 88521223397517)) (node (lf 95669055742114) (lf 123710025162911) (lf 109961632350236) (lf 95669055742114)) (node (lf 12752076954) (lf 24294211626) (lf 7822338331533634011208) (lf 12752076954))) (node (node (lf 1140957193) (lf 5436416009) (lf 3277077) (lf 8560226106682844512324)) (node (lf 10671579287) (lf 102762974726246480931749908) (lf 109961632350236) (lf 10671579287)) (node (lf 130304007577765) (lf 843875) (lf 136352327729216) (lf 130304007577765)) (node (lf 11806208975238779502624) (lf 958547) (lf 5460866824533992112136) (lf 11806208975238779502624))) (node (node (lf 10134659219) (lf 44535388872717) (lf 3547567) (lf 10134659219)) (node (lf 1008911880453062800) (lf 8120885321) (lf 112161729380396) (lf 1008911880453062800)) (node (lf 4362477613) (lf 125909316706469) (lf 125359358771296) (lf 4362477613)) (node (lf 1663171) (lf 974935) (lf 6124985642184786214924) (lf 1663171))))) (node (node (node (node (lf 1204357) (lf 1613893) (lf 16712130743) (lf 8560027917512914272268)) (node (lf 14161240211) (lf 114912724033677) (lf 3473755) (lf 14161240211)) (node (lf 15235063971) (lf 6376104011) (lf 136350985551916) (lf 15235063971)) (node (lf 105564995944592) (lf 1062977070778040484) (lf 8264961094718503436332) (lf 105564995944592))) (node (node (lf 11074183301) (lf 125908377247941) (lf 761917) (lf 8560172040397571784730)) (node (lf 117659959279767) (lf 1827023) (lf 3408241) (lf 117659959279767)) (node (lf 1324087980348203042) (lf 15101305037) (lf 123158993305676) (lf 1324087980348203042)) (node (lf 1107989974287310998) (lf 66527500738633) (lf 8265096208204882935862) (lf 1107989974287310998))) (node (node (lf 918828891648401540) (lf 126457663258818) (lf 3383707) (lf 1071971072335282224)) (node (lf 990879889489084556) (lf 696403) (lf 3473789) (lf 990879889489084556)) (node (lf 33538124898341) (lf 123710025113761) (lf 109962706092076) (lf 33538124898341)) (node (lf 1564735) (lf 15906480301) (lf 8265105225299742343240) (lf 1564735))) (node (node (lf 5436219409) (lf 15638077641) (lf 3227943) (lf 5436219409)) (node (lf 1318945) (lf 990909030104334484) (lf 1572928) (lf 1318945)) (node (lf 3288719399) (lf 15504007331) (lf 125357748158536) (lf 3288719399)) (node (lf 106115288670369) (lf 2023635) (lf 1071938084301602824) (lf 106115288670369)))) (node (node (node (lf 1597587) (lf 55531042086981) (lf 1117028512710705334) (lf 1044936278015803404)) (node (lf 117108525670547) (lf 8117504253868195217548) (lf 3375461) (lf 117108525670547)) (node (lf 1017906985415508131) (lf 1558296054108602394) (lf 116560447045686) (lf 1017906985415508131)) (node (lf 12349374612) (lf 1892455) (lf 8265042159511796252716) (lf 12349374612))) (node (node (lf 1188989885118226436) (lf 8412670172896167502018) (lf 1941725) (lf 8560226086891635212320)) (node (lf 86871888846994) (lf 6510223437) (lf 3252619) (lf 86871888846994)) (node (lf 100067236438178) (lf 14832738461) (lf 123159530176596) (lf 100067236438178)) (node (lf 16711622839) (lf 136904835915977) (lf 7822320312737077985344) (lf 16711622839))) (node (node (lf 1433745) (lf 5436416069) (lf 3293449) (lf 936856486981271620)) (node (lf 2080595991) (lf 14295916691) (lf 3383707) (lf 2080595991)) (node (lf 11068316686594672508964) (lf 1153045214564941984) (lf 109963377180726) (lf 11068316686594672508964)) (node (lf 12953575599) (lf 16040706222) (lf 8265096220299510841420) (lf 12953575599))) (node (node (lf 10805715081) (lf 113263389532354) (lf 3457325) (lf 10805715081)) (node (lf 123705863938193) (lf 16577716439) (lf 1753174) (lf 123705863938193)) (node (lf 12819243183) (lf 13134604255219359170596) (lf 123158993305676) (lf 12819243183)) (node (lf 1153027620231119008) (lf 958565) (lf 936849886690279432) (lf 1153027620231119008)))) (node (node (node (lf 1409359877) (lf 125907840311491) (lf 141303956299961) (lf 1071953478269927444)) (node (lf 14295474325) (lf 8707854109071898083468) (lf 3506533) (lf 14295474325)) (node (lf 11611185315) (lf 761933) (lf 116561118134336) (lf 11611185315)) (node (lf 34638307581975) (lf 15504007335) (lf 8265096202707324796972) (lf 34638307581975))) (node (node (lf 13422952585) (lf 8412670172896167501956) (lf 210014640521278) (lf 1071984265669705764)) (node (lf 15944730714125) (lf 123709085556937) (lf 3449251) (lf 15944730714125)) (node (lf 1342097980676988962) (lf 6510338135) (lf 125358687682646) (lf 1342097980676988962)) (node (lf 12819194011) (lf 136355080093896) (lf 7896161332227578953792) (lf 12819194011))) (node (node (lf 1695919) (lf 4899512329) (lf 3293455) (lf 130857454469224)) (node (lf 10805829783) (lf 1744981) (lf 3539327) (lf 10805829783)) (node (lf 130304007577771) (lf 1859683) (lf 116561118134336) (lf 130304007577771)) (node (lf 864796144030826654) (lf 24696717360) (lf 9150621013826612281444) (lf 864796144030826654))) (node (node (lf 14027202705) (lf 1679437) (lf 3440961) (lf 14027202705)) (node (lf 1008894837821505680) (lf 8120885333) (lf 2031736) (lf 1008894837821505680)) (node (lf 12819226791) (lf 128108474425541) (lf 125358553464916) (lf 12819226791)) (node (lf 13624713411) (lf 8121147495) (lf 1071964472581062664) (lf 13624713411)))) (node (node (node (lf 11074084997) (lf 112713432342661) (lf 1153058410315186360) (lf 1071953478404145174)) (node (lf 1252047977422446610) (lf 1712335) (lf 3441003) (lf 1252047977422446610)) (node (lf 15369347237) (lf 6241820749) (lf 116561655005256) (lf 15369347237)) (node (lf 105015642742935) (lf 8121032807) (lf 9150449851752004452406) (lf 105015642742935))) (node (node (lf 112711552868493) (lf 15503909065) (lf 17248821441) (lf 1044936280029069354)) (node (lf 86322065875085) (lf 941365585509941392) (lf 3375485) (lf 86322065875085)) (node (lf 1417261) (lf 123160269340878) (lf 126454307012636) (lf 1417261)) (node (lf 1392794) (lf 24294015018) (lf 8265060189303468556360) (lf 1392794))) (node (node (lf 2214731789) (lf 57729796874249) (lf 3162391) (lf 1071984267817189444)) (node (lf 12819095707) (lf 117112149942421) (lf 116558702215196) (lf 12819095707)) (node (lf 1062946280693907596) (lf 15504023779) (lf 112163608428616) (lf 1062946280693907596)) (node (lf 1441187618913386528) (lf 974947) (lf 5682227753418909384712) (lf 1441187618913386528))) (node (node (lf 10403094675) (lf 121509793849541) (lf 3391829) (lf 10403094675)) (node (lf 2617548835) (lf 6510256201) (lf 116559775957036) (lf 2617548835)) (node (lf 11215908654132681342992) (lf 130307766132933) (lf 136354475212896) (lf 11215908654132681342992)) (node (lf 1728707) (lf 974903) (lf 7231790286609372577804) (lf 1728707))))))
set_option maxRecDepth 524288 in
private def p13606 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x82e2bb856d041615821a3c47d09a20a6a175c10d07d50b6e1f5810d037d044e07f811285370fec21a426782d6060a100c29f057d076e007872d0cc6026a0b2c675082503460e081da813f0b44177820107d5022e19486ac80f30d6c1b84003800606d2032c1c102fa1a02024c3d5088a12e2001c71501b203d40df80bb017a02b40eb805702ca05dc0b781790005005e36d830a8007101407d843b0cd203d41948431083a000c1a582ed07d60e4c1ba820103221a441b4400381f610ec07a83290862101420e80b105d60d1c13382f1057e1a6c16882cb04ee0a14123838f006e000c2f384ed05b617da001c0030c2e187c00b80790116116422d845f08a6027c02480d1007a182a001c0650892185422585ff0bfa180c300825701a20a6c001444b80ca005401e84530896019401644498c0a005c03c808b0892113433c4605802e0194302803d08a6112c33c46058c0a095c274403b8dca00ea09bc17500b104060a28101026d1cbe01580128e5b0d94151c40b07d507f615181fc8e570ef4394c1c7026a06e2393c48909aa121c25083bb030f0f7c2194181830e013c0c04725839a06e2391c32f0086032a22ac1f308aa0d52390c35906dd1c7e19286ee8e3b0c94170471b84360ba238cc2e10e2f0fa41c2471581b21c4e0ba81d683fb07f4123449f86da08de246849e845f08bc00582368e2310ec218431186720c42387c11f03211c3611382e68e1710340d3470985960b92383c22105d11c1621f834a8e070b2c1714701844e0e2a37fc43f01e207ba37ec1c703751bee11086a48df30d8c009430d866a0c3237bc36306c2004a37ac49b097d1bce04b81908de3041409e46ef887e10c2139c27304ea07dc07e44518036017c377809d813a117c22846ef817200ea376c32901950d4e1e38294869b0d4c216834c8147037405146eb8306015c15f46cf840207fc1f544cf819a08c2265c29f048d132616582e084fb07a4218418580ee0612017c01504a609f401786e50079130e19584308983074402c445582de039422a44bd819a08d225bc1f5046112be0088232895b07d41264493853e0932235c47b0851119e0fa8232850f01b4143804683f710a423d81da819b07ec0fc83ea80f700b4367807a809711ac233804a813b033404e4001819a00021b8c3ef06e10b761f882dc88270fb4209414f8382053a1b9c3ef06e50db61f7836c86df0fbc1b7448d896e124a23ec4c30981116e257845a88f711f423d447188fa11c2244c48d091112062468480894312b42504499895a126224ac4ad0929126e267849a88c712f42314429899610a2263c4c9085113062608428897f12fc21444c5898e10a2067c4c5085101ee03d80ce8da31014210468f83fa1a3a06bc0d70da519e603286788ce310fc338466981ae028a25dc4050839128e21681ec813b01e404e449d80e605b40c144738206049222ec3a1058501be00f806e88ab01dc24e4449894611720b4c057048904a61f68668809705a4239403182d60162001c04b08aa12ec2248031000604a224ec2a100b1122e0288057030511a624e84c308c31344219444f80a20612221c217071504a6221812880c7015402983ce800b07d4122400180c6059c000848b08d2049c00280030da10006227846100011ba6026805303091b9e03e818c88af01f422b46e58896114a199c31305920ccc18546dd87da1b72371c01d00dd008e035815b00451b8620984290966130c26046df82da1b1236ec3f508251b6e26884858986121225ac4b7096911fe261847e8db303c40f846c983e601a436446d782f20f3a22bc0e308ad119e2578466889712bc2254679802e00b2266c437085219e426646d58cce123a011c023008900060168001013900ce00e80328d93030c364445f8976117a067c0cf01391b4e03e80a28da3027401686cf88be12ec22446cd89a21b2e261849c88af066c051444388d2012c221845688e70404093417f82fe012c23984bb08a91b2601080448d8f05dc362c103025d1b0e0bb84ab820604c2222c445095519a61fa86688d830a9c1a546bf84361af619582e08217042c1f546bb875e1072223c4b1088e133435cc3f5086d1ade20381af08411ad634880128d67041401181248d5b0b2c35646b187fe10da357c2cb065a1ab604b82e28907133c24146ab82e604f2354c32b0786089c14646a788761072161c43307a6133426784a4857b0af402882c28d4b0e1421782e08d47001c00782308d4306ec0df869f820a1a760ba813c8d370a8c0fe82748d3310ec21240f780a2015407b4697848e1024122439587260e541f5469587de0dcc349c429092612dc2624691820e0faa347c2a304891a3615282748d17020416a4689864e0a4a343c3e507d20bc2342c43d08491a0e201842280df01bc01943d180fa026a07ec327052d03e607e804d01f10d061e3843082e305c41e8426f854609ba131c2f108120a7c13181f5048d0cfe1a08055067d1a0621481d90982130c23a467f8246046c009467d865e10c233dc31704da0c2421484830cf3133c25f467787da104c1b7867589661246261849088df10a423784ad098d19ce1e38671864e10c2337c31704da0c3a336c313061519ae15a82bb00b119a620984350962199e26784cc8ccb021c0574663859a0b3c00943d982fa0f620a7c17d029d) (q (ReplayFast.packedGroup 6 0x62c0c686a10702030421840478b661ebc023832f088e0f0c20d8415031606341bc811b07061a8405f83eb0eba0a52023c5b3075604543ca804707be011c1f8856d0ade011c3ca87af0b660eac08a85c704da08243d8826f0462196a2b6c5b10b7e163c0e0847a808f1e5402381758f0e15b2023c7950b660eac3d2804701520bfc0ba4487835e06320bac48706e9011e0dd86a102ea062c0d78046890f121c24484a109aa1df43c385c08b6716cc020872b042e16f61e18753037e02b433f86f88b671ecc21287950f4a16f42e785930b661e341f882c703821e7c2e884bf01520ce4241830a8b7b1e543d987b70b7a1e343da47b78f1a1ac23d9c4250f2a09dc3c687870a5e171e1f882c70b8e19ee17a85348b8f16c42e3858f0672070433d478d8f5e1e543cf80ad0f1a1ec43d947b585f214b23d9c2310cfe0e223d8c2d1080a1e341f547af81261eb60918190884b10f40d984248f3f1e7c34e86a10012004411883888e5701041e187138f1a0e12323c1990371011e2e1804d01b2011a2e1c1bf0e2606ea252c22507110f7e15e81810b2e173c2e183df055a191a1efc17d0ab10efe25384a50d96199c219843907be1caa0eec4a7094a1b2c33383bf0e52077239ec3ff0865118623e846082eb06fc0dd81750e791eae0be80488f530d7c1c447a5862a1e920efc17d03bd1e9e163866c8e7b1cf409e8009002208c23d2c313062e173a3d1c35f05450dd616383748f430c0c2914041865e0f0c005804104560a723c6c36306c21e32131c0d704c51e7e1b1869c8f3b14ec3cdc52505fe14ca3ccc1990efd1d4e3a9878c8f2f043c09d80588ecf1d9c0e680ab014a068a3cac793045a086404b819102361e3201ec26d007901a603481bb018b03640624793812e1e4619682e88f1f0bec18285208f1b004c3c5c0ad0d3903ee29182fd0a6901a606280c900d203ea14ec29d05291e261b183ea8f0f09b4234477d86ba1cac14d4769826a1da237ac3ab084516961fa839f058506f62d2826d037916962d987570b491ab6350838c88f709b418b86f5098a12fc09a84a10cce06e40e381dc8093012436e4477825a0aa61cc82a90489039607281ba861f1d5c0e4847a807b0c4c25f8483098a128419a803d0c2a02a41f183e10782133409a877c837b0efc0ee83bb026a071c1f181bd01520c3a236c407037206ec01d80ab015a1ab20eec3bb07be10d20a7c17d08da11dc0a78153026a00e40dc80cb038e039c0ee4785817e06f23c1c40b06ce0faa3c0c021008b01ac022477f807606e234ec1bf0d3a06ea3bec1c703791dee10382e68ef30b9c3bbc20700f11dd620483ea8dfb074c0dc46b98d7202a437e4773880e0faa39ec73d02791dc60eb81b882cb059430f460b8c161b343a1473d86c61cf23b7c1c1098d1da605481bc83631c940e6840703621da23b6c33708651be61c6838704561be23b5c40b03511da601d81a48e2b080c38a4767839a06ea3b2c0e903f51d8e0e485a68ec30aac1a5475f815e06fa1b7c35b0d260dba372c35b0dc91d76101808700251d6e026875a853b09d414e82968eb702bc028800f04e91d660e384368eaf0ffc3aac1c90869125e24084968ea7043408283868ea30874300474f81ba020c057474d80ea0b023a5c3a307a91c9e39382748e930d641ce844c8e8f1b2c3a2c4a707a51d0e1fd84328e83004c39fc2d307d51cf6082838a8e770adc1a544d38942134c21a473981aa016239bc47d09661b7211bc23706dd1bd637a83be8cd30e9433446b185fe0bcc290431185f614b2089c01902250c3603b820080c30b24188403d86260c32017c061005d006e00d803c816f0cbc05b44e1873a1c8226fc1c90d61028e04180a288df10ec368416d84660b820a8c46f02a104ce0b681328007078400144dd89be137418184e08e6b0c9417146ab8632137a232c3a508c9175e1d283a10752175a2e6c39f0ad1172e2b384658752160a1e6c20f041a157a1e5c39d074a0e8c2e6402d8b960e7c2e44015802a00b2093c105024901761b3801280770424355402d80ba00ec01641158796015c1e640ff81fe049c08a846388c61192399c02500891c3619780ca888f0f0c33e40b9838e111a02fc17d0382077a01ec0b900be00f20cbc381077100060cb80008bd303fc09345e583920a6a223c4470db9178e1af83868bc30ee41db835f0715177e19587028bbb0b2c195870c816f0f1c0218296816b02dc2f285dd016a178a05bc5df0bc202dc2f445df817202cc2ef44d783921ac423dc1d908f6135a398c11f03151c9e1688715840a0faa372c4c509420eea356c0a503551a061658679881a0faa249c49304d1007600e80348ceb0b341194669841a187e1ad836c86a30ca41a84469866a187c1f183e108d20eea30fc3350e4e1852023c42f018e031401080468c030d7c300449f86b6127c1dd46178122064230ac313066a0c22305c35d0775057e1e3804302bd084e1098225002503460e480d08c0b07b40bd83d4895312342544603880610f420f4601875a0e122ffc2ad07a517f60c181f28bef0adc1aa45e781120b722bbc32f052511261e2844888bf0c94381445b86b60dba22cc18303e1114e262844507a51136262849506d9112e25083bc8893047c0b0438f898a11141eb4375866a0c2a1b8c173021204c21b4c16d0955) (ReplayFast.packedGroup 6 0xfa416880130f2e04ac02041d9838205f40e484d703b20cc43b043dd83ba0f4a1c9c3eb013e0e4c265400381de02ec001818c87b702ac072430786620d3a0eec3bf060e07721c7c403071d0f5e1a282b306a90e3e21d86ba870304d42204347887617da17dc051068909360e4834680f3024c0de404185720acc02c4039865a0b8a00bc0790072093400b807900821abc17d853686eb0fa416682a886df10241f5805d86ca0172199c783002501e603c84f0861f0c540a342c586720b12175c02b04660b560088124858b12cc25884850cce1ae4185407980f2093600b830109d901e60208097065a064400b8335040a0b2c03c420585f613ba03cc11105ce081c0158079024a123c08286910cce06e41f98758807701a401d41cd85a20d943ba4017802e13da030c2d10e5900ee39281cd035a00ec030840d0ecd051e1d1814387de050c23e84bf06de129c24d83d5028211020a1c143094e1244365845b028e11020efc2f70a6906f60da818c836306d40c5403d835e08da00bc017007a00e6020857c802f00e400b803d030e14ac1f7847b0add01863bf81a48073005c01e81870a56140c357832f00c206bc0c58111029600e2030c061062a16e42d3814f82fa0c3a030c3ef0ab201940e4855080730fbc2ac80390dc9005e03081b1087a00f40d98381031606340548111012e02ec0f781c7002e052e18a852e802f005c2d483ff086a1344248845b07361a1200bc3fd05920ce400b843680d300343c5406187de00f40a78061065a146c28181bd080e06bc2bf818c80c3053c01e814b00d2025c054818d032206bc088855903be164c2c3859b04da0ce403086db09bd077e10281c107de1dbc2628489092a01e410382e7058a19bc18583390ba106f63d281c1097e126c333876f091206f20a7c03d065e053c0a5c03d0a36077c126814b0152165c2c3859b0eae0b1c18a8339002d077e020840708da06bc0ea82eb03160634056802703bd052e01e851b049a02ac16a81b9026a0ccc0a583150ec5052e18a85d30672052a199c1c105b70fbc22542d5867e071c0eb817902de0b5418a85d306720b6a16ac3ef00c909362e182eb0d3a015420180110499081618b856e829f025c0c881110b7e152c28d81c1029e123422d83a50ac901a6196806882a312342704069812e01a2060c4790ae900f601e8187018205420c3c43d03661b420a8c03d036210f402081b3070206340548097017607bc0e383350b5610dc26884850f4e0ccc2ea40c1807a10f402081b30702062c0c68111018202ec05f8431079210f40f9817b03de071c19a846904d610e41df83d709a20aac2488777051d052e22086cd087100f6020814b030e054410286af0a5200f41f88530840b0b540e087870b290546020814b030e0cfc16a83350a5205441ee826d0c1618542ed848904de080c10284d507d61dcc26f84030b590b563c385b4846f025c0c640d1838211ac06841df814a11cc0d4418787de05460a5815102960c4c0c3846904da13f20c3c3e10152077c0dd415188d209b42aa414b82a2010416a86af0626156c298814b038214120a5c33507e211f40a584d1030d077e0e3806482a30b5427386af09c60c4c1f7832f038211f425f84750906077c073823702a20dd211bc33506260fbc0e0847d09a2137c2878469035e00e40a9c1110315052e19a831308fa12fc2688483093610e41ba83bd038e1da20a1c35b07aa050c0a58237088100e6135817d03820fbc214847102a600e4262849500f2081c2e0838e82a302a40df80c7026a00e40a842d58866010416a80a9066a16dc189859d07c20f6c1ee85c70cd916de19a85cf0b7510ce16a80a90866167619a85cf0a0110ce1f782d5015210cc18983e1838212fc241847d09a20cd41f0443386260cd41f7859d08fa12fc268848307c319b41f084328b3b0cd419785cf0b3a06bc2de818d012e16da2cec3350b3a1cf42688491090a1b2c1ba866d0882145c1628147012e1de22e7c3fd0666171e24484d5086516ae1fe83ff0b550b6e0be864885ab1a740df810d05aa1dcc2e1801105b6100c02a824c89a7134c22042d5865e01a434e8011001a025c16a444186b60ef216dc2db0d390f66349861e82a307040be815083b305f41ec844103b115861d285608b830aac147444b898a0d6c22545bf865e025c38d45bd858e0fc43368489098e0bcc28081c10a31125e16e84970c3d1696066823285d71a740df800d05d515fe04680c10d3a06fc175c01105aa0baa2bcc3ef06dd0e060d983808aaf1ed428f44798cf6148a220c44508f105d6168867e808f05f42ab404189e205d402380410f2a0f0c3a8821d065e0cd4180846904d60a3415585a50af105d63ca8041060205d21c7c17d03820e3a020c047088216fc020857f078608741d8838506c216f22dfc4410afe1e542ba8047076210942b783f108f614ae2a581c10ab11106023844100820f0c10e832f066a11a413583bf051a0aac1e9839b0e2511062208469088f09b429544418882011c1d884248883011c2c7821d088e0f0c22083b10d5a0e141c680ad06c219fa2d9c4050b6306bc211458f88d209b4275456d85a20faa023c795008e0f7e1ef8301060a158220ac0bf03210f7e3d08574808f011c2bf87950f350e06350818a852b1b2c333877c808f16cc023843d0366))) (q (ReplayFast.packedGroup 6 0x77c297431186020c42098c05302610f4e1ce835907a612a41b645018596039227fc08d0e1d11ae10d846a87970f141c542c587ca0f9c37d426b85920b120a6c20704d601020a4c11d0132064205cc3c70171027603f809c828b051431e81490c6905160a681450c6500b61e5802c85830afc27f82c1078e1bba085c10b026113fe15f832705810bbe17783ea89fb033439744fb875a0f142f043df87be1e72270c18b031a137e013809a84ff09fc13e40e9837e037c0dc407189e2139c07484d8806f01c401b44d785961dd226ac2210e2e1c72264c2210991134e192870689830f1c33e44bf87861be2257c3c307090a5e14b8293040e09ac24f449b838a0c7423e449581e20d3a244c40b0355116e21a86d508b5089e00484ae81cb0cac11382e08187030c00940e181c20392241c32d01a511ee22f832500520b8223cc3c3071911c619682e685870e741fd82c288db0a7c125446b86560ba203ac34b00ea0d3a190c3f1064211f2220c4410b060e742c2444187460e7c2c04173809a015415f4109800e0422097c03103710426007823281bb04240b9812e8107020c06e443988e610de0d680270319029e07180a6886710ec25d4423880a108a0e5c721085212440e384a70c09034e33182e080cf034c0e5806688530a6c36a84e0853306b40c6417f835a062a033c067053205fa1ddc29d03e205ec02440bf8e8e0eea04ec0bf015d006e04e801a882b0f940d443db844218021ebc3270e7501060218040868f0c9c1a3429187861c0208cc3c50231076e00881da851f0a44217828e877f0c5c067439380521a8c04d4231805208c21a8c36104320e121a4c38d070e0d84118434581e21bb208cc36302320e1a187c08101910c2e00980ad03750bee206856c81b302ec0dd80d90b850b6610c82cd05cd0a96204873e853b071c09440dd81ba0292143c1e1037507de0fb801284cf06a40d280e3014905d633c80c302e9087e02682fa83bb05dc098414f854e091a07dc78f01f5051e0d48085810a0faa0a1c38706c20d8c0c8812b811a004a012c025050d03fe02a824681fb006407f40c3881a1cfa000c62b0be218843268641000218e2047c32d0cc6004c04782e28173010c2bb40a9866a0ce429a408b8d62155a03cc029099d011e04083ea80830cbc1a9403b839e1302001c0030076000c0208017065210fc078834f06aa0cc400b80f1057210fc1d180b903e2099c0dc4041802e0ca4001843f01e20d3c023835507b60cc415b82b305720aac21b81870082050c05482c7062a0c2c1df848907a613541d28428808f005c194843f01e20d3c1ed83d68007005c02380c30006022c04b803d031a1cd41f383e9059a0ee43cc806585520922023c01700ca011c03c40eb87ea0fbc0b282d90e6d01e61d183f506b60ca406882b70dba19dc0b281290966044410381c70d9610e40c84047861e051c0ee80470e950196001801700f2141c00b80790af6005c03c83ef0aba070418a8065097e071c24d80bd870206e203cc43b0d6d000e0018411037a02f4001807901a313fc18184fa817b000c03c80bd0606053a05ec4150256145a03cc01700060ca415b80bd069a17dc1ed842b0b860adc1d183f506b619dc0b28111040e064405f80fc80d30c0c2964041837604dc0df400380d20a940688003008215ec03c858d0b1210cc2c8407980d20a940688003008206d403482a501a2000c020857b002e01e4194818b031a1a8409280bf0152004410f823506620a74215834e8007005c03482a501a211ac0c681b5002e03ac23581910b86000c0dc8135022210ec202841d073609ce22d848f09361102068c0d103b2005c13982b3065210ec1a8834f01560d120ecc3930a65034606885490a020bd427d40d1802e09cc1a480e706520fbc0ec814f05ea144428c831501a1053e285814f0a29076628785170ac2076220ac5af029e16821c9c52505ea14e2152c069002e0adc13980bd00820d342bd833107b6170c054821f0b1a0c541638392843f0fbc18a82c70616122426a876f0e7a167a05ec017056e09cc19480eb08d6170c0c68191000602f423681b900ae04ec0da84050e4e049410f828e84e7005c194827306aa0d3421583db0b860d1402b82a508da10543444273802e0ca4075846b0b86064405e846d00ae0d141a5842b04e60a4a236c1d70de206e221bc017065210fc21880f106aa0d3c142828907b60b8406382cb086d030e194821b056e1afc17482cd08da10ac14b828d01861a341a6446d86520d541a580c30d1a0a3a1e0c135078110de194842b07ae10da235c0eb0176170a234c28506a90f0613583c086a3005c19485c301ca03ac1a84437865210dc05d834e889707d412444398872110413581350f0a0a3a21cc35b077501a600b8069087606f604b81bc80d3025c0c886a1015601a400b808b065210c41e4873505d210dc1668229068a004c02b81050ee110de174828506950d46063832908620a241a844338cd21b543ab44298e7a168a1eec4910e89050e2cc83f305560adc2e283a507ba050a1f9c43f07c303c41948354872702a42c483ff03921d5c26984d1026a12140dc830b00060cc41a6414f8382053a095c3a502fa050c0ee83d48083005c237843b080a1074194871100d20d1c1a78355076a0cec1ed82b905121c341c980930312) (q (ReplayFast.packedGroup 6 0x3ae1cf83f9037a03ac289850f0822059418a851682cb14240e0848909f103ae1fc81bd0a1e14241cf816509b6070c075416587f206f42878509073e0fd41ad8165082603ac33b8207041e12cc0e081110a1a1b2c02084f8837b0fe4284839f037a136c0e183f509bd165e19284c887f30fe41cf84e7082612c43338754837b10440de4149823e08840a4458b86be135a282c01f03ef00740c840c5882206c2056c0ad018a170a05cc6c701ba06e205bc0b703ee02e20a1c3c50f5e050a0a4c617029214121a8c3c506a204642d4453186be14c221ac4110869000e1978002897f01e425f42c587620b1203cc36100f10f0601d812e808315d41e080408ae70f9c006456d82921692118c3eb019a0b7c11845458596117c0ec809106dd150e0c680910afd14fe08881890ef60dca299c6650b85137e18c853289ab0e7c28b447185c20ba41668594818f03c4194834500fe031a1cfc59709aa0e7a180c30109d90e7e1cf85af0b6e08fe11f84f485cf086c173412d812e1bcc2388123025913562d782210b3e046c09186630736088417286fb06c21652252c123094912be09c810e892716540c842238446009c17441d7837203a40eb4489836a1cc21f0c3e10a8607042a243e1838607142c543d78022003c00581250ad90e66095818c85b3062c16c818c847b014c09e823c85b300d426f423d83a206e20e9c53f064615ca096c11b0cc50306196809705b21bcc17182cf0cfd02161e384c2804b0f84012834480f3085c2574047808e026a031c3c30b4100ce2cb839b010a01e419280c100c6077c26a84d304421c7421582cd09261b8c1aa82bb0065018e2cb808500f203041af839b0f460b341eb82cf03a619fc09680630b690306192859709920b2c3d181de80f312240608597010a10ac217823d07360d7c03c81750b5a0a7c36040c1818208f611f85b68183165c1cd85e306be05d41d480c080c70d7c2058399047a018a2dbc4ed05ee13ba2d7c3a909d1021604284888b3f0e6c1c4819106c2167a244c39f09e9077e1d485cc810b165c2d7839b06be08fc205823d010a018c1cc40858b5e165c042822107360d7c1c4812d0246074a042c5af047e077a031c40b00c61b5c04284888b5f16bc07d45b586be102c1cd87a9045a086423b81d28b5f165c1af84110d020f7a03cc35f08160e1c3d483c300f206422d6c40b001916ae1af822d03a516a62ca870e8b4f01fc0dd4349871a0d24014870e86030c0427845a38cfe0d840ba45a187360e3410b84be8b3f0d8c2ca453186c214c2151c09f029d0846108808e83ab0044005812483a7198c151405983a6075402c41db8016076a2cec19b0dce02922cdc3e906ca165417142fd85fa13ba2cac0990b290d061a081ba8b330a7c0064597874613ca2cac0910025164e03e81a8828f051c133443588ca10d2168c2d106dd164603f809a886b159c1c0c6dd0962199c25986cb07ea0e040dc81c70869133601d81b881cf07ec07384cc82ef0b2c192817708bd1636193835488f710fc36c445581e2115423d41ab8e9e06aa226c3ef0899148633280af0a0614822c4c2a70019161e01586628aff0b2c1b742e785ce064416782cd023a045c009457d80a2015407a40ff812e1bcc3c88735005619d206fc0ff0da5031606f80c48af700240c84577815e140c01a81908683020c0d340038682000a2bac3c70086058224fc26d093d15c6088808903210c3e1db8386840705f42a341f982720cbc021830f03f2080c1a9430f8616004c0db830e8203085435e404b80960402095c093025515be03e80a4810b021405241cb873a072a184c3c30ce109e613c830888b70ff422d456d813606422b2c6a707ce1cd22b0c043078e058a2adc40308411566192834a8aaf0d641ce836c8aab0fbc3a445518762088420e842b085a1c622a6c41d07ca0e222a5c7890e81152602382df0a3d02ce316862701661862228c62f0c22114430d446588ca0e8c2e5446588ca15aa17dc66305cd030e17d80c28a6f07240e181fa8a6b15340be855c81b70d5406d834a8a670fb43704531829e1a1a297c2090ca114b607d852485230a4c399828c81cb03941f4829087b30fbc1ec430785961c7203ac07501ea0d3a073c0e7060d14ae18e87648a53199c14d452182120b9a080c167020112561fe876c80070dac001447b887e12521ebc0990f5905660ac86b281ab10ec1eb40bb817603520ecc2cb08f501a603481d88a3f009c35a451b864a146621d834a895b0f9425442838982005a13ec28304f909a6256826888ab10fc19484550dfd145e1f68736892b0ca424a45158386033a0bbc1770e390f7603a82bf0695098e1ee861e80d3030417e80688183147c17b85208117022c06041778696098c1a7410b834e06a40bb810a8a2303740dc81bf02ee037c0eb43cd86fe0ed2122c1b30315087601484668417087423c4209879a08242b8400d8d9e0912004c009001a026a104c20b079a08242b3450b805212f21e6c3cd041509d613a828e86671cb419945058dee047c1e5450380fe02ba06ac07f01aa02ba254c6cf049100b62eb802c806b00340038124803f007c01a44a586be0eb42524437886e05fa24ec11d012606420f7c18b0e1604740508012828b06b40f681ef093a06920a0c1450c1a181c0a08608862310ac0f641df8622) (ReplayFast.packedGroup 6 0xd541a78077013f0a8415f407d804606cc00286af07bd01b601181b3000a1abc03683f307bd01b60028023057a03c4194843f069e0a8417682bf00da0d14063809306de027c2654023816606cc03e802301a2037c05a86a9023902d6059807d004603440f481e70366163405a802300fa001406b81890056177c16a40d78166079c0f4807d004603442c6800501ae00140d980f300f9037e140827e81af00a41eb8617042a15fc06b40d1850a09f2011c07d016607a40d980230ce602d61e384c307bd008e03e80b301a2008c05a40d1832202cc3c0807d016b02d434d828e816b02cc14f80770306014c1e0407d8166001405a80d100fa048c08d811f026e07d406bc48b048d01f606880b500fa02cc0d6800501ae0dec1e281910726162c10c81330b2a043c0b5818300a2091a06bc3870bc6037a068c07d01a2093c27440d1800a06b403e80b501a2047c12980b281a30e243d480de816b00140688189016a08bc015819281a3064410e80b580fa06cc0b9830d016501f60d98005028206440a781b3000a02d42bd807d029e00140d980b303d202d41c981e7076e178427d842f04a60d541ef40b58b160eda059c0b501a206240d9800502ca06cc05981eb01ae02d40688189000a177c21a81e30ce600d407680af050d078e07b83cd049e00ac25e81f50d2d02ce05a80d1031206cc00280b302cb177408ec30907bd02ce0d980b303e210fc05a80d103120472059c0d7016a03440c481b3000a078c0b286710ce610d401a8465064e117c1aa834f050a0a2419e80af0165059606880b5031206cc08ec00501e7177c1ef40b581a2059408f811b0246035c12f8005016a03cc0c4845f036604dc100811d096e093e127826104aa096c2f9416581a20624002825f08be08bc06b81b302ca05ce232824f0869059612f80b501e6080206bc0d1029e046c09180d7000902d606880b5000a097c091811b026e0594151834c82cb001412f843f03e202d406881230236047c09b81730d3e06fc057800f0995035e09b80d6816b06cc12f843f03e211940e38164816713740598257016904de1af8136847b0754123419388ce1c220a0c14f0246046c1bc814082cb04a427b414f83660ee20a0c3b7026f0a941688012823b15ac0ef819681af06cc1db40d182ca0344184819101a204740b2843f035a00140a080f301ae14c41c48201072604dc2ac4141800a0594068811d035a10fc0f884570a620e241c98177026f08642a2814e823b06440b280d1023a15ec0d983b7072613ec0d1411d800a064c18340d1832205940d9843f047a19cc338800504ba04741938465077210fc0f8834f06aa0cf419d82b9051204dc0a080d084bb10fc0d680050c2e05dc0ec83070afe0cec10a8246847b06cc11e82e0849f097412b824f0bf109762fa825d0cb90b8621a84f704970c0c276423d82ca0014115c1d908ce0c1a068c0d10a0d05960d9825f047a03941ef407d8786059410b822b0026064403e8531054a0c3a06fc3610a62037c0c8423d836608d6012843483c3003c11a411d83c208f2012c4f7060a13c2002c005004a06cc22a818d012e022a012c00505d60c44170824b000a062408e80f1087e1c8c0124311800a1bcc03442e1849600141708227849208bc11380970de6161c17142eb88aa0472170c0c100d109660c8836306c204aa125c0050f2601a2124c32d065e08ba11ec1f1017606ea0d1c69d047a140a002c00509d1065e2af85470ad614f419181c50a2d064e0d98258828f14741578522800b00140d982fc81a70b3424940a98132034a002c1930009020e04181a280cb0ac41568526800b062c124806505c202a4124824b00ca0c9417586ef050a0012032c24904961c7416683e707d210fc21083250dde051c0cb845b00c9051e38e83e7059a0fa40c680910132051c08180128497092c08e42e18236086424440a98152062a125c24b0491097e2c784f08153092417080a9023e04441da8699005a1c7c0ae8311038e097c17ec2fd09ed0b86054811f076a109408ec33f0a5902a60548249031a047408b811f08ce08542ca40a9849202a4217811d022e034a054c2490e3e02a408e811704920e4408f850d0772119408e81170222198c17084a3038e094412f439184920af419580d28153047c124815d0a1e1c7c30180a8867f03ec1c840a988ca0cfc05486548a1f047c1dc850d887a156a21ac4350a49142617984f087af00a41eb823489f300a411a44df804e1a441f5851f06c2049216ac2d50469116e36f86c703d90f26007800b01350dfe367801284bf158c22d8566800b1c14153800484b30c941dc837f0ddd094e03b86ea808b0f24022828e84a30964129825f04a217b2129c5f104a619421c8c53b05f214e20c9c01d003e064a125c1b3087a0914210868508060e441da811f0496136e02b805101ee17f2252c36506ce12262ca818c8493022c21f8069048a06cc2108403031a009c04d800f04910f460c5818d004e0f4223fc39703510bee11083ad094a0f6c3d4842f03120bea1e6c0f70e99096632985ef04b2193a1c8c1b3087a108420183e70d0a0c9438e83cd08610db637b868086bb0d741c842fb82360bea16ec49108fe0db41f182dc815b0c2c056801288f304e41fcc1bf01d2140a1fac0790cfe12fa0dec117032105961e185e108f1)))) (q (q (ReplayFast.packedGroup 6 0x3140068599015503162be800c813300440c8409187d607fc15440118022025c00281b5003e100c0a58005036a007c008841b012e01760458403065216642c4834a802300140da801f0806017420e842d013203140488011055203741fc4099803e00140da84030295017600281b5003e062420181470c2e026402e83eb000a14cc02a8572828f051c00f414980ae113a0a3c3c90d160e52073c12301cd007e225801e811f00ac08b8249044e023c26084170979007e00281b502ca007c0a3814902ca001408885670a9e154c2b481c90851059627481f7000a051c0da4151887619ca003c00703c1053e0dc816f03ad053617282e907ce10b420e414b829610720a4c44b0291052e21d808a8293052400f8005036a13a40a3c46d028e093a0a4c191000a06d40c481490856106c1c64149831200140da854d028f10642544033806604a2023c18d004e046c0238174828b0eac20f414389c605f42734131880e0634098811b031504861b881dd0371011e1f48361008d046608c8013024212fa023c40d008e004a0a0c4510c4501162038044827b0e842ff413b895a112c1c2413788820ecc29a8181011902962ae81c30a81023608a864a801300240c68131022e062a029c313029500d6131814d017d00260468009031e00d413386c30956069c02980a4811b062c0c68093011a11cc1334009801204c609881dd0b26099a098c1a7034a04c42b7413389d6083c27640e381c61ca413940ed8e2a09ba04ac3ef0265023e076808f04520254174413388020cdc23041238632136208ec40d0316045c0c683c907a207bc36181a8821f0844241410b865e025c1734101873e0e0207fc00f05a1038e3908529091d029e07180a681e7047c0a140ed859a0402072c2c50aa1029e2ce80a6818b0d9c2cd40a9818203fa050c39f0702008c279405180a20032023c0a10215008e0118047028609641e580a904ca0012054c023008e104407587af031609641e584ff02861bcc05483ad08160ccc26781f90ae902a61e583b7009a12bc109404780460e7c02383cb06ae064436e84b30d960fe409a83bc80eb06ac0dd404780460e7c02380050292089403a8190808f1044011839f032200a4062804700eb164414e81ba808f03cc05482df0f05008e023839f04b203941c48023075a001403a4023808e0964072838b085e10ac00b8411023a03ec01180f107e603b415d82b5039e0f0423d40fb873e01d2072c39f01ca011c0c8808d018a00140118213002e0ca421f80f107e603b415d82b502761332072c17f00eb138c3d584e6809b0dc43234047808e01d40c84047809a05fc072810f02460d7c3d483ad071610ac217858b008e03ea091c0e5009a05fc1cf86dd096612c436586670246145c3be83e082471df40e9410f809a08b4110839f0c2e0db420880e5021d04761db8388809b064403a818b032210441cf81b10c2e026400286f704420bec1c5842b085e1324207809107f204ec14e804d0375043e17e819681bf037c27b40bb855e13aa026c5030176013422c410d838614aa07bc585074215aa07ac1bf01d215da079c149076e0d42076c66b06a9037e10284f081b70544067409f854e09a203ac00901a101960328146808f01d410f809f008d02a610c859480eb0f7402a80748043008404d4083810606ea048c0910132004c06680a881af0fe408680d18d3a140c029813d01d1028e05185c301c606ea059c6f103ad02ae153834c80fb034c080859480db0b8c38183e706e9011e06d80f506a9011621d842080770c543554023815607440dd40058a0a00ec0118455008a008c002807d07bd011601d8023046d00ee01d843f00460014036817f053210dc022840d0ce6047c02384e107a20b4c05a810a808f15b41834045807610fc011804503da0014036840d086e0a640bf80b30352040c06881dd06be135c02340d180da05fc002840d004600ec0598439035102ce002817f081a10dc1e882cb060e1a04348837d02490116002806d081a05fc01d843f004601140f280b3028a0c1c339811f0ad90116036803b087e008c00280450167103421b829902fe011c1e881a9072e0da2022c325060e0114234843080db00ec21f8023000a11bc03680d10ce6047c1dc8465045602ca068c023031a008c01d843f00da001401380d10236068a068c12505b2041c16582ef02ed031e1dc8465016708bc2974045864a02ca01dc023000a01f41ef803b0046001406383b70316063400280c703fa0cac04c809107ea011412380130996014408b82910856136a022c32b042a0754120804506a600fc1604045851a0a3c21583c7008a1b22063c4a509ad02d602383d108fd00ee0118005007601f621e86d080770f7c011818d00fa008c0028099012200ec37b83b70596062c33f82190d4900ee232803b0132024403e83b7004600140c580b5022e004c12081710cad02d6245823c80fb008c0c68023000a02642a1406d8046062a01dc3df0046001401d80f703e610b40c5818d0122009c16582410cfe05b201dc03b0046063201dc023031600ec08f82348077008c0c5809101320014165857f09be0edc1f2824703ea1a940ea402380460014036807d087e19cc01d848b087e03c41978355069e01dc19e83c0807701b4011807d08f610fc078832f06aa0ae4159803a8167) (q (ReplayFast.packedGroup 6 0xe200ec18709cd001e00d80e509d213c417c84ef0a0213ac18d8065057a011c003818709ca1364273807101f2070c0e485d903f5006e278801b01be009427484c9085e0f6c27a8335003a13443a1401d803613c427b83ed0066030426c849b09c5006e18084f680330054277839d04ee0d6400c84f1017609b405f4019860e081c24f4015862e0b2419c82c30e861344248848504f2155a007c1b309cd00361c7809e801706bc1c784330019001e09686f3046e0e0c0d78189001a1c0c21684ba800300040c883b902361eb40c68057076e1e8c08f840b03221a84043837e800300040c480070772008c27b40078002015c005840b03120074003800f0e5a1e0c3d183eb0b2a04ac27c846501ae13a402a801b078e00640b1803f002a06642d34015881601d41218058801f000402b800b081606241f4801508ca003c06982cd059611da00ac08107d21ea41fa8230801f001427480810002015c005840b03120074003850b002a003c00c801b841203b432c80a1088d00661e385610042058a007c00f0a6900562f582570c89003e12582030aa5002e0008057032a062400e804d000e002c23283b7000a003c00a83810b0100560028007076e002c232800f07ee104c25982950961003e08a8137011a04fc31b85fb0c760104231811280170edc1b580230b0a15ac08a83a10c9618dc2fd863b02ce03f2000c18b00160414002800f000204d406880eb023e15042c180a506320b6a007c0010316002c082800f07a20064244400f8316002c0828027002a10543b5800f0186122400d821905fa00b200dc0150ed60edc0c580270016041420a80c300020074068811f017a00b200ac0010316002c08280270242102c0ed8595016900060c5800b020a025c1cc8001002a00660c581050032006c20686ce8037029c04140198242067c0d08061068100560c58105004e003c090806100d1003e20a80c300d100060c5800b020a009c1cc80970162007400280d900020ee4232812502b217c4307813f002900060028511014600040c5811f0d3d0006003800101fe01a2000c3b70002077c07b400b8316009c0038005037203a40df83f9013a01fc04b800b00d2003c0eb81790159003e0c58007032a168c1dc846508e618fc320860f0096010a005c18b000e047c0af80c6800f001401b81810dd2001c0c6818b02b6055408f81bf029e0ee423280310be2183c329800b0a0602c411b822f005e1942005c18d037e01fc0c58117004e02dc1fc4007800a06040a486e900ae00c403b807300d6002c0df844900320624036801b0e1a1d7c007875b04ea0a4c1958006803700140c0813f0dd2052402b807700d6002c22483b908ca01cc0dc819b032a00c400c81890282045c0ce81bf009e01943768029015e003c13883cf0c3a184c31886250166006a014c10909f9006600281810dd2052402b807700d6002c22481bf02c210bc1e380190de6148200cc00502921ba402b8077009e060403583cf001605841e3844908ca0ee403c400b80ae00140c0815702aa04e40c88019037601fc00583b90bc20edc2d58029010a023c04d400b800a06040ab8155032200640dd807f00b6052402b80310dd201dc03581390016018c028804f079e01e611782090cbd018e00281810dd205540c886f30a05002e0c8807d00c6002c05b83c880c713e413a405b86a202ac03c811880a30e6c232806306a202aa00cc00502921ba402b8077009e06041e781550272055c02d8195033a066c0db8051003202442324019806e18a431b85fb0c4a006403d409186a2178c0558079048d01460c883b90bc20ddc01480c300a101de02c812e806305243748077030a00c437e4047817206bc04883ab008e062a033c5570922129c247866705360f4c3a185e500ce0f5205ec46d04a101761d8805c806b0cbc1e38034812306bc04881308173101c2d840b38cbe184c13d8660815b03ac29a864280bb16cc0568239097610ac21e840501460bc434382d300b902b611d843301c20d0a021c3b908ca18e201ac35b00860a5c1558034812706cc2864009880e06bc368800880270f1408f870f09fe15d412c838b0126085c09c80128157047c1a4409f8866035415b809e81330e7c094409188061bd2047c3c30dee110c185403d8d5e00f400682368117100c0a24033823e008a016c56b005a158c1fe8413006612cc25c86cb09320d740e380bd0b91021620585ab099d01261cf804880bb19fc1c34057800a06d2020c1670bd100e617f84ec80570fbc1ec8579098a081c08884a10081007e347846d08960a32008c2f309dd003600281b5003e0044006835f0756015c0c8400d802200140da800d003e0174379803908060534015808f024a11cc083809080730cb420d84310de600e43c982cd005608cc142828b01960324141851b01de05a4153873880bb004400281b5001a007c201809900ba107421680b901220d9c1b28005015a1274059405d800a06d420d801f00ba0032036c15d0301015e201809100ae1b12006c011000a06d400f84030132003420e842d011601b40a682e3020600ac167837e80ab1664127400d813200140da801f0022106c04580050756100c006802b019a08cc042812701e9003620182e5001a0154299408b8156022a059c0b300af015c00640ab800a06d400f8403000a) (ReplayFast.packedGroup 5 0xc742748007000213cc1f783a50562114a006c00d09ed003e0d7800d89ca002c00284e709b2001c00084f307de07241ff810d09e20c9421d80e68017048c005800f09ee06cc0d784e5000213cc27384d9000e0fbc126853709ea0e3c038400b82460004279800b002a054c0064015800e000427984230d321a0c27784f1012a13d2006c007000213cc1f783af01b613d2003c00109e6001c005c10109ed001e003800b09da003426c832d0de608dc04b82230366043c27381bd0382138a006c00d09d60004279801b038613bc2738093002a13d2006c007001613b4195821b08d61e4c23884d9038a11e4271400b800213cc005839f09ee00342738093003d003600e800b073e13dc003800109e60034277839d047d0076005800109e6007400fc39d09e90076005839f09ee001c1c7825e8017002c009c4f7001f000408084f280170004279800b09ce070c0e084d909c600d416b800b09ce070400784f1000213cc09980bb04c5003e2718007000213cc21d838f02a21adc27a813300ce1392006c1c109c60544284400b812606cc27a800109e6062c08880e2800f001c2748001074a13ca003c00109e613a400284e703861364003803d09da0834213800b09a2003417a84ef001e121c3ab84e4801f062423782ff09e1003600084f309d2001427381c309b2001c01e84ed041a109c0c88089058e125a005c49105ba15c41b94007800a139c0e184d909d2109c00084f309ee0e9c36e84b304d61244277830309da0cb43798237059614fa000c00d0016001c00284e70386070426c84e306520f140798711000100360058007001a13dc01984e3038a070426c84e701e210fc1cf83ba801b0ec4005842509ce070c0e084d901e6138a005c00d002613bc00584f7000e0bdc27684d304421c7404082cd0cfe008a006c00b09ee00cc00280fa8017003c27583c3000e0c9c006801300160eac00f400b800e003421d801d0016022a00ec3c3027500361d88347041601bc006400f800e10ec00984ef003a13b41f882f5063e13a423e83b109a21a6420e840709ca1d5c007401d800e0ff407284e9055a0ce422e84f508060eac3534013800e004c165830703b2086400e84f7080a10cc1bb854a803b001c18382190a0213ac2cb84e908be008c1d4837d0dba12e42a48445081204f427a4013803a13b400984eb063e135427b4013803a13dc1cf80070a2e012404c803b02f6071c009847b0285007627683f1003a0c54276401d800e10cc1d584f500ba13a400e82ab055a13ac193851906620fec230401d800e10cc1cd84528037070c00e400789e2001c276801109e2006c02e84e9000e))) (q (q (ReplayFast.packedGroup 3 0xec26c83ef001a14dc272400d801213c400084f309b2001c00284ed064211d403884e7001600ec1f781af05e607ec02f84ef038e138c08e81cd0316045c0f740098016002400684e68017000427980050076001c00584f6801b10fc00084f30366024c27a82450222072a004c00109e6001401d84ed000e003427b843b0012100c1c784e9041a003c1f784c709021a54226811107c6179c0c84009800a00ec00684f7000213cc00383ef09ea002412684e4801f0e6c353400d800213cc003800b8746145a002c4d9000213cc1f7800b09d20014273800d074e1b7425a81230a29003600584d909ee003c006804509e2) (ReplayFast.packedGroup 2 0xe0098009000213cc002843b00050026002800109e613ac004858f09e20c5c00580970032159405483af09e9002e003800109e60fbc067848d09da04cc334855509d20e3c27a4009800213cc00383ef09ee0e8c36e84b5077d001600284ed00160024278800d030e0042006c00900e2139c00084f3000a)) (q (ReplayFast.packedGroup 1 0x2e00084f3074613dc1ce84f50126139c1d284e90736000c2788009000a001c1f7800b0216014c23e84d1092a1d5c27785b309c9002e00180170009) (ReplayFast.packedGroup 0 0x2800d0016000c004800109e6001c1ad802b002d0036001831309e1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13606 : (runProg 5 (evenMask 217) (s13606,get4 s13606 0) p13606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h84 h89 h90 h93 h94 h99 h108 h109 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u45 := (R (R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84) u109 109)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u56 := (R (R (R (R (R Z4765 u12 12) u20 20) u76 76) u84 84) u120 120)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u55 := (R u63 (R u56 (R u53 Z2827 53) 56) 63)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s13606 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u99 (R u65 Z1701 65) 99),(R u57 Z3032 57),Z6895⟩,⟨(R u65 Z422 65),Z1956,Z3713,(R u65 Z422 65)⟩,⟨(R u1 Z823 1),(R u44 Z2254 44),(R (R Z4775 u12 12) u76 76),(R u1 Z823 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2599,(R (R Z5178 u20 20) u84 84),(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z66 65),Z1752,(R (R Z3120 u108 108) u122 122),(R Z7255 u28 28)⟩,⟨Z535,(R u71 Z2012 71),Z3806,Z535⟩,⟨Z909,(R u62 Z2367 62),(R (R Z4840 u12 12) u76 76),Z909⟩,⟨Z1387,(R u56 Z2672 56),Z5444,Z1387⟩⟩,⟨⟨Z291,(R u99 Z1802 99),(R (R Z3315 u120 120) u127 127),(R Z7695 u28 28)⟩,⟨Z685,(R Z2081 u120 120),Z3874,Z685⟩,⟨Z1077,(R (R Z2450 u109 109) u127 127),(R (R Z4919 u20 20) u84 84),Z1077⟩,⟨(R u62 Z1515 62),(R (R (R u53 Z2744 53) u54 54) u61 61),Z5658,(R u62 Z1515 62)⟩⟩,⟨⟨(R u7 Z338 7),(R u44 Z1838 44),Z3428,(R Z7842 u55 55)⟩,⟨(R u71 Z746 71),(R (R Z2183 u108 108) u122 122),(R (R Z4749 u12 12) u76 76),(R u71 Z746 71)⟩,⟨(R Z1127 u94 94),(R u121 Z2541 121),(R (R Z5128 u20 20) u84 84),(R Z1127 u94 94)⟩,⟨Z1638,(R u57 Z2940 57),Z6716,Z1638⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1723,(R u121 Z3058 121),Z6980⟩,⟨Z440,Z1966,Z3739,Z440⟩,⟨(R u65 Z849 65),(R (R u45 Z2316 45) u61 61),(R (R Z4800 u12 12) u76 76),(R u65 Z849 65)⟩,⟨(R u90 Z1328 90),(R Z2610 u122 122),Z5220,(R u90 Z1328 90)⟩⟩,⟨⟨(R u65 Z70 65),Z1756,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z7397 u55 55)⟩,⟨Z599,(R u99 (R u71 Z2022 71) 99),Z3828,Z599⟩,⟨(R (R Z940 u3 3) u20 20),(R u126 Z2390 126),(R (R Z4853 u12 12) u76 76),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1391 u89 89),(R u56 Z2683 56),Z5474,(R Z1391 u89 89)⟩⟩,⟨⟨(R u7 Z304 7),(R u99 (R Z1815 u67 67) 99),Z3351,(R Z7731 u55 55)⟩,⟨(R Z703 u94 94),(R u57 (R u45 Z2095 45) 57),Z3878,(R Z703 u94 94)⟩,⟨Z1082,Z2500,(R (R Z5063 u20 20) u84 84),Z1082⟩,⟨(R u63 Z1560 63),(R (R Z2821 u117 117) u120 120),Z5693,(R u63 Z1560 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1870 u108 108),Z3505,(R u71 Z362 71)⟩,⟨Z774,(R (R Z2188 u108 108) u122 122),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84),Z774⟩,⟨(R u7 Z1141 7),(R Z2556 u117 117),(R (R Z5133 u20 20) u84 84),(R u7 Z1141 7)⟩,⟨Z1650,(R u121 Z2961 121),Z6764,Z1650⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1740,Z3071,Z7029⟩,⟨(R u90 Z476 90),Z1973,Z3776,(R u90 Z476 90)⟩,⟨Z864,(R (R u45 Z2321 45) u61 61),(R (R Z4804 u12 12) u76 76),Z864⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z2634 u35 35) u55 55),Z5256,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1760,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7488 u55 55)⟩,⟨Z652,(R u56 Z2047 56),Z3858,Z652⟩,⟨(R (R Z966 u67 67) u84 84),Z2401,(R (R Z4862 u12 12) u76 76),(R (R Z966 u67 67) u84 84)⟩,⟨Z1427,Z2706,Z5591,Z1427⟩⟩,⟨⟨(R u71 Z322 71),Z1830,Z3372,(R Z7746 u28 28)⟩,⟨(R u7 Z723 7),(R u121 Z2123 121),Z3882,(R u7 Z723 7)⟩,⟨(R Z1100 u54 54),Z2504,(R (R Z5095 u20 20) u84 84),(R Z1100 u54 54)⟩,⟨(R u93 Z1582 93),(R (R Z2876 u120 120) u127 127),Z5718,(R u93 Z1582 93)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1920 u69 69) u117 117),Z3534,(R u71 Z366 71)⟩,⟨Z800,(R Z2238 u108 108),(R (R (R (R Z4761 u12 12) u20 20) u76 76) u84 84),Z800⟩,⟨(R u71 Z1165 71),(R Z2585 u54 54),(R (R Z5142 u20 20) u84 84),(R u71 Z1165 71)⟩,⟨(R Z1656 u94 94),(R u62 (R u57 Z2971 57) 62),(R Z6846 u28 28),(R Z1656 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1746,Z3106,Z7150⟩,⟨(R u90 Z486 90),(R u7 Z1986 7),Z3789,(R u90 Z486 90)⟩,⟨Z897,(R u62 (R u45 Z2358 45) 62),(R (R Z4829 u12 12) u76 76),Z897⟩,⟨Z1372,Z2661,Z5275,Z1372⟩⟩,⟨⟨Z247,(R u99 Z1793 99),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7595 u28 28)⟩,⟨Z663,Z2071,Z3862,Z663⟩,⟨(R u93 Z1054 93),(R u63 (R u45 Z2413 45) 63),(R (R Z4874 u12 12) u76 76),(R u93 Z1054 93)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z2718 u84 84) u120 120),Z5610,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1834,Z3412,Z7806⟩,⟨(R u71 Z739 71),(R u44 Z2147 44),(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),(R u71 Z739 71)⟩,⟨Z1108,(R u57 Z2509 57),(R (R Z5120 u20 20) u84 84),Z1108⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64),Z6329,(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z1925,Z3617,(R u1 Z389 1)⟩,⟨(R Z807 u76 76),(R u44 Z2247 44),(R (R Z4769 u12 12) u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z1175 71),Z2590,(R (R Z5152 u20 20) u84 84),(R u71 Z1175 71)⟩,⟨(R u65 Z1694 65),(R u57 Z3022 57),Z6876,(R u65 Z1694 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u65 Z1703 65),(R u121 Z3046 121),Z6898⟩,⟨(R u65 Z424 65),Z1961,Z3733,(R u65 Z424 65)⟩,⟨(R u65 Z840 65),(R u44 Z2256 44),(R (R Z4777 u12 12) u76 76),(R u65 Z840 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2602,(R (R Z5181 u20 20) u84 84),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z67 65),Z1753,(R (R Z3121 u108 108) u122 122),Z7285⟩,⟨(R (R Z540 u67 67) u76 76),(R u99 (R u71 Z2016 71) 99),Z3823,(R (R Z540 u67 67) u76 76)⟩,⟨(R u90 Z910 90),(R u62 Z2368 62),(R (R Z4842 u12 12) u76 76),(R u90 Z910 90)⟩,⟨(R Z1388 u89 89),(R u56 Z2677 56),Z5452,(R Z1388 u89 89)⟩⟩,⟨⟨Z293,(R u99 Z1808 99),Z3326,(R (R Z7696 u28 28) u55 55)⟩,⟨Z689,(R Z2082 u120 120),Z3875,Z689⟩,⟨Z1078,(R (R Z2451 u109 109) u127 127),Z4932,Z1078⟩,⟨(R u62 Z1516 62),(R u126 Z2815 126),Z5665,(R u62 Z1516 62)⟩⟩,⟨⟨(R u7 Z339 7),(R u99 Z1845 99),Z3489,(R u7 Z339 7)⟩,⟨(R u71 Z748 71),(R (R Z2185 u108 108) u122 122),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),(R u71 Z748 71)⟩,⟨(R Z1128 u94 94),(R u121 Z2542 121),(R (R Z5129 u20 20) u84 84),(R Z1128 u94 94)⟩,⟨Z1639,(R u57 Z2945 57),Z6732,Z1639⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1724,(R u121 Z3059 121),Z6989⟩,⟨(R (R Z461 u12 12) u26 26),Z1969,Z3756,(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z853 65),(R (R u45 Z2318 45) u61 61),(R (R Z4801 u12 12) u76 76),(R u65 Z853 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z2611 u122 122),Z5242,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z71 65),Z1757,(R u126 Z3201 126),(R Z7451 u28 28)⟩,⟨(R u93 Z628 93),Z2030,Z3829,(R u93 Z628 93)⟩,⟨Z956,(R u126 Z2391 126),(R (R Z4857 u12 12) u76 76),Z956⟩,⟨(R Z1393 u89 89),Z2694,Z5475,(R Z1393 u89 89)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u99 (R Z1816 u67 67) 99),Z3353,(R Z7732 u55 55)⟩,⟨(R Z704 u94 94),(R u121 Z2112 121),Z3879,(R Z704 u94 94)⟩,⟨Z1087,(R Z2501 u108 108),(R (R Z5066 u20 20) u84 84),Z1087⟩,⟨(R u63 Z1571 63),(R (R (R Z2872 u117 117) u120 120) u127 127),Z5696,(R u63 Z1571 63)⟩⟩,⟨⟨(R u71 Z363 71),Z1871,Z3521,(R u71 Z363 71)⟩,⟨Z788,Z2189,(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84),Z788⟩,⟨(R u71 Z1158 71),Z2560,(R (R Z5136 u20 20) u84 84),(R u71 Z1158 71)⟩,⟨Z1651,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z6837,Z1651⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1741,(R (R Z3093 u28 28) u64 64),(R Z7036 u55 55)⟩,⟨(R u90 Z483 90),Z1974,Z3778,(R u90 Z483 90)⟩,⟨(R (R Z885 u20 20) u26 26),(R u62 (R u45 Z2351 45) 62),(R (R Z4807 u12 12) u76 76),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R u99 Z2642 99),Z5261,(R (R (R u90 Z1340 90) u94 94) u122 122)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1761,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z7510⟩,⟨Z653,Z2058,Z3859,Z653⟩,⟨(R (R Z968 u67 67) u84 84),(R u45 Z2402 45),(R (R Z4866 u12 12) u76 76),(R (R Z968 u67 67) u84 84)⟩,⟨(R u90 Z1433 90),(R (R Z2714 u84 84) u120 120),Z5601,(R u90 Z1433 90)⟩⟩,⟨⟨(R u71 Z330 71),Z1831,Z3375,(R Z7761 u28 28)⟩,⟨(R u7 Z725 7),(R u121 Z2125 121),Z3884,(R u7 Z725 7)⟩,⟨(R Z1102 u54 54),(R Z2505 u108 108),(R (R Z5115 u20 20) u84 84),(R Z1102 u54 54)⟩,⟨(R u93 Z1590 93),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),Z5754,(R u93 Z1590 93)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1921 u69 69) u109 109) u117 117),Z3545,(R u71 Z368 71)⟩,⟨Z804,(R u44 Z2243 44),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),Z804⟩,⟨(R u71 Z1167 71),(R Z2586 u54 54),(R (R Z5143 u20 20) u84 84),(R u71 Z1167 71)⟩,⟨(R Z1658 u94 94),Z3018,Z6858,(R Z1658 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1749,Z3115,Z7165⟩,⟨(R Z488 u76 76),(R u7 Z1992 7),Z3801,(R Z488 u76 76)⟩,⟨(R u90 Z899 90),(R u62 Z2362 62),(R (R Z4831 u12 12) u76 76),(R u90 Z899 90)⟩,⟨Z1373,Z2666,Z5278,Z1373⟩⟩,⟨⟨(R Z268 u5 5),(R u99 Z1796 99),(R u126 Z3302 126),(R Z7632 u55 55)⟩,⟨Z679,Z2074,Z3866,Z679⟩,⟨(R u93 Z1060 93),Z2432,(R (R Z4887 u12 12) u76 76),(R u93 Z1060 93)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61),Z5619,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩⟩,⟨⟨Z334,(R u44 Z1835 44),Z3415,(R Z7807 u55 55)⟩,⟨(R u71 Z740 71),(R u44 Z2151 44),(R (R Z4736 u12 12) u76 76),(R u71 Z740 71)⟩,⟨Z1114,(R u57 (R u53 Z2512 53) 57),(R (R Z5121 u20 20) u84 84),Z1114⟩,⟨(R (R Z1629 u28 28) u64 64),(R u57 Z2933 57),Z6661,(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z1931,Z3619,(R u1 Z398 1)⟩,⟨(R Z809 u76 76),(R u44 Z2248 44),(R (R Z4772 u12 12) u76 76),(R Z809 u76 76)⟩,⟨Z1182,Z2592,(R (R Z5155 u20 20) u84 84),Z1182⟩,⟨(R u65 Z1695 65),(R u63 (R u57 Z3029 57) 63),(R Z6883 u55 55),(R u65 Z1695 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u65 Z1704 65),(R u121 Z3047 121),Z6909⟩,⟨(R u65 Z428 65),Z1962,Z3735,(R u65 Z428 65)⟩,⟨(R u65 Z843 65),(R u44 Z2259 44),(R (R Z4778 u12 12) u76 76),(R u65 Z843 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z2607 u122 122),(R (R Z5185 u20 20) u84 84),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z68 65),Z1754,(R (R Z3123 u108 108) u122 122),(R Z7292 u55 55)⟩,⟨(R (R Z541 u67 67) u76 76),(R u71 Z2018 71),Z3826,(R (R Z541 u67 67) u76 76)⟩,⟨(R Z913 u84 84),(R u126 Z2386 126),(R (R Z4847 u12 12) u76 76),(R Z913 u84 84)⟩,⟨(R Z1389 u89 89),(R u56 Z2678 56),Z5457,(R Z1389 u89 89)⟩⟩,⟨⟨(R Z294 u69 69),(R u99 (R Z1813 u67 67) 99),Z3335,Z7710⟩,⟨(R Z701 u94 94),Z2083,Z3876,(R Z701 u94 94)⟩,⟨Z1079,(R (R Z2453 u109 109) u127 127),Z4986,Z1079⟩,⟨(R u62 Z1520 62),(R u126 Z2816 126),Z5670,(R u62 Z1520 62)⟩⟩,⟨⟨(R u7 Z340 7),(R u99 Z1847 99),Z3500,(R u7 Z340 7)⟩,⟨(R u71 Z751 71),(R (R Z2186 u108 108) u122 122),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R u71 Z751 71)⟩,⟨Z1129,(R u121 Z2547 121),(R (R Z5131 u20 20) u84 84),Z1129⟩,⟨Z1640,(R u121 Z2955 121),Z6733,Z1640⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1726,(R u121 Z3060 121),Z6990⟩,⟨(R u90 Z472 90),Z1971,Z3763,(R u90 Z472 90)⟩,⟨(R u65 Z856 65),(R (R u45 Z2319 45) u61 61),(R (R Z4802 u12 12) u76 76),(R u65 Z856 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z2612 u122 122),Z5245,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z1758,(R u126 Z3202 126),Z7466⟩,⟨(R u93 Z631 93),(R u56 Z2042 56),Z3830,(R u93 Z631 93)⟩,⟨Z958,(R u126 Z2393 126),(R (R Z4859 u12 12) u76 76),Z958⟩,⟨(R u90 Z1421 90),Z2695,Z5494,(R u90 Z1421 90)⟩⟩,⟨⟨(R u71 Z320 71),(R u99 (R Z1817 u67 67) 99),Z3355,(R Z7739 u28 28)⟩,⟨(R u7 Z710 7),(R u121 Z2117 121),Z3880,(R u7 Z710 7)⟩,⟨Z1088,(R Z2502 u108 108),(R (R Z5071 u20 20) u84 84),Z1088⟩,⟨(R u93 Z1580 93),(R (R (R Z2873 u117 117) u120 120) u127 127),Z5700,(R u93 Z1580 93)⟩⟩,⟨⟨(R u71 Z364 71),(R u53 (R u45 Z1879 45) 53),Z3530,(R u71 Z364 71)⟩,⟨Z794,(R u99 Z2226 99),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),Z794⟩,⟨(R u71 Z1161 71),(R Z2581 u54 54),(R (R Z5138 u20 20) u84 84),(R u71 Z1161 71)⟩,⟨(R Z1654 u94 94),(R u62 (R u57 Z2966 57) 62),(R Z6840 u28 28),(R Z1654 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1743,Z3102,(R Z7052 u55 55)⟩,⟨Z484,Z1975,Z3780,Z484⟩,⟨(R (R Z888 u20 20) u26 26),(R u62 (R u45 Z2354 45) 62),(R (R Z4826 u12 12) u76 76),(R (R Z888 u20 20) u26 26)⟩,⟨Z1341,(R u99 Z2647 99),Z5262,Z1341⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z1762,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7520⟩,⟨Z654,Z2061,Z3860,Z654⟩,⟨Z1023,(R u63 (R u45 Z2404 45) 63),(R (R Z4869 u12 12) u76 76),Z1023⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z2715 u84 84) u120 120),Z5602,(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨(R u71 Z331 71),(R u44 Z1832 44),Z3382,(R Z7766 u28 28)⟩,⟨(R u71 Z733 71),(R Z2131 u109 109),Z3885,(R u71 Z733 71)⟩,⟨Z1103,(R Z2506 u108 108),(R (R Z5116 u20 20) u84 84),Z1103⟩,⟨(R u93 Z1591 93),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z5755,(R u93 Z1591 93)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3615,(R u71 Z369 71)⟩,⟨(R Z805 u76 76),(R u44 Z2244 44),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R Z805 u76 76)⟩,⟨(R u71 Z1169 71),Z2587,(R (R Z5150 u20 20) u84 84),(R u71 Z1169 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R u63 (R u57 Z3019 57) 63),Z6861,(R u99 (R u65 Z1689 65) 99)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1750,(R (R Z3118 u108 108) u122 122),(R Z7172 u55 55)⟩,⟨(R (R Z514 u3 3) u12 12),(R u71 Z2007 71),Z3803,(R (R Z514 u3 3) u12 12)⟩,⟨(R u90 Z907 90),(R u62 Z2364 62),(R (R Z4838 u12 12) u76 76),(R u90 Z907 90)⟩,⟨Z1374,(R u56 Z2667 56),Z5434,Z1374⟩⟩,⟨⟨(R Z269 u5 5),(R u99 Z1797 99),(R u126 Z3303 126),Z7641⟩,⟨Z680,(R Z2077 u120 120),Z3868,Z680⟩,⟨(R (R Z1072 u69 69) u117 117),Z2434,(R (R Z4909 u20 20) u84 84),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61),Z5653,(R (R (R u93 Z1497 93) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R u44 Z1836 44),Z3417,Z7810⟩,⟨(R u71 Z742 71),Z2161,(R (R Z4739 u12 12) u76 76),(R u71 Z742 71)⟩,⟨Z1115,(R u57 (R u53 Z2518 53) 57),(R (R Z5125 u20 20) u84 84),Z1115⟩,⟨(R Z1630 u64 64),(R u57 Z2936 57),Z6713,(R Z1630 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z1937,Z3620,(R u65 Z415 65)⟩,⟨(R Z810 u76 76),(R u44 Z2250 44),(R (R Z4773 u12 12) u76 76),(R Z810 u76 76)⟩,⟨(R u56 Z1197 56),Z2596,(R (R Z5172 u20 20) u84 84),(R u56 Z1197 56)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R u63 (R u57 Z3030 57) 63),Z6888,(R u99 (R u65 Z1698 65) 99)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1712,(R u121 Z3048 121),Z6957⟩,⟨(R u65 Z431 65),Z1963,Z3738,(R u65 Z431 65)⟩,⟨(R u65 Z847 65),(R u45 Z2297 45),(R (R Z4782 u12 12) u76 76),(R u65 Z847 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z2608 u122 122),Z5215,(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z69 65),Z1755,(R u62 Z3193 62),Z7375⟩,⟨(R (R Z544 u67 67) u76 76),(R u99 (R u71 Z2021 71) 99),Z3827,(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z938 u3 3) u20 20),(R u126 Z2388 126),(R (R Z4852 u12 12) u76 76),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1390 u89 89),Z2680,Z5466,(R Z1390 u89 89)⟩⟩,⟨⟨(R Z296 u69 69),(R u99 (R Z1814 u67 67) 99),Z3341,(R Z7726 u55 55)⟩,⟨(R Z702 u94 94),(R u57 (R u45 Z2089 45) 57),Z3877,(R Z702 u94 94)⟩,⟨Z1081,Z2489,(R (R Z5061 u20 20) u84 84),Z1081⟩,⟨Z1553,(R u126 Z2818 126),Z5673,Z1553⟩⟩,⟨⟨(R u7 Z344 7),(R u99 Z1850 99),Z3501,(R u7 Z344 7)⟩,⟨Z758,(R Z2187 u122 122),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84),Z758⟩,⟨(R u7 Z1135 7),(R u121 Z2548 121),(R (R Z5132 u20 20) u84 84),(R u7 Z1135 7)⟩,⟨Z1649,(R u121 Z2956 121),(R Z6747 u55 55),Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1729,(R Z3069 u127 127),(R Z6999 u28 28)⟩,⟨Z473,Z1972,Z3775,Z473⟩,⟨(R Z859 u89 89),(R (R u45 Z2320 45) u61 61),(R (R Z4803 u12 12) u76 76),(R Z859 u89 89)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2613,Z5251,(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),Z1759,(R u126 Z3207 126),Z7481⟩,⟨(R (R Z647 u69 69) u109 109),(R u56 Z2044 56),Z3854,(R (R Z647 u69 69) u109 109)⟩,⟨(R (R Z964 u67 67) u84 84),(R u126 Z2394 126),(R (R Z4861 u12 12) u76 76),(R (R Z964 u67 67) u84 84)⟩,⟨(R u90 Z1424 90),Z2700,Z5588,(R u90 Z1424 90)⟩⟩,⟨⟨(R u71 Z321 71),(R u44 Z1829 44),Z3357,(R Z7743 u28 28)⟩,⟨(R u7 Z716 7),(R u121 Z2119 121),Z3881,(R u7 Z716 7)⟩,⟨(R Z1098 u54 54),(R Z2503 u108 108),(R (R Z5090 u20 20) u84 84),(R Z1098 u54 54)⟩,⟨(R u93 Z1581 93),(R (R (R Z2875 u117 117) u120 120) u127 127),Z5710,(R u93 Z1581 93)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1919 u69 69) u109 109),Z3531,(R u71 Z365 71)⟩,⟨Z799,(R u99 Z2232 99),(R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84),Z799⟩,⟨(R u71 Z1163 71),(R Z2582 u54 54),(R (R Z5141 u20 20) u84 84),(R u71 Z1163 71)⟩,⟨(R Z1655 u94 94),(R u62 (R u57 Z2970 57) 62),(R Z6843 u28 28),(R Z1655 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1744,Z3104,(R Z7127 u55 55)⟩,⟨(R u90 Z485 90),Z1976,Z3782,(R u90 Z485 90)⟩,⟨(R u90 Z895 90),(R u62 (R u45 Z2356 45) 62),(R (R Z4828 u12 12) u76 76),(R u90 Z895 90)⟩,⟨Z1358,(R u99 Z2655 99),Z5270,Z1358⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z1764,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7566 u55 55)⟩,⟨Z657,Z2067,Z3861,Z657⟩,⟨(R (R Z1044 u5 5) u29 29),(R u63 Z2407 63),(R (R Z4870 u12 12) u76 76),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u93 Z1487 93),(R (R Z2717 u84 84) u120 120),Z5608,(R u93 Z1487 93)⟩⟩,⟨⟨(R u71 Z332 71),(R u44 Z1833 44),Z3388,(R (R Z7768 u28 28) u55 55)⟩,⟨(R u71 Z736 71),Z2136,Z3886,(R u71 Z736 71)⟩,⟨Z1106,Z2507,(R (R Z5117 u20 20) u84 84),Z1106⟩,⟨(R Z1604 u127 127),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),Z5855,(R Z1604 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z1924,Z3616,(R u71 Z370 71)⟩,⟨(R Z806 u76 76),(R u44 Z2245 44),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),(R Z806 u76 76)⟩,⟨(R u71 Z1172 71),Z2589,(R (R Z5151 u20 20) u84 84),(R u71 Z1172 71)⟩,⟨(R u65 Z1692 65),(R u57 Z3020 57),(R Z6862 u55 55),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1751,(R Z3119 u122 122),(R Z7247 u55 55)⟩,⟨(R (R Z515 u3 3) u12 12),(R u99 (R u71 Z2010 71) 99),Z3805,(R (R Z515 u3 3) u12 12)⟩,⟨(R u90 Z908 90),(R u62 Z2365 62),(R (R Z4839 u12 12) u76 76),(R u90 Z908 90)⟩,⟨Z1384,(R u56 Z2671 56),Z5441,Z1384⟩⟩,⟨⟨Z289,(R u99 Z1799 99),(R u126 Z3306 126),(R Z7650 u28 28)⟩,⟨Z683,(R Z2079 u120 120),Z3873,Z683⟩,⟨Z1076,(R (R Z2448 u109 109) u127 127),(R (R Z4916 u20 20) u84 84),Z1076⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R (R u53 Z2743 53) u54 54) u55 55) u61 61),Z5656,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z1837,Z3422,(R Z7817 u55 55)⟩,⟨(R u71 Z745 71),Z2171,(R (R Z4741 u12 12) u76 76),(R u71 Z745 71)⟩,⟨(R Z1126 u94 94),(R u121 Z2535 121),(R (R Z5127 u20 20) u84 84),(R Z1126 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),(R u57 Z2939 57),Z6715,(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z1955,Z3708,(R u65 Z418 65)⟩,⟨(R u1 Z814 1),(R u44 Z2253 44),(R (R Z4774 u12 12) u76 76),(R u1 Z814 1)⟩,⟨(R Z1203 u20 20),Z2598,(R (R Z5176 u20 20) u84 84),(R Z1203 u20 20)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R u63 (R u57 Z3031 57) 63),Z6893,(R u99 (R u65 Z1700 65) 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13606 ok13606)
