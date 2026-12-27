import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34525 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 8781541996272953114686) (lf 90117)) (node (lf 26940786647049) (lf 8265006130714777223212) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1080969471202197568) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 1130500274499485732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 94568470126724) (lf 8486313007608072929308) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416605737) (lf 9150449850652492824628) (lf 35737416605737) (lf 35737416605737)) (node (lf 9002984002601856041108) (lf 112158642487372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 1130525566220091472) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214780937) (lf 94569274638376) (lf 2214780937) (lf 2214780937)) (node (lf 8120623157) (lf 1116992771199549494) (lf 8120623157) (lf 8120623157)) (node (lf 69825364451415) (lf 1117015861346893920) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 7969759126551875895304) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454621) (lf 8855392010868080934952) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115624206496) (lf 116555346772026) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143526599) (lf 1130500272888872972) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 6494019607249497178132) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 94566456066055) (lf 8781695132953935151192) (lf 1597587)) (node (lf 128104984289417) (lf 136350985551916) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854107422429315212) (lf 131955086458956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367650955440) (lf 1130531060959739942) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288473609) (lf 85768618328092) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 8486421107193269551156) (lf 16174817457) (lf 16174817457)) (node (lf 135804250415255) (lf 1080980466318475348) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056413) (lf 7231754255613330292744) (lf 2056413) (lf 2056413))) (node (node (lf 32437673631771) (lf 8264952085320225423400) (lf 32437673631771) (lf 32437673631771)) (node (lf 991273) (lf 12214681654) (lf 991273) (lf 991273)) (node (lf 1585320401457315872) (lf 1117019159881777254) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 7969930263337716285448) (lf 3162411) (lf 3162411))) (node (node (lf 15235063971) (lf 9150593959243499175976) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 131948912345146) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 1130514567077117972) (lf 62129454243881) (lf 62129454243881)) (node (lf 3514795) (lf 7969741119849947774998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 7114276871) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 1035922479409578028) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716465226540220432) (lf 131955757547606) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023635) (lf 1130512369932877872) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 963869284760207412) (lf 4094074917) (lf 4094074917)) (node (lf 8120901717) (lf 1035945568885309526) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 5682272789415183171592) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 92366090747944) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575917) (lf 1080963973644107830) (lf 4362575917) (lf 4362575917)) (node (lf 7181492323) (lf 138003608412254) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 7305577262904345001996) (lf 3359031) (lf 3359031))) (node (node (lf 99517413499013) (lf 810742496966901804) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366468) (lf 123158187999296) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355080093864) (lf 1130522263792844822) (lf 136355080093864) (lf 136355080093864)) (node (lf 3457387) (lf 6272640670563140157472) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11275411588) (lf 774704901707366428) (lf 11275411588) (lf 11275411588)) (node (lf 1062946280693907620) (lf 12080070708) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 15435874404) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1130514570298343492) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248530) (lf 1008892085552283676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65425170161703) (lf 1035926877456089140) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696389844703002698) (lf 126450951569498) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178765) (lf 7305631303900850290696) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070832541726) (lf 13690830906) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 61029808365639) (lf 1130522262853320712) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 6125039685380314759180) (lf 3211591) (lf 3211591))) (node (node (lf 15503532199) (lf 11543199788) (lf 15503532199) (lf 15503532199)) (node (lf 58829979639883) (lf 963875879414054976) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929871) (lf 1130531060154433562) (lf 62129856929871) (lf 62129856929871)) (node (lf 3252619) (lf 8560054953404329705510) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 3473791) (lf 8781623061066245931070) (lf 286727)) (node (lf 7046832169) (lf 8855301941074556616748) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 9150620994035402981440) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792259289136) (lf 1130514568150859812) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 918828892453707908) (lf 810733703289798684) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446953) (lf 117659824472116) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106488855) (lf 1117004866230616140) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 1130534362850115672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972877321) (lf 774711501595705384) (lf 5972877321) (lf 5972877321)) (node (lf 450601) (lf 864791190053584950) (lf 450601) (lf 450601)) (node (lf 105785658228184424395685918) (lf 126452293746788) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522845) (lf 8191147077034557440008) (lf 3522845) (lf 3522845))) (node (node (lf 15033958561) (lf 8265105207707556298792) (lf 15033958561) (lf 15033958561)) (node (lf 5033730115) (lf 123151745499194) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 1130517865075179532) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490135) (lf 8781442893991406600212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 954862082686615559) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957384) (lf 9150539918246993887276) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6376005711) (lf 14227816532) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 1130507971483648042) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1116978477548388380) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607913) (lf 954862083089530932) (lf 132504104607913) (lf 132504104607913)) (node (lf 8191327264458147414166) (lf 8855473099850629562452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975227999) (lf 5534689829625983565832) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85231410240267290920763402) (lf 8855247895680004816936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064422427) (lf 918834385582129206) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025113761) (lf 1117024657439916144) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 8781623031379431981064) (lf 3309867) (lf 3309867))) (node (node (lf 55528357437477) (lf 1080956277062713384) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 1080990361923141690) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 1103509461987557396) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457381) (lf 8191210135125922136086) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 6346436651858344083484) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350181) (lf 1080958476085968940) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353741) (lf 819290) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056371) (lf 1130525564072607792) (lf 2056371) (lf 2056371))) (node (node (lf 5704491029) (lf 136349911810076) (lf 5704491029) (lf 5704491029)) (node (lf 99517816152213) (lf 98963160776756) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 9150621006130030886998) (lf 136904298930391) (lf 136904298930391)) (node (lf 3318163) (lf 6493929528659879837704) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799912972) (lf 105564391079976) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094009373) (lf 1116992771602710582) (lf 4094009373) (lf 4094009373)) (node (lf 57731139264581) (lf 1130485978969063432) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440955) (lf 8191020978444014092300) (lf 3440955) (lf 3440955))) (node (node (lf 810740302977712260) (lf 810742498040643628) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12027736546106338197510) (lf 131954281152576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 1130491477735243802) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 8781505950983259668512) (lf 3285391) (lf 3285391)))) (node (node (node (lf 221195) (lf 774704904525938716) (lf 221195) (lf 221195)) (node (lf 1450155) (lf 98962086772788) (lf 1450155) (lf 1450155)) (node (lf 14430134419) (lf 1032292) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 1130514570432561222) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 8855473069064303984668) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 1116991671688314932) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 131948912394330) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 8560009900915381501960) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 11275108392) (lf 6375596059) (lf 6375596059)) (node (lf 4362592317) (lf 15033172026) (lf 4362592317) (lf 4362592317)) (node (lf 65428391780391) (lf 666609718516678668) (lf 65428391780391) (lf 65428391780391)) (node (lf 3195211) (lf 8781505939988143390732) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981128999074) (lf 94564040261676) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99740291233317385855918090) (lf 9150548936441364922432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1130496975696117792) (lf 61030076833871) (lf 61030076833871)) (node (lf 3449251) (lf 8781442903887011250214) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 774711497837576199) (lf 8781695121958818873412) (lf 286739)) (node (lf 92919941079177) (lf 116559775957036) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 105561572851776) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074417) (lf 1130500274633703462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 253959) (lf 7527091322972686172188) (lf 253959) (lf 253959)) (node (lf 11216124826914660876304) (lf 126455917625396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151126) (lf 8855401042256591503444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905574121688) (lf 1130534363923857512) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 172041) (lf 9150359772062875484200) (lf 172041) (lf 172041)) (node (lf 532533) (lf 864791192469504054) (lf 532533) (lf 532533)) (node (lf 1835231) (lf 1117024657037197412) (lf 1835231) (lf 1835231)) (node (lf 3195173) (lf 8781505937789120135176) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 9150548923247225389096) (lf 2886000675) (lf 2886000675)) (node (lf 6644359235) (lf 136347495645242) (lf 6644359235) (lf 6644359235)) (node (lf 9076843046387410583718) (lf 1130488178797658132) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473755) (lf 7305631311597431685142) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 12214255627) (lf 1409392645) (lf 1409392645)) (node (lf 58827831861283) (lf 963864886713696300) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 14227947604) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1130517867088445482) (lf 811091) (lf 811091))) (node (node (lf 3422773267) (lf 864776897073512476) (lf 3422773267) (lf 3422773267)) (node (lf 3959873587) (lf 954862084163272756) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1117009263874359380) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 6493920521460625080328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1278107) (lf 100066832859176) (lf 1278107) (lf 1278107)) (node (lf 94905178124558541550665770) (lf 1035927976699183158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622460577) (lf 137999447662624) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178801) (lf 5682263784414951669772) (lf 3178801) (lf 3178801))) (node (node (lf 88253503491431971867082756) (lf 1080956278002286632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918561476612) (lf 136347495776314) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044840) (lf 1130493676490096662) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408231) (lf 7969885235038023893014) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 92369446043676) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1116987274044571692) (lf 97318390292645) (lf 97318390292645)) (node (lf 16107962577) (lf 16643981402) (lf 16107962577) (lf 16107962577)) (node (lf 9224480056518695862450) (lf 1130512370872401982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 8486457122796149047324) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566636692) (lf 8486511179185817124916) (lf 134152566636692) (lf 134152566636692)) (node (lf 1117015867454570708) (lf 9150666042126304673878) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3482023) (lf 7674521149379438624776) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682645) (lf 864783493472190504) (lf 121506840682645) (lf 121506840682645)) (node (lf 69823350956091) (lf 105559156588602) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134604253569890156580) (lf 1130494775062216712) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277119) (lf 6051207673089068548108) (lf 3277119) (lf 3277119))) (node (node (lf 56628540153895) (lf 819749694074175532) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 918839883811356736) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355992207350703931434) (lf 1130500273828397082) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3408241) (lf 8191327234213792120864) (lf 3408241) (lf 3408241)))) (node (node (node (lf 24740152582149) (lf 9150359765465805717532) (lf 24740152582149) (lf 24740152582149)) (node (lf 1400999) (lf 1080962874132086836) (lf 1400999) (lf 1400999)) (node (lf 12544308434414017740820) (lf 15436071014) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 1130531063107223622) (lf 7986798679) (lf 7986798679))) (node (node (lf 14362534034) (lf 1116978477548781596) (lf 14362534034) (lf 14362534034)) (node (lf 1107989974220161190) (lf 864791188308705334) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832738461) (lf 136347898544218) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 6494001586253917896712) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 16107044922) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 1130485979237498892) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391821) (lf 6272568606372032331796) (lf 3391821) (lf 3391821))) (node (node (lf 22542605918217) (lf 94565114003500) (lf 22542605918217) (lf 22542605918217)) (node (lf 13691871426) (lf 1116998268757950528) (lf 13691871426) (lf 13691871426)) (node (lf 13503584177088541573198) (lf 1130514567882424352) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3219847) (lf 8781695105466144456742) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 864785690750451719) (lf 8560262142076933308496) (lf 1204357)) (node (lf 128104447402121) (lf 11543543852) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 116561923440716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 1130514568285077542) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731789) (lf 10469457948) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 12080627764) (lf 12953460909) (lf 12953460909)) (node (lf 122610110881991) (lf 1008922871475208276) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007707) (lf 6051162634893771505672) (lf 1007707) (lf 1007707))) (node (node (lf 5972959241) (lf 98967321215016) (lf 5972959241) (lf 5972959241)) (node (lf 991285) (lf 12214550582) (lf 991285) (lf 991285)) (node (lf 53332690018385) (lf 1117019159479009382) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 8781532959386884407304) (lf 3227943) (lf 3227943))) (node (node (lf 6644129827) (lf 1116985074618417192) (lf 6644129827) (lf 6644129827)) (node (lf 13624713411) (lf 1080987063388209210) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 1130496974890811412) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375457) (lf 8781370837496880168982) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 105560230330375) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 94566456442924) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 14362034262) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1071950177655177258) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 112160655638556) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 8265105214304626065460) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 1117009264277127252) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 7969660047360073564168) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 11274764328) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124085) (lf 100062672486454) (lf 4094124085) (lf 4094124085)) (node (lf 1013430876934635680) (lf 138000521404464) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309873) (lf 6272559594774731063308) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561924366530) (lf 136347898544186) (lf 116561924366530) (lf 116561924366530)) (node (lf 136905372803241) (lf 1130507970141470742) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342697) (lf 8781623039076013375510) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122313) (lf 756690506016423964) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 819754094939258932) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933395) (lf 15033253984) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 1130525565012131902) (lf 958517) (lf 958517))) (node (node (lf 117110136348821) (lf 954848891365916700) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 98963160858676) (lf 3691307031) (lf 3691307031)) (node (lf 52232909905995) (lf 126450683117658) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 5903651732698609958920) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 8855301938875533361192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823216705567) (lf 105560230330426) (lf 69823216705567) (lf 69823216705567)) (node (lf 61029942616135) (lf 1130511267736879112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 7453160222693544607756) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912192706764806) (lf 819749697295401004) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15436792007) (lf 8486457142587358347328) (lf 15436792007) (lf 15436792007)) (node (lf 131957301805228) (lf 1130514567479771162) (lf 131957301805228) (lf 131957301805228)) (node (lf 3506545) (lf 8560054952304818077732) (lf 3506545) (lf 3506545)))) (node (node (node (lf 81000834017446539126980612) (lf 7822230220953321111580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1958055) (lf 7822284277342989189172) (lf 1958055) (lf 1958055)) (node (lf 121510599237781) (lf 136355548954736) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130775) (lf 1130525565817438282) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214780949) (lf 6641602578033813061672) (lf 2214780949) (lf 2214780949)) (node (lf 9076653868811560468630) (lf 100062269489206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 123153758847072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 8781397851398063046664) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 7896161319033439420456) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 112156897542202) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 1130491476795719692) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342673) (lf 7969669061156398088212) (lf 3342673) (lf 3342673))) (node (node (lf 2751782921) (lf 105564659515436) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 1008911876761583680) (lf 1679437) (lf 1679437)) (node (lf 16108085478) (lf 1130531060557086752) (lf 16108085478) (lf 16108085478)) (node (lf 3441021) (lf 8781505959779352690736) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 8781560010671462629438) (lf 155653)) (node (lf 2751766537) (lf 864785693166534700) (lf 2751766537) (lf 2751766537)) (node (lf 1495239061920104460) (lf 1116998268758032448) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 1130507971080994852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112160656171140) (lf 810733701947621404) (lf 112160656171140) (lf 112160656171140)) (node (lf 62125695672361) (lf 864790092957876276) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 1035940071327170636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117028512710705334) (lf 1130531063778312272) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 270359) (lf 7527046293573482151976) (lf 270359) (lf 270359)) (node (lf 4362526761) (lf 100064014319670) (lf 4362526761) (lf 4362526761)) (node (lf 69825364451407) (lf 126450951569508) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391773) (lf 8560054936911655288840) (lf 3391773) (lf 3391773))) (node (node (lf 12886220956) (lf 9150539916047970631720) (lf 12886220956) (lf 12886220956)) (node (lf 12953452704) (lf 1117009263874179130) (lf 12953452704) (lf 12953452704)) (node (lf 127008828350631) (lf 1130507969470382092) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 8560054943508725055508) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 98959939239943) (lf 8781695136252470034526) (lf 1597603)) (node (lf 792726454291169416) (lf 11543756844) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898083468) (lf 136353133035596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085497268139327664) (lf 1130534359494672422) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957257) (lf 1035913683047759900) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766697) (lf 8855355988668131672116) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 1117009263874310228) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007277) (lf 7453115184498247565320) (lf 2007277) (lf 2007277))) (node (node (lf 50029725442067) (lf 810740298614734888) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511308769138041061416) (lf 131953610063926) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1585320401054597152) (lf 1117024657037197418) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195179) (lf 8781587002582412951560) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 1116985074618499112) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 136347495727162) (lf 15235342531) (lf 15235342531)) (node (lf 66527500754985) (lf 1130517865612050452) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375461) (lf 6494019608349008805910) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221568645) (lf 126450951569415) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 8855473077860397006892) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 136353804124246) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 1130514568956166192) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 10469802012) (lf 12013756563) (lf 12013756563)) (node (lf 4094074901) (lf 1008905279020679220) (lf 4094074901) (lf 4094074901)) (node (lf 8120967257) (lf 117654858530902) (lf 8120967257) (lf 8120967257)) (node (lf 3260675) (lf 5903633718300100444168) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477269) (lf 1080956277062320168) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362575901) (lf 1116992771199942710) (lf 4362575901) (lf 4362575901)) (node (lf 15504007363) (lf 138004682154094) (lf 15504007363) (lf 15504007363)) (node (lf 3227961) (lf 7453151215494289850380) (lf 3227961) (lf 3227961))) (node (node (lf 6641602578041397330052) (lf 8264952087519248678956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 12885721152) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 1130525562327777302) (lf 136355549880488) (lf 136355549880488)) (node (lf 3162479) (lf 8560081971703559094304) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11275411588) (lf 94568469331996) (lf 11275411588) (lf 11275411588)) (node (lf 1062946280693907596) (lf 918833285130829876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 868452) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1130517868833275972) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087519248516) (lf 9150593952646429409308) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730988573316399126) (lf 8855473082258443518004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696389844703002650) (lf 1080990361923141722) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195149) (lf 7453205256490795139080) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 117659019165736) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 14227767354) (lf 12953575607) (lf 12953575607)) (node (lf 61029808365607) (lf 1130525561388253192) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 8560027917512914272268) (lf 3227975) (lf 3227975))) (node (node (lf 127005875314855) (lf 918828887084318764) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979607107) (lf 963875880085143616) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574823) (lf 1130534358689366042) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375481) (lf 7453277330577507614758) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 8781650082664010203198) (lf 155659)) (node (lf 57727649128457) (lf 9150449846254446313516) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 1035933475868033088) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107241) (lf 1130525563267301412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 139275) (lf 819740897981153308) (lf 139275) (lf 139275)) (node (lf 62126769446929) (lf 12080332852) (lf 62126769446929) (lf 62126769446929)) (node (lf 65427317907527) (lf 8265105231896812109908) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775456473) (lf 1130531064717836382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 729111) (lf 8486276985408123666472) (lf 729111) (lf 729111)) (node (lf 8120623145) (lf 864791191127326774) (lf 8120623145) (lf 8120623145)) (node (lf 105785658223678075989245982) (lf 131948912394340) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 8560081958509419560968) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 963862685945610280) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 126450683035706) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394310) (lf 1130525561656688652) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 8781505944386189901844) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 100059450884103) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915941000) (lf 963864884297777196) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449747535) (lf 123159530176596) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 1130511270018580522) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 85770363158556) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863656) (lf 8265096207105371308084) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076798002144061571222) (lf 9150621005030519259220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975227967) (lf 5682263782215928414216) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85232590831888008332066826) (lf 9150395800859894513704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 918834387998048310) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709890961617) (lf 137998105485324) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375405) (lf 8781650052977196253192) (lf 3375405) (lf 3375405))) (node (node (lf 55528894308389) (lf 1116985074618548264) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1117019159478976570) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 1130534358286712852) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506533) (lf 8781505945485701529622) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 6641584557038233780252) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 94566456573996) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430988) (lf 15435874394) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859795) (lf 1130531061630828592) (lf 1859795) (lf 1859795))) (node (node (lf 5704687637) (lf 10470015004) (lf 5704687637) (lf 5704687637)) (node (lf 134152566751396) (lf 1080962874132348980) (lf 134152566751396) (lf 134152566751396)) (node (lf 136904298930389) (lf 1035945570495938646) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 7010438362724686807048) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 7527136365566029725736) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 12885426234) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1130488177992351752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 8559955859918876213260) (lf 3473723) (lf 3473723))) (node (node (lf 810742502000967812) (lf 8855247897879028072492) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 136352327729216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 58830516477995) (lf 1130493676758532122) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 8560172043696106668064) (lf 3309935) (lf 3309935)))) (node (node (node (lf 352267) (lf 8486276978811053899804) (lf 352267) (lf 352267)) (node (lf 1450151) (lf 1008905279020417076) (lf 1450151) (lf 1450151)) (node (lf 1744981) (lf 15435907174) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 1130517868967493702) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279781031942) (lf 9150620974244193681436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 98964503085108) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 136347495776346) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 6272631650169745866760) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 126455112319016) (lf 4228112407) (lf 4228112407)) (node (lf 35738356260913) (lf 819258) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029808136231) (lf 1103463281961631756) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 8781695091172493295628) (lf 3244363) (lf 3244363))) (node (node (lf 1384489) (lf 1008900880973905964) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 105559827890240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1130500274231050272) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473785) (lf 8560199068592405823526) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 774711497837576203) (lf 8191327255104513048646) (lf 548883)) (node (lf 128104447402149) (lf 117659287601196) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 9150666030031676768320) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856721) (lf 1130507971215212582) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 647199) (lf 819740901202378780) (lf 647199) (lf 647199)) (node (lf 11216124835161333661712) (lf 12080463924) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511405016791359471638) (lf 9150548947436481200212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056315) (lf 5460866824533992112136) (lf 2056315) (lf 2056315))) (node (node (lf 5972860937) (lf 774711503340535848) (lf 5972860937) (lf 5972860937)) (node (lf 8120705077) (lf 112162400469046) (lf 8120705077) (lf 8120705077)) (node (lf 15034212566) (lf 131949851967588) (lf 15034212566) (lf 15034212566)) (node (lf 3227941) (lf 7453367386077380771848) (lf 3227941) (lf 3227941))) (node (node (lf 3422871587) (lf 1035920280117788712) (lf 3422871587) (lf 3422871587)) (node (lf 5570650179) (lf 8456454202) (lf 5570650179) (lf 5570650179)) (node (lf 9076870068535266164902) (lf 1130491477332590612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 7969714098252183502870) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 105557411708935) (lf 2483134469) (lf 2483134469)) (node (lf 10994520700901422022666) (lf 1035922479141044268) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6375989319) (lf 131955623329876) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1130522265135022122) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 864776897476165660) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 8855392017465150701620) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 116556689129556) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 7305577260705321746440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10470252690) (lf 819747498272145448) (lf 10470252690) (lf 10470252690)) (node (lf 94905178124558541550665754) (lf 100062672404534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714764496) (lf 137999716098084) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211569) (lf 5903624713299868942348) (lf 3211569) (lf 3211569))) (node (node (lf 88255274414891845003001860) (lf 1116985075021316136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512599404548) (lf 8456585274) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803303) (lf 1130494776001740822) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424615) (lf 7674755344256643710998) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 7822176177757792567324) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 7084369478396991160372) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1032282) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 1130514569895690302) (lf 991349) (lf 991349))) (node (node (lf 117110136283283) (lf 954848890023739420) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 8855446060660679245876) (lf 1499191) (lf 1499191)) (node (lf 136354006221012) (lf 1117010363788755030) (lf 136354006221012) (lf 136354006221012)) (node (lf 3514795) (lf 7969669054559328321544) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 8265006128515753967656) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823350956087) (lf 1008911876090232890) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134604255219358924836) (lf 1130496974085505032) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3309887) (lf 6272568601973985820684) (lf 3309887) (lf 3309887))) (node (node (lf 10846928731713944436742) (lf 7084369473998944649260) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14362927298) (lf 9150503900445091135552) (lf 14362927298) (lf 14362927298)) (node (lf 16175177933) (lf 1130507970409906202) (lf 16175177933) (lf 16175177933)) (node (lf 3441009) (lf 8560262115688654241824) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217805837) (lf 774704906270769180) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564843) (lf 1116991671687921716) (lf 1564843) (lf 1564843)) (node (lf 12544308436063486509076) (lf 16107044970) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798647) (lf 1130534361642156102) (lf 7986798647) (lf 7986798647))) (node (node (lf 117659959222418) (lf 85770363551772) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107989974220161174) (lf 12214288438) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 1035951066443448416) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 7453232278088559411208) (lf 3293455) (lf 3293455))) (node (node (lf 53328528793629) (lf 11275321384) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362575921) (lf 16643981370) (lf 4362575921) (lf 4362575921)) (node (lf 128108608643271) (lf 1130488178260787212) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 7305586274501646270484) (lf 3178833) (lf 3178833))) (node (node (lf 3288670247) (lf 1080958476085575724) (lf 3288670247) (lf 3288670247)) (node (lf 1671371) (lf 105561572720704) (lf 1671371) (lf 1671371)) (node (lf 13503584177088541540430) (lf 1130517866417356832) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3375485) (lf 8560081977201117233194) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 8781695128555888640080) (lf 1335429)) (node (lf 97318121808009) (lf 126455380754476) (lf 97318121808009) (lf 97318121808009)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587536) (lf 1130517866820010022) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473613) (lf 918820090991296540) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 7896125296833490157620) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881943) (lf 1008922871877861460) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007675) (lf 6124949611188743929864) (lf 1007675) (lf 1007675))) (node (node (lf 729121) (lf 7527082322370501181480) (lf 729121) (lf 729121)) (node (lf 532521) (lf 123157516910646) (lf 532521) (lf 532521)) (node (lf 53332689952801) (lf 126452293779558) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 7969885227341442498568) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 92367433187368) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 123153758814266) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1130500273425743892) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408225) (lf 6272631657866327261206) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 1080969471201902599) (lf 4630814725) (lf 4630814725)) (node (lf 11544125602) (lf 8486511174787770613804) (lf 11544125602) (lf 11544125602)) (node (lf 62128917192781) (lf 123159664394326) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056437) (lf 1130534359763107882) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 963869283015376948) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 1117010363385856086) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 8191020976244990836744) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 954855485616898088) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124077) (lf 1035927976967716918) (lf 4094124077) (lf 4094124077)) (node (lf 1859683) (lf 138001460928574) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 6493920523659648335884) (lf 3326257) (lf 3326257))) (node (node (lf 99517413531813) (lf 7527082324569524437036) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284410613892) (lf 116561118134336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880550) (lf 1130512368188047382) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359083) (lf 8781650060673777647638) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740061023700435124228) (lf 9150341751067296202780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 819754095341912116) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 131956428636256) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 1130531062570352702) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 963856090620674076) (lf 117110136283269) (lf 117110136283269)) (node (lf 7986405415) (lf 1080962874132430900) (lf 7986405415) (lf 7986405415)) (node (lf 52232909905947) (lf 7114358874) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227913) (lf 6493947543058389352456) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489035404) (lf 9150449844055423057960) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11732417495893935570974) (lf 1080969471201902650) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61029942616103) (lf 1130512367248523272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 7674521151578461880332) (lf 3178821) (lf 3178821))) (node (node (lf 10847144912192639614982) (lf 8855256905078282829868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200121538) (lf 954868681233039424) (lf 126458200121538) (lf 126458200121538)) (node (lf 1957999) (lf 1130517866014703642) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 8560081973902582349860) (lf 3359091) (lf 3359091)))) (node (node (node (lf 81000834017453136398098442) (lf 7896017197248293535772) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1958079) (lf 8265006135112823734324) (lf 1958079) (lf 1958079)) (node (lf 119311307415701) (lf 16107159664) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 1130531063375659082) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675913) (lf 6715389554328785485864) (lf 1543675913) (lf 1543675913)) (node (lf 4362526773) (lf 1035927976698921014) (lf 4362526773) (lf 4362526773)) (node (lf 53332690001951) (lf 9150621011627589025888) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 6494019600652427411464) (lf 3293463) (lf 3293463))) (node (node (lf 6509830161) (lf 954855486019764264) (lf 6509830161) (lf 6509830161)) (node (lf 106115624206496) (lf 1035940071326974010) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407277777063) (lf 1130493675819008012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 8559964871516177481748) (lf 3375445) (lf 3375445))) (node (node (lf 7046766631) (lf 7527136367765052981292) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 9150593972437638709312) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 1130534359092019232) (lf 1974385) (lf 1974385)) (node (lf 3473789) (lf 8560262124484747264048) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 8781587032269226901566) (lf 286725)) (node (lf 7046766629) (lf 8486367059599694495788) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 105561572802624) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138960) (lf 1130511269615927332) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112161729912964) (lf 8855247889082935050268) (lf 112161729912964) (lf 112161729912964)) (node (lf 62126769446957) (lf 112162266251316) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834291348) (lf 1117004865827799116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 1130534362313244752) (lf 2039929) (lf 2039929))) (node (node (lf 5972959255) (lf 7822194198753371848744) (lf 5972959255) (lf 5972959255)) (node (lf 532535) (lf 105565330604086) (lf 532535) (lf 532535)) (node (lf 69825364451359) (lf 1080990361923141732) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440925) (lf 7453277314084833198088) (lf 3440925) (lf 3440925))) (node (node (lf 15033704604) (lf 954855488435683368) (lf 15033704604) (lf 15033704604)) (node (lf 1597507) (lf 117653784674362) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 1130512367516958732) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 7453277320681902964756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106663500726404) (lf 98959939239947) (lf 106663500726404) (lf 106663500726404)) (node (lf 1044931881915957412) (lf 918828889097732140) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465227) (lf 13691240524) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 1130500274902138922) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 85769020981276) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 918833288486420532) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976533143) (lf 116556689080404) (lf 122609976533143) (lf 122609976533143)) (node (lf 1941725) (lf 7674476113383164837896) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 8486313014205142695976) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399019) (lf 136351656640566) (lf 34638710399019) (lf 34638710399019)) (node (lf 123710025179345) (lf 131949851967594) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244331) (lf 8191327221019652587528) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 8855473075661373751336) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8456536122) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 972858891627593748) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391845) (lf 7969786155846221561878) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 126452293746699) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 9150620983040286703660) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078771728) (lf 14362329174) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056419) (lf 1130517867491098672) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 10469851164) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 98962758123572) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509781) (lf 1117010363385938006) (lf 123709622509781) (lf 123709622509781)) (node (lf 3285391) (lf 6051207670890045292552) (lf 3285391) (lf 3285391))) (node (node (lf 10478020867438799962132) (lf 1116985074618155048) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094074925) (lf 100064014712886) (lf 4094074925) (lf 4094074925)) (node (lf 15504007331) (lf 1130480481410842632) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 7674512144379207122956) (lf 3359035) (lf 3359035))) (node (node (lf 810742502202319010) (lf 810742497637990444) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 56630687883331) (lf 126456722931776) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076801099) (lf 1130531059885998102) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244399) (lf 7969849211738563002400) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1376393) (lf 7822194192156302082076) (lf 1376393) (lf 1376393)) (node (lf 1062944631225090188) (lf 954862082686664756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 16107044964) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130525565414785092) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 85769021325340) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 9150620987438333214772) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 1117019159478976602) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 7969714090555602108424) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 11275026472) (lf 2080595991) (lf 2080595991)) (node (lf 12886466742) (lf 14362001466) (lf 12886466742) (lf 12886466742)) (node (lf 56631493189671) (lf 1130531058946473992) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 8560054939110678544396) (lf 3293511) (lf 3293511))) (node (node (lf 127005875298467) (lf 954857684640153644) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 8486466149786613104704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 1130493677161185312) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408249) (lf 7969786164642314584102) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 85765799510023) (lf 8781695118660283990078) (lf 286731)) (node (lf 7046766601) (lf 864785694911365164) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871693) (lf 1080969471202246720) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107185) (lf 1130534359360454692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 253969) (lf 7084369465202851627036) (lf 253969) (lf 253969)) (node (lf 11215908654132547092496) (lf 123157382692916) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232641372183) (lf 963886875201421396) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437736) (lf 1130534363252768862) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2214764553) (lf 774711501998358568) (lf 2214764553) (lf 2214764553)) (node (lf 991287) (lf 8855301946572114755638) (lf 991287) (lf 991287)) (node (lf 15034212566) (lf 136347495776356) (lf 15034212566) (lf 15034212566)) (node (lf 3277089) (lf 8781442887394336833544) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 8486466136592473571368) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 7114276922) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 1130534357749841932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 8781650059574266019860) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 864791188308672523) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 963864885371519020) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 14227898452) (lf 5302214727) (lf 5302214727)) (node (lf 1007715) (lf 1130512369530224682) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 105563585773596) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 954862083760619572) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1035944470984310868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975096895) (lf 5903624711100845686792) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85232590957989897477251082) (lf 810740300359565352) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 954863183674900534) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961569) (lf 137998776573974) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 8781695088973470040072) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 92367433318440) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 126452293746746) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282160193960349040680) (lf 1130488178931875862) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539301) (lf 7453367393773962166294) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221666949) (lf 756690503197851676) (lf 13221666949) (lf 13221666949)) (node (lf 11068316686594672508964) (lf 9150666019036560490540) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 15034097868) (lf 868442) (lf 15034097868) (lf 15034097868)) (node (lf 1859763) (lf 1130534360165761072) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 918820093004709916) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751380) (lf 98964502954036) (lf 134152566751380) (lf 134152566751380)) (node (lf 1117015867454570708) (lf 1117010363385987158) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3416479) (lf 7305586267904576503816) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397517) (lf 7822284270745919422504) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 918839882200645690) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604255219359170628) (lf 1130491476527284232) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3506491) (lf 8781316788803793485836) (lf 3506491) (lf 3506491))) (node (node (lf 810742502202318980) (lf 9150395803058917769260) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027736550504854511622) (lf 12885934144) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13355992209000575549514) (lf 1130494776270176282) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3342703) (lf 8560181050895361425440) (lf 3342703) (lf 3342703)))) (node (node (node (lf 614411) (lf 774704904928591900) (lf 614411) (lf 614411)) (node (lf 1564849) (lf 98962757861428) (lf 1564849) (lf 1564849)) (node (lf 12544308436063486623812) (lf 131956831289446) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800663) (lf 1130522267014070342) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 1035913684658733084) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 1080962875072053300) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 8456585306) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 6493992579054663139336) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 11275157544) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 15435874362) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798918) (lf 666609718919331852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293515) (lf 5903633724897170210836) (lf 3293515) (lf 3293515))) (node (node (lf 26940786663461) (lf 94564711350316) (lf 26940786663461) (lf 26940786663461)) (node (lf 13691871426) (lf 1035933474257322048) (lf 13691871426) (lf 13691871426)) (node (lf 13503584177088541573222) (lf 1130507970812559392) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3506553) (lf 8191327237512327004198) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 11274616843) (lf 8781695123058330501190) (lf 548899)) (node (lf 97318121824393) (lf 11543461932) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793800333) (lf 1080969472141819968) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856689) (lf 1130511269750145062) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961593097067841011718) (lf 819740902544556060) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11216124835161333628944) (lf 131953475846196) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 119311441748167) (lf 963886876946251860) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 5534653800828964536328) (lf 1040507) (lf 1040507))) (node (node (lf 729109) (lf 810740295796162600) (lf 729109) (lf 729109)) (node (lf 434217) (lf 116560447045686) (lf 434217) (lf 434217)) (node (lf 1827030) (lf 136347898544228) (lf 1827030) (lf 1827030)) (node (lf 3162407) (lf 7674728314962298044424) (lf 3162407) (lf 3162407))) (node (node (lf 6644097059) (lf 92366091010088) (lf 6644097059) (lf 6644097059)) (node (lf 6644392003) (lf 123152013983802) (lf 6644392003) (lf 6644392003)) (node (lf 9076870067985174806694) (lf 1130493676355878932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 8191075027137100775446) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 7114014727) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 94565114265644) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449731143) (lf 136353669906516) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 1130525563669954602) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 954862085505450036) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902398014) (lf 7453151213295266594824) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269906) (lf 9150404808059149271080) (lf 1269906) (lf 1269906)) (node (lf 94905178124558541550600218) (lf 100064014581814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976714764448) (lf 137999850315814) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244337) (lf 6051198665889813790732) (lf 3244337) (lf 3244337))) (node (node (lf 95119098552483) (lf 810742494819418156) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 1117024657037197370) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404841) (lf 1130496975025029142) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457383) (lf 7969930271034297679894) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 756690505345335324) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 100067638165556) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 15033204832) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 1130517868430622782) (lf 958565) (lf 958565))) (node (node (lf 99516339626117) (lf 8855392004271011168284) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309031) (lf 1008905281033994292) (lf 4228309031) (lf 4228309031)) (node (lf 136354476007638) (lf 123152416637018) (lf 136354476007638) (lf 136354476007638)) (node (lf 3383707) (lf 8191029983444245594120) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084564) (lf 864783494143279144) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 69823350956063) (lf 105559827677242) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 1130500272620437512) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935))) (node (node (lf 10847144904496058220550) (lf 100067101294636) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15436669122) (lf 954868680159297600) (lf 15436669122) (lf 15436669122)) (node (lf 16175177901) (lf 1130511268944838682) (lf 16175177901) (lf 16175177901)) (node (lf 3457393) (lf 6494001601647080685604) (lf 3457393) (lf 3457393)))) (node (node (node (lf 80999653353768227677749252) (lf 98966515908636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1958059) (lf 98964502691892) (lf 1958059) (lf 1958059)) (node (lf 119311307530389) (lf 16643981418) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 1130517869235929162) (lf 7986667575) (lf 7986667575))) (node (node (lf 14362787991) (lf 1080949680932519964) (lf 14362787991) (lf 14362787991)) (node (lf 1107986125593821334) (lf 918834384642457654) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690034775) (lf 1080987063388242016) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 7969741112153366380552) (lf 3326223) (lf 3326223))) (node (node (lf 4362346525) (lf 8265060171711282511912) (lf 4362346525) (lf 4362346525)) (node (lf 4362477601) (lf 1032250) (lf 4362477601) (lf 4362477601)) (node (lf 128108608643239) (lf 720652914045222924) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 7453160227091591118868) (lf 3211601) (lf 3211601))) (node (node (lf 26940786663433) (lf 1116987273641410604) (lf 26940786663433) (lf 26940786663433)) (node (lf 13691871426) (lf 1008911876358930496) (lf 13691871426) (lf 13691871426)) (node (lf 13503584176538450182222) (lf 1130522264463933472) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3391869) (lf 8781505956480817807402) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 8560289168072744091736) (lf 1597573)) (node (lf 128104984289445) (lf 11543593004) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707800064226900869260) (lf 13690945612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919587504) (lf 1130522264866586662) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957261) (lf 85767947239452) (lf 5435957261) (lf 5435957261)) (node (lf 12953460905) (lf 8265060178308352278580) (lf 12953460905) (lf 12953460905)) (node (lf 135804250415303) (lf 9150593983432754987092) (lf 135804250415303) (lf 135804250415303)) (node (lf 208915397509180) (lf 6272523563778688778248) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 729097) (lf 7822230227550390878248) (lf 729097) (lf 729097)) (node (lf 8120705065) (lf 12214632502) (lf 8120705065) (lf 8120705065)) (node (lf 53332287299617) (lf 9150666050922397696102) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 7674755336560062316552) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 1008898682622050344) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 126450683117626) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498665) (lf 1130507970007253012) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473761) (lf 6493992586751244533782) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9463472261) (lf 15033171979) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 94565114347564) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 14362116182) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056439) (lf 1130507971886301232) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8486466143189543338036) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1008923970986836054) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 8559955857719852957704) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477275) (lf 92365017006120) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124061) (lf 8855473083357955145782) (lf 4094124061) (lf 4094124061)) (node (lf 6913040483) (lf 138001997799494) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7010429357724455305228) (lf 3391797) (lf 3391797))) (node (node (lf 95119098552453) (lf 7822230229749414133804) (lf 95119098552453) (lf 95119098552453)) (node (lf 112163408068740) (lf 117660629778496) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117024664621465768) (lf 1130514567211335702) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391851) (lf 8781695096670051434518) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11275411588) (lf 756690507761254428) (lf 11275411588) (lf 11275411588)) (node (lf 130303739076749) (lf 9150404814656219037748) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 136354475212896) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 1130534361105285182) (lf 2007253) (lf 2007253))) (node (node (lf 810733704834072708) (lf 85769021243420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307680295) (lf 1116991671688265780) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 131948912345178) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 6125039683181291503624) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 864783495888109608) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719620923932702) (lf 1116998268757737530) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 65427989127207) (lf 1130514566271811592) (lf 65427989127207) (lf 65427989127207)) (node (lf 3195205) (lf 7969669056758351577100) (lf 3195205) (lf 3195205))) (node (node (lf 100616656707747) (lf 819749698637578284) (lf 100616656707747) (lf 100616656707747)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1130522264061280282) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391859) (lf 8781505953182282924068) (lf 3391859) (lf 3391859)))) (node (node (node (lf 95118293049477) (lf 8264952078723155656732) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176731369638) (lf 864790091213045812) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9003002018649834406084) (lf 16644030584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 1130534361910591562) (lf 16577781975) (lf 16577781975))) (node (node (lf 188437) (lf 774711498777133096) (lf 188437) (lf 188437)) (node (lf 3691421737) (lf 100062672142390) (lf 3691421737) (lf 3691421737)) (node (lf 69825498701903) (lf 1117015860944126048) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 7231889363602151653384) (lf 3162395) (lf 3162395))) (node (node (lf 6510092321) (lf 954855486690852904) (lf 6510092321) (lf 6510092321)) (node (lf 12953567408) (lf 963886874261880890) (lf 12953567408) (lf 12953567408)) (node (lf 135805324288199) (lf 1130494775330652172) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391829) (lf 8781325800401094754324) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241161) (lf 7822284272944942678060) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 1035933474257403968) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 1130494776941264932) (lf 62129856913489) (lf 62129856913489)) (node (lf 3506557) (lf 8781695110963702595632) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 8191327250706466537534) (lf 548869)) (node (lf 3288670217) (lf 864785693569187884) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323595) (lf 1035933474525855808) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792662138928) (lf 1130512369127571492) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112161730035853) (lf 9150395794262824747036) (lf 112161730035853) (lf 112161730035853)) (node (lf 62125695672337) (lf 116560312827956) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 9150621000632472748108) (lf 1761367) (lf 1761367)) (node (lf 8121032793) (lf 1130531064315183192) (lf 8121032793) (lf 8121032793))) (node (node (lf 188425) (lf 774711500924616744) (lf 188425) (lf 188425)) (node (lf 8120705079) (lf 7527136373262611120182) (lf 8120705079) (lf 8120705079)) (node (lf 105785658228184424664121374) (lf 1117019159478976612) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 7969786148149640167432) (lf 3490077) (lf 3490077))) (node (node (lf 123158188531868) (lf 963862685274521640) (lf 123158188531868) (lf 123158188531868)) (node (lf 4765294659) (lf 117656200593466) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1130514566540247052) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 8560081965106489327636) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 12080021515) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 954857685714108460) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465223) (lf 117661971955796) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 855777395541000234) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 1080949679992553500) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 7896161325630509187124) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 1035944469642133588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 137455329968348) (lf 7969624018563054534664) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 50031738740763) (lf 810740299017388072) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 12214845494) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025179297) (lf 136347898544234) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 8560262102494514708488) (lf 3260715) (lf 3260715))) (node (node (lf 55528894275619) (lf 9150620980841263448104) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 126450951569466) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227497) (lf 1130525562193559572) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424613) (lf 7969849206241004863510) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 131948912394247) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1035922480751755308) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078755344) (lf 15033172058) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056403) (lf 1130522265537675312) (lf 2056403) (lf 2056403))) (node (node (lf 3557007381) (lf 131951865233436) (lf 3557007381) (lf 3557007381)) (node (lf 93091568025196665124454420) (lf 1035926877187555380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043093) (lf 1035945569153761366) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293443) (lf 6272568599774962565128) (lf 3293443) (lf 3293443))) (node (node (lf 10478020865789331144716) (lf 92367432925224) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 1080963974583681078) (lf 4094074909) (lf 4094074909)) (node (lf 126459072495778) (lf 1130484879457419272) (lf 126459072495778) (lf 126459072495778)) (node (lf 3391803) (lf 7969660049559096819724) (lf 3391803) (lf 3391803))) (node (node (lf 774711505958748292) (lf 8486313016404165951532) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12027664488512300269574) (lf 12885770304) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076801067) (lf 1130534358420930582) (lf 61030076801067) (lf 61030076801067)) (node (lf 3260783) (lf 8191210140623480274976) (lf 3260783) (lf 3260783)))) (node (node (node (lf 106507) (lf 774704903854850076) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 963869282075623476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 16643981412) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 1130534361507938372) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691241495) (lf 1035913683316555804) (lf 3691241495) (lf 3691241495)) (node (lf 100617327796375) (lf 1035926878798266420) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 126452293746778) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 8191075019440519381000) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 123156577386536) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 737338) (lf 1581121) (lf 1581121)) (node (lf 65428391780423) (lf 1130534357481406472) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 8560081960708442816524) (lf 3342663) (lf 3342663))) (node (node (lf 15503646887) (lf 963864884029112364) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 963875880487796800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1130494776672829472) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424633) (lf 8560081975002093977638) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 864776894657298439) (lf 7969930296323065118788) (lf 548875)) (node (lf 97318121824421) (lf 112161729380396) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 1116998268758081600) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074449) (lf 1130496976098770982) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253963) (lf 100066027552796) (lf 253963) (lf 253963)) (node (lf 11216124835161333661736) (lf 12080414772) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 103367511432038939215151174) (lf 8486466160781729382484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437720) (lf 1071984262515638376) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 270357) (lf 8855211866882985787432) (lf 270357) (lf 270357)) (node (lf 4362510377) (lf 9150449851752004452406) (lf 4362510377) (lf 4362510377)) (node (lf 15034212566) (lf 8456585316) (lf 15034212566) (lf 15034212566)) (node (lf 3326241) (lf 8191210127429340741640) (lf 3326241) (lf 3326241))) (node (node (lf 2885984291) (lf 8855401018067335692328) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 131948912263226) (lf 5570617411) (lf 5570617411)) (node (lf 8781695141208057757862) (lf 1130485979774369812) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440987) (lf 7010483406417541988374) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 9150548925446248644652) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 1130514568553513002) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 864776896402423836) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 8486457135990288580660) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 1080980466318524500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 6272559592575707807752) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 7084369471799921393704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 963870382527004726) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890896033) (lf 137999045009434) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 5534689831825006821388) (lf 3522861) (lf 3522861))) (node (node (lf 55528894275589) (lf 9150666016837537234984) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 131948912394298) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004648) (lf 1130491477466808342) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359079) (lf 7674728322658879438870) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221798021) (lf 7084306414808068325404) (lf 13221798021) (lf 13221798021)) (node (lf 11068316686594672508940) (lf 1080958477025542188) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16107839692) (lf 16107044954) (lf 16107839692) (lf 16107839692)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 954848889621086236) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 1008905279289163828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866687700) (lf 117656200757334) (lf 123159866687700) (lf 123159866687700)) (node (lf 3449251) (lf 7453160220494521352200) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 7896071247040891846696) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244511) (lf 954868679756480570) (lf 35738356244511) (lf 35738356244511)) (node (lf 13134604255219359170596) (lf 1130493675550572552) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244351) (lf 5903633720499123699724) (lf 3244351) (lf 3244351))) (node (node (lf 1368103) (lf 810742499382820908) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8265060184905422045248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992209000575549482) (lf 1130496975293464602) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3375473) (lf 8560199065293870940192) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155085) (lf 8855211860285916020764) (lf 1155085) (lf 1155085)) (node (lf 1958065) (lf 98963160514612) (lf 1958065) (lf 1958065)) (node (lf 12544308436063486623764) (lf 136354877866086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800631) (lf 1130525565549002822) (lf 8523800631) (lf 8523800631))) (node (node (lf 12215050386) (lf 1080949679992946716) (lf 12215050386) (lf 12215050386)) (node (lf 855784546461073558) (lf 1116991672091082804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 131949851967578) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 6272640657369000624136) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 131952670539816) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 868410) (lf 4362592289) (lf 4362592289)) (node (lf 108203214782563847118798886) (lf 1130484879725854732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 6124994653782087483412) (lf 3342667) (lf 3342667))) (node (node (lf 2751782949) (lf 1035922479140782124) (lf 2751782949) (lf 2751782949)) (node (lf 13691871426) (lf 105560230543424) (lf 13691871426) (lf 13691871426)) (node (lf 13503521126143666995278) (lf 1130512368859136032) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3187075) (lf 8560262118987189125158) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561892663303) (lf 8191327257303536304202) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 123156845821996) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 1116998269160849472) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 1130512369261789222) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140957193) (lf 864776894657544220) (lf 1140957193) (lf 1140957193)) (node (lf 11879686313) (lf 136351522422836) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748119) (lf 1117009263874228308) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007723) (lf 5903588682303826657288) (lf 1007723) (lf 1007723))) (node (node (lf 270345) (lf 7084360464600666636328) (lf 270345) (lf 270345)) (node (lf 8120606761) (lf 117659958689846) (lf 8120606761) (lf 8120606761)) (node (lf 1843297) (lf 1080990361923174502) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 7969876220142187741192) (lf 3211559) (lf 3211559))) (node (node (lf 3422904355) (lf 1080956277062582312) (lf 3422904355) (lf 3422904355)) (node (lf 13356277955) (lf 1035951066443415610) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1130494775867523092) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 8560009908611962896406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 12885426187) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380184383498) (lf 1116987273641672748) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7449862223) (lf 14228111444) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 1130531061228175402) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 864776898818342940) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 963869282344288308) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 1080980467258097748) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544365527102) (lf 7674512142180183867400) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1286173) (lf 864783491727310888) (lf 1286173) (lf 1286173)) (node (lf 4362575931) (lf 1008906379203444790) (lf 4362575931) (lf 4362575931)) (node (lf 1013431976714698912) (lf 138000118751274) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260721) (lf 6124985642184786214924) (lf 3260721) (lf 3260721))) (node (node (lf 99517145063587) (lf 7084360466799689891884) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289221) (lf 131949851967546) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915945) (lf 1130500273559961622) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309929) (lf 8560262110191096102934) (lf 3309929) (lf 3309929)))) (node (node (node (lf 581639) (lf 8264898035527627112476) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 7896026217641687826484) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 126458870415456) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 1130522266477199422) (lf 958549) (lf 958549))) (node (node (lf 117108525670533) (lf 9150539909450900865052) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309015) (lf 1035926877187637300) (lf 4228309015) (lf 4228309015)) (node (lf 136354476007636) (lf 1117015860944044122) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178761) (lf 8781325793804024987656) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084556) (lf 864783494545932328) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 69823216705591) (lf 1035933474257109050) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273482279) (lf 1130507969201946632) (lf 57731273482279) (lf 57731273482279)) (node (lf 3408193) (lf 7231799293808627335180) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120682653817520134) (lf 8486322023603420708908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126458200121538) (lf 954868680830386240) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906480301) (lf 1130512368456482842) (lf 15906480301) (lf 15906480301)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 81000833945388945089052676) (lf 7527082315773431414812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564839) (lf 105565196386356) (lf 1564839) (lf 1564839)) (node (lf 117112149942421) (lf 1032298) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 1130522267282505802) (lf 16712130791) (lf 16712130791))) (node (node (lf 117659959222418) (lf 1116978477951549468) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107989974220062870) (lf 100061598400566) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701915) (lf 1117015860944076896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 8560036922513145774088) (lf 3227927) (lf 3227927))) (node (node (lf 6509830173) (lf 9150503887250951602216) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238779502624) (lf 112156226453562) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 135805726957799) (lf 720652914447876108) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 7674521155976508391444) (lf 3244369) (lf 3244369))) (node (node (lf 57727649128487) (lf 94566456180780) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663170) (lf 8486511185782886891584) (lf 1663170) (lf 1663170)) (node (lf 16175194343) (lf 1130525562998865952) (lf 16175194343) (lf 16175194343)) (node (lf 3416479) (lf 8781695107665167712298) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335443) (lf 94564040146951) (lf 8781650096957661364312) (lf 1335443)) (node (lf 128104447385737) (lf 131952938975276) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 13691076684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919390896) (lf 1130525563401519142) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731785) (lf 1008892084880883740) (lf 2214731785) (lf 2214731785)) (node (lf 16174686377) (lf 918833286741590068) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 116555346903124) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056429) (lf 6493884492663606050824) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 7896017203845363302440) (lf 1269787) (lf 1269787)) (node (lf 991297) (lf 126456051843126) (lf 991297) (lf 991297)) (node (lf 1585320401457315920) (lf 1080990362862747750) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 8560199052099731406856) (lf 3326247) (lf 3326247))) (node (node (lf 12013838499) (lf 8855446054063609479208) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 7114358842) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1130512368053829652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490145) (lf 6494001593950499291158) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 1035945568885194763) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1116987273641754668) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 14362165334) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 1130511270421233712) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 10469720092) (lf 12013723795) (lf 12013723795)) (node (lf 3557187621) (lf 8855401024664405458996) (lf 3557187621) (lf 3557187621)) (node (lf 6510288981) (lf 9150593984532266614870) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 8781316786604770230280) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 1035920280117526568) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575925) (lf 1035927978309894198) (lf 4362575925) (lf 4362575925)) (node (lf 7181475939) (lf 138002266234954) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 7231790286609372577804) (lf 3522869) (lf 3522869))) (node (node (lf 99517145063557) (lf 7896017206044386557996) (lf 99517145063557) (lf 99517145063557)) (node (lf 116561454579844) (lf 12885639232) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957033582760) (lf 1130517865746268182) (lf 131957033582760) (lf 131957033582760)) (node (lf 3441003) (lf 6125057710773940551712) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122436) (lf 6641602571436743295004) (lf 1122436) (lf 1122436)) (node (lf 792728653582860428) (lf 864790088797077556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 15033417824) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 1130512371275055172) (lf 2007221) (lf 2007221))) (node (node (lf 954848892909928580) (lf 1008892085149630492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 98964503035956) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 136347495727194) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 7010483398720960593928) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 112161460944936) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719620923899934) (lf 105561572507706) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 57731273252903) (lf 1130517864806744072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 6272586616372495335436) (lf 3162439) (lf 3162439))) (node (node (lf 12282306727) (lf 864785690750566444) (lf 12282306727) (lf 12282306727)) (node (lf 58829979623499) (lf 954868682575216704) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 1130525562596212762) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424627) (lf 6494019617145101828134) (lf 3424627) (lf 3424627)))) (node (node (node (lf 112711552966797) (lf 810733701544968220) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8855301945472603127860) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 954875277900152908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 1130522267685158992) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972877333) (lf 7084324435803647606824) (lf 5972877333) (lf 5972877333)) (node (lf 450613) (lf 1080963973643714614) (lf 450613) (lf 450613)) (node (lf 69825498701855) (lf 9150666047623862812768) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 7674611221371986198536) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820304) (lf 954855487093506088) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953567392) (lf 116554944118842) (lf 12953567392) (lf 12953567392)) (node (lf 128108608413863) (lf 1130496974353940492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 8560036929110215540756) (lf 3424597) (lf 3424597))) (node (node (lf 3288670245) (lf 864785692495446060) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 105560230625344) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 1130496975964553252) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539325) (lf 8781532989073698357310) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p34525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc71d86c504da393404782431b1a08fc70680470102053c6d580470222017c6b3440987f2419420584091ce6399c7428057084e0e1c8608e8d0a22145428b8487208943263f7875ea183109c02b8169012a1bac37786bb0d821dcc3b1843f09ea0f1a433c0950dfe1fc437646c584e638ec51b86c505d2388c0c8805505a637ec433806b021e046c08b8dab1d12359c01f80b501e2126c74690ab2182017404a81eb217f42fc37950af812a42bc38550c19bf6026404f90c88d8b1b146fd509f807a018251bc365146309b41c14a2b821a04046d58dc713cf02d407748218df21f2438d481f8fde1b5a362c1031b8d023e047827704da388c0f98e4c811f023c1398e3b00d618f431d8821103e28d44f482310d8a0d944ff82d304ee09b47118e4d03a61c6436086ef06ea37ec4f38a2b03120c7c84f8a3693cf207c24385151d1a42ac86580948d8b0d9c1398e3b1042207c047806b04da393439b86c51d0a37ec81d8e8d2156432c8594821811e09cc71d806b13ce2084518836704ee09b41b18e231c9a277439b86c51d0a37ec81d8e8d21820b646e34a3184e638ec4f3863d0c7628341368e4d219a0dd46fd90cf1462062418f909f14a1433e85a8de3090e145474684dd1cfa0fdc01080f0a19b09dc8508364a187200c3ed506b814a42ca4f3d06b06ce023c03589e71d1a09dc1368e231c9a015486149e780d641ac1b389e7011e4302865c09b014243266c690c79ace431601e805ea18342ac13b826d216a388c7268de300aa42cc26e87370136428c73e50b788120fca835c9e7011e28641a5836505a60ba413682731c4642d47268e3b00aa06440e98de300d61c5438b87190d761afc36087310e461bbc11a853f20d63a3485584dd012a39f4054809b21470fcc74284091b1941ae71180550c8a18f42798515094a39cc2ca906b06ea42dc6fd8095207602a4742506b80aa281439b828f0cd6157c83549e7811e371c4f38e8d218a09cc28a8e3b090e430405580af214543164f38e8d1b8e014c047836704da09cc7268e3b00d6430e36287371bf640ec74249e79b8e014c04790ab0a02279c03684dd1bc604d413980ab1c7643041b38131011e09b472686c5216637ec04d814d1b194306029836505a609dc0758e230df6064485fc1d321771b2438e4a2d866e1a724f3c50109e628646a186930c8e18f473e906504e612bc71d89e7145a14fc2e687bb0daa1fcc85d8de3217b04d401083f6a1770ca434e50b984ee0bd285bc69321560f8435b85cd138320143dec7f70f7926d638e80950d921bca0e6d03b1d19023e04790b71bc605946e38a1903d627040e680ef05d2388c0f781f91c1a359c025805c839b07ac324863b136a0b340e2c1c5003607324dac6490c7626d24e0c1eb02ca371c324863b0032007c05a81c7136b383416781ab1382049c4da50b790ce37ec09881350296006405e8dab1b8e023c0f580fb00c6359a433c15d02be42da048c19103a5023e048808f011a09dc13682732172388c7268e3b1d1a064428a851110ce0d9416981d30e2a1c5c35d86bf0e621c8c14682332176378c09a80bd016e371c6d5815f1bf603fc2938e88a17718f431d8165024e371c24d868f063e28da433c08f011a0d9c85d828d1bc61cc40ae86bb1bf61c840c08233024e048443350bb826204d40c080bd1bf6057c6e350b982da05a485bcdc71bc642d605e8134a1670a34858c0950e6242be3f786ea8e6f02a414687310d761bac04a8425084e42a2362c0a5051a1cc439b86bb0d8a1bac386809521563a34288851702fe04dc85781311bc542be09b8139027636ac6c690ad808a0202855c433085e42a673990651cf9429e31e863b0d191f5630386d18da21f52852c6630d6640ae8158688a14704d46f150a18c9218f417a509f89921a3a84ec65d098e1a3a369c6d30fd9426e32e86a6a11f0aa4847509982ee148284bc125028942563319078a1271a2432990918d9a1f9239ec7f70e79422632f9088a11f05c41c1508d8daa422e3f9869ca1130acc16650878cf641d2842c52121071e6c366c6cd0fea1a7283dd07b0a4142060cf8024a0fb196c23084c720f941fe33786b4a0fb036423f474190061d0283dc77d0fee1e6a83cc6950d6941de22b846ea0eb196c34747df8fbe18da382c7050eff1fa43bf50738cb616cc33b868ca0e3200c3c5506f830214e23c2c8030f0941b600f80210a8d1b3e074849088bf1a743f987f90daa1b3c3c587af0f4e13842a6854f0c560e2c01d856f031a115c22f83b1002e1d6c3f786b8a0d71a54358860520d3200440187cea0cf13a40c243ef873e0fba832c39f07ed418e32f82caa0c3037400f81c8a0bf0a4482ec7150afb1fbc39845738ae615f4328505b8caa154c82cc69d0f4e1fa43fc419f833e0684328505789d2107a221c4250885415681d903ea0a702d406f505189d2108a827c5d70d4d1a4632d8690a09b14a4228504b8b8616fc33b868ea093086c0305047843e0182822c3c7087e410e3af90418fde1dca297c52f0d4d40fe6ae84dd1ac512a625584a90cfa40f281cc399207140f61cb83d4a07714a42885039880a0fba81bc4f10d4d40d6270869d0f1640ce40187f2a0631f943d2c7f70f4940be2eb902d89d21a9a815c7e32053200c400502788c611940125025850a0932344c6530d11) (ReplayFast.packedGroup 6 0x10d4735903b1cdd432e85a86470c7a02a4050809b1b12351481d913300be061400c853121954386362812104ee18f43228595216a022c0f5808f224e4382521ca41148e177c5215127a22e42d481d91210486286a890c06b1afa35cc6c59127138d048613b9117011e022c0f5812104e6383c7168d53086a0284890912f1afd44ee04a807722731bac3f786e0a2434484090c27304ee445c31e86450b2a42d4047808b03d61a7c86f8e0f1b9e38b421a9133024223a430e821f04c237fc0c681d50e2a1aec39891371afe026c1258290a26f00f4040412183d61a7c2ff8e37043e09846ff818d03aa1c6436086ef226a048447385df11d904860908125012a0a1c5195135975a177c5d348e999c62ea409288e8a267017c898c6a1007a00fc0ac512f8052438c02d81d50dae005435d875f079144b621884351cd144ae3608127224544a63b380950d961bd2871c7150e3a1aec36486d70eca438a890c27704e6445c31e86450b2a42d4047808b03d6383c7168d53086a028489090b71c5e0e341e4875f0eca1aec36486d70e3a016c00281d4a24f1c640b491258d82448e3778094a2431a7c30f90dd21be373c7168e311aa610d43008ce31752049c88fc0950dd61bbc35d86c10dae1d8c871d0e300b544763f08762a2331c743cb8764a1c301ac88b863d0c8a165434f861f21c244644e387150e321aec36087310dde446c3008e6b1bb63a0421a81690129446e68b8ba9045e0a4288cc06b1c36373470f842b0c0205a468b8ba9012a08bc37987390521445e02a80571c2d438603590e10856180468b8ce3175208bc14887310d761bac38a8095138e049c6e650e19c3639ac4e384350e3a1b243b283cd149f121c28a49c783220752045c277011e271c52790e1218a022a88ac38d0791444e720910f8ad644261c683ce811738441398e25032242d46e8808b00aa07ac6aa809f014637ac722903b0446392402391090d7e1c5c0ea856b1c82419472185c9221b13746265109a20a1c8c3b490b71c86172426e823507d208f4883c3f9010943866db90e1218a271a850c6490c7a0bd41c18364949f271c13b8e11011e443c1398e25149e42848864a4f8322441402a81eb216a374452781d50aaa15ac7209065220e390c04a85c90dda1afc3b48e3f1c9213741f5838507a9293e85a8dd1220a015438c871d0d821b243778765012a44240b48deb1c9240ec5278e44a22315ac1e4510f80d643f2886cdb7220a01540f580950dde1b0438c82d900aa024487ec2731c49428688490db144b05346f549c7811e441413b8e1100aa07ac6c0827300ce38948508365138e289404a91091bd643f46db90db02da04c4724910b8302144287ec19100aa42d48838dd11c8205a42b58e4903aa40ec87e8e44a21305740af8dd1216a36da883d0b51ba205a47248e3f894a1452512c19100ce01540f586ed0dde1afc36087230e3202440ea855b0ad6392c72090651c86172411a82471c02087c6aa82d91b6e047407a849f1c8d271e85086c504e638946c082771c22023c04e80971c8a355488389c713af010402f49c79b02192431d82cb1c02091c5128e410ad6275c17f89c6944b3604350869f20ca40f47218e3f084217241ff8a24a20f1a8434f86450c7a16342ca85b520ca113c880c42121ff010c02f50a184ee023c87f8e451c2209cc712819103d6015416981d30e321b043778d8100ce4414324863d2142025404c8deb22020bd2882c431086a440e72190651c8144066c080672076392421b8095012e35541b190b50d42060c87d8158a143428485a8dd102d20574724903b1bd543fe70882731c4a06440f5805505a6074c38c86c10dde3604033809d0856025485090b51ba205a472490fd8e3a1b243b28a4f8856015428a8487094a39042b583cc9487290c52485e7149d43ee01f805e801301ac121809b001143e68328e6ea1ef375c8328dd8a08f010482342938526025287ac04100c143ce37190f18fe21cca4edcaff13b608bc5a050ef8fc21bda876c0a506ea42ca875c6f721d31f8437742938de60a4c39cc6c90e71439e1038d4aa1cb43946ef816d1b5943960b281691b85438e00383c8a1c3041c6aa4009851a42cc398800900a6015c35d8db51b761c8483282350b9236f286fc06900d6373a86ec0a90142357a86dcdd102ca36da86ccdcf02ca36d286bc0fd1b3543560a790aca1a71da41f350d181fa366282ec22f128e179c49f490b921a244c2f3890a94574174146408f811e09b4726408f9456023c34f827f04e60982865c4a701e1207e02a809521661bbc1b386c106ca1c6416981d28e6f207c38a41cd8e6e42cc74290ab039928ae86a82d32196023c12b8e4d21a2359c0288a2b1bf6094c71d823d04ee388c0fa80910e2a1aec869414d829a04c2869c20701421cc414683670306053c86950d5a196023c12b8e4d21a2359c050805104a638ec11e836506ce09dc711820703220a3439886bb0e2a074c16c8dc701de02d4869c1111b554346865804700bd433e1088060945709dc7118a2b21a2359a515c2771c4628ac865808f04ae39340fa82531c76064402a80a5047a433a868d0cb011e094c71d819100aa095c72680a502e2011c11e805d03d628dc867c37505a60a3482e81d2a19b1fbc38a50cb811e411613686c58d3e102e1398262811f)) (q (ReplayFast.packedGroup 6 0x7ac13b808f086217242b08dcd00aa156c2b58de11bae0a2c11e823f0486372c6b9821f008e352c050903d07aa02146ea838507f200bc1f3876f00b61b2c36f428ba16a064402a81eb046a1c8439186bb0d7e1cc438b809105a60d941b3828f051a178c0508a4b0516352a2b0c08f02e60484045827706963a0c85a90df0b92443470f8e3f1c2e159c2b08559222e388469a85c9086207ac34f8cdb09be44bc1208329225627c45d986bb04c206ec2f1873114de0cfc1474cdb8d3e336c0d2823f04c228d289ed133030944ae3758721046a08dc0c781271bfa025410f80a11aa13a0e04781730b9242d486f812101160d2c2b485630ab615ac74190cb047e090466d84df225644be349912120660cbc5d9512b9a7a38fc6a050338c6e1a7481987daa24f1bac3908095024e08e2890d1070d69446e3299095220f1a74819880099b71a7c67685e319d218742dc8ceb19b6194c2a7909521d340a43d150e19cd638fc74050d39b0a38fc6c55055a0aa3532865c55b0ac615a40c880550b9207ac34f8693046a1c8439186bb0d7e1cc438b809105a60d941b3828f0bc6292c6768bb304c206ec26f832f034a2bac68786592187153c31b90c30f453a0e090808f0ab6158c0b9819100aa172485a90df011607ac34f84dd19da2e342f1832919d218742dc8ceb19b6194c7418a35046a09840dd872315921afc180871703a53a0e349823f19ab41642a747f98ff21a720b9d0b521be0484047808b03d609dc7078dcf00aa15ac71690651c7e33547178e35086205a426e80950dd61bb437786bb0d7e1b0439886ff0ed21c640b98e8303a60b4c1b28367052a178c2ee8cec9d0708f42b58e2d20ca38bc2188011002a063409583e51bfe04dc0398d7f1a37011c040417380aa10c404a86ed0d7e1da437586bb0e62207c14880150bba0faa090d0b5011e022c0f582770242419471f817304e6383c71a8dcf1c5e10dc523c06d19aa015471f8e3502d2291c04a90b30dde0d9c36083650e320b4c0ec4cd58142026c6a990c51afd291e71f8e3509ba05a40368055216a08f451d80950142026c6a98d7f226644da51dc23d00da015437686ef0d7e1b0437f87690e320754008801502560f9409b83f900e6021c6bf428ba18a1b120b9c1211c7e42d4047808b03d609dc0b985f50b9228b46e6828b1c3d28b603580550322271c421c2350e2e21063f887228517023c13b81eb011604840b985f50b9210c4116806b0d3e191431e816909ba21046708a350b1a16dc2da8261037633ac6748ac905160c4c859428b85162fbc1808363166517d60358e3f20ca42d46ec8e191cf205a40c88437103e0a1e050809b1aba43146c3417380d638fc83290b503d608f411f824302e617ec3008285050e17d46ec8e191cf205a402a89c7086e26d236ad0e90e3117d60f584310b92210c2fa80550daa21022fac1eb08621724421806b224217d43608719138e386c6e68dfd09ba011c2288bef010223a60c083828beb1bbc3e280950bea05a427f81630a0a372c66a8dc917de011c0c08080908701ac6c58e0b1c3e3a040238055010a271c1fc84110e2e399435f838921a505ce71f90b503d605cc21885c90bde1f1436087191086387c423c055138d210e0f5869f108e18742da884311d23382423c84719d223a64e386d589ba37320b9c243047e08f40358e3f20ca361c70c8e091cf201544e38047086e1c5c38c86bf0d821bfc37787c50bde08bc83290b51bb2020471f81371cf210dc0b48095025202940568df121aa3682090c2770c8a18f42ca812102e631ac1178b6c846308fc11e806b222e07ac3009135050a0a1c1178c071a36338411885e5216e1b5404a81270a0a377c81d83828dab01ac88b86ed0dde1afc36087690e32271c70b8e191bfa0e341f38047220d08c603591171c3639ac6ed89c7086a44ac38c417382e604840358277222e18f43228595216a023c04581eb0d3e08c46e68191138e1c5438b86bb0d7e1cc439182350b92376485b861f1bb602a4300911a84631a7c090822d046209840b9806b04ee445c31e86450b2a023c04581eb0daa187c5168a3b11d218042ff91351c3639ac7418191138e10d410f871721ba1afc40f8723024e08d4521c5df19cd23a6474807f07e528ee0358e75225a386405486010322207c671812717511b5634f8121045a08c4130817300d609dc88b863d0c8a165485a808f011607ac1a590b7225a1b545168e190322271c38b86bf0e4608d41198a3b11d244cc4354a3b83d617fc2ef8e7b19ce087c0938d5d0142207a516c5c918d51b5634f822d04c207ac34985fb0c3a16e410f886b0b922e9c68d8ce11a0634642f784dd0caa1f0c84a86bb10021cc436a828f0fe628b2435ce191aba271c050905e846305cc090806b04ee18f43228595216a022c0f5808f0d3e28cc4f78a41148e290c11885c90bd6187c85b8e191bb2049c092881f10d60294050913320aa37c20b9c12100d609dc88b863d0c8a165485a808f011607ac350869f0d8a432c0ab90e1225e090c04d8a3313de2904521886b0462187c09291271b9a372451d8173103d44be0358d7d1ae635e44e380a502ba26d2893ca3313de2904521886b0b92112409283f31bb143862158437086a44b46c28e6b1cde0fcc12185110892290a865c08b011e432c870842b086e) (ReplayFast.packedGroup 6 0x244448790650ca6198c30f89090a7e241482a9143221642d417a88fb06020b3447c5055824e1dbc05080a520a9450e6e785c91bb1241648388fd0d4218ec32486930c8e411c03082cb007e010c47c848306720abc48284572065450613b912703e607fc1038dfd21ea354289fc1f31c3144be0f98dcca07f40fc6a5512b83e6387a282c1270a0a377a893c27f04f6002288bc00500b5443601f8062a21702dc09a50f3a1e6442c6b781391ae5442e0a0813b1b2143ce6c98dc9027e35e2875cd9501f236c2872cdf102be36f282ecde902ba057c6e790b51b69207e3f787208acf159c8798d7e8d8338bc8328e2c8d77015404a86ef0d821c6437586bb0e6206444e38091103e1554169905d06ca26b41b385e3052943761f98a3907f200a403b50d1832215ac0ed4cdb80aa02440ec856b1c591b263f087188d7f028404d8d448beb191431e8913121624342c685b30bbe243a2b3c24b048637fa143c7e10db508c62e48e18824310c421a8e1920ca385a045c053012a43ac075400984ee023c0f5808b0242159c1188e1920ca385c21a8db300a6336c324863d05ea42841b2836704e617d4707800900d635f404a90b70dd6386c35d86010e620a52118c2310242023c04581eb04ee1924322863d00aa0bd41b28273050e41941fb8595003a0e1435f8dbb1b6a10d42b589c70e3a1b243b283c8a19702a404a46bf86ce07ac16c86bf020e017c6a946bf80aa024438a86bb0e62432c054809b147215ac59f8afb0bbe08bc147428784ee048431e864905ea0d941b380550462159c047808b03d636f435f82d90322074c38a86bb0e620a1c865c28d052a08bc2ef8b029ce3200c3a24d178ab615ac73846cb8a620622118c12104ee192431e823105ea0d92118c12104621b2c1398db48d9708c42b3812104ee023c322863d0d7e41942ca86cb04e6383a365d0650c9218f417a8273219638b235fc2731c5d08c62b38121011607ac13b806b214208c46de8e1900a6064416c80910e2e1afc3918235047a090c6c390d5051703f46d0423184ee0484850863d0c920bd411683670ace023c045864520ca0fdc2ca8021026a1b2c1188db30516087c0838d50846318f432290650b2a192417a822d03d61a7c118861f087242dc81d90e51a2e432c51c8e6f086e0022865c56b1b8b0b6459d4d17845a36ec6b88435001108c60f58dc51b7615ac68b8a2d0462090c6b84dc58c7a192417a82d91a151b2e31e864905ea1a7c30e8d0b1b8a0b643654a39a0ca28e26e2ce191c4241942ff8e170ab2345a69ac18d03a92b263918a35a1e20a42365c69f0c8a18f430e858d1b8a17fc2ad8d168acf1b2c04784310242022c0f582770c9218f417a90a106ca0d9c1398d351b6a17242b380091ae205346d68ac9047a08fc6d88047010206042888dc309ba28d45994ac98b9201b40f590cb145928d6324863b029e0b3417f8ac88acf023c0908277214209cc69a8db50b9218f432482f506ca022c2b38131029a06043628d710a22090c6e18a4b0a0a28d22b3c08d011e048413b90a104e634d46da85c90d9610c4036808b03d61a7c6d690e52076187c2b38dbe9a6b09dc09090a104e618f432482f506ca1b2c045808f0d3e34d40b2816d05b2434486c90e50b9240ec30f8ddb0c022d02868c135026202dc0c0851101fa369a2b3c6010acd34d613b8121214209cc31e864905ea0d941b381710d960154047843107ba01b404581eb05b2041c69a90d11aa6172400480911666351438c814d0d82352c377905521ba0252868c2730c7a192417a836506ce10c40f5869f043e098486290fb21a2172400489d921e708fc6bd4d358d3e191431e861d0b1a342c2e48e370bfe156c59e4d0b968a2d042f18b3a8d97023c090808b04ee1a7c32486450c7a18ec6d982731c1e172417a828b020e354410f861d0b1a388434685ff1a2e348c2cd8d0a8beb05940b68dcd1c3e442c098428b9c1e1a7c324863b04c237f4165823f13920bfc4ec412184e604820b9ce190ad639a2090c121216a023c04581eb04ee1a7c86f8173051615842fa8e1920ca445c70b843519b61b2c2ee85e71a6a187c85b90391afa0fcc70a8243006a0fe41488e83a1e601e26c2c7f10dc534d66778bb7045e049c3b7d0b105211b2e13b808b19b6023c8328e170ab23884365876e99b702a404d8a379c3642dc6be476f811e09dc8328e17086a445c04581eb0d3e1dbc14887310d7644ac51a8ce90d8a42dc30f476f8d3e090c6be90b70c3e31ca365c6010bc6386c85b86c51afa090c52545f5811e09dc85a8121051615840b990df011607ac02a855b0d96419471f85f51cf639e411e823f048610dc0b48e091b0e087c6ae80a1012a1bbc360871901220b4c51b90d502223682365c08f0ad6064402a808b03d639a4365876f046a1c8439186bb0d7e1cc438b809105a60d941b3828f051a180404d8a399cd642dc6c2476f811e15ac04581eb0bd217742f38cdb216e1b146c28a3913ee026c3b74cdb811607ac34f861f1cd633bc5db80a90edf049c40f46cb811e15ac2ad8e71011607ac34f823f0486381c6c2821f216e187c73590dd085618042b385e7045e2eda2b3c19100aa33a45d79127024e1aec04a87310dde0a5436083670e320d9416980908ac337346ec856b20ca375a145c173216a437c09085550116))) (q (q (ReplayFast.packedGroup 6 0x68c08380fd146903fe162868f149605c40d18995135a1a4c09a8131003202dc0c0899d00ba13dc35a8521021203fc6a346b589ee1e6c3cf87f70f421e3440584e30c561ad2162c68f01ca068c4a089ad0c9218f41a5835705891f9e3f487e68d1f292c0d18941132a26b431d86490c7a1a3c49382cd0596012c42189d90f160d5c499876d05e602d402e80f11a9604746ee849b1bbe13dc4ce8181098a414a4ecc84303461a3c49386490c760b3406289d9016a0d8c077490b8de60252421c1a30d1e249c324863b059a03145258941135a255c1a8878b04da27641b2910b05d20b4c1398dd11b9a060c6e78843029e090c6b9478b9ba642d46dc468f8d1e36b409a8019016e363c088805f1a911a3e15e8a4b034626544d6863b0c7a1a4c85a831106322c2c4ab89ab0ef61a3c401890b0f1625fc06584571b22138c05a80e109ee06044ce4b0b8cb2068c4ca863b0c7a0c644d5868f0962242c4bf80cb20ed242e0d18995135a132c263899d0a1e242a525c1a31496372485a910b026a36bc6c9801900c203ec6a64a4b8206068c087811713b242d451acd91145b44346a549d99b5a442c6c749c98f121e84405477d8fee1df2162c2f31265068e0d182c5120a292c85a8b0b1b7227246f6815f00a638f435081350262008405b815b168638f4714806b014a0fdc72989d904f2384c51681910aaa08d42fc87230bf628d24ecce3d1c5201ac4ec8e5c968742d46dc815f00a6244c03f827507e63974729806d13b310c487649c996162d0c85a8db900a638f409a8131029a008405b81371b063674033809b006201d437187f10dda1ccc4e4827507ee0a4472e8e530c0210c472a8095207605b472c49c98c76192431e869f04c6281c17982cd13b20bec4e44b439c7a0d9c1c081350262053405b81371b063674033809b006201d437187f10e660a32585d0b516862c2c324863d05e52d0e324863d05e62d12525c9051ba6292c5a18b4586ce2b848938bb2968724146e98a4b058a2c2e1be87f48afb1c842be828c94972414324863d03be0bc2520c601175d28f64f88a4b06a2281a421c0551b9e437c0c8884301211fd65708b58858b068c48282970fea374c16286490c7a292c1a88357140e27641548a4905e2085c0f18de11482166451e4ae195c20d341ab8c1095c32d141a88b0a8feb42d416286490c7a0bcc3fa82a3149627641ab8ae102691fd6324863d05e60b145a182a51496276450383510fea36e25a1c6490c7a0bcc162863b16862c2c6068c1106ae36e416c8e13042e1a3472d8c0f0b4a2ffa5a1c6490c7a0bcc1628b4306a20d345a24b438c9218f4179863b1b721fd482a821d0d1a396c59c8b430b4a2d0282ac63b0c920b2c1888a5a8feb18ec324863d05b20bec1838e13041e085c16587f4858b0a5c4f841a3920a0b140d190552119449e1a98afca11b374c846829d16b142365d9863b0c9218f41a98afd05e2083c10b82cb0d1a29bc1898bb0a0ab192431e90b505e62bf431d8135016e0b3417f8a6e858b068c4829055047a244c85a8bb30c9218f41be82f316b22bf41a98e3d1c520dd412182c51bd941560d189051ba637441be836d16b1349634f84490c3d343e11c87250e461f843f887190e6602444e383530aaa2cde14a85fb0bf1068e48281a295d319b427c86b48347068c6e981350346374c85a8ae19b7202dc07e8d9c95b3394c2188e5c8feb1a3457442c5829a360a0d1c34b058a068c1ab834d18221fd46e7826906f91fd611e90b50fea244e11d890f803e04d23fac2d71b69068e162834b0c9218f43fa8351034642d41798b0b053a0df20d1c23d03451fd6162834b047a243c85a81a39b9e068c3f9c18b04751db685a863b0c9218f41798a5b0823442c16641a3847a1a7c6e7823b0036008c0ce81a304d209d41fb8dcb1b9a37446f18dd9049601540e9806d086235cc38e80850f2e0fe4379876d07ce0e246ea84111bb6187c0548601012a0d6469242c586961fcc48987f506a20b124edc02f00b50b16162823d0c76192431e89db06fa2c2c1788bff03c6084c603868d1bc2166c60749db8c76192431e820f043a0bc43468de116162d0c15489db0b4a2ce2162c23d0c76192431e8dcb047e091c6e88d7305962cdc17881e3042e1a346f082c515b22b842cd8ae8858b08f40d682c517fe364486a837e966f2c2c52d837f058a43546c847f5968a1fd41a586490c7a0bc41078dd106fa0db460849138fe60d5c1a68c110fea0d2c1be820f05aa37323fac6491b96418c57581ad1a1d1fce1a586490fe60d5c1a68c110fea418c17f8aea8feb18ec324863d06fa087434681351a4e02dc166831915d51fce85a834b0676243c1a887f3216a18ec324863d05e62c2c1be821d0d1a04d45a180b7059a0c6452d47f3a16a243c350863b0c9218f4349864705e60b2c52d8b33161619641bf8171026a04c405b8181166e13dc34e87f30fea200c3fb878b0f36138c2908457096211fc596490f8c9218f41798b44921b43541c1490b89ee377a484cdd3216a36e409a80b701f63672483c1011b71241613d826d001123ee15883570665204e08080fb1b2605346b7481186661d1684687449003200c40090948beb09cc13f863b0c92191431e869f224e09ec04782772282244c47e8907121a204c408890b0bea177c2f5858d0b2a) (ReplayFast.packedGroup 6 0x17e42aa8bff1c2e39040fa850297ff0144219912517fd39ee05080971b012ffe0288bfe8abb13740b4806900a2463471286c11c1e025c014843303ea46522abc27504f209bc02886931a7e38bc7218e19014206440fa85030bee183c73d91691cd240f4730802f00b61b5c3f787150e42271c0e982330aba155c16e8241206545a605084330abe45a2281c1910bf215540ea83950e32140c3f08bb70e4a1d3c119828506b9466613d84dd233245ec7298e5507e60fdc1fc83852181466613c826f09b613740b4913b00d201448cc91a520ca0fcc1fb83f9070a0e648d485550bf217ec8d68e1b1c8a39ac73181f5014210cc0179195a32a02528d6c16900d2014405184292357025437587ef0ee611028d4c16900d246a470d8e451cd607d40508433223d46a60b4806900a2028c21490c11c2e39040c891a783ea0e528d2c0510d2634fc73a8e431c32028c214819103ea02541ca86eb0dda1bbc2aa87ef0fe21f842fc87310e461c642fd82910472074c120854122ad2da65ba84f716d1468e0808df0a34309b4721519f9b0e098c8b0c24322c146761e3919b890e03c28ccc4dd04ea4664360513ba276466c13d8e58a3370cb413a8e34a277466c89d827b22f544ee8cd84dd024a049c03480510866467421c827b22c644ec729519d89ba466c350869f233a0fcc1fb83f9070a0e64211806f04f643048b1519d84f6394a85fd0bf0129466e196919b04ea45e28cdc32d09ba0494093806900a210cc8cc843904ea38bc8c6913b87e6025c01483f92275466626e919707e60fdc1fc8385218209d471850c180d2028c860519784ea38ba8cac6ef050e016a8c9c32d0b922dba8c8ce8d091a371a8c7cd8b216e3a028b1ce591caa360c26e9162a31b38d46bf8e3109ba42dc717518b9b8e3974057832d025d46267398def225a10ac09d8a38a30f36e46de916b07d5461637887c90f2a1bb43f887691c521b046f48e351c760f9435783f90a0e145c28d844d1c61452e357914aa2b738a46f48e351c761abc8ad51838dea02528b9c32d0d26172426e84df176608dc11c8d410d560d248b951819d1a1374854517f9b8e10c46de517d8d8210c471d517b9ca2396483284dd1ca545e636084dd1c691db686f9179172604bc057876ca2f341541968db51c6a1abc246850aa2ef0fe41f9517587f210fa245c48b206545ce0cc8197206545c607f9143a286378a1f5c5c907d545be09d8898a2db0d24819516b865a004c00a812f07c608e28b4c20b223f014488f5167a0ca39e2896d12d1ce610b473e51658dd602528b1d0b71ca545861b8832d13bd457e04a876f0dd61fbc39891491c5208fc701515da1be373c0c88394a1ef10bc21990f6a2b705dc28351599c9615e472050f9885e10cc72986a9a0ca39421c9d0f91cf10cbe71883d908a218642c643298b922e3467683eb06520cbc3548392a2af0b848aac2dd206526d62e48b8c872b26d40ea439387260e548195139886210d489c51538fee1f763ee86368dcf01d4373871ca28345048a8c34d06a62e4a8a7cb0917e60d5c5a8514d865a0d6a8a5c5c91cf145261b88294a28f0b5c7295145820237ea855c43721551b5636a81d8a2832cd41a88af6a27337c48328deea24f1f243a850e79c7a0b7c6db50af968a2d62394c6f304661e5c3945055a0aa378a128c19d04a1423624f8594a0ef126c0785055865a38ea641c2691c1d1d9e3aa8766982344e404a4c0d812a111482086ea93b338941968e3c84a3094411d499d93b22672596c2870dc928b666c83df19051046035823281ff1ad452580ff08222cb2487ca2d0129104685a86490c7a053482282f2838704d405b815a81ff070c6068a4b216a1ad407f86490c7a0bcc13682071c01070e52580ff03d618ec3248c11121e10440e14df5822604246c74c11803204d2606c20301fd099634f826704d209923a3c7f70e8d2cb65258813a16a1a84885813102b601bc4098d8f021a36ba525c0ff165a37448738a4b1b2203fc0f5910c965b09b45964bff8ec60f22596c6b50c9218f45964b438c9218f41784b3986362f1a374c7790eaa1ba2596c26b05e11b9e3cb86e6961715fc1ec4aeb84ae346a558c26d1ba1296e898806091a7234c55880c91105234e06380cb11a5292e07f81eb022201946a5492782e20dfa363c7970d8d1db66e186af1b8d1ad6525876d0d6a0d5c49380ff0c76192416682fd15d5292e525892714b6364485a81071b1d296e0888a4b9496249c6a58d47216a03f46a44a4b924e03fc0f586a10c761924323805d0082010c16784831672296c59681ab01963652499c019007a056c09949278d6a249c05b8133029624ca51ad0af02fd28b63e486f093b327646d781191a91276608481051a9926766e08df502023582499cb450fea0d2c1bf492781fe07ac4f38dad020e28b2421c7630f1b0e341e3476d8eda210c6d689e70f19210e885878d8c7619243c682cd14dd1e3657e82fd01fd1db657e82d70d691b4e36987828d6b1db435a80ff0c7619243c68a5b05960b34025910b04ee44bc6e68dd103f241246a5478d862a03fa3b6c6b501fe374c18a876c8d6b0c2407f468f900a0b163fb878c81ff18ec32481a301fe255c1628135016e1a3c49982fb059a249a347c68f01ca192431e82f30d1e0394324863d217103fe07f82c58d1e)) (q (ReplayFast.packedGroup 6 0x140c03d8e8d1cf210c41c88e5904e638d42e484db0a0b09dc70f44db8a0601ec74682731c6a01a408f826d1c9200240fa89ad0d7614144a043918a0601ec746843100d201440b380950dda1fc437f8723072209c471a85c9065a45cc11c801102510e46281807b1d1a10c4034816700a2025437687f10e46387c1c88e350b920cb40c88238872301ec70f85031d1a10c4034816700a2025437887c90ea2137c6a0869304d239240fa83910bf61804740844f07f2136c2b1836106ba2ecc17082dd06d615a62e290328ac710c404a86ed0fe21da42ef85e307ce00541ca44db80d2059c19583271a1e0652245c3570bc607621c8c0950dde1f8438c86eb0fde1cc46a08693052a1dbc1b5823d0476062c1ca81d30ad2158c8aa407b8a06398403d848b09b60e4404b80a304ee458a1c8c07b0a06398424584db0aba42ac0b4806900a2025437586ef0de61fbc3f087970dc21dcc3b187cb1c2a09dc71e917b072223b48b14391872218045ff85f09c2b09ac2454bff80a22ffc2ee8e1497ff01445ff4e15888a110427a83f9078e0e141fa4a378bba31da26dc16900d20cb413584db07ee0e14011826b045a419485580510d3e025451b86eb0dde1bc437986af0fde1f843e487970ee61d8c3a887cb1c2a0d841ae8e2b216e098c4fb8e5d0be6155c1428e409cbb1a7c1698bb30aaa17740f48bb70c3a16e41838bb89c570db47224e159766419485580510d3e10e430f8bb70bba18047208bff8aae0f341c284f5175b45d41fa4a37a156014404a86f10f921d4437787e10ec61bac3f787730dc241947398e4d146e0e448d04a37a14623b6121917711d9122e03d8e610a0628dc5d680a1012e028c8b1826d09152eb62818e6100f628dc2ae83f707320e1483290ab02d201a402880950dd61bbc3f787e10dae1d8c5d6826d1c562ffc2b58e111c2a00bc103805a975b140c2ae805122f644447094a3787ee0e141f983f90c7a41943228595045a42ac0b4806900a20d2c196827d1cba025404b80a31472428c3578bad0ad628da72ec63d0c8a16540b486f10f921d4472e86af06c22eb45d985dd176e46b414f894703a2385c70d85590c32388272ec6f10f921d4437787e10ec642ac0288e231ce644ec28083c69c5715747288e171c820024745439180a2140427b83c7087e0e141fc83f480f701ec1c8827104ee38a21c8c50300f61574855816900d20e44139826922f6384c71e856b014207d488f4b9b8bbe178c89a812511cd15760478e5c872301ec71491791cc209b41f983f707f20e14860855c80f7398428190ab02d201a4028869f07e60fdc1fc8023003a0e141cc807b04e209ac8bc8e2b1c4a430401780a1231a025403786eb04c61fbc37086d700f2016c2b381eb038d01ee73083f700460e44134823b00f6136e05080a3091739ec85b8e4480f708f4281863d1cc24194322859507ee0e6401083f309b642ac0b4806900a2191c04a86eb0de21fbc3e486d70ea223d4357848b087242dc03d8bb306c22eb416985dd176e11245cd84f5170e03bc257407b80d2014404a86eb0fde1b841f983f90d260494195832700f643746be8d2b1b0215ac0fa819489171a8434f84230c3e01fc245812517662eb42ee8bb691eb01447118e4d1cce07d44ed43919cc20fdc1c283f307f2140c8bc8e3b21820e4404b918c91db00a403c448b91ea23cc2ee88ec87231abc28190ab00d205a402880950dde1f843b1863d1cc24194322859509b61a4c8bc8d371c1e15ac5d6832b064e01442ab83cd0722122a730c4dd0a0642ac0b480691cfa398471791571ca609dc1368905224a44528abc4dd1cc238bc2818e7d215605a40348051065a1abc8ab826b1c86028404a86f10f921d448d0c36d06b9466628b8508a2af140c26e8e7d0d5e3984717832d1c320b541a586490c7a0bc458145c789ba38640c886af065a2ecc2e38d3f09b605a403486930dda1bc43f887c90e461d44119836106ba0d048ab4e618a06137473e90ab02d201a4028827304e209a47298e191c861abc05080950de21f243a88e6122770b541b04e618a0642ac034816900a213741348e430142025437587ef0dae09c470c81f51cfa09cc7298d3f09b61a4c1958327032a15540b9903d13b639820cac0950dde1f8438c839503b206541709032a24b02848d051159c32390c745c1f50d75343e2b4856320651c9616a8e188a0701a4028913b0a06343c832827507ee39bc71a83991cca00bc7458e81216e362c04b826f04f2392470f8243032207d4119805b050e1c92745c06900a2028c213826f04f209ec7248e1f1cb207d40b391949a1f140c89d806900a239e488a826f04f209ec13a8e491c3e396471a80a1032207d40b38e8b1cde44941f08d0f176544960288095072a1bac2aa87ef207a1b5c4ed8e649d1710b41ca85550abe17e43078e8aa22b140c73c84df1a8244ec03480510d263a04051842504de09e413d82751c92387c72c8e3503ea06440b38395012a155437686ef0bf21fc43f085fb0e461c643b78239012209042e5915696d3109402891148aaf01441e4450380d205a426e826f04f209ec8cc850322f6394c71e8e1307ee02848b4838517fe396c2aa860f0bf1140e8cc843904ea09e413784db09ba05a489d80690aae41941f990b707ee0e142ae8e7b0a0611245b4450380a2) (q (ReplayFast.packedGroup 6 0x37bc0ab813b10c1111e0fa8191005e014402d86d70db21b6c3f787f10fc21c54390875d0eee075411c82330766111c2a082410b32117a5cdc3f320ca0f7408f86a10c8a18f48548595085628e4735806f207611248c48157114e2e6c455438f824601ec0cc8193065a10d4213838f04f210261fb83990a220fcc196822d06961a7c1378409216e40ec2248263070234b45b889e1050a2d2a696c6a1023e055c6c0916f1bd510260288e1b1c8a398c0fa802f00b61b5c3f787151cc10e3e03d83f300d2047c350840921463a1481d8dfb02ae45ba091c07b0332144428b8515090e0fdc1cc838507e60fe4832819302ce01a402880950dd61bbc3f787e10dc21dcc3b18e1d1cbe00bc091819504d6390421f8a39048601e2091c19900f60fdc1cc90650a220fcc1fc83850a2a121c0c9806902ce014404a86eb0fde1dcc37787e10ec6387472f802f0dda1fc435e86e10a2e064400b8123087e43720ccc07b03321454221838f1cd238fc24c8d2d1b790e3e03d81930332110c1968431084a0f841c782791a550e3e28a834b0c9218f469f826f225a0e3c7118e3f05be0be457e4d3f869613cc324863d1a6638fc24c82f9168a2d641c0903b165a042473f4d33869639ac720903b1bde0e041b88b588887144421684271cea40ec2928df1023239da0ccc19302ce01ec0348051012a1bb43f886ff0e461da40cc8443032e39a471f8dbd0a2a1264696c1091ced110e0cc807b0a2a121c6958279032a110c11b8e691c7e36f2695c5151ce60e3c24c81091d11110e03d85110a2e1454243819300d2059c02880950dda1fc439186eb0fde1dcc19684f3032a064411c83df046e0e3c13783910bf217ec2218b2d08922d82596d0e11b7d0e460288555072a07d40fe9158871f39cc71f8dc6846f059c03483908333064c034816700a2025437787e10ec61bb43f887690e461bfc196807b09e61a4c59681971a7e145424383c70e461bfc0348013002a0e3c0948233069240d20cbc32d02ce01a434984df22d617241f38239046e2ecc1fc8011031e06640cb823d0d5604a409b834900e640cc6958d33008e0222596cd2d165a09e473e4d2d9a5a064c034816700a2025437787e10e322cb470c8e4303ea398616a80909c67145c2224d2d965a09bc73e4b2d832601a40b38051012a1bbc3f087630dda1fc439186ff00f645ac72e419382ce01ec034819307ba41941f983f707f2008c1cc8d2d1c5609c413a823b04d208f459690a91c2e390472f842b03ea00bc51c8e83223d2cb621a84271cce428c47a802f165a01e2715c3dd0696047c35086c1086a109c71d8e31216e40ec6bf815704de37a41c0813b1c4a0dc44564d2d8a2a121c1fb8399070a41940288d2d04e209d413480950dd61bbc3f787e10dae1d8c47a8e1d2256385a70ec051078d34b61fb838507ba014436091291cb9064e03d85032182064c896842b086238fc73a917f2076468a0c9c16700f601a402880950dde1f843b1819304e238bc730836b9c5a38fc6da8515093204247194193a18201a40b3807b222209a47158195032639a471f8e651b79064e03d816700d2065426f8192832b385c71f8db30a2a12640848e1c8327014404a86ef0fc21c6437587ef0e620d2c324863d0d2614548958e3f09320be472381f5228a08ec11e828d05220dac5a285dd072a07640c982df1a5a06528a2c6ef0fc21c6402880230316075489dc55507a9391e72381091b6d44ae37787e10e321bac3f7873100a239040fa911f047a08ec00f818b03a60b4c16f80ef1b75447e146829106e218046f7903b1cd538ae034816700a2025437787e10e321d8c1e18e2b1c3205cc72181f503aa076400a82d305be0f3c6de9115890e03d2715c06900a2025437787e10ec60e34715511180d2059c02880950dde1f843b18e2f1c1e44447168e3f1cca36d2888c051071a15ac527ca4f079d430603d85031cfa430489684251c7e3a146e3903b2289430671d82711c46059c0348051012a1bbc3f087631cc239cc71f8dc71ccb145405782df090e022a730c38d1cbb0144715ca4f078d343e1348e3a8a0709e428a85030a0a38fc24c82751c6604246da45058a0a2ffe21691968a07059c0348051012a1bbc3f087630a0614143c6c515090e059c0348e3f04ea383c1c88db48a0b09d471645038a2a121c028878d232d0e4605782df011501ee322863d0a0601ec746839120ca39bc6878e2b1c2a3964282812704da392413b80092256387c2ca856b127d14167468505086a01a4028819104da15ac5ff83949c2b38ac0348167065a3852715c0970146463a70ace8d20ca39bc21a8051012a1bac37787ef0fc21b843b187191c2a38ac7248e5d176e3a0485b88ed1b152ede34f84390c02187c5db85e7175d397602880950dde1f843b186ed0fe21c8c88f83c903d6080400a83871c1608cc732819b009e08f40e34e2ba0ca3a34737843500a2025437787e10ec61c641358e159d1a39bc21a80511c3e06442b581db079a0b4c16f848701ea370a687c50300f63a341c890651cde10d40348e3504e2387c2b58e1504e639640b38d0e9c2b01ec71a80a104d23922687c2711c3e41947378269223e2ffe0fa8e488723140c03d8e8d1cf20e440508e4904da396413491931c6926b670f8e8d0c8a18f473785638b2a136e2b58ba68723) (ReplayFast.packedGroup 6 0x6445c9812d025e08cc5c586ad016602c41a4856520651aee0c88b8d172604b409782330b961ab405980b122d903de60686bb1c2603dc03d85150a2209bc24385170aba1b6c322863d07861db42b585950ebe339c67087ef0bbe2eda69fc7611a671fc43b446bb8d763036213842b084a09bc85446bb82ce03dc03d806900a21454243826f012a1bb437787f10fc21bfc39187690ec61db435d8d2b032a419471f8237230e09a488846bb8a2a121c137806902ce014404a86ef0fc21d8c3b686ed0fe21da439186ff0dd61fbc3b986d70a22145c70b8e73087e0fe435d83f31cd11aee03d80690d760fac69f476d80a20fb207bc43900f601a402880f71c661db472c8e131ca205a48328e5304de157404a86eb0dda1fbc3f886d70dfe1da46068d329c6710a421283928edb01ec137876d1907387c71186af17260cb4641476d80d2059c02880950dda1fc437f86eb0fde1b5c0b3807b00d2014470e832d025e000c3b64e1d80f6343c49f89a89c0f39bc73986af17260cb469fc2691c5934f602880950dd61fbc36b805b000a0e52699c3eb024530368328e5300f601a402886a10d3e0e1400380130712016c0958e4f03e204dc701804f15d6107c1de49a984d238d249fc6af18a5142e357850a8edb07e402d46bb82ce01a4028800722d6016c71681f104a2381a07bc07b00d20144322863d0786109c137859501ee3964709855d02d215ac04a8ce719c21bac37785df0fde1f843b98763088a13e41f640f784de109c03d8069023e0144324863d02ce025437686ef0de21fc43f087c90dfe1d8c3ca83ed090e1aec1fb802104d203dc3b646bb8dde1f843b186ed0fe21da431e83c30c8a1654213807b00d21aec2ab893f02e615ac1f58c82927f01ec687875d865a2d9a35dc38d078a39e473e86af19cd0fb61e183c7079a0e141c683f702e639f2091c2691c5103de17880f680f701ec09183ed013e0284051856304da111a1f6cc0d13520fb403d851109e624fc3ae8d330d7640ec2928d2d1c7e428235dc5db001201a470d8e451cd62cb40fa906502ca39d421886bb04e638c2699c26d0eb934b66f781191cd924fe091893f0ab926a64d48c0d84ee1d724d4c43907da01ec28885170a2a121c091869f127e1574215875d04da187c00487211c7e26a43008c0d02ca049c6d981f512853036300842b00d201446064bb78ee611124d4c069023e384486d8db7015e0b64045472188721a7c30f86450c7a385c720859503ea1804390493f84f61d761f6807b0a2a048c36dce511c7e12646dc81091cad0fb603d851102460fb436d82770dea04642b146db87da1d741e1812300f601a402886450c7a1b6c2ae8595086a21843b187e10dde02540ae8127088e158c00489a92076379c2b581f5127d26a631e83c30c8a165434f8e1b0c3e15ac0c946db8eba0fb436d842d00f6048c08f86a10d3e09ec13a8e551c7a394c71490b72076360c13181571bda04ec12188628deb39542928e568db70fb43ae807b0a2a121c03480510db6025437586ef0fde1f8436b8763078e0e14003838d07ee016c72181f51c311b6e091807b02ba09ec2b1ce55207637b21f6c75d00f6144428b8515090e048c0348051084e0fb413c855d04ee38f430084450eee1de43f087550ec61bd41e68095024e2eda1f6c4270eba01ec28885170a2a121c091806900a22ea42ae8563024e025436d83ec8ac718f41e186450b2a158c4d44ba9884e014413d82751c52384c71e819103ea2e6c1e38385071a0fdc7294b9b8ebe1d943f787970ee61c7422281d50bf615542fc475d84d61d721ddc4c5077526962aa89a48ebb048c03d806900a209bc2ae84350eba21843b187e10dde02540ae8b9b04da37b25cdd03b04da3952430c43507861454243805110c20e141c683f702e60f32430c4351cb91d76091826f0aba1d742b5826d1c251d76028807b0a2a121c288851702460f0c137855d0eba0fb421a863d0c8a16540348861135310d489a89a5879a410c22243ed886a0f0c37586ef0fde1f843b98763087e0f1c1e683f9070a0fb40b9475d82460f0c137855d086a18f4322859500f6144428b8515090e01a4028838d078e1d7c3b187ef0fc21dcc3778445087e0f7c3ae8861824e02523aec5fb1766178c0c94721934a26a42f389b08db71bbc3f087630dd61fbc3b98051071a2da41e3856b090e384428786011c65158e2b58bb71c21064e89a8ba8824701ec324863d0696048c04f80a1012e028c223838f065a064c1358a390ac640ec6f88def1bce38fc13782f91b5e37ec36cc2df0b922bf22b1c34b09e6192431e8e7521c22cb470d82f905be09bc57e85c91d09064e03d8123013e025c05185630142111c1c7832d0c8a18f41e1826b04de064c8518595216e386c2b58b6c8ac7362481d8d7883270f0c322863d04de16540c9903b1be237ec6f385c909b5064e73a8e850b92064a223cdeb207639121c7c199207609a46f4419984d238c20cbc6ff0e461da40cb41938786191431e85631c35048e03d869f032608b4196819907ba4194091838f088e09ac720845f147209e4699806f048642a42f5826313ed117e21582792151111e03d83f70732419472f8d3d0a22145c1c283f307f20f7411684f300d2047c35086930d3e385c5cd85db04de39042238a391cd601bc121903b04c6))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc85b826288bf09ec058c02901ee391403480511c7a059c22f80950de21bcc3e487970f2a1f2c0588e411c7a39340b3807b17523924285c50b0d5e121c283851708a217ec2f9855507b102c607b8e3d02ce01a4028845f012a1bbc3f0876300f61aec13880b08d7739344308e0688bf09e407b8e3d02ce34e403d806900a21a4c70880950dda1fc437f872308be39048818275175238944ec86bb1c91117e07b8e3d02ce09d4058cd3b1c4900a603d86490c7a00a4213842b084a38cc854845f04f61c848328e3f1ca6386405885028e4310ac2138425215238cc03d8e511cd209d43ae8e2a81630be46de832d05be2bda014c43901ee01ec34f80b10c3e00a40478009120e1db407b80b1005209dc04780090e4243f48328e4300f60dae2e48c4c805310e407b869f0162187c3b6807b148600a41388c830f6218046968b8f0d5a0cb41b547b1816200a4138806900a201ec3b6843901ee1a7c30f8a431906059c04a86ed0fe21c8c37f86eb0fde1b5c08f8c0c8053290c21c80f70d3e02c430f876d00f62edc014816702ca1ec419740298162290c21c80f70d3e187c3b6807b00d20144014855d1c26320c3008e5d03ea15543b783950fe708f43f94029816201a402880950dd61fbc3988a43087203dc34f861f0eda01ec01486011a5a33bc5c78351052a07d40ca8e1e805302c40348051012a1bac3f786d70eda290c8548e2303ea000e02d806900a2025437687f10ed21bfc03d8027000e000c002802907ca04ac6a18d8d07f204dc11e8088990715747288e290c0241946414c0d9c7641546064d4380d2014404a86ef0fc21c6403d81f5216645440e94d2d8c021abc6774bb78c8a18f473985951cb9290e07b80b10eda38f47208e4d1752290c7244ba98a2a129424c8e46948701ec49f40b184f609e43b680b102ce05941978e510f6338fc6dc40b18eda10e405880f700f601a402887b11ca2384c832827503ea394c714809503221bb41c887f10bf21bfc3b485fb0ede08f4121823f1b06380c023808501020fe409b83e9045e04b23d8c7b10fbb0cb46a147b188721db469680b18bb603dc03d806900a21a4c34f8e3d1c8234e40b3906504ea390c13c8e2513b238440c88b8d17260e4404a85cb0bf22e2c37686230cd61fc42cb856d0dfe1ec409787f7016602c43ee476d887203dc03d86450c7a1a7c1e18ba90c3e1db413b808f0b2a39744cb8e110ad626965218ce08edb10e407b869f1752187c03d80510eda09c45db8e1502ce0cbc2ae85150a22180472e84870a2e269270acba90eda09c403d80f708721a7c30f8bb700d2014404a86eb0dda1fbc3f887730ed238542ae8e290c020fb422091771ca538565d4876d04e201a402880950dda1fc439186ff0dd61fbc3b986d700f603dc21c869f0c3e2edc70a832d1819385671d860119de111435785170a2238d23b6c43901ee1a7c5d4861f078601ec03480510c8a18f42ca876d012a059c2ae8e5d1c791db61e1863d0c8a165421c869f0c3e1bac37787ef0fc21b5c3b187190eda121c28a8e071c2a397630089969c2b121c0288e23232207d402d800503a60b4c07a4e07878618f432285951c7a38447268e490d5e15ac6734ba984f603dc13c8d0f02ce0cbc28a8511090e145c5d44d0f80d2014468780950dd61bbc3f787e10dae1d8c38c8d3b1a860cb470981f50122016c1698007078e121c07480f51b71350e03d8b669a7701a402880f7012a1bbc3f087630dda1fc437f822d00f6276409780ab002602bc1e3919b1b6d343e6878d2d84ea34ae0348051012a1bbc3f087190dda1fc437f86eb0fde1cc436b807b1c1e38a40fa8d3d00b6155400180050bf204bc0e985fb069a0a52687c0f704ea3892641ce530b9233a2606c07b00d201440978b8f0006004402d828304652ede4ec8e4d171a2e4c2ef8b8e936b39242468db6932f33bc67485e719c5241e3008207132d03de13580f68dab0cb43578b928d5b39bc71a8e8d20ca0cb44da8e788d5301ec0348e8d1c6a385473c83ed871a0faa197c16702d2396207bc26d01ed0ca636a809481ef01ec19780f704de2b6414d86a881ef03dc197807b065239642b1826f0536394471f890686530cbc69d807b00d20144349816904de157404a86ed0fe21da414d8e5120ca394c13483291c510a6e2ae8e130c8a18f41e1856b0b2a33845c58ce70bbe09a46718e29053608bc519432f81ee01ec324863d065e0fb413786ad1352419471f82f922fe34ac09082df166a17ac59949a980f6047c350912d1cd642dc81d8157231222fa356c07b023e10d4134905516cd0fb613790ab1d1a10d421891671c0d0cbe0b3806900a20cbc13780950dde1f843b183ed10c2065419780f702ce01a4028826f012a1bbc3f0876307da21842888515090e13cc02c8237165a40ec2928d2d1c7e26721f6c515090e01441f68d2a865f01ec1378c8302ce01a402880f704de025437887c90f2a01ec35683c320ca2edc197832d171a452c5c9432f9352059c137807b0c8a18f4357850b0a0e121c28b8269065d2ede0b3806900a2025437687f10ed21c8c37f807b1a1e42a4196819122d60f94096823307f201cc09b823d010e3632356c07b0c8a18f42ca8e070d5a15ac5c58ce7065a1b6e35789a88d5b1bb43f887230dfe059c03d80690d263a346a18d0f065a) (ReplayFast.packedGroup 6 0x360c85b836b1ca508c6709855d0c8a18f42ca8e510ad633820ccc7dd024701ec00180a1014600a404f8123088e38f4726893f1c91048e0918003013e028c1c780291c39065614e82f108bd03de322863d078615ac2ca86db19cd02c6322863d1c8a39547428199065a2e345c985c90bce39d45c5906504d61652014c26f0006028403d8e3d081209e45a1400380f603dc00180290162023c13b8009025a10d4090827322fa07d411840b184f600a600180f700f602c41f690ab025a0654014832d171a2e4c2f58e8d20760e046fd837116a100a600183ed215600a456c855d1cb2419421a89a887db09e4281800300b20fb428590f91cb2394428a903b094a12644ce450b80f603dc221cb4308130df422f43ed8a060fb40588003005201ec08f86a1085a10cc2048e591ca6158c81d90b702ae360c09d88be8813000c219842d005203dc03d832d0a161024221450b845a1a7c73c90b704c6362c12189e88a0702c4001802900f6192431e8e5504f20cb470d85031cd6419473a842f165a438416f82f915ed140e0018279005210b42198e7508123a021f6c27901ee38f40148e450162000c03d86490c7a0fb47209103085e392481d8e3f07020be422fd141229d0fb6001802901ee10b42198e4308123922058c003005203dc03d86490c7a02c4855812d032a09f421a843122fa09c41c9903b13520e0489c90651c7e0be472983eb86e2453a13ec6490c7a157471d8e8d04e240ec1c08dfb06e20bc48a74195800642ac0148e851d0210d421889a920ca39d2096d1051c9902c600182751c5202c436083dd085e140c71a40b188662ffc7158e34800703dc03d80b1000604b4047827700120654103823180a20164322863d127a266c4ca85e7045e17242ef899310d641942ca419581ee000c09682770012023c058807b00d2047c02886450c7a09cc70781f5133626542f385df132616541e186c1148e436404a8a3b0edd04b613d8003816200a403d806900a21d740018271012a1bb43f886ff0e461da40ca823107da04b42ae8e5120ca394c2e483eb07d2004c00a83f9025608d409b823d0486021c6c1412d8eba01a41968b8d025e04b400880ad015e04dc119823d048608fc51c827d230e1b542e486ad1c7e39a21f6c231032a00a43ae806900a202c404a86ed0fe21da437587ef0dc201ec22f8e550aba0fb472990b711da360a22fc231032a00a43ae806900a202c40018271012a1bbc3f087630dda1fc43b487230dfe01ec1968b8d172604bc0968013002202b409b8233047a090c11f827d0daa179c52786a884fb36ac6c68e0d00960202118c19500521d740348051016203dc0018271012a1bac3f7873100f638ec714837d06da081c5f78bf30bbe0a520cac279000700a43ae80b100f601a402886bb012a1bac37686ef0fde1fc43f087310dfe1c8c3b4871908be000c0ca8e511c26157483281f51ca6271c1f58555071240f4727419580f600a43ae8069065a2e3409780110466090c51c81950462388a0cac0290eba01a403d832d025e02ac5c9805103ea02444e382d3134a03bc8c5400388be00a43ae806900a2025437587ef0dae02c403d80031caa39447098e2920ca07d472989db012a1bb43f887690aaa0e540c5801504760f9411e83f90ede17ec227400388be00a43ae806900a21aec04a86f30f2e1f2c37887c90f2a01ec0018e231c2e065470d850b1c3d000e22f80290eba01a402886bb012a1bac3f78731016203dc03d81f504fa23d42aa80030eda269467685dd0ede08f41ea8a33804608ea4d2c5e70bc62e341a882948edb07d437587ef0e62192431e912b1cde1abc67685dd0ed9000e05881f500d2014404a86eb0fde1b5c00190a884fb1aec07b827c91eb025437587ef0e620ca41ca82d30316450411d823d0519117e014875d00d2014435d80950dde1f8438c86ed0fe21c8c37f86eb0fde1b5c05883c308be23d41968e130aba07d42b589c691eb18f4322859501ee01ec0348b8d172604bc0968b8b002202b409b85e7046636ac47a823d04860134430c0811b19117e31e86bb0c8a0f0c2ca80290eba02c403d806900a2117c7098e290aba07d42b58ce1072a339c0c585df0e4308ec11e876e88bf01ec01486bb0eba01a402880950dde1f843b1845f1c46218449f8e1e88bf01ec01486bb0c7a19141e185950eba01a402880950dde1f8438c86eb0fde1cc405881f51466117c2fd876f052a08f48a0823b05a6062c0e9445f8c7a19141e1859500f61c8403d80f7005226940348051012a1bb43f887690dd61fbc36b88f5207239f41c6845e94670f0c71d8cdb0ad62e2c1ab8ce6934b18f432283c30b2a1a7c70d861f1d0a1c862b589a519c51aee014875d016203dc03480511a1e1aec04a86eb0fde1b5c3908e511c2607d40c8839113b740f44ed8e4e8e4301a402880950dda1fc439186ff016203dc03d832d172604bc0968011026e08cc11e8243047e1c84483c051012a1bbc3f087190dd61fbc39881f501220e441a98b368f6309d4714476d852a0bc48a0475d82ce05742b1832e8e4335f468d8dfc8d7702c413a8e2902ce34aa22fc3e507f2113a058c02901ee01ec72280b108be393413b80091c221aec88182731c4a17240fc89948d7709dc7088e4d0c8a18f434f83c30ad616546708b8b21fa08b42e4822f1c86)) (q (ReplayFast.packedGroup 6 0x841c2919c8163043483281f10006014408c808d012600a428a83f711da121c1c28399216a37546e88dd71b9a00bc0fa80b100b50466086906500060fb40f8810d217a044c1ee800300a2378c6e88dcd0ac210d405081f51a7a438c00681d482274194001805104ea0fdc0108399026a37546e88dd71b9a437c6e7802f014207d402d86d70fde1bac38a8095138e109c2aa855f1bb617e43078de0821b046408682710eda04d405b90b506d6046408682710eda04d405b90b5000603fc1388122821b094408c81f10006043485a8135016e044c0b58029072236ea089c1f1023209440868135016e42d41b5811903e2094408690b50c9218f417c800301fe044c1168253025a10bc21883e1084a09f47424253922604d405b8845216a1bcc2e5881300da014404a86ef0fc21c6437587ef0e621b8411e800301fe07d414890b30bba45041ca81d907be00140c682df00f236c41298d70822704d405b90b505c21bca086c0031bc61db46e88dd91bae37340368431021a05ac0148e3f1b5904360fa80a1000603fc02880950dd61bbc3f787e10dae1cc438c810d1b5a0b7c19481d30bba062c390410d83ea028400183b3003e02d411d8d91047a0a44146810d022618041b38dc91bba1b2c6ed43b380a203bc169911703a5094608c825104e20ecc3b64123871e048c2e486da871f1d746e342dd9c8638942e48e4c84a30f0c08c81f105ba42d447681f102320b7431e90b50786191c12885150ed21442128c11903e20b7485a8135016e204c08c81f105ba42d422c81350156192431e82f9108a0f0c8968251071e244c11e840888b3191c31e83c3095e19142ca806d1cfa36f473c8173091a20fa204c1f5078618f4322859500a21aec859876f0ad644d41a68328871f390c8738db7136a01b4045425185ba42d442283c3225a014422c856304a2390c035819102e6469a16ec3c30c7a19142ca912d00061a7c6f18dd11bb237342b582dd02c200a46e4903b0c3e376c0c9860106b2347a16ec56b00da000c6e881f50142014416a8328823309e408c81f100060b7485a8135016e0e3c0b5802911da0e4628a84991bea37021c7c1f102320b7485a8135016e204c0f8811905ba42d409a80b700420e441ea838e8723136428a848703e2046416e90b5108a04d405b8275015601442aa867303ea142c4e3806b03221c741c887970df610246de82df01d51026324863d05f207c400180ff084a0f84204845f20760e02339c1f10b9736dc07d8d9a89b307c408c82dd216a04d405b881303e2046416e90b5108a04d405b82750042142c1c783d506d606440358391085e1ab216ec0031bb2375c6e682dd0a2a129424c8dad0212377216ec00304ea373c0c880ff0b9601b46e881f5014234bc02886930052377c87b8395012a0e4448386ef0bf21f842fd87190ede0244120822f0ce60b745c984d92065046613c83c3023242d447681f1108a04d405b827508b20daa476c0030c7a191c0b58161005236bc28a85110a4e12b2422c09f0142289473d4459871a10b40368135016e42d402880950dda1bbc3f887e10d7a1c640cc8459102736cc07d8d9688b304d405b80ab216a01440c880170056366c6c781f505be024208cc0031bb209e41c6842d03e2000c6e880a10c9218f46e681f504ea373c0c884590a2a144408c8ddd0936149c6d682f90702372416f83711609046628885170a2a121c0018051078e2e6c6ed903b0232372222cc0031b9a07d413a8dcf032210b403680a101fe01440148ddf012a45a41ca86eb0dde37842aa87ef0fc217e439887730e3217ec3078291052a074c6ed822f06a611041ef8b92881310246df41f180062424135800303e2116483287dd87ee375c281c0210269116613787dd04d20ece09a80b7216a09441b582e1826a02dc85a800301fe17242854251826a02dc85a86f283e309bc00180510a061454243825107ba0fcc1fb83f900420e141cc81351baa378c6e68561005e10d41e7875f0ec21d943f787f10f2e1d6c35e871d07660ec4134800301fe14fc69780510d26437c6e78191138e434400b81fd03e20b8416e8459218509462818515090e14441e1826f0c7a191c12890b50ed312b4293881284a30f0c896800300a2378c6e68dd90eda15ac1c68251079e372c3b2818d03e21e5c38e81d48a0718f4137864507861654001805100521da41ee83f700420e1409a8de31bbe158421a86af079221143b187e10dde025404b8503216e35ca3b4c63d04de19141e18595000603fc3248647225a1f7485a82f9095e09a42b1806b0d7617240b98e791b7a1abc3b446bb826a02ac85a80030052371c8c88e2305be022c04f80970d751f76134876d800645c23b4c48d1995158e31e86450786165471a86a90ac50e3e1c78dba8ebb17246da46f39b8e1b6e07d8daa86d70dac6de46bb9bf605346c646ad9b8603ec6d346a99c7615ac70745639c76383c6da86af05be2cfa285c1231b69140e001809f012e028c6f98d89029a376a204c0fb1b450fb66eb90b5026a36ec05b838f81f6367a1b5c0fb1b41066685a8db5026a02dc091c0fb1b3102c61e3807ba1921b5a014c16b02de370c85a8dde800701ec00180a1014600a40588e7b1c8a42dc892827b011e09cc1b58e24816309b4014c199024600a42ae807b0006028404b80a30162) (q (ReplayFast.packedGroup 6 0x98c350853703e20cb40ca84dd113a2ddc5c48b5113d201cc0bc8d7883e31a8429b8e251afe37a471a8e3107fa0dc428d8bce82e7059c03480031aa2357c6a98d5500aa02a4212832d0322025437686f10fe21f2437f87230ea208cc11e8243047e35146a7804702e643546a38081015a04dc0944173865a059c00186a11a9a05cc1b885110a2a453429c82df093635220ccc5c9215d064e350869f083e055c0cc832d022607c416f8e1b1bce064c6be41f19b5e36fc0c98d70833338c46f48e0f1afe36d41fe813b05be22420cacd8b1bee3a040c9c13b07fa226a0b9c6a10a6e000c81f8d631abe353428d8b8882272bf457b83df15e9004e134801281ef0cac19386ab206501c644a888b06a2223202ccc1100f1004e322863d002609bc091816702ca0cbc7298e131c5215746dc8e3f0b92165472882310ad6049c5d34013a1be192431e801305f209bc09180f700b201c47298e130aba36e42e482d9015e01540018d5707862bf4599812522f6224c28a9131090e03ac37c87c90e360244086c1eb00c101c6324863d05f20cb40388e191b7a39f402a8191015e0b7c5818afd0d5e179c73c81db0a2a1c7424387970df603aa038c6490c7a0be403880ff85aa0432038c32d10562bdc57e83e109ba0e3c2e483e3015e388c74681910a2a121c11b80eb0df21bdc3e487e10d861c9c3808017046604a40138071047a04dc430405981ee09bc324863d00260be4322859500b2394c7098e510aba36e42b585c91b89016631e826f0c8a165407b81230c92004c17c832d00b238646de8e7d02e60b7c57d405981ee09bc091832d0c9218f400982f900b203fc31e86470a221454256852700be00fc01e913106fe43cc455888b06a6225a086c2d71b6503fe0018d511a921b646b34059865a192431e82f90c8e12bc02c84dd021a3a3207bc26f0246192431e801305f2000c6a98e291c5e383c6da8e3b00aa02bc16f843101ee0f0c07f8515090e08dc07586f90f921c6c089903b1bd202646bf803d00c241240f58dff031a074a089c0031aa61a84322863d0d3e38c404e8d7f007a044c20c903d00c208842c64113807a0214041829714b503fe71a91790d5e2cd207bce3b1a6e191431e86931c5a16543548afb16622cfc59d80b186560c9c26f86ab0ad1016657b8b8501d20b546d94013802609bc09180b101fe004c137812301ee38fc1e180b10226394c6f6917b0aba1724899805911ba046609d8d82822738fc1e1812321be044c08c8e191be20e4c02a90ab0daa171c04a80590132361a08cc32d1c7e10c42e48835171a13740cb8df70fe21bb404a809900b2362a089c32d1c7e0f0c6fd91812266016444e813b1b1903de05880f701ff00a4324863d05e203bc00c829d00b903de31e86450b2a02c407b8e531c2639442ae829b0ad6172408c40f78c7a19142ca832d01ee38647348e7d0ad6064c14f806481ef0cb431e86450b2a1a8407f85110a2a126c29c80f7022617245d38d171c2e156471041138c7a19142ca8e231ce63a442af8b6c81ff0cb407f85c917661abc4d640ff8c7a19142ca86a11ce63a3426e80ff01ee14dc0898e848247450c525412185aa388a08ccba7024a44cc4734113865a1b545c4851b1bf504362e489ac81ff0cb436a8b8b1c46157c74840f7844218642df40b18006191431e8d511aae35746b3832d0b922e3481f8e3f0b2a136c6ad4029a266060a009d0df0006354c7178e0f00aa09bc71d8431002600a404a80b11c7e40ec28a8e2d1c62121c1c686a9013a0f3c6bf8765007a01843cb904903d61c7469a8dfe8163000c6a98dcf1c5e38a471a84dd00ca192431e8194805338bc71d84311c1e015437786f10fc21f243b18795016200a471a40b18006354c7178e3b0862373c71486af09ba141c28b913c802738bc1378e3b0862383c02a80031aa6373c86f8de90026025404c8d7f00b300f48998061052e44da009ce3b0862383c02a86ef0fc21d8c00980299c7e14547168487071a1aa41e740138de21f243ca86ed0fe21bfc71d84311c1e38a471a84dd22b604ac07b80132309000e014827701fe42f4014800300b209cc6e740598162000c6e88dcd03ea03fc8328dd707ba0164049808d00520144091808f0ac2438c4e340ff805209cc08690b5016200a400180ff0246023c16e8113029a1b142fa81990b92090c6c3411380b2000c07f905d0b92439202cc029022609dc02c4113823200a202cc059217a016405890650052000c0288dcd1bae37440fa8113011e10d42b5827322b9016602c8277005101660148059023304641368844823302840148003156101660148273023202c4014800301fe014402c8123011e002416e8435086204842f485e10bd61b040fa8947045e21aa091c27b005104660148273023201ac0368e2e8233000c07f80b100520434139827b05ba023c48281990b923a2c70c410d805209cc13d876c816309b4014c003121207c40018051021a4194058827104f20464046809302c200a428a851107ee0fcc4768487070a0fe485a8dd11bae378c6e48529078e376c3af904104a1046683280030fba046485e812284a318042204123800601446e88dad21be378c0508435012a1bbc3f0876307ee0e141e38487091a14546ef41198006014485a8dd121be378c0508435012a1bbc3f0876307ee) (ReplayFast.packedGroup 6 0x37b40ae80691c7a0294709805515b2025437587ef0e6215741c08e530006355c72c84dd0242411c08c8e03031a0dd41ca82950bba2fba090c55d1c7a191431e869f0c3a163472d85ff132d02c671e8ded014a05741c08e1300aa01a41ba81f30272396409080b1012a10b40948e508163029437587ef0e620a5405887b0824338f46f680a5032a1bac37787ef0fc21cc43b18121052904e6034842f09ba42cc5a88bef045e1ec2094c5110dea38fc0828db88233000c6ab81eb03da01840208e0281631bbc3f087190dd61fbc38580a502ba000c6ab80b10a22145c862811902fd048621285fb0c0617e472d85550af214547288487221102c602a85fb051217e42aa89c680e3004c00180b100e2357407bc37d005101c609c80130d3e02c40c9903b0c3e192431e837d024204a403882f106da05cc30080f71c3505ce5ad8c1506ae2c3207bc7f50bbe0b545884071845a0df434f903b0c3e1a84324863d0d26384469c82f108860b5407b8b4506d20f7c34e87fb0fae1cb4089841f00de093c038835102e501c6581807113b9044e0898351165504a600981390162064c81d837d0242192431e819705e206640948e0e83330cb40cc41299a6e09f2090c16700d239347118e8500aa109405480950dda1bbc3f887e10dfe1c8c38c812902420db40f981cd0fe6074a094c0031ace059c0348e3b20aa0644119823d0486363489b90d5026e04a46d5429b967a179c68542538006354c6af832d0b9229020c9c1390026192431e819304a6390c73e8e790d5e0bc4392836d1621094e0c981390026192431e83b30536094c70f8d4105e209f61b682d501ed08de0018d53207e1b546b1419380260df20b9c5df15fd01c622f812506a201c403f8b2a81ef117c26f869301ee1fd2058c013070204e40b380030162357470c8e431cfa37c402a837102e639e48628e431be2029403486a11b0e055c09d88b7116614442f58517146905ce0018d5d1cfa1abc5f98b5f024a44cc45b412d82e600f40c940b180260e0409c812d04fa0cac11b836d1bf634c46f386490c7a1a4c0588e3f05f236bc22f87f505be137c07bc5c515e203dc58840b19bf634c46f386450c7a1a4c2ca8def0ad62fb45ab8c0b0162301a11bc003046e43146a84237872243140b38069014a015421880950dde1f843b180030a2a121c11b8d491c7e443c6ad43918006431a195c4f302ce01a435081570a22145428b84870656379c6fd91391af2015404d8095046e1bbc6d787e11c7e1d8c8878dee8657059c0348371014a0e446be813b101e0caa1c8c16700d20154195813b1b1a10c411b80951ae21bbc86987e1071a15ac3b183ce84fb004c1c0813904fa43141c843b384a63a321c8c0031ace353481f8d6306e21abc5f9427d87021a840ab827d04a637da13ec69306e209f41298d411b160dae09d88af112e22dc05888b284fb3a346c684dd027622ba096c0031aaa38446f5812d1c9a094c72490c500aa059c0348d810132025437787e10ec6145424382371b6e38fc88941978c9218f416e8e111c4a27640968e4d106a2ecc5c68b590d5e0d4c0cb8b451c921fc417c87171c7e4344720413984ea04e2118c03d0b6a018209cc0130c9218f409c8e431c5e0cb4178837d0e4a0db457841938006017c6ae41739c5e390c34f919e8273004c0b981392076064c118827d218a40ec0098003207e110a13ec32d0026059c034869f04c609f4121809b13d2205c4f884dd07c2387c04a81910e5108c681d829a832740ec11841398026059c03480030702064c6a88e0f1c22379c1968371014a20cc5ac8b5107c2137404a8e1f0dd614443f785170e1605fc09c813b1b2e35f4022805e8327004c1c0817300aa064c1b5832d07220db45a5439386e22d2a1c8c01302e601540c9838106d60cb46f5836f16950dae2888517070238946f48371014a110c5a5816700d2192431e812502fe1c343e486f1012a0f842828ae1065f38fc17c432b82fe22cc457870d07c2243a0f8c6f10129064e02a80130702059c034819303e20cb414d844309ba37dc1b880a516b20f8404a86f10f921d44195429b84a639220f8c06f0872463422141938d421a7c131815703260cb40f8829b09ba37dc8b08d8a85372d444f48371048635e20f8cdeb1b02392409d84dd1139064e7128d7f1bd238d409d837109ba22ba0b9c01302e6064c707832d218a38447078e1b0d421a7c131841f1afa0ff412189e28327004c0b9819303e2431414d432b85aa4532170c42521950a6e28a848709e60154350869f04c6107c14d832d05c239146c4824313e227a41ef89e285c301540b38069084a0b846c080a9012a08dc3778d710fc2210c86942e1865a0ff44f18243048e275c700429b8a2a121c0b380691c4a35fc718809b084a02543c686ef1c5a1f8442141f180aa059c0f88231065a06441298e81084a01a472480a9012a1bb43f886ff0e4608cc11e913721aa04dc6d38129815a04a2118c2531c6907c6350869f04c6107c0f8832d04fa08c47228e81048613744f4427d9b16094e26e844284630ff44f18b770486137472441f18c9218f46bf8e351c6213741fe8b7719020d5c1788b288327004c0b990c50325065621280950152029c6f5419380260e0435086490c7a1a7c20f8157032a144428a853909360be40c941958d3e)))) (q (q (ReplayFast.packedGroup 6 0x1660f9805880e3059c196809106c2018638c87e10e9d01660fc8f04806f09b400940298dc21fbc37e40138006192431e869f0026047c85a802906fa0bcc35a80371aba394c7218dbd228e0db4578805904e238bc117811304c6098401e90ce80b3004c85a80371b7a01646f8813102960a2a02cc0370052390c89f8e1906fa192431e8013216a0bcc6de91471ca60db45888af1105a05ac029811f0d6a029402c8e2f122608f487685eb04ea39f202cc091045e28aa01bc013023e192431e90b505e61ad402c80b1002600dc0a680591b0604c40a58d9d0062047c3c58053005238f40018d57026e01b4324863d216a0bcc322869f1c260b640f9806100e238a4489826504ea087c2ae861d0b1a396c2ff829b168d01c604d809104861b9a030c0590026000c0308d5680b300dc00981310296053408f86490c7a42d417986b500520df434f807508be0f841ef807104e2098c02c809501fe08442b382d70227274c4e8835113b903fe0098029006e01d4030c1350032018204ac013216a00a408f86490c7a0bcc35a807104e209e416e40598d3e09c4131806d1b6e363c6b88db506da00c404d8243027228344ef835900b101c6009811f0c9218f485a82f30d6a00a41be803700ea0534350869f01fe440408c40378026047c324863d216a0bcc35a802906fa01c40f580371bda38f404a8e13016309c471485c904f2157204ac375023e1e2c0af805300da1ad416c8b0915e20f84876823d045e244c714403780e207ac0098029025201b408f86490c7a42d417986b506fa117c1f0803704e2084404a8135023e192431e90b505e61ad41be80b721ae048c0b5805305ae044a04ac06d216a36bc6db809506e204e201bc0130c9218f485a82f300520df40388129016200da091c0fd1b25044e052837121662bc411780f91b3102c685a811f0d6a02c408986a10c7619240988135003e02dc0ad82cd00fe072a038c0130252048c0094037870242d4324863d05f201b40f5811f0346117c1f083e3216a01c404a8135015602dc0b98de71bca364c16f818d006e074c0c5c0170d8e1c720b9c135016e05ac85a807102e602941b890b3047a244c07c90eb047e36620b9c0f91b35025685a8daf1b6e36c40b080a506e242cc11e823f122636d203ac06d0262052c09b814d216a000c6aa8d490d7e35146a3805302d600c40b980750dc61fc437682e1012a357c217903b1ac505ce001823d0486244c6a9413984e220e413c838e825342d40018d491a9a442c07c8d46805309ac0098029216a04d4098814b025204b600c805e8233046422f41298006352407e8d46816302c422f4029802642d4324863d05f200a4089805e82470174089c03f0d4224ca058c3df01620b5c089411987be044e0898b0681ef010482440b19b6636bc1b782d5160d01c602980551b6500a608f86b5000635741378d670b9209a46a94013802609c40148279024500a600982710052394c71480f700e209e42ae85c9016101c6014801300e203dc0018d5706fa05ca07bc0030232355a014c07102e2004c138863b0c9218f434f802902520cb409c812d04320844346837d04c20b2c0c580f72076188c13c81930c7618f4346836d16ba0c6452f41939c960b7472684470bfa2eba0c5ce430326382207bc6490c760b2c196818b01ee382c0c9c36d047e277a0c5ce4901ef137407b413980e204b409c817394b6060a09cc02906f904b60148071002609c413c80031aaa357434f8d67046e40ec30f82528253004c138802902ce437c001869f1aa63894717812903d608441be826106da43146bf8567013628f44ff881907c242ca094c029002609c4038837d0006354c0949131030504a6001827100c2354a08cc21500c903de5a88b91062629a2038c01304e2000c34f802900e2355c7298e3d1c5209e42ae85c90162018401f8041007a44c4130856721e621b2058c55d04e238a471e80031aae1a7c10c82110c3a396c70182610bfe08fc524407180520e040098271000601c46ae812d1be101c60098029070201c407b80b1023104860cd81c68233059c1c0827121be1a7c7128e3b1bd210c40528371023200f403081eb0432084430e8e370bfe20ec8af41199bd234dc350869302ae0dac6bf40b1865a02c402f40f784f2004a058c6a10d3e00fc01e9131008643cc210889d114a0f7c44d407184e2000c6a98d551a9a0cb41c9402984d6004e03880290026000c07b8d4a80e300a46e680551bb201b40098dd31ba2292c1c08dc902c20dc405281190162048c6f18431012a1bac3f7873100e242cc8a4823d0bba08ec0c583948163374c6e68a4b0c9218f4058842d07c2375c19783ea816302940b0806d024217ec03880b0824302940b08055012a1bc43e487510dd61fbc398837122920a4c09082751b9d04860fb8de10006352c525822f04860d6c5ad8d7303a208c45ab4119802600a46e88dc9014a374c1b881610702373402a8dd900da192431e8ddf21ee025437586ef0fde1f84398871905e244bc16a914915e22c4419485fb091615542fc8de2816301542fc82750aaa4572038c0031a9607b40fb8dcb208e3782014c01300e202c41be80030052355a058c0711c26004c71e80551ca601a46f6815d014a02c42ae8ad9012a1bac3f7873102320dd40f982950c02144408d86f48233) (ReplayFast.packedGroup 6 0x441c33946fb8d360cec37d4811824a2042476c6d308dd23762f588068f3f1e7c3fc47c18f8211b245bc6530d121f94457c7a50d9a18b42a7489d841e048244bc6950bce1b34402888c8df708bc37d489580d6242a1c7c055031a0e3a449c56b07992246036842f0ac114660b791228a131464284488d8cd619ca445c021102e409c06f486b90d63c2c0fc8fe690d708240f982071ded21862d28c6c908b167c2cd8c64900320043f1476d89d61314230876c908714fc2a8483f8c0e1b443f5483b9f0a3e242e48f8090733d1c0848f2e8d1f1a3c271483589ba0f92419c5c91ee917c62e485f08187030c09a482d9dae1724767482b809e009240bc5430cfe1942089c28d0226104211ac18f047e08d2409c4350ab20f22407c6010529200e05e80f28fff12641ec44db89b6202c3c884830bbe1734314868c8ffb096c04247fb86fe054435347f794ea0d144fb47f58696249a3f9c53d0a9d1fc622a84b308dd1fbe29e85e30a9e15bc3f4c45f0f451f5e22a87d68fc3115425984f920f611ba3efc7a50a9d1f7629087db89be202a3ebc4b3070211bc3bf88068f9b190c16647cb89ce1a9a071c4e705f10386071801901c11e6e2ef86728ad315a43cd40b7816e04ca19ac33706691f261cf83d48f87190483a43c18b8a1efa1dcc3b9003a0f023e0c48b07651eee33c90748f7313dc29047b7834a0b423dac77d0f4a1534318846c866b0d4419a47b38d020bca195c46106551ec623083588f5f0acc16747a98cbe1a9a3d3c77f0e911e860c0837e8f3f1dfc237479785520e0a282c50507c11e560dd87108f270eac2a6478d88fa422a3c5c0d9059d1e2615383828f0f42443444783854e187a201c06d00ce100a2e8c06d00d617423bcc0d905a11dc6151837c880710ec20145d18a7e17423b6c0d906b11da622b84e48ec701b421885608ebf0124041475d87e60fdc1cc90508eb336143b04755879201ee03d805a86b700bc050820b00b501d6485807506b51d4e275815a8ea300f40414743817a03ba39fc0bd02651cde2eb84208e5f17f42ac85ee8e5b030c099414b816e052c0994729838a071c15a82cc8e4f027401a840100f11b5611f818f0da91616034805502ce42fa2c0c5810b0a19422a3c5470ca11c96276909a8e4713bc35343a187460e8432847218ece0f1a38ec4e908311c6639b81d48e2b07e4048471388c20be2388c2b320c51c3616a80908e17185c353470989da1a9a383c0df01c602e48314703870e0f1a380c0f100420f4a37fc39d077d1bf609680ee8df71d1419846f9872e0f4a176c2ed05ca194237bc55b0bfe17ba37ac5fb0b7d1bce20080768de312941e946ef8c261a9a376c39709320f4a375c02307791b8e2b091830dae1d9c37146e7833e071a371c05b000e0f1a370c65b0d4d1b6e2ad85ff20be075236cc0cf036e00920e5c19f03951b5656482348d971dcc21f46c7803e02fc16681ca825301ac11f818f02510e761ce839b0ca10976023825d082e0212361c25d0d4d1b06883868c8d7f137c28f46bd8d920242091c04502450bde078868105e10bbe177864305ed07660ec86bba2320f2235cc28700b50e5602a83948653015419446b78d2a448235ac05721c501c602a80708d67015c86846b18d2a446a356c4f120cd1aae02590608aaf109c2ab46a98d3623ea34ec69521491a4e34a907e80b7014402d45d18d2e17422e7c6970b9d173634b85cc89c31a6427045518caa15420e9c05503a501e60338078846b01ac11a412b80d204aa097c069025d0f2e02b83ca8793015c1e443e780da0f9a1e3c057078d0f3e02b83ce879b015c1e641d780aa075a0edc05503b5075602a81d483b301540ec40eb80a603aa1f2c06d07c90fa603683e880ef019c03b42c78cb20b1a239c65708e511c632b847088df195c237423980d608e2346c6950d610cc634d833089cb1a6427244e38d32138a19ac69b06690cce34d833288db195c23646738d2a1aca31dc6950d6d18de1a090248aa719542a9454d8caa15322a7c6550a9d17ae3f487de8b971fa43d945c78fd21e1a2e2c7e90f4d15f63fb87708ad31fdc38145678fc21d0a2b1c7e10e2515863f79164871f1fbc1c7455d8fde1f0a285c7590e7d141e3ac872e8a0b1d6438444df8f421e7a26dc7a10f2513663d0878889171e843c144858f421c1a241c7d70f8112063eb87b488ff1f5c3d4439190060e4223ec8030f75117e40187ae88b31d543e644478eaa1ee2221c7550ef110263cb87ca87db1e5c3db43eb8f921e5200bc7f1002d0f8e3f8871087c31ffc34e43b38ffa1a721c9c7fb0d390e463ed8636802f1af400b438f8d72005a048c05501210e0634a8ae886d713bc83e43618cf24272167c65f059d0d6632e847e865f1974242432b8cba120217cc65d08f90b8632e8482859b197c16642d18cbe0b4216ec65b0d190b2e1ee803685370e7c1e942938006359a145c0031ac509f60018d6084a7000c6af424f8006357211bc0031ab508ce0018d588463000c6aa41cd8006354a0d1c0031aa106660018d4e832f000c6a641958006351a0c9c0031a8905ce0018d4a829b000c6ab413980063592091c14f024504a62be82348247020c040902f030904662eb8260822743c439140ff80420f52058c53108a10256293818480eb1e5c3a9406180aa059c8a680610121)) (q (ReplayFast.packedGroup 6 0x37ae4dc834114ed37a60f08590959b379c56684f51581379e27c84f7156d379626184bb1571378e25d8c3a9bc30c4418c82ff161d33ae34c869719d5377e1fb84209bbb178c2cf86049bb7047c2724dd98d2a1a646764dd782ee36223c7c4f92131171e2e3878e9bab31cc2d28c629ba7174c3704dd1853e088a6e7c26b0c3918ce31982c69b9b19fc2a28650997f140427b8cbe9a1f0c6468741e58c9619040f24869868e0d144344dc9a0621a220f2c1e50b29294e1868a529b8f0eac06282e0971319fc5c447bf8f7e172c2b74dc58bce158c4e0888c8f0717543c149a5934a1eaa6e1c4571b83115465d4dbf835a06ac47f4dbd875e307a2a4c549206536ee1d787c09b730ebc5424db7875e1ed26dac44907e5052603981489b670d244dc4d9d89d236726d8c3ed0ec911ce23987aa9b5f13e43464c9b8986326a6d6c2a906f936ae33f82f48f83195c3e04da38cae368c1d94da786961ada6d1c48b1821368615083829b3f19ec6cb4d9d889214ca6cdc64305b92b261d28ac89b330e4c24185629b2f16e416e45638a82179c2e641b18ac606c26c9c5c517dd3646023808288e7122c2394d8f86960df25e8c31117a1363625a8c3e9b1711543cf446d875e11b26c4c4f92109361e34b853f19a9360e13d861e94971a5c29f8a4a9b032ec4478812519d535fe33b85949afb0cf443a4d79824a230a6b9c5a5152935c61888c029acf05dc4584d65898631526b1c5a518e935866b08a61066e29da6b0c33f06722d2a527c181149d357e00e81c89abb04d40ac4d5b8546099a6acc4670049343e18f8a7c9107343c4414d5783de15ba6aac48b0f55129e325863f094d354e2f1859f0d3935462d286069a9f2b641fb4d4d8a0a05226a5c66b0bc61a326a3cd47195d352633b858a9a8f178c6534d458bbe179c6364d4385ba1a4433c84ce9953177c2f38ca895c7177c2f38ae29a8311a43284d3b816a0bd269ccd3919f90c4e1898c669a7313dc6754cad8bba32b269bc351174534d652086890cce2b02698c48b0fda29022d5c5ab18e534be1e985949a5b12c483a4d2b8bbe1a7268dc483101219ca68bc5e31119227e19c8347113d343e19c83471149342e34a86cd0fca2902677c885067a29c2673c3c10a9d338e25e8c6699c31f94344417982f2051266dc2a706f929be25e84b31885220e537833d11052b860518ae0949f13ac52746d9837e1b62363c0b50d8d1fbe2cc87ee966319ac59841238d3e048a407c0a9101d146602a85188a1310a4284472f886a1cba36dc1f70db5327619e909689b7177c26d412f82d204ba52fc31f14bd291e32e8a46912710d444948618b362182643c0a522912c0e2788b02990716643f94c818b6a0f52626c56b0009305621d851e9823032c4894c0d899641d2605c5b713a523ee2ce88fa97ff066c0f440ad8c9a1642002c00501592fce0c681ef03a52e1e0c881da91b7236c19e8b8697df0ebc4214bed89ce0d625e7c6710cce19b46904bb7822a3aa251bc5ab146e31c22d5c5e30bbe31aa2d0c5a10b3e16ac4b545a192e216846374ba9863e0c6453b4b9b98ce16ac4b44b93875e257a5c8ccab075e321a5c7c5990b4a31ba422cc67108a31825c6ca0d0c0d2e2e0ce81c6971319441ce8b858a8a00925bbc66320561a325b6c57907a92d7e16a8328965713ac5954b51809202025a3ceb9020e3de25a2c4b709722d0e25d8c9c967f15ac0ea4b3d89e2056a59dc4ed05c12ca60c68b28966f420c291452b8a561a9a01cc4ef0f6100a601c8028966b135c26a84ed08c20b82599c18d03a52cc62f1856c8da71b4c3444b2d83220e52595c5d50d4d2ca60f6839485970b2c1274b119e3a0ffc75245938cbe40da2c7c5930c7e163a586c4ed0f612c26799815f1e5d2c1e331868c9607175c03f842287cb0e341f24aff835a154a002c015000a1d5257ec53d0a992bee0b8908495ef1b5c86483c695eb19e416e446d88aa11b2578c10b1d8520860818ea88ec33b0c07e8eac8de7045c08881071ed903ae0ed882101d51afe2e9844c87c741e435f880a83af19ec16e41b3831a1d843b283e321760fb40d981d7060216ba35ac22100c902b635a81d4805302740b4813f09ba1bcc01480ac95d306340ea4ae1887e1ae635c877682570e641f840ad815a04fc095416586da082414a412f89ba04ba057c165015e03aa56cc46715930e9c3284ab182d603aa52fc31b062224aa52dc65f209d293e0ab910b0ea5292e1c984830b991e462418790919f292c06380cb119d292e43f80c9155929263328688948f1184521c6810ca128ee29f854c89b713dc26d86310c5617344e0868c89b713dc26d8a3a9483198c3444a3d8d02129a51dc4f709c128e629f87a308fa173251ac5d700fe098a515c37d04fe181a512c5bf05b928362e287d293ff06ec12f47198e32016a4fbc05f044527a62e48fe893bf032448949dd8cae0ac41ab86fa93b7031423749d993b23d6c1fd8f5693b30ff41ff8fae93a719dc16e49d1830a0dfa4e3c4c90f7526d68148672935b0ebc2a649a9834a416a4d2c48b08d92676278841e932f139c26287b0932710c42f98409121524fe29f854e926712fc493c45708dd244e22a84b708dd243e2b8865092130e4c36886048e97120c3a547d58faa0e4a483c39308fe153247dc1a90fe51e363c685ce91eb) (q (ReplayFast.packedGroup 6 0x156c574871f088e16b20d9c55f03660f22871c4370856147a870d0c5044517962ea826089fb179427e868ca1bf02d407950dd89ea148200bc45d002d110621284409b37366c83150db8a860f442c84d3188aa12d4698846ea1b3195445b86290c4e335286bc0d921113b0e0d2871091bb237483c4a2f9d8628ba40bc65f102d28ae2f187f321821e941a587d11455435684e879aa1a70d8c1be50d185aa4302867c1e305dd432e34a88f4a18f0d2c0e782f0a1871204404509d86964272860cd1721d2320a85fc271044938c605484292165120e29f847f090638c42a742518152094285ec051232942de2bf903c8e2b0b6438a50b5885a0e341e350af8a4a1132384c5d30e1142ae050805a8d7710d40c686baa1530abc19c8332a14b069464150a38d36424a476c8ed0d1138c671881a5045a0982850c5d5054e187284ec27f06f91fbe84481c88317062c5994179868605e2351c66b0fdd048e35181228e6f01fc39b4993816a03c2445c023111506ce10281b2883b01b44c9441b883a1a9420d509b85aa2cca35dc56b0d762cfa84cc6550d9922be32a88aea12f03243cf50498376418a271c12509c53a2e15b82cc86ef0d0414283769bc31a6c19e86cc8e0b115c064846f0e0a327264dc4c1193520064008a40923b0c64190891c8d2713dc3494d4181da0f542564a5d9fd23502529ca5d1bc2294a705c6631d15335e0c08752997f19fc2c84cbb997e32ec66b4b499692305a665c46707512f3e3408e0a95032f3c6654a5f9502297c824492f86420c3449748178566205a19ac22f06690936117824c9b8b0f7c6e245f5846217d40c950918a2212ba841c455187141fe2c78ead053537c67568df0a0fb0c3458245f584e617d412181cca0f7067411d4b47968e044407e8ed28387070c0ab50678732009272dc3191cb541861a2833913d5417e19d8339139d41761fb8012a0af0b8482ac64f05993a2e5e78e8aa0930c641908916a05f40bc5284b4997720d345a44dc185660bda521c2b31485325e19d86a885ef0bdc1774c939926370464b4b0f92c21f5c4b34b0196022c3a821c35115e5410623e85cea07f0e5c8124de38986378a81acbdd06a22e0a819c2f501821942817cd27045e2ee26a0c6811a8140ae0678024a04b0ad415b80249fd30ae47f444978942125c3284fe9857600927d7c4c1098630aa587cb5d06ae2c3a65dc4f91975322e6458c349f132ec42f38baa9def3d6c77b44698d0211a415d865081a313bc813802501a20d6231dc63b111a339427b8cfa933b01fc4ce4f85977612f45e04f81862224b2708c4bf1c213bc627c84f7130d2a065408a5f062a256a49acef1060a0c6c49a4ef1961e0c244ad4b0186a60d44580486b90d6083410481fb1de13de633d8c6c9eeb13ac37040b9817202ec3284c6d85760bc239bc4f10e6d16862d0896f18da168c63c4f6d86a2345a665c66519953d5e7ab8c369def3bdc5ee4f5b89822eea7abc4b718893c2e874868c9d4b3a946184f05986a12dc621475d8eba415a77bc4b717d1091634b82449d9f13045084ec3942212d45094d8d9b1a30c2756c67d0b193a9625b8c3e945f28a425b8a2e8b8f19d422d83df0a021b3c2e384e09d1b13ac3534e8b8cd63322540ca5f15013a2632190749d0b08a4741c9d704493a062d485a512dd1b3e28086ce9cff11544c34e7d9caa418a73dc31f17b520fe2ef883f14811b3e22d86ce9cf30ebc6114e778bb21a9a701ce03211539d63368e5f0d19276e3be89da9ce70d4c8838d169cdf0ebc60e4c9388ae116c6494e6d8b3217741204cbd897632f2735c30d0632296257dcafb06fd363e1548d8e9cd319f43288b858a862e12733c77b08dd39966e680249cc7013c1de8e618046071a72fc9c90921397631a84e2848b177c1224e5b864224b272cc30d14a9294e18f8a5294bb378452e4e55836e06fc0124e5387c2142c06582c69ca3174c2114bef875e11cc5f74e4f8bbe169c1204d8788ce205a122c5a50483195412086cd2116361c3e8847d0c0e08fc718424184821f443d287bd127e09147184d938caa1a5c6c94e4d8d1240c449f4c21875e3082724cd5517dd26d64da87ce971b169c1448b8d127d1a3e336845b0a021a3c83c4e4781de12b23eec7dd20f139162ef85a70d1a390e874893e9ba713c46e949c19c62270431d4e418cae30b271fca7d0682271271ec34513f138ee10982dc966f10ec59b4ce786222ab2120c53f0c0e09041248ce71c6138de1d585509c5719547154e358bbe38c2719c3410d6d346e68d8e318a7e173a717c0f105e92fae1888bea9c5b0cfc1a28a02980b0c446024e2b8d2e416451d4e2985fe2c72712c9191c470c2452a47918f221732710c4711aaa28ea70fcbc306222a3a6c9cd930ff1387619f83411371386e1ce83bc9c332f0c18d89689c2f19546c34e15818a12c42374e138a2212aa708c4b9184d383e25b8c3a9c1b37ec28f40f981f21482705c4670ca1381e1b786b69c0741c42714e01818a0b326fec4f91a9537ee26f87d89bef10ec61940499be601240ac4df5850a181a6f9c08502b1376634b8dd8991712fc62e4b45951a12fc5434b4397522a5c1888bca94df2d0c53784c3168a324a5a1cb431be631725a1cb43191537ce25a8c3a9be30f4c2c74def81e20bba6f6c43b1509297652e83051501) (ReplayFast.packedGroup 6 0x42c44a48f4d04f60dea27dc1eb043213ec79b8f4d2136111613d8f3c879b0f34222448d891209e47a644898d6a3cec02f90ff1e7e04b40208f35040a3cdc10c8064840b07b4640856b0eca42ec57441b38d6a3cea096c487036604b479741b3890e12242468f471e92149c286412d825a03c207bc387084e081407b854b1e76180c27f81b284a3028c02d41b38b5a0f2207bd0ff1e7e0e1c21380f71e6a3bbc01d81b30d75081687f8f3f070e3d3412885fd1e7603dc79a82050e311aee1358f3689ff157c13c8f3689f71aec7ce8e9287db081c1b68294879b10d42ab8b69079a0fb47a184fb09fe3d2238cc5591dde204c2d6cdb10b591bde0358b2c8d6315ac21a911d0d920f2400a8b3e8be702a40fa870e8bdb17442f745b1811a156c0fb88470e3e11642d885d18b9241947a145b1869617fc2ad86f70bda10dc2e885ff0ab607dc6b486db03aa1c7c36484470e6a16c414a86631c65161e2ad81f70be601ac2c345f3872a17460c8858784e63ce2000c001001a1c622bcc1071e5d05962bc8f4b0b0e3cdc0fb855504f609d42fb8f3d1e72211c3648735209a3d14301816489ff1804054842709fe0f2488e8777088a145c28844ff870a0fda1f6c38d1e860e1c79f800f0c0202a4213805723560fe4095425184a20fb4104880e87db082412885590c0202a421380571ad235b414883410d620f243b2911d07da10243bb85ad0b621cbc2f984452132422c402847d0ba2448c1aa84ff21291ac630080a904a20a441a08559084e015c00787c5079a1d9488e83ed08121ddc89185b10be611141aa84ff0d611f1600786010152094414883410ab2109c02b8d6922561ddc3e29123088a17cc27d866d06aa1ada895c3871e7e0054003860101520944148823d0ab20a1c364805b03aa3a4c79b804322563cd411f82711e7144ae108812084a3109c39a873b223a110c4098251070a0e341fc83f11e85449679d860103d602a47ce8f4b22561ce48928294a2571d9436e8813000e016a892c55907da0c7c2d84f9d815207ac3878f370c02084c79a802d00b61b7439c8291052a08fc1b68f391f2709cc79e46bb83d6086410f8f370d763cd27aac1911eaa3d040f98b3e9eab06448238f3503da0754048855505a60f543e3c02101dd142621583d307aa121c252849f0aaa3d247a386af02de17cc28483eb0f8d32062b58387086a0f3a487c487094a32047a48451086e1abc0b791988aef15dc4874c8b9f5e322a772d063211234de02580de8ce72ff41888ad68c7719cc331863a969334dc601449d893a12543284af195e23b940838f9295e304745784b0196022d227a8cf51048e08fc7aa4f519ea2090c7ce51219fd21eca71ec6810955217e71e88650196217a71ec0c7019226f235cc33f1c79110605186b908811dd61fd84410b921dd469983e688830fec220511f91a2032c440511b81960324444485790ae05f40bb884e90af254c0ba8856a0870d4c8215117922e36fc4aa511386860cdc44c476186820d0c43146f38de643e43b051118876148a820c455096a11ba81bc457019211ba3c8c505193913861ef879109c1292e32a8a4a9df3175c81b4eed86a223d22c5c6430c9a162a395c24d045e41043954e9d83c608a274cce9d1dda3a6411f8e9e9ddb090c1238eec815b190c05647cd8f9a0b72777cf350a963cfa416c82d1d8d3bae77785c91df112b623084c509593a7674e8eeb04963bea71bc4530c6238dc45e510f8baa1b826e4cdc91475442e1a486cca213078c2dd5031a062320a883d09f01ee098a882d0c90eb5440e09f8076920f14f44834ce398aa338c61650f7985a1694619429f853e077c114485184de186a066c919019a2142858c0a921613ab62e18eac9c87390c3cd448384fe120a391c65d0e453f9e13b85949faf126414d424d86760932766c7b519c11bae00d86ea811301140444a5d94ba0092603ca05180e08bc5ab4ebb80a2014c02b8ecc9d731a940ab4eb589ee2c1a72fc66d1cbe41e2759c6a504c53aae82e839900253aa64cb84e7098a313602682f8917b13bc170471d88921c72410ccc9096e32aa387c43518991bb61178b6107be2d9a29bc537041208140fd8fd48a6f14dc0f781ff1fcd14de7ed81f31fad13760f1822482ff16e43484141842a43da09dc103022e046c769410f8cba1f2a082c171020a43fc273847b0a72043c273847b0a7219740a0410fa0720b2c1c14105821e139c87f813b132e04140b885370a720d9c28b81171d6e20843768eb3084e02648758eab02ba05fc3878443087e0fe41fe812b1d69041687f813b00de335c08b8105132e3aec37c88bd1d66123475490eb1d5640e426e88be820b14948818eb9020a3aa226ec4dd1d69440e4cb84e70a4a0d6423280f0a1fb1ce4146470b84860a320a0c141070505ce098817282831a9c2078140827743f409d840f0d3e139c0b8865d07060506385844e8277139c87f813b028204dc32e80b702e61a9a0a0d0ff132e050287ec17109ce14e423d84c521fe0502878c01921e105060a0813b21f944061588332a1fb045c41090eb1d5543e6087882182e21bcc41050f785d20dea7afc06b00d23d7a858d0b1101d044e0c7823f022543ce79d8f3502523ce2878c021077943b646588c109ee22fa875c0bd01e143a60e2812121cf0acc02582cca1cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a47a68f371e72156c0fe88470e3e1d9c0608f411026224c1c68387090e3d0c79f80f1080a20e4298844c81833a4c1ca8f3b04d63cdc0fe826f1e9a09a479c826d1e7a15e4038c01501e203bc25282d31e921abc03880bd826a3cc2055c0f11e5d024e1388f390dba1ce436b855d00a209ac13c82771e763d3479e8395041617fc2188763052a0d542f8406982c6224200ac0691d26014c79980150a19023630084fe80d300542bc400183fa000419440158156008405e8f3100d2023400a8f4d04de09ec13a82791e763cf479c8f37072a0cb402a809301823d042848f4907ee3d0c097842f10cd030600a8f4d04de3cec13c8f3703e609ec79e82751e721c3400a8f4d04f23cdc02a80bd1e6209bc79d8395011a01a401086c90a96448a049c0151e9a09e479b82751e7209bc79d839504f63cf405e8f31018202fc6b78d6b0aaa16042bb8f411e9607dc2c14015802a3cec136826904d63cf479c8f3701261c5c07f855505aa2e1a07fc0930e2e005479d826b1e6e09b479e82691e7203fc7a082d50d65024e05e8f31002a3cec1368f3d04d23ce4196826b1e6e064401088410472172428c4015818202fc010801f1ade35ac00a8f3701263d04089848d07b603b40f4411381263d0400a8f37004207841ea4093802a3cdc0498e93040e014405e8f3104ee3cf41388f39065a0e540468069086a242c39c81f106da0e540898295091107c605e8f31002a3cdc13b8f3d04e23ce4196808d072a01a40498e9300a210d40f89127040e09fc1b6835d216224dc3578f4506f6043681d8f48812702f479880151e6e09dc79e82711e720cb400c810d1e7a014c7998371072a09fc0898f3504220dec49b4015803200540f581f5044100561ca808d017a3cc4034802101263d2421b80151d260f3c7a0913b072a1bdc79c827316be3cf21e7c3950ad62ca44eb8f34802b023402a80bd1e6201a4891911d121642ec2b98f410ad62cfc194801505a644541e74573811a02f4798806902d334f485e855502cf00bc0e740938042024c21a86f11e81024e02a8395011a02f47988069018202fc010890b2176024c79e808d017a3cc403480210de23d042b58b5e81270e5413985871e723d2c0c88f55167e3a4c2b98f40811b02f479880c1017e0084046809302d205740b38f491e663cf413d805304da09dc7a68e931e763cdc0fa85730e1e3d022b9cd6f1ad6022c2528f4b0ae60f6a2c1c16700421bdc2a5c42d0a330fdc7a14509894a0f6a246c5830b121942244cf4b04263cd2223cf3302023a4a0f2c2b903ca373207bc055032201ac05181f905aa16140488f310d92146427d8f4902d63cbc05e80f6886707d48554409823a3a4a1afc26f1e99028e05180a706bd0fae2198f41086e10bc7a68f43073e2db21cac0a501420d7e79980531d2502be7978095015d0c9608d8f3285af10d421b84311e823d247eb8f42852b17fc14a428f8df23cfa045c27304ee09b479c8f371e7601ac0c8808b014216c41ca422180ba3a4a04ac0951e5d02a608b8f32812b014c0818f3280a7014c7a5809504ee3cf40328211015243fc777805f003203bc58e82d71e5d02a604a81df00c9025604a806500a6275c1378224812b43fc7a680a900a63d2c79b806503d6275c04a40a980a63d2c79b855b00ca07ac2fd85fd0bfe3d1479d821b1e6a3bbc574871f088e02a40588f4681531a1c2d740959e6a3bbc872405380a63d0414780a91e79014e0298f370432152c00e805c80a7014c7a68b6d003a017a029c06500a63cf41108f3b05aa0c94797809502163d1a192d0471e6a01940f580531e7a426c364873504423cec1b6880f1e8a1c6c1f5870100be007448740a9891a3cdc0548064851f09dc0298f3683b71f247a141cf87aa0e5c79f4095812a02be0838e92812b05ac04a89d700be01947a4801d015e1d3c0e740afa1de02bc24383d2815f02bc5588f31015604d20e7c27f06da0d7c3578f4d07aa2db40f082248153411c79a81eb21361b2439a87171082088479d836d031a12247a680a901d709d479c40a98912411c79a85971ad235b411f8411051e0a3419280a91211014e0298f41091213fa029c2731e72411c79a806504423cec0c681eb039e014c0e98717108208d413d85d11e99022e2ad84fe80a70b4c79b82d90dfa3cba008cf4d0c0210ac0548555090e1424797805302d6002c79b82711e72225420485ec801705ac02982df0016448c04586c90022076a005c00b001a03aa284c3d10a1104267978f470212017c7494753808620e4749473f84be08fc10089008e5f3cbc1748f3c8e3303bc7974603823a3d1a2d6c4a51e91152e2bf83d48a1b040c79744fb80d6448a096c39d105503de08e850c812b43fc79f852709f63d046b780950a963d14213838700ae017c03289d7003207ac79a907701ee3cbc7a584890d6a08647a68f3b1e6e09ec09680a905b23cf417783c7106205ac894454ba15e11446e98b3489f71ffc24c8065181613520afc15f02ba3cbc798849b21d50f26053817100ae109403686b51e760f24891816302be05747a48f2f09f63cc2286d0771e8d13ee39f87530a210f26212838d223a0f2485a848709f605840af815d1e7a3cbc798880305d23cdc2b584ff84f63d3227dc4fb208e3cd227dc05700da109413f838d0d9205c427d837503fe) (ReplayFast.packedGroup 6 0x2c7a1806d001e3a4c02980071e8207d40b4407180163d0c0368f4d000e3d040298001000a3cdc0078e9303ea0e5402885ff0ab6022c79e805b083a1d8c19483530e620a5202dcf3d02d605bc0b08f2f1e923ccc25285290a25002e0038f410f92155402d8f3d000e3d0414d805300020e540028f37090e002c797849f1e8e003c204405b800e3d040078e930002001479b81f504e63ce43e485552072211c79f90cd005e1b5c2194053801e3a4c029883900a63cbc0038f41001e3a4c16b8f4d00b63d24214842f1e8a3d0c3e481010bee02c4799405b85ae3d340298f2f000e3d040008395001e1264223816507b1014e0038f41001e3a4c00080051e6e07d400a8d6f1ad603bc07882d3094612947a48429086e10bc7a28f4d1e8601541cf82751e72024486686d708660d6c0138f3f1fd22e2481e4007802a001a016c2d3002a039c38c4007815e466c0168f450002001479b800f1d2607d41ca870f1e9a015413a855f1e72211c38f90cd0ece1b5c1e58007086500b600080051e6e003c74985f31e9a03ac0028f37001e3a4c00085f31e9a11140028f37032201ac213800f1d2600040fa839500a2005401691230dc61b2424381d305be02aa016c427001e3a4c00080051e6e07d400a816b1e5e00b40e9871f219a1b5c219800701e2121c390402d800a0b5479b40058002003c74982791e9a027c7a280051e8200b42aa820700a500b60078e9300020e5413c8f4d04e23ce413b8f3d013e3d140028f41005a3cd413f9125021a3cfc0178207001e016c7494005813e3d1413b8f3d04e23ce413c8f4d00020e540078e9300e242dc2bf8f3f0f9200bc7a180f7000901c613c8f4d0002027c7a2860104ee3cf41388f39072a09fc0078e931e961884105896f005a078479a87c90125016e12886dd06da1ce4407405384fe003c74991250c0201c404a402d80d601440168201047e063c02d86d70dba207c39c82350822014c146834f0bc2158204fc2711e7209e47a68001072a003c749809f1e96082c2ff80a31e6a1b5402985c90e6a3d0c143903906b63cfa051c00104f23d3404f8f4b0bfe09dc79e8093001e3a4c1ca90391e7e0d6c36e873907d9024e0cd8001001e3a4c10582711e7209e47a680151e861724049835b1e7e013c01283971e8215644b681e118d5027e1388f3904ee3cf413c8f4d0002003c7498d6f1ad6027c7a0857f16160f543e483a31e861724051821317fe2f3c173857881473ce41ca800f1d263cd4100836d0251027e054809f20723d0a04fc2771e7a09c479c82791e9a00041ca827f0b92027c0f5821306da43ca04fc2711e7209e47a685c90152028c000800f1d26027c08680c11e6904360cd804f0fde2ffa054c2771e7a09c479c8001001e3a4c79f802f015203de1ca800f1d2607ac109805b1e6a1b741b6823f21f902a60078e93014609c479c800104fe02a45ff873f1e6902a60078e931e7e00bc13c8f4d086a09c479c806b0002045c7998207072a003c74990bd02260432051c2791e9a10d41388001072a003c749855503c2028c7a190391e7e00bc1c3809f0ea9028e7a68f390b9225b404fc00f040e3a4a04ac395001e3a4c1288027000e00b42ab8f350eca066c39c81c7047a0a42038c601084e003c74983950dae1b7c86484430799000679d86bb00023d1479d800f1d2601c479c826f04da3d3479e842b01ed01c61348f3a80033cec0008f4b001e3a4c30c80a8800b10c41c486f50ee9000635d80010ab60d7a000c00f1d2608341378f4d0b2e003c749800504d63cdc2c782691e72027c1368f3d00e23cbc41c816b05be0b5c00040058d7609bc7a6800f1d2609a479c809f108e433436b80951e8210d40024095801e3a4c0b3805a80c316b47974053847e0a42007c06503d6003c79d82151e6e014c799801504d23ce41368f3d05aa0dbc03080bc801f275c0078f4b012a3d342ff839504fe07ac0298f331e6a04bc79b827104ee07841bd8f3904be0dd4051806b047e1b5440c876f0bd22812097c00f1e9617fc1ca80531e66156c0c681d50db61b2411f87351e72321c7c94095801e09fc13c8e82801f02542cb80ff090e003c7a2904700aa3cd47a6812f1e8e127c35a806521fe3d0479d82191e7e081479b412f80a60c92051c0531e66058c7a4815f0145003e0298f33002a003c0ae80bc801f003c0d940ff802a03c2007c053001e3d04799801501e2127c051c11b1e8d003e0298f3307923d0c0978f3f0732109c02b80ff0146050400785610ee62eb207fc0531e66005428d851d01fd05060298f3307923d0c00a812f1e7e010c1cc842700ae050488e919b078d050605180150eee448c21f883d02360fe407883bb1e8d04be213805700a63ccc0518015070e411c07880ef1e6a121c16983c70eca447485d912306ea07fc5f98837102a050479b411382da05bc39740ff9e8e41dc7a4408d9e7e00bc0fa808d0882076a060c02d072a016c36b881f046a1c3c79c82711e6d01560608f4b1e7601547a3839504f609d413c8f3d1e723cdc16a836d03e602443648735051a08fc79a90470811015630784511e760e5429285311e923ccc1f5816304f23cdc02a81f304f609d479e8f3905aa1af427d40c19e96183c35a8e930153114408e8f470a6202a204fce93013e3ccc1ca8f3b01463d1400a826f04d6)) (q (ReplayFast.packedGroup 6 0x19f486d41ef83de426a1c5c68507150f3e0a7812880cf019c7af43cd88c23aa21e4c63d0c8a17e42c8906504f6004a1e3c2bb2065090634b824087771a5472743ad8cee34ba1d3c66d0d9d0e8e34b8e6c872b0064363438d8cbe290a1c5c6631501092e1258f0487130ae46e643759872314c27c8c4686e3012c840435f82ee05f4459435d875e12f4766435b89f20f8a1aac6570f3d0d4e51887a0869f0494701433189d641ba196c657212d0ca605583bc836306c4372432585622042173c6531a150b8e33b907485bf0d243fc42d78976424a163c2c71a3a179c69142c78bbe178c68c42af9a4234a42ee8d2683b310d42b581d882c3058c0b08800854b1954720429589823252147c53d1a96430c598428d936a1812125c4bb0982309a11cc8510c45062e7088e0f185502ce27682f880df01bc7a88f52801b00344ea823905fe26e2006c2391372031451181d70b2e062c4fc800d143e367c2d989011432286c0d587f30f5a142c4f082af06720b1a006d087096226e400684c70996285c4f08339142613e433686950496369c1258afa801b26e4062800d06722782006ca11210e1a5400684c91b46284a006ca11210e12c42cb824b142e133c3cf8631062a27844808c0b001a286c13f80b306f9062e11c8311137102ce19c82af0d362864169824b103620741a58a230cd6178c68b90c1100a201c0d781a70f4a1d1c8a985cb0a9a0ccc1c5856f0166062a11cc71104710a1e85c82f2847308e44ea828d0b72366a11cc28f143e0a1c508823913f21c4413489d509620a344e38a170cf20b74006827f06fa43ec148c27704450a3e147823913f10a3e143871104d2418c15684b11426133c4f0869b13aa284422a80c5051e1e841a58e6701d219d412587410f0a0e441718493061215944808c0b14350a3e34d8a1108aa03141258863067a1e7a143c0c501b2218c13483610962132c4f08a13142e05dc1438a14851b0c2448042398e2208e2143cc9d0ad24372134ce8920c5094626586908497195450c423f8a02138a0a1c1430a41003624385970b6e207440d8a1b143200344fc8a230a7a19ac2f186070fa21f4c3e787d90f6a172c81484df075a2cc468b84fd1a960f1c1a5816f223a0dfc8918171087a148a006c00d04730c144ea400d943216dc50d86570b2e288c2f1800d0c0e38743e887110f4a429211ac69b0562454a110c6951ce508660d687a50e7a18cc2a742158cb212fc06582150cb2394a10ac6350f3d082e2d28c7c840b308461942018c1a1a9a0fec2a50c3907de4028747058a397419941f59e2a0ff478941f193b23eb2037c06f1ea23e6c1258fa283b70c6c1848b0483ab006c00f80de839f073c4b441d381aa033c5c241cf972625820d9c5b703ad064688f80c9018e2aba0c6cfbf1ec2091c7e0416b869a0d5c5e64169885e20d20b3c251084e2bda0b2c04b008e056203dc07b2169057e1d78e2082bb02ec6ac41418b9e1d2c198413b8566205c732412f867a1e42094c0450105049e65d8d00822718e431e904e821b12f48494109803e00640e341018876181207fc3a707e903ee2e9902c81ef0edc59d40eba1ce1c42073c2b320c61ecc0e080ed0049030631586270f3d02f62eb826681630acc388908906fa0bc4025889c815f0e641fb40ab8042007406e40a9815203240658884815323540638ab2800f001c7b38f63047e3d92051c0a31eee044476840a381fa041c75b409f813e3e540838ee6813f045c0818ed4812b158c2a087be81273eec79580fb1f19023610b837c811735d46bb8d4c80e3019c121876e80d704ec5784061896a11b202dc2a30705015619d8a6a80a7070406d82ce805b009481383b5117900562eb899c8023193431f82f0801f17742a0872a801b1a542f187d480172d1c085811d176d001e0038ff3048e3f6a003c24b04863f62002c84510c22e3c63c4001801e3a4c0028f37001a001c797816b1e7a09cc79c80010dae433438a4007802203fa000c01100163d140038f41001e3a4c00080051e6e07d400a828e8023001c7a0800f1d26004424f86028023003c7498001000a3cdc0fa800b1e8a001c7a080111e7a09cc79c802d0aaa211c86686d7002a3cfc0068f2f02da3d2424c8753021100b60088f3d00163d140038f41001e3a4c00080051e6e40f40464011801a001c7a0816b02de0182006c00b1e8a014c00080051e6e003c74981f5072a00b479c80111e7e00bc00a90bd0dae003486681d304e60b5479e4011800e3d041cb802d1e72002c7a280071e8200041ea827307a63cf413a8010805b002c7a28053000e3d0400080051e6e003c74981f5072a014403586f72246155414381cf002b00bc128400b80a6001c7a08001000a3cdc0078e9303ea0e54028800b00aa09d479c806b002a448c37b82870aaa0d6c0e740158016001c7a0827b00b5002e0038f41001e3a4c00080051e6e07d4045805b04e63ce4005876b0d9200b4048400b800e3d0400a855507aa0e141ec800b1e863d34045805b04e63ce42e480711e96014c6b78d6b07ce0fe4227844d0c26024c7a481630a5e3cca049c4a50a522c2200ac00b1e863d340038f410116016c1398f390b92001479b819100a600040078e9303ea005442387170e3e21046998459047217bc2fd844f07f20fa409380bc811700040028f37072a) (ReplayFast.packedGroup 6 0x5663118159084a1b7c105874b06ae0c9c1868c3518f2314437b845706762884162855f13b620120acc2a51bb2056411a8c7d186a319c5928b7318a219bc158845721160e441a9c53f18e908d60ac8623064e0a943d386691bb21e1a0acc623064e08d463e8c79164a2dcc628835706762884162815910090c9e645824583020d4a11ac2a50a1619a434487e50fc640a43e082450ece0c9c11a450b964e2c74520850b0fc90b16337879b18e9056661a845718ce1df416287b5124e0eac35780c502b11da62608b14864f0b14285824506ae0cec1938c3718a6288c3b487b51b6e0f741d5873718490916162877d16c62dc45ba8b670f6a36dc22b892707562d84062815913c209145b7415989e2056211ac33b046a30a450a87b5054606ec05e8e6e846b08d461b8a110d260a8c4748c2a846b1df422b8927046a031429f855f1439142e162877d162a2bcc58c850b0f6a0cec22b892709e20eac4ea80c502b11f066348c6516d62c7433183570f36318a3dfcd7918910c961528dd9164a2dcc628832511911e9e1738b268e971b3c58e46f7854a376461a8c67164a3144158866f08ae1522105cc69041631ea285cb15164618ac589434d89d2296a0b5c34d160a0d340b58b4a869b142c1a69043164d11e623c82cc81171d2c37b8a6080e701cc045479f8622246228ec7030a3a2c123c8c2ff152d1dde6d687668eeb013c81345a38b4631823b9c4bb16c91dbe59284bb162d1d9e186832112611d8e4b8830916491d862308e688eb3359463345ef85c217bc2328463038206e4012471ba2261c6c5a54755820e03f475e41f585fe24c20f8c1f1020e07d458883fb08023a8a3a9c3151c451cf639e89188e9f3c9c0838fb68e970ce41a289e08e8f2a5c25d8a888e83319c39fc4bb18791c0e18887028e7b06b448046b38d662d2c1a089e08dbf1b7c5b94739a21208aa0eac1d5059d1cc62d4859b12d51cbe1a38db28c3f087430f472b85fe2c12393c30512611c5663c8c230d5e1c5462e47218ec222b41a489f88e3f133c843471d8536165238dc337067a22b238ccdd9212518ae2d283af0c561c3a1aec3af06ba18ae314862b134a153238ac43b201d1c3e6db8ce08e1b03143d7470b951e0c544b44709977e2a2c18789648e070c1452a4701869642a237ec3191cb119d633a8af282b301fc39b815907ba376a272c45721161f0483883ab09ca0f741f346f786760ce44dc46f5824a40dc3d391008de30ce46be46e997920c4454a46e3a10e385484446df96d616945b846dd85fe2c9236dc31914a9120e36884830c0d1b5e7618e168dab2f0c18f8c668d9f2c8c2d28b248d970c0454346c783760a8c16890fb04551af61868b1c8d770c6454746b386760cdc4fc46af986a39e46334687978e0c44549451d85fe29da163c2c70a3919d61808a608c7337ec08046358ba64142319c3b5016518be06a902a8c47188c83e8bca8c470c7c1828b248c27268c18c892283eb07d4750460f8b3228aa306c31915250ec61c383b08c07189c31788ec8bdf17bc167460181b21e2c32783588bff09b41bf434f867a0d3a2fec5d30f5117d63368e428be305443c445ef8c9e0b822bcc0d90af102f603f80bc8a9315243e045ed81b2415445e45e98cae362a2f2c2e30b7d17862ea87a88ba3139c29945cf8a7a16642a645cd90d227141a4887e8b6321bc1a389ca8b23165c1148591055200122d7c97118de167463345ad809e1ca22c5c2af201916267f081f91e05161e32686430b2209e42c5458586760cf443145838df628622c0cb6108762dc22bfc93906162bca2bcc4ef065d155e2ab86048ab737546868d631a45146e566855b158510962128e8117363192212cc791736169c4b8428980e60002108c21121e901a628d806885030a041448a4c87fb195432b8ca280f310941fe843f0dd201e22bbcbcf14b90e961d2881683e327640f88f5908023eca2b9c9af12220a144ad4569867a0ce4443456595b60c44600456182da38c22afc1bb05a11576138827305e1029e1f587590e4d01a621280a700d21b2a04bc0970e1d156e56a85011571156627b84f51889155e1fd85cc8a9728fc5268a5121822912282cd211a52166468a42c7890e378c25c8c5c855f0b1c15743e587ca34fc85a41798a0a05e2294c64f08c6119472a878a88e70ebc23989ac8a3b378c621441f883e2d4420c45198cd613dc83c451382ee12fc38244a5894a1f92286c43b0c11142e8218b748393067c0e4450984da360a27fd11b11b2031c55a44fb8b522f0a271c11b025d13267f4868121724482254d03b095112d623080e28953118425480e2894b1df44934099813201e2249cd73152d1236814888c887b33fc25f8cb4886710f421944898912256418a8a7e89130c6c188892888db2f642f38bda88b311243114447863e2ff2222c21704e2097a1afc35f17f205d44704441915a05f4460443d86360c44491443394fa0c544aa431397860c4c547443198060c4456e442f99de0ce41a388a6885b16945b5833d118510a61a3833d14cd02fe05f80f284eb1934321827104ea163220ec89f10fa227c19e8a6a882319743844409997633c2147c599051d07f62dc81fc880b19b46d743ed81361c2a1f2c42d07c9044e274811287d7109c38143e98d8a17d21f3c5d30e390f8e15385e487b7))) (q (q (ReplayFast.packedGroup 6 0x1cb613b837c816f1cb405b82cc902f0cec5a947f7a0be1fda40ac813037e06dc4084813a0c60b4406a90248f171e2c536833b13892046812862f0599200e83182cd0fff042469b41d5856a07523f7c69b0d2e2e9a398c73104c11f6634286228fab265c05584b48e4b175c39247618cba1d823e4d0250f8b14a4166476f8ede0cdc1a089f28edf282419d8b5a8e5f1cbc431834510e916c62d8876f069222123e0c349068623fa3dfc337068227b23dbd0c504551e9e10587918d0a00b20f0c1e11d091e2e19c834513d91e1e05c80de82b7011c025815a8eef409c17c476f857a0d142d8476981fa249a3a6c31912511d2e18c87498642246a3a1c1f112bd17de13c8dce8b1b19fc2fb81e70b191d063408d408e63364413146fd89ee312a37dc321109d1bde2cb86dfa14209ec66d46db84d60df2367c4bb09823232365c4c10976323a35ec3df1b311ae619b833f14d91aa6501833b16a91a76502833b16ad1a4e5168d0288d30acc77283c3a0da11a2105c31f0786082c5e1468f863e2fda33ac36f0a410f0e1e1859b04160c7c5e24669804600740e345a986322b9a285c69b0a15168e18c892484170d8c105837d05520f0c271c7310b4625a21e1c20b09c60f0c2d485970bee42822d4c5a905661c4408490e906c60bda309c2b30e2243a42a445ef8632146a2d4c5eb0b520c6448c45eb8d0a0c84309459185960fa22bfc34113d5154e00e888a8a930bd429ac2b301e202d4166452981b614a2271c3c3063e138a27dc62f211112d61e684b489cb31341ac44e389f6252225ac3bd09690f0e10584e31752078c33f859707850a5625d829489c7165c154849389ba275c74e43c385660bc41368e8484171a140028685084a082c34084e30d0a165c0f183db09ca0c64249420b8d0a0014342842509c6169462081e309c616943428597041612ec627845b0cfe0394280864d07850d3e22d8501069d123e34a8d88885b1a6c21643c38cc619fc65f858d0786176c24789c9160d138e342800509c61a043428597084a078c1ed84e50d7514a6069802489c714a4271432d88aa0cb2294cc3d0d0a109433f868503c6082c3a08319151e0acc62480e58a02116c17882f50696039472f450b8d2e2e7a272c2b3211234ec1a944e38d0a00121e3c3c71c5d12a61a884f90fb9120e0ee81b7044d0d4e72a8710860f24bc183831d12610c9635c8dea846b119c7344145a04e18ca016c23518fa2c945b98623005a23240a28c5d18a207de19e83570d2613dc09281f6828b31f46338b73064a2324628833d06ae0494354874d090a05143478c42828b265c26284b5018a0512192c8c9186a314419e82b10caa19bc6ec812508ae1aa43a483530bd500b60168235164a2dcc1928c5d18fa319c3c88c51090630d463a853f01b20ac432a83570cde376434984f70df6201446e8a210f4a17543918e370c9206943c5448385620d5c62886550cde376427b845706a62372192c2450c4508d61868623090600b411a8767030a1e5a11acb270906223c11a8af3163a00b431184a909c60c9427986630ca6369c3bb44e3846a2c9c3bb876705520b9c2cb82771d0912a658a87691632194c6ec8457024a36ec2728b1288b3174c22c4147898a12d20a2c145020a051a192c4b109ce14d429983250ede279c2544483861a00b4311850b164209142418b1d09c6198c36d876701b217b46d682d1059a0eac4eb81bf0c8619346e48277207e1642285c623048a322c186802d0c46138c1228b1b0cc61d9c3cb8dad02e20d2c3ee84f71631138e1868b268907130c58d442d867642621c8c37509ee140461d42df8ba6164a016cdd905be31f46338b2516e6195401688c9067a142c6284159845e346a016c2df164a2dcc63c8159072210b42cb8425000a188c3c884ef18ce19546ec80d90d8e14a42f682cd06b20b4415b82b50962013c016903f184637cc056874304d6084447490f9166e3172216c2df164a1e440ac80d905be2dcc1c88c671bb217b416883ab13510e46592833b0672288454b80d90abe0c244b842df8dfa0c34216839105be194c0ac8dd9163a1b3c44787a709621dbc261846116362fb406284e3163110b6186815905be1af459386cf05ce0364277832487230c345794327854643846ad42df861a0564579823506760ce427789d514aa036416f832589621ec43b742df89de03642f783ab164e2c743678a410fca1e943db855282b3056416f86dd152d0b7e0ac839102b239ac36d832505be130419343918d962c52192c30109250b7e0ac8d6101160b7c378833915322a1c5478a5509260d5c1c8832515150e461228b44864b115c331870f100223b454284f7018a01fc66b8a8c85bf056433a42c58bbe120a0acc159058a31f45928b7311920d5c19e8324858b05641528dd9058a0b7c36f820b0e9643dc33182b10afe169462784570982152216fc2c502b20a946ec832705be0e4421684c1185222ec285c1250a1515fe6ec87bf0a171d14354442d858a1da41934391898230da193c7a70cd21c62162c159058a1b7c216833d118d0b160ac82c505be0cf426088ba85bf13045b142c582b20b1411a82df06ae0cf434e88c70bbe231216fc159046a19a434487e50efa1f9c1528dd916c622645b382df124e2784062855f0afd0b165ba833d119508d6579833d111d) (ReplayFast.packedGroup 6 0x20cc7b84097838219dc1be827720ea133c1c1852d01be008404b86450759025e0e080df05920df413b899305ea0d2c0d285970cbe1ea405c834d04aa03fc0b4809703f2081c0838f9e831b03d4001826f15d619dc83a84cf04da0dfc298852d031a1ea412c88030bb209ac32682c90b5a1c7420d418d8c8a004c14d826b1afd05b651c893e82d325bc4b989630bea25a204bc031012e24c44b7897312d20b6c721409783e6016602c8f0d0b923bea014c9cb006226740e7809703e6016441d8edb00523c22099c3b914b61054759411d84ee1ca400e827b075903d600185be814725cc587896281333f7c4f48fe2812f3a6c0f98e9e8007000c16e8643059a43ec001829d103101c651b890a80633bac77940038006087c013c2d1007e1c1a001cc0b0bf207ac32f803107b2221c013811d022e041c00188df10da01c413482d103aa133c295800d052208ec29885d90826085c0c6407183d608740df82130706061404085311eba3ec47d080971f71009e1b38031110e302c1ec85f903d6197c15e807120c609a438882d103aa192415b84cf0a4a14ac4368707052208ec29885d9081e101c2098027042e0fe4099809880e3302c44383d90bf20a940f5821d037e41ec1c1904d11be020407a81851d7605a42988ed31e023ca478d8f251e0e3a9c2c2843502da01c2018cc0b0bf200c408e8111020e0b64051418d831a3e447cc80971e9d0b6644388df10da302c0f5821d037e084c1ec808105b227143458fb51f4a3ec47d085f31f710b660008f7d1ee6025c7b74031981617e40f58367006209a483a821d0426190c166899307b205a44078f291dea3c6c358873482d33d5c0858d451dad00c660585f9099e00c4051c29d052100c644385170d16302c0f583670cbe08740df907b07060df40048081138a14b405b88df01ea1a9c05189a51352176404e87330e760fe46c28443006210fc2158ebe8133272c04c8567064620b408182d91db90266372876b013e27240b4810301323b141238ec682d33b8476c8ee3070e05a24e5cefd1e32172478949c99d2a040c74b429185220df24e2c8870cbe020406f8707056e02ec836821d0ca226d61f4837c935326a44d2403181fa00c48818ec0935326a407e8ec707da3b224d6c04d009e0b424d4ceaf07da3ac24d2ce9501fa00024cecf231e3a172477f49959e3e3c0c2e48f2c901f3c84783880f1e5125664eb805f01b60b42461c47b01ef0ed446140b389da213c0598359076a034c07b8e7c92ab443487a82d0928706141c14941830a17fa46fc711036e237a49bc64d0751151632685430a8924be84488210cfe02e2492cb1f0b322c722c2ca370b2e221c49280e9187a2d94509853f0b0a08bc097492593aa090458e492396fe08bc513490f9a0205dc47b490b9a8a31ea47ec22f145123e663d8c3316462dc44ee8a1e8c13383430448f3a0c60b34025905291db0cf437a48e79986183c66748e5994e327c3078cb28fdf1fbc6638ba7067a0cb2470c1190b85237e0eb867b056603ac38881c704261522437c86f05a1221e151855f0376221c38345ab8b5631da46ec8e511e6183c47345ff8bfe0e0a089c5bf05ba190c089880291b323cc5d9870519d9231619688c491ab1664465c53d08e523261fb83e6918f14546ce475d88921d7240bc6650cce2f92060c0c121250db61b68606866b049419a457f88c202ca25ec895097a205c19b857e902f205c50048c381ee0b3245ec4d71c8d22ce19b834111f900565819067002922c66df9117035226da453c3370682278a452c9fb06762d3244fc0c9019621d244ec65f1d1921fe0d2878d84c2099c13890e08b5f21fc0ba8d6717e903de32780f686bb12f41ae44e389c616ba10cc345043118d622486348c0313bc30041fd8baa07f21fec65307f902fe17280be826344c401ec01902621a8401e803f1ab904be34b878c81371a6c0974071813601c204ac5e70129030631280c08277197c09d482185663b92365c6cb104121fe458817d11bd21be026870690db437c74580f290cf219c1a4833b1149219e4f8833d10d904662af80db05460464437887f04e2219a01cc0d90071226676783411eb5225644a89fd06762d3a44ac341066e2792449cbf917b61fc45f348919122281c19d8b5891230d0419b89f0911b130425d8b7c9117222c5ac833d1165222e1a183371149221e022803f088a088a43fc2a30abe06ec3bc80db10de020c22248638cfa19344319024852f0a5c133487d852e02f208cc1bb023209c4437c1bb13ed21a63ca879090cf06ec3db89fe80a7197c0298e1a88cb193c23284631caa0b3a3e2c65f08c2265c1e680d31cd115162a287c48a6b1e44159867f03c60bd429a87af0f21218e1e885948f5f0acc33f81e305e2241413687af056619fc0f182f50cbe03b46c38e548f5f1ebc87d822290c320541da85ec81ef0ad429480f7204921462ef87d1100a4354303484f8c9e11942318e7c909324a419c8942908f0d0477b48458b0e0b32420ce2d1c7d20f60a7825e8d731ae45aa833914f920e62618cbc8b37344c2cd8d1e82b7056c41bc257010920d625d84c119211a7634e8341066e27ba3dfc69b0d2e2502354c7bf0d5120ae2f38994903f13045ec47c18f82213c1a08848903b20741a3834510912076425834911f1206e15488198452)) (q (ReplayFast.packedGroup 6 0x2b82033c1eb06ce083c13881e3070600142fc80710a4e03c40a5901b1ed63fdc7fe90231d763ef403382430ac10dee28b8669084a43a409c81130f520f5c2fc85d907f201c480d901520223dac7f88f2d084e00d40fc8ae086eb250429885fe85b7000c4a084cb03c200b213acaeb121907862e185bb0426044a0ecc47b070d06162ec87a882d3143c04b90131e4a407c7f681f903b104ce08e80ff0e8504760f88c1e8233170c0e38121004604ca04fc003023205a438880b7013e16fc08e409f800605a416880db20c6192405b8119013e139c1a681e10996238413a829907060f3c12f409f82d20b440c285d7013e0e0c1be83cf03d309cc12f41e18c9e09a417c85c3207e161a04fc9d102d21c444368379012e143c04f418585320984139818506f505a6001811903c207a40b485d5021e1b7c31e8c0d0b8105a600181e903c2069408c865f0b7e094427181390f9609641be834b04ee05a20f4c1e1034a000c08c83750b7e0b6c26a81e903ae09645ff886b12d225cc4b5860f12dd0dd60c2878886470b1c2fc82eba04201c603885aa83d3135485381e885b71a442718207858e025c287901c83d3135416e86e10c8611e20f0c00303d2078410382a70baa336c6da8d82840f07040dc87c90cbe0e6481380e30996151408c88e1084a04e43e5825906fa080c13d907e83d306e4001829903d217543c48cdb030a043c32482730e620b3410383e683d30a640e08003023207a416d85d706fa0ef41cb820312820bac17185c304f6163a175c4cb08f6170c422416990d605a44b642db8372000c32f89430f960df43249045059a1d7c103c3b50a5107a614c81c10372000c0f48383030a081c81380e2840f000c35290570d3e132c0698475027600b20f4c2990006197c0f084e70f960e0c1be864704e6038c39885310831078614c894283ab13b42104123984a30742808c1a810f35fc7f386da804f062c0134003810e000c037d0fb05a1000e043800300de0aa4148411d9b3600b2037c08700de366c0c6406f810e01bc05cc269031901be05c808703aa08ec08e87110006134c26785b30a6221b40f082d110de07a409185d30c2a1c1c00e83f5001a01bc74c404d809a0efa08ec0870e22000c08e838306fe418c168886f0c2a184430c826b0c92190c32687070f520074022820704d234bc2e04207869612c426784e907ea07c45b088b9162630644768c1c8173021c00180b787c609cc66d408793ae021c05b80b90d22092c13e80030cbe081c6d682a9037e08a4016908910423a74175906d0f0d081e04380b701721a4440182b3005902e600184d305ba190c40d8802816f021c36f8002810f021c00180b701720b6c1be8363005902e60bf8206816f021c05b80030cbe06ec2ea83230496170413e87a906ea1e0c2b880b900590dd629786ad08990c8e00185d5010e0b6c05b865f20ea0df431e83230a5e0612043c2db016e000c25884d3099e16e4298811d06fa0d8c1a5832303c2200c2e982b5010e0ee40e3801d07e207c445c8a0f16262d8460c8c1d06921bd2191c27b0f050b6e05b800305520a9c30a811d03c21ffc005420786ea41d20f0c4d3099e14b440186490dc102de05b811d0de502de001879705921e2440140a38892185c29583f3059502664b1896112e634c44b8405983e607e402c40318062081c04c40278146009c0f981f91e0d009e77a82071fc9000e00189d7004d000e00182db1d4a02dc26981e0816f0b6c05b86c700063a9416e89d303ae190c83181a507220dfc1a5832287233a940b8832307222c841ab8b6e8723236465942db816e3764443800310ce0b6a1c3c26900590c8e6ec88670646239446e87ef065a239a191c8ef168232bc5d786f519d10b6e7528c3f118a30c205bc0031d4a02dc16d869103c3156c0f042db8b8602dc2f28690816f134c16d90630c860b742df82db09a60b44383801d20c6193405b837d04d60c8a05bc2db09a60b44383801d20c6193413d80b686eb190c401432384de0eb216dc1a50006134c639896d18c60c2463b8b210c1e19ec635811d0566044c13b82f285b339841df425588460fca101c26b0e59000e32f800313ae418c16886490c86193401f878683f73f4c0818fb68223008400e80de8007044400186850496134c3d381e1823a1d3a088c0030d0a16ec29a85c28007000c088818d8e2200b2099c26f1be104464eb8003023a092c26981110e9e109400281e100d6083c1bc82ef0059047643682b311e504460888711000600b2088c1110006084c2dd802d02270acc33f85488223000c2e140b98cbe24ba014c4d3049609f2001c00312aa00a44e981d70d220b74258864320c62ffc6a1811110d6044c05c41118d220b7431e864320c6350c166804b01be17fc29687a904b2042207fc0ff132a07ec01840ff841a07e42c48ff10b923faa014c003005216fa037c06f01eb081c10181f91fa901be0f8810700de240a05fc531070500a601480bf04f609bc1be40bf85a21c1c00e90630c9a02dc1be826b075902e6498897312c625942e3895e816f09dc1d6409787220dd42ac8c5e8053000c07a818d06fa025c13d8028812f200c32682c9023900a600180f50cee06341be827720ea133c1c185270a5a14c432f8097059a02dc32480bf04e60d34361813307e600a408881071efa) (q (ReplayFast.packedGroup 6 0x11c152811d0336047c082411d87e200c63a180310239047e02381a509e2106c0b283dd023e055449f816d0f46177c7388a2302d22dd20aac18d1439024e02482b70c86193c03c80530006205414881a505920554605806706fa0d2c3dd82ad04f6056c152849900e2024c0b38105030a066e631858316d506160c28c7114460e8c63b41858c1e1bf20b3cc5b18be31543078c5682b7190c327909082ab22f41e885ba80930adc02984ef01b217b40598135009104ee57a802c80f30a8409d815504d6014c001865f02b60b3406780d502ce071c0d080790f762bd424e85bf04de02620b3c053059a0354067826b034a000c32f8815043a08d457a80051916135c7f7879118ce31bc5928c7d21a231e20adc13b04d6000c321864d056a0b240b381c708a216b4023815b0336106c01687bb093e07c40c2419b827609ac321864d02ce41940ad4185830a257a0c6cdd916de2c8463b833b0e8a325a0c2c309162505a619d833282b7056c2e185bf04de35fa0b3c643043a056e16e802c82ab014c27780d90bda0b344d680b3056e20dc6ae413b8542014c831864305a20354001802d05ba0a7413585bf04de218a082c8f918e5014e0018941138e014c09d81050f2a00e408cc36319b5041609d80530c92418c16689410006271c08c8275136a041401c40539282000c09d805302a9028e2628147073a12d2029c68105660d340518053028d055609d871100061a04159894102aa0bd432f90e903c611a432f8147095a0e741ea415580061c4434082b30cbe03b44798461028e067c096413b9282000c099c9c7005904663249063059a09d415089b482271a8434f80131d560952082c645041e0b2c10e9065027232fc00240398b8600e207bc5910025016658a8513163100c602c80308187144451e40bf93ce12ba051c8f3050d026633e8b850b2901be017816680cf279c74580ee8073109409c40358072322c13e400b93ae01ba001c0030016275c16840038016000c06a805e8017000c005803500ce09142674067918617b201ac00300ce00d447484eb03020b440ad8cd6806b000c06a803500ce23a42758181013220dc0e1409991d2060483186491eea1ff40618eb880cf000c00584cf09de03642f68779059a43c432487a904ba357201ac00b0006091426a400b800600d412290750c860b3406c818b210e21b4171800b013100d60018067014602cc12282c704fa0634027803500160efc010839b005a422409d80050173264c3a740b381b203da051c0670006020c1dc86eb01b218043ba8358813317e40388f29020e3ee2033c003048a00d4005818d00ce00b40a580050645019e01a800300ce15e4125827d09e2296c0058425005a0c8c874811280cf000c0058067089e0cc2033c0030af2092c005803500ce1e44105820680cf112c38a40358016170c2dd814b0059009e63c8c2308763172005c0270006002c01a89ad00ce133c1dc83bf11d2374c1cc82ca80cf020c06c80670ef2230c16685b91cc6192488740358006134c26a88c301b213bc0c0815521e204d2005c0270006002c83a863d0c86374c16680d90771002e01380030016026406c8601006a0d6204cc02704960ee413e85fc810713bc27883b8804f009c00185ed099e06046d04027804e000c34885ed0dbe020c016829f21120314348824b21d2044c2718f271fde07e404c4083804e1a440c64027804e002c00185ed048a062c13e85e10172020c2da83d8810719a41e940278016000c2f68245031609f43d4861506fa0d2c30585e10172020c839817f210e41d45ff86431c02009a041c0030bda09140c5802d05a6422407580cf01063954109838502d1002e00184ef09d6133c051908910da002a051c0030d421a9432f815114621fea01ac64708c6013c20883bc8007000c4ac8034813f26b41cc87c88107048408985c080cf0b74348864308f60b3201ac0350e220b4400181d90006250401a90630c9e038c265818c806b00d404182a900ce027c11485b90059027e13b8dac8107027c01a89410146013c73180810105028e4a080670006028c071864120ea00b2051c9410006019c26580798ece1d8a033c0351282027c844827500ce020c03c8e628107174c3ae40679282027c001806701c61904427861280cf00d4033807986c636b2033c0031282132c01a809f211209d431a80d301d6139c32f90e90cd22e2c08985c109c60fd4033807910d603c43a1407982720804078813280cf028c05f4035813e01e40018941006a013c03384e7023206dc05987c9010617641cc87a90326004c08283e906f2065a08cc04f00ce197c1018729038e11dc0d0904b04a2109409c819f0f221a0c4b8811910d501e60018035013e2504033908709ce078403c814b000a04e43d485d9081e14542e8414b83c6044a03cc003013e250401a8067210e078484490e9084a044c2fc899300e23ef40838f2c80cf139c23d82cd0c92230c0c240358006250401a80e30c8241d401680e30c82192c32384e720ae0b2406d865f078e066c8134035800600d44a084cb005900d616d80031282139c82b809f04ea0dd426584e720ae034c28b837b00ce0a6c20d85d90f5241ec09c823304a6064c0e6824f0ab600d404e86ed00f1019e0f5851700ce044c00285f900e2406c80a90111ed63cb42008427006a) (ReplayFast.packedGroup 6 0x55c1c2800306ca07ac228815b090e002c0388f1120023ffc037900482b703bc00183650a1e06320a6c1bb10f9020e10d8083072e053402c85ed0006008c077815702b606ec0b3415b8476056a0b4c6931a06342468284db19e50536001805901060e5c2f680ef02d216ec0a681bb001609a40b58365099e127c083c0711e22041c7d5414d80b203bc04183970bda05a400181d881070164001836507e6004c0a6865f010505361f9802301de016400185ed03e2412411d81890a860534099408381060ee406c855f1ced07c6327893683b3008c11d818982d6056e1b28193089601c40ad86b3200a3ffc7fa81f103ee36f41fd86ed141d05a62db813282cf002c0b3415b82d60a941b286b300e207c40fb8a4b1b7a3ffa0abc00302d505362db8d4881df000c1b2805901de04d40098221102a0e5c2f682df00061f641b285f907a2302c58081d8826b0e7c40a40ef80060d9402c8221026a004c16f80ef181617e2077c00306ca04d400980590442164c3ec85f9160203bc20b8059044213c40018189102a140c0ab40ef80b217b40018189102a00842a18ccb01de1344537815a826b088402c8135029a374c31e8d96829b01640018221102a1f641cc85ed160204d42e9836509ae322c72b8592826b016400188150fb200842fc8279026a05342db867702d105360018365160205342c94135826a10340c48eb8829b19241e4814d043e418a110c05902660884114c17f1b2e190c16680d902c9089e7d481071e1d088609980590442089c1dc80d90f99089e2f68d42844304cc2db85f88437302c09942078d5222544488bef040d064e32a8192840f229c4524203996e32b465942018d2a1b020fcc34310e107de6308c6518d22c741108bc283e30a946178c33186e2eec1108b1483c316ec002858a83b31334537850f005a401a0e8ce1700f1070e5d18d11180634547b68d068337385c82d8dbd1861064e32b8e271246327a0c6c09700e2402a0c2c35502ef249c84141698a8641946f4400d8bf201c40068fdd1fea091c7b44167845609ac11341538c3e186a0a8c39501e502fe05f850482770d241a088b4824f05dc0ba8bfa8183180c060405980160162091c1f102450166001818300b2049c16682b70266271c07986f2824f016409989c721be000c0b3411f938e188a07ac3d901e90166001818700b2047c16682b7024d047e0058003030e05a202cc11f09ae04ec16881530006061c02c86f28277047c26b813b007e054c383413b8006279c0a8412781de04ea08fc00b0006047c0db81bf024e05420b6c53d02a9047e001818705a2047c0058168823f002c1688003023e05461b2818702a1047e08f90de82d3279c035416786ca05460b5810382a2045c0818eca82a33e3c0838ede80b3133c24d836502d601640c3815080b301641828b4b17822f340fb8bbe80b32c6c02c8af282cb133c26b86791b2d056e7d381031f89055632a8cd482a7087c6a14151a1da11047e3413b80161bca099c0030c45049e3e387c8823f131c311411d927e320c68c40f79b860d5207ac3f30751029e6698d01197212cc05340eb9a46385c68840bf8b36167c2d28d088163025400940a79a4e322465c8bef1a2902562fc8009043a086c09c40938caa195c650404980922942043ccab097e33ea029cca1124e3372024c8f7121e32241a48072805b32ec093840909ea334a001c00b00a600b4001803786c61e82001c003005a014c86b90890e22012401881d7010e087401b82a7012500de01687110006014c86b80490062075c8448087043a16fc049823d04ae00dc136905c806f064c1e88095073200da04ac237090e08cc053845104a5024e33483f70595021e4da814f07050126029802d2112012404385f10bc1012601680eb0566000c02990d70cbe021c3ca9089019e019c6c385bf03ae0122043c02d00061a041b180b080f3318c6358c73218231da024c5f91916135c049800505d500b600181330006014c0168649059a03640188af50092412403380790b7e0a9c3c4814f136901e631e864707a2144405f40498006014c0168649059a036401880d520c61a8431e869f0092365c16c86691b42053c07b8ddf07e50126029802d0c920b34350869f0bfe053c07b80af07e61144211403189ae00d2016c053006200b42f082a70f12336c0a982731d6500b60298003005a00c457a867900ce0124010801d0b7e2e141e8808704f60a641be4067902606e40e08810809306ec1518290806301e4024837d04f600c430e86bf0c4100c603c804906fa000c029827704f609cc0338597005a0dac33c8dd31b2e0ee4226803105a21ca43348047023900c61be838300a6000c13d844d06d60ee483986791b2e1eec13b827300ce05c41a580d5029e00c48318669023900c61dc84b10c9e19341649025012a0fbc01840959bb20ee433c84af1996003415284f307ba3a6404a811f01ea25ca08fc7dd210a19bc04cc33b15e5025662c8c5f1636315c4b3866f03a20252024c0030276014c02482cd01aa0364067906300f2000c32f80930cf21eec1c1837d0dfe05440a784510dc2047c36c83710b7e080c24a827b0131047e56c841b0bb1024e32f85c30b7608d440a4049800604ec02482ad00f2014c0018597012616fc1be8067069609cc13b845104f6218c00e89ad1026))))) (q (q (q (ReplayFast.packedGroup 6 0x3408f867b02560acc0698e2f1c7604da08fc003008a00343ca8721023d028627380a0823f31f4705811f02ad030e6ec81330caa030a099c13b0265059633d815b856623cc71d82f482af319c63e8c4318a219540a8c501040104ee5a48d14826f1c44006412ba1120032010c0211a1904166648cab096633ea061d0590aa2210c29e8d1880b3061c08580588163304c6018105181101ce1a183371151016650588b517a6041c0394025804a057405a84aa808b21a429a8044809b1a243f287a51c9a1fcc6354045826e082c05880c300b2011486b84ed0d02174c159865f2112036c069804d21f6020409583b508421c4456c81390c32084c1f482f08257009472a81dd0256120a026d08901a6036c27690d706a60ed40408e50808b000c05881370416030c02c8045009a12f43428ce30dae326a079cec302a9011634085d305661124022908920c6227406a815300be09ec09c821305e1011627485d3008a422407981111191013609b80590162030c2e9820b05661a14026906302ca164c018821f1d0d013602c80b10186174c09b8165008a197c3508468808b4224088804d02ea377c02280de80b302c406181370276435c276800302a21124050805901b603cc040863480b313b409b90d7016211242e980af00b1054605880c3026e04ec34284d52112036c02f814503ba06dc6e8414581b60514294413b8162030c3428003027629bc22484e902f104ee05880c30ba604dc15986850006134c09d844909d208e428480a12112033c83182131b8104ee09b8003211203141599063034a082c1c586890fca0544354813a82a30e2c34487e50efa1e9449f831f112504ae30c8222818704dc15980030cbe054486b87211bb2055c23080a302b612c484480d30e2239f40c483970185028e34081470256028c482801282b7376410582e721261994638415782ae04dc0a884b10006435c0bf873f1bb21c84105815b036e06fc81380e30756194c4838e2b18d505fe6f18157826e054486b8dd900061c84105815682a304dc001815b034a422406281511132000c09b815b034a422406281511bb21a1436a820b000605fa0a8cdd90416081c0a841798d0a12c477b8a2f0d9622346c682950d9e14cc1a885e7045e13cc4e04151a12618a43328155088d02e612584d30171040e10782130c3902c629a8137020605e40a8871121ae000c3908dd9211206dc069868104160acc32f8189013e02c40964189834a1184258820b05661a140a382f90d42291c29d81550eb105e60ad81bf036e06940a88003026e040c86b87210416409c6ec81790756416c39f41798962038c41c81550a7a130c347408381a6036c32f8025073a020a081c535026e000c105815102061a041599063034a062c0bc81890ede060c34e418b8d0a000c36a4189800604dc15981510416418c0d28dd902fd060e86090c70d4505e618f817882ff055429e831f103d05e62608bde82eb02ec3a041038d0a0a544468ef7145e20d43658f6d0bc6040a0abc1572125056e388813682a314d409b82b320c60694105800302a21aa428590930cca111a0a8c1510c52189c332869d02a9054634488b70fca1e940a84157863e205a0a8c76f0d52320c34e414d8a7a15ba09dc20b0ca61e94366862d0d361a5c285854f170206943868602826f000c3ec413582fa05d44714127824e041c0be88e2826734346428d071a2a371466f407b981e23c403d817919f9048e23086330a522c32085c13b0216282a08fcc750bce31ba085c13b03f1041e09388b4820b303c1d18a0a820741a46fa40f597060cdc5ee40f388f60132057c0af083d01ee607834311e101be03d806e809b044402640ef8942353a06cc4b10e260b1a050c1830a71020e06d877680ef132c3e180e280b311941704021974608bc51f400d80b2003432f802100ee020c07d863d0c92365c16680d909a6231a041c003001a016401080a1037601dc0a8821b0c4616e41288d970c860b340b583b90c7e19040bf8365001603bc1fa808281df0ee407a40b39962225465c88971955028601090630c86365c099409d83f6042c08d8f968043016440a800d013a271c001821b001605ac01080f306ca17e4083409d843617e400187d906ca2c040f040838206053c29385310246089a03dc33b06822d7203bc00d0006047a006c059001a2052037c9f5066e282a006c00300b20034114862280d33e245dc400d81de000c02c808304360534519800d00de02cc0b5807106ca064c806806902b501be077808300b2003410d815700060d940a685ed1466064c0ad807100060d942f6814d201a01a60828599124a00ce1828bc4805714f42b687e90a9d0036077808300b2003410d80b302ae000c1b280710056133c0c590088057007432f800306ca0e6400985bb0cf21bfc2438397029a28cc0f58ff520064004019821d043e0b247fc8f111f1600ac050807a80670e6400983f9026e0af40f58fdd031e164c20b840f1ed2401404e803300ee091c0d84051996223f45c1400d80b217b40ab8083029a28cc10d800306ca064c0ad800302ae01bc0418059029a086c2dd859714661acc00681a503a10036001836500b204d40778071200605341fc82d1001a43140a784511e223f24288900500a201a48054167840632a46a3415b8d5207da037c0ef0436) (ReplayFast.packedGroup 6 0x6b486c415785ce052e0068a988293423c3dc413195aa2ad41ae8aa481e7003421740db86321e4438880db026217ac10580f31cb6198c19081b71252246c69a87e50fd62a4c3de86d10a7e055c6e440f38f221c4406d85eb026204fc48e8321098224a4315891a81b704c43c8868503360c643c887110e5e1e4438880db041603cc560866709761c62079c7910e22082c06d86950ca60ecc17384850976046c08a8a9b10f605244df40db8f22082c388813f01b6173418c8aad15be03be26082e681b71e44388813f0262052c2d880ef01e618ac06d414b8f221c4409f820b0632052c17384ff01822ad2098c791016e1c44098872f032606a472d41b7864212ec48f41b18f4a1e4a0d4c31904161a143a382e681b70c6406d4193841604fc0c941318f2202dc105871102621cbc18c86850e8e067e1738a988327247472d86630bd6064c079870f0e95064e48e84c1025504c63c887110262064c09f872f0d76082c18c814b05ce13fc55a8aa511962b9a0cdc2a30ee2066c39c822283370a8c3a881e883270aa42da84dc827f13143ea413187c60156139877080870384173909309fe3692020c72f05cd00fe1ac84e506520be201ed06100a90076231863280370174098909f0082006c1328649007e0b3c350864700860b846ca885f047637fc702801d0d3e377c1fa8e091af60ffc01e8dcb027e2334117889a831f12dc196418d8162072a0c5c21308890626336835a82ff293c12d8e8c82b30564551417990ee37845314175868e0ce4426416988b613820b3c347067222aa0b2c347067222820b1c2710b7a14da0adc7a5152628ec29f87bd02ae2a520accad306ba2aca0abc5df0aad054e55083af155d052e2608a86826f379418b8050803313bc00c80d71ab902ae23087b109ca02aa09ac997079a118426280ab81561d0406e4133948229242d4412f956a2acc5538dfd155504ae1738e5a823f130448e411d8546002202ac0551385045e214887a82071bc453040a5814a058c85940f781ee0c5c180893081ef24641858a5481e71304077c0ef068e0d1443240ef937a0d2443c40db81b621da075c66310a1036e1a483471375030e006831f0642257205fc4b90f1d02ce06782b30cbe06e4317812d074a1cda02fc05f0ae501e61ce80788163003432f86e6815f01444c884b91341028e183893480bf0a04609828100bd024e5e98c0f07be2fc203cc19f0a8d01ce3f98ba6808f011c41b405f8506282a02cc1a902a9014e22b8e7e80a3130c25d8988808b18e4888400f97ba0d0c46b400d801a01143d7800e8093036c3b04045801e052c006402180e622d419e8b5c801f003c00681d70cbe003c0108679008a0dac0018815001a0acc3888d970f2a0694233859704260bd4178834b012a0bb429d82a500e21acc03c81d1025e2dac1178a18808b04dc0068045001e008433c815a808b003c1b08020806b132c8434021801e055c00682b321121c4406780a2801f197c010805900a6003415990890e221a0406a81b7001e011427d84d700be00d42bb83a10a22129a022c0490ba61c44159844900a2054c13d82f0801f000c0228059001a1c440d2879507fa01bc67580b1000a1fe407585c5023a003a029c059009200840228003001a1e548448711018a0ff40d28053015e29bc0378093016632e2057c5d32112033c38882b3113a014431e8e2e80a70abc0298d2918262ed45268d111a46382c1a8815880a7014c5058c03182e30245ae8c0f190608bc1e08e3480a70abc0078053015e02fc6908d191c160d4468d40bf99061e8c3d690290a0e3db431b8a50815f0abc0078053205e0d442a590c1045e3462029cbab13ea014c2cc8a0d1be9003e5d18d07147e3434142800e812733ac07b405980922184010c0210126047c09b800d05661a0402485d311e601643d9827b0205024e010800d012604ac06d81df001a1c440db86810092174c15987950cbe0bc417a80810246230c48280ef03a9024e09b81bf001a1e54010804909da174c0498449010202bc2114093808a000c0c382c709aa017c287802d1fa2045c7924051841e084c22c4021800600343ca87210566011467585f9055e02fc340855d0042014409b81a50ff2422c2e29029038600140494021801a1e5415980bf0d02157402282af0bf2000c3908ceb000a16ec7488ff7148e008429d80f2817f04dc0d28045055e17e4001800d0f2a1c8400285bb1d1e0abc67580b10ff2422c2e2902900a6070c04980bf1c163bb2049c11d01d5014e5d58ba319062ed2024c049001a0acc8448711019e030c05187bb0006003415980490e224224061867b0f2a435c06780a3138e367c0d280c50962081c6ec81d7034a165c109819b05e20d2c09980530cae18940498c9918fe37dc0b3828d1949014e36683b3100a122c6348d1700a504ce0b48cd8818700343ca80490e22069486b80450006030a059d0350165030e357806f0185028e33d82dd042638ba044c66d0cd63302024c00d0f2a04ac044804902ae1a04159865f00b21c4441088f30422083c1e183e90f65016600682b311e60bd2028c65700a238e2024c15706c200340ab8dd900061e5439082b3008a197c84480c5011204cc32a80a3030e0164024813502ca2eac475809b19c9059663a8c230d7a31420abc00d023e055c0b2871082af)) (q (ReplayFast.packedGroup 6 0x396a012c5d704b202da011c65d002a2ea436f804d0546077c011867f0416396c331806108c2013c05b84ed00ca04e41c4860d03760b142ef84b110121a34586801d09ca13cc012404f84fe19fc10586ab009e12c402a4061802a2ea436f804d0546077c13f820b026e015641f860c809b434c5d4404385ce02840814023802a2ea436f820b004609fc15181df014a1994021811f0d121fac3688d510bc6396a021cba900460a8c052853d002a1b7c0ef827f0086082c34284ef1cb6178c6a887d10fa61e943f3854d02660eac06c40238086008c5d480150dbe082c05e804d03be029472d8665021a178c277837d070618341a58d2b1a3612c409b822d107a1ec2026cba9004600540ea822a8087008c5d480150dbe082c05b804304fe0a8c0ef80a51cb614f42f18d510fa21f4c3d287e70a9a04cc1d584b1026e15fc08f40439752005436f820b009a077c0528055023e396c021848703a1015600a8ba90dbe01340ef8685004602dc2eb826102c6029410584ed1cb6015424380ab03a1015672d85e3026e07445bb84f912cd013601180b70bae099c00a87b680472ea400a86df0232008c151804c8047069410581df004602940e584b1026e047c340846109de139403e8e5a809b04645d4804d00aa28d2026c01517521b7c08c81a506ce08f410580610cba13bc091869f06fa045c3408461009a0be470982e500f101362588133009a1f9431487de822f06941c5811682470464105823d1752005436f836700c213bc32e86df041604a43b84119802a2ea436f812305460462021c01517521b7c0214129812a1a9a091c1a50416077c35580a5039612c409b8681023e013e32e87b106561184350804f0391029619085a280c3018424380a48233250c5d440ab896202aa08bcde30099028618b817480fb3fa40c1402983ba06d4112401980fa006200ac11900061a1408b813d023200a42e081e10e2206e40e0908900260284067881103a60f4409184490029048e1dc83f319950286159809f91e6044426440138baa1c440dc90890eda13140a3810f024604a404f9045002500a608c86850cbe04f40f085d50016028486b80291d1902860f481190d0a1c4484480a109a6092c0b240a183d2046433f81e1027a175406186630d2a1c440dc81c121120acc10587c9021e034c717855d0af602841da8d2504ae18d2050c5d503f612c405081290c32098a0fdc71b212507ce15988f303ce36aa0f8ce4d0da607c209ec119000607cc34081190566418c0d290890d0a045c10580c30cc604f40f48c8b09ae002c0fc816504fa02cc0bc41f99c9a1c3c73d41738d020acc83181b92112044447990b901cd04f634282b320c6069410590d701a6036c2e0800b0092061c0b9819706be04f470b41f38232000c3428117023207cc53782b320c6069484480c50416030c3318a411c9a1f943be81f183e230c20fbc0cf002907ce08c82b320c6422402581b90f92435c32f81170d0a01440f4855309aa002c13e4051864201420f8c9272082261c18e8be08233078408b86850232297a0f7c5ef100107a634281170b81078608b86850b85043608f8a410fca1df43d2891d0cc61c3c34a810d21260b043a441df86421d320b2c2b30cbe19fc47988211b5602ec2ba821104fa1942086c91d02ca04342a7863108de0b0c3a44117822e07661b1877083ab0df486281e882b309cc0784153801a2d0a078c1e30cfe433c63680f08287264c6d5403fa04e00fa098c0b7034a436421788831a56393433388da825f084c13883e2822f00345d440a5801a029409987e50632056409881170f6a07440a940a5801a0c645a24061801a1a1453781330fda137c3f190290fd61b443f2877d03d60c64098815900c202940ea8aa0822f2acc55781d11569010e1c5820b0d0a29bc34487ed09be1f8c81487e50efa134402181d9028604bc08b80a912262afa08bc20b022e107482081d52235076616081d882872b445738abd155e220427c81430fe107663be87a50fe6153c4578631068e0b0c23788d083ab37f40e8401f803e0ae40ee8e2e83a329043f586d109021f943d286630a7a1fcc57e8ddd1aa6178c2b7856d03de44641f540238046357a052c57d1b6e3054201850d0202444441484370149018655c8aab00c22a720e5d0311491070e42a833d127906fe0f986a2837729043f190290cc61e6c84e883e83531fcc24687a2833716d436f41698a0205a20bcc31f0642252a0abc4a51481036e18f86fa816f02dc38880da82930ebc23840b7816e2ea206dc0b7060e02dc342800d14a502de190814901b602dc0ba871110960cf448a40db8642036c05b81490e22055c72d820b09860b9a0b2ca9d062e25d20adc53d0b8a172c6ab87f282af0c6449041498ece02de0a4820b016e00347354149816e0524006831915bd05260a480b702ca0034547414981b602dc6b282e681e703cc1a3834510e503ce4448349139d02de18c80b70986036c0068a8c816f1e9c18c814b02ae036c05b8339068e23040a4889b068e0d1419c8a410fda137c3f190290fd61b443f2857d0cc607ac1b380f3080613f4888850d101a0584835414981b6055c05b8347118229043f684df029222fa05bca410fca00343298179016e29043f586d10fca00340ad40b7816e055c006872e82af1e9c18c81568327) (q (ReplayFast.packedGroup 6 0x18618a8a7680b706943888011005e22c418d873c80ab015413b8d3b1c5d01564c982f28023004415090d2802300bc0eb90870cf6016c2df90d304da09ac008805480b7421c267836121a609b41be826b00f9015613682ef04de4232028c1d70b7e00be0068001005e016c6cf8b431b3e00343cb8dad00a201541a5819b0dbe1bdc2ea8181025e0c9c0d28061127e1e8c814806915de0ce45dc406980c218ec03485e706722b92030ca9306722ec202dc00d005e3584017800d0002016c039802f00b600346058071085e1cbc3b8834b00c2040a039c051054623a402a405b805e0034000808b00b62a5c017808b0672024402dc00d1816075c84387710bf2016c2cb84b1069602340b88073152a2a346f685230f3a1b4454c80090c0901ce160833900e61eac26f80a11732160429140a180e61eac26f80a1172e44445bd40a1a1822dd2039c93f00e502460008b72811700bc006808a800b322c26b8004811b1dc408e85d70dc21ab402d408383ae023403e406d8c5214fc69c9078805f01b4017407d9ef237ba038c29d11d101b614e90d2800b00142dd902080af143c016901c808716ec00284d5058e112c0139018805f054c0d98d9f001a07ac32a86e901223764041807100fa1a1c3fc86cd0cd6010c525820111ea090429e85cb0fa22014036816f1662181c01780571c61026e3e88805005d01e62ef80788123166403e408395320c445e6407d95220c445e2407b9c92052203cc66d02a1007600e80d1076e035c19740758f461e9481487d1005d01861608339068e059c86088a280ab15a453983471151014602889cd067629ca028c345067227d2027c1ad02a9013627c828e80871a542f18908808313e433a8380807f0a6c37c8420805f178c017403d8cda13e434a8e071b1100be1b68d16805332241d78cb8804b17e422580050b760abc013901a802b33ac6c0807a800300a40018001004a005401482450caa0c6408d8115098221e4554809b14c900060128001005e0c64105803c805f00a41228014804b00a400a8001005e12c41228025038a02dc00e803f079a265c06e80b5099100fe18c81b6804b0054014802f048a195401283190236045425d887b156e026c533402f802a00a4000820b064200bc01b881d025500be18c8015005200041058245004a1cbc1738ac1005e29d200ac0290006005201ec04109fe2ad407980c0802b005418c84c3151900560008015063226e200ac0150632082c52087ed09be1f8c81487e500520d9c00082d305ce10b401e8a691046209475a87b921c613dc0bd816100ea200200ac0010fee082c00a819e805f199c85140298002082c5d4800d018600bc18f83210f8200a4077894c805300045d4800d005e0c843e0831f0052082c01f8147075638ac4ab403f80020c7c5d4800d064200bc3e080c30cc61a5410582d7129d00be5d480c3001a082c86b9089018a0c7c190894d12a213040ab40299752030c34a800d0002082c01480db063e00bc3f28a410642130c4a9402f8caa0c8488588fe80532ea4061800d0416435c84480c5063e3e1452087e50efa0c844a6892712a1009634083cd132e037415d80ed05ea078c09a40238f4a08646e38afe802b0d140c9400995c62a4a000c00100060024000871103720694844804b0566197c00a820b0186002c09c80230aee14ec2a7847f0fd6290418f8f5a80471a1405c400980021c44844804b0372409c159820b002a008c00581390006030c34a90d7001a036c27381a5001212c4071808307561a0482d833d0ee5008e00080030002003401185d70d4a1a7c06187110372069484482b3004a435c00484b100a21a0404140238002030c3318711034a4224159800d002a082c01190d7004a00a434085930272157488340298d0a031453781f0804b000406186630e220694006820b004a05e2011c0010186198c342871103720694844804b0566005410580230052037c4798111017600bc073834b1916135c40084f31c7900be0c3868514de1344726835f1fa500a61fc81870d0a1c440dc81a52112012c159865f041611ac3e48145076a12c4726835f1bf23f2c00584d51dd2121c340802f07422b247e68fcf216a44141d840238002030c3318711034a00341058179004600967d781f88047000400680c30d2a1c440d282b3002a082c0048051001604e4523853b0e360552004c6630416393444590d880032ea401182450002002448e801517521b7c0ef820b1cb6183426081ba801300545d486df0002077c011820b0c1a00242eb80b7034a24fc72d87a501d5002632e87cb00ca04e2000cba90046005436f8367041607ac151877111d20d2c00485d7016e364413981a5004a038400080a909fe198c72188d280030b4c7c38f8300020fb439a86c901223dfc10882e90eaa3dea012c20b1752008c3b8834b0012005436f85d7054623a409f8131096202dc0de86a5005200fa004cba905460054249802317520a8c474820b002a0094070877106961b7c13985f904c21cc400481a509d21a9c6d484ff015243040c840258ee219743e58139218a4112011cba9009a0a8c011811f002a1b7c0ef827f0416015472d40239752013415180231cb613bc00a86df03be09fc10586850c1a14fc2ef883f1aa203640d887d080472ea402682a3004a008c08f820b0086) (ReplayFast.packedGroup 6 0x400a90d70e2242242688a6f034a031405d80c100ce019433f81430422143c0168057051615ec05983a5203e029c80b85df01260c6c4d540c180be0aac02d8ffb0cfe16f200ac0190116002c00080210e22069484480c50caa385c00a408d8bf2023205dc0bb1a5102460488c088177304c67f8cb500a2334205cc187024e3f0a055c9ab01530c6c60740a5a1120062047c711003102361578ffc8117000c00c40798caa05543fc86310a7a1dfc655810508dd01ce04283e880d3021c1aa8caa80cb435c53784d10b7a015a030c9b30b3a3482029c1ad068a085200cc00b0002006418a8a968033002c017800112e1002e33d800b20ea132c4e3865b005e0064023806100a601cc03485d5054e1e2447480650a5a1a9c070889f032901ce4e3867b20ea0b742d98047096202940398315151501ce18a89b915222a6454488fb0cd614043d187ab0f0a122c3b4849080a719ec00589c720ea132c0238061062a2a1a023c2b300aa422200cc67b00160b742cb9075099612c44e380530032000c84480c50e22069402380790f0211fc039407982ee1b8a039c93f1671011e00180b88033002c029808b0cf641d426584b105ba271c32d802f00e60064244804711d2293c0bf86b500fe0ee41028232808f0294054846f0ef641c418a8acb157e2bb4538823f1109006600589c700a600bc0238709011e195400c8d6100f22ce2023c00b00a6022c039867b20ea132c16e865b011a23a4527817f0d6a01fc0238199077206ac6dc8232814b115c22a8315156d02366ec867b20ea12c44e380ab062a040a039c00b0cf641d426582dd138e196c32a8073014a23a4527817f0d6a01fc023819903562a1a045c67b20ea00bc26589c7011a0acc045408d805e02ec01b8489011e02341dd8b3880e70c5403940bb8cf641d426584b1138e37643978655014a02ae32a83b30916227c0c240a59bb202ac0528315156902ae18a8aa8814b0c5443c8a65069e2a9a029c00b0cf641d416e802f0b2e132c4e3806100061c440d28053014a2602029c0530dc61e0423f893f12d90296017894d12fe24fc70b87a506e61f4430385df1309022e02d880280c3002c01780ab00c2022c33d907509960b7432d88e9149e05fc35a807f039e0ee41194061805e022c005867b20ea132c25889c7005e376432a8061014a266c42e892d128e40dc38281250ef605c4738870106fd02960298655014a05d40e1891f10960d3c48a40ab805e02ac01b808a815700bc33d9075099612c44e3881d0caa1efc0308053014b03341aa40618f7e25ec429897912760d3c4c240518fae0dbc3f0401995120c3c5de400b80c2000c05280ab014a006403090890e22000c0d280c50016075c2d9859700a20c6c59c8bbf127e3554499405186362f645ed8bdf17aa11b4335893f09ee3c2a008c3690351002e00880610032029438f867b00a20b7438881b903820acc844815d090e002c001867b05a607cc0e98067071a0e141e882370aba073405a855507961d9485d8b87034615ec1498b390bbe0c6c5e640b986362eea05bc67b144902d618d8bc8814b00bc4b3802f00c21c4400181a5014a075c2cb85b30f7e25244b589730a7a1fcc0aa87a306d240a40d48519105502960088061005e00640018949014a19ec16e90890e2207040dc815d001616fc0f981d3071a05f40cb8451029e411408940a5a11203144b9817d12c21f844b140918b4e19ac2f1815b0fa6181c0ff81be80e70c6c53c401980324224159867b06c2015200cc011003201cc052806880e700bc1b0867b05ba16cc052808f008201cc83a84b10122245c48f891502fa12a2048c02f0121029633d82dd0b6641d4258802f014a02d44b940a586c21e240b88cdb069602dc05283610f1205c466d834b062a379c3ee866b0cda2af205bc04112ce3bc43ee40418cd619b44c64019802200bc00c8041011f023c18a831b1505023e7c0895c8083004400c802f00e601a433d8d2d005e0d8432a804112320cfc4a440418d2a0ecc845809109be40a448b8041123d006600c802f03ae165c84384b1011e0c5454a4019805e075c2cb90870962023c00c80b5862a2a6200cc02f03ae165c84384b1011e0064052c3151519006601781d70b2e421c2588361011e006418a8a890cda13e47228a92803319540d581ff016a00642eb8ded0a36182200cc50f1bce040c3918019014902d60508a88811f0d8432a808f1362267c4c788490141023e4b9836112321954047833912710296031828a814313e433686951b121fd435b408f8d2a1b344b1896d0cda214203ac0750fe5016e15987112112035406781211c5d004602d801101420294055801100b6018405080a5005e02d418d867b20ea133c0eb85b30566200c159867b0cb61c44844866921ea03543178b8b0242068417882f5093e125c13d81cd034608dc047856b180d02d6008805b00c20284052867b20ea12c432a90d706c20c6c6ec8bcd177a1c846eb88ac814b075c2d98597005e25244598dd902da25aa050c011014a00440178967129205f46ec896f12e624041a090990eae02841bb40ab86362f02052c31b17922f344fc83bb178d02861a88938811b0c6c18a89b680c30044046831b00c20232048c31112910236017808b8f3e2522039c07306360c5453d407392420c444a940698636)))) (q (q (ReplayFast.packedGroup 6 0x3c0eb821704da01f2007d08709620df41c1817106960004285878b012e315484286250cb21f7456f400b8cae1964556400180220064159800b005e000433f800f002642240e9801500ce0f440f382f104f6165200ad08903a6035406787110cfe0acc32f8669038e04846d582f1002a09b413d805d07d23ab46928084802b19fc1b884a304f60792009c00f0002004400c800b005e00540b9908905661f14886801300710056007800100220064159802f100619fc15989970f8a0f3488687110cd204841fb82f101021642007c00100320acc84481e70285000600880190566002c32f802f0002003c34080030056435c3889089019e03540d280c5004a170400a806f00422cac00d8138802b26cc4d389ab1332260c0c18457135e01ec2ea85f712ee112400a40258d020064159800b0cbe00bc00086550052009409082f1069600c403780a9005a00f413d826d1a4a0174039403d831a03ec229815f00d900c64ad89b3134e26ac1a08896805700bc00c800f056600ac0b98802804b1684012402b805e0064008800f0006002c000802b00261c442d081a5004100ae008800f079a11844cb802f00321a0415987110cd202c409083f705e244348568590801f004400580190cbe00bc000808b001e435c3889089008e0694062863d006216840378b2b01f600ac014403180422cac07d8029005602a4036802d1b26211c5f7402d86362f72015c95b1356260c4bb83411b25003e0458011001600bc05284e30016000400c8ceb018a0acc32f802f0caa00ac38881a500aa18f401085d501f6043c649802d015201b449f815f08fe003c1c9402d808201a2010c087055e00840548b8d0122305a015c00b0002006467582b30cbe00bc08580250e22069402581090cd244340908b8b1c5e18f407d806901521704435826f07e203fa012c5bd00be0aac046402192b626cc03a89a6802b142417b40118032422400a80110042165c01281d30b19009601580190566009402d87110382027c8444021805600641598025002a016c2ea87110382197c0dc801121120574340800b005e00840678e690aba441c018402180321c440d2800b011600bc000803d0152008470b402b80320acc012805b0e22070400890890016022c017800121ae01240c38063032e215c18d8106802300643889089004a0694062808b001600bc000802d09c6121c00880a9127e1eac24587a308fa385c07a831b17f6305c60484bf126619ac2f3856317de0f94015401199d6256c4d989a7135614f42f3801102a900b600c805b0e2206e40e09089004a057434081a50016022c159865f005e000486b85c100c6138c09c86510a7600b201ec0411c2e26aa016cceb00420552012c0250cfe006402d871103724224062808b0566002c32f802f0002050c108802d09a229bc049827d007a083402880cf016604b43578f1680a3061c479806a807b002c000801900b6422438881b9004a00b426882b302860844537827d005e022c06280930382069400a803d00ae01b40288bef186900f638882b3030e23cc0b2809c805b435c01640258116009400c9089018a002c017800100de00f486b8092807b01bc4c880af12b626840308655008200f2028cd2719623334607805119f9009600c805b0e2206e40e081a52112031400a808b0566002c017800100aa18f401284d114de024c03c805700da33ac03280f5063611cc29e8c0880af197c27881f70dde015a03cc0192112031438881a50002002c675802100f1009601780190116002c00090d7004901064ad834310b50096675802100820092036c31b17a5010632a804080b7016c2cb80150032002c017808f0cd201b4844862f03421634271406d8116016c047800b0002042c0d2802f005233ac32a83e10a0e422c73880a704120c6c03640a792b626cc42d894513560cd44cc406f8b3a029a036cb5d049a303a014c0291221016e005801901160acc017800100b61a0405587112112069406a812105e20d2c675806f1c2e22bc0aa8d27100a01b2055c08b001600bc000808f034a042c70b80aa814f0c6c604406982da269a032c1550c6214f4034405b80160064017800100ca435c388908900b60694062867f19d601bc03c40939342256c4d9898300a22642032c00b005e000432a810b00ca33ac02040658216215c32a89a1136602bc247899080830c6c5fd8c1717d2041c25c8d8880530c6c505402590ae26844ad89b3008202bc4c884a91289005604580190566002c32f802f0002005401290d70e224224025808700ca019c01485970b42169c1ed8d87134226cc4cc8511042213dc14540298566197c388868100ce069486b80291b0e1a7c2ae9107007100a62de85f9055e3a4477c839d20222e440c1802880cb069409081c70342109434082f505e20aac02f806504f63ab2043cc13063626ba032c6810b7a392c24b8ffb087a021c0c18c7c804b002c0178425002a002c00c802f00020194844802503e61c4402582b301a61d842e18063027100963889089009616f40b98063004a04e43924065802a022c00c82b3001600bc000805f05560294032808f034a042402588210ec2006c118404981a60122032c2ab00be16f405c4015801600bc2128014805b1c4415981430422197c294850f005a0a2c2a9401581160064159800b005e) (ReplayFast.packedGroup 6 0x1e42011c001164d002e0058a96801f000407b800e800f00043c88006803300045924007800e0004592800700620bfc18683090032000c4954019800e0c3417f800d152d001e00c80010046223c01182510062006400180e10002001400387530dbe24c44ea82a91036116486282891625008e00c82510062000c07082ff06120014003891910ea0aa436f881b08b226e486282891509008600d800d000200a200dc0010a3900660008245004d00560008727129100260048b42802715042f3822f05620082004c00d0011001e003887501922a1a003c89f018e22ea002c005000e002e18c80010db9001e0028031000600043c88a96800b00c40018001001600146058e24800b00c40058007004a16fc0018597151e00540018a991522178c0008a55005a1f3c303827f0f46173c1d58c830ef6006400d80e9000a2a34474887513be01dc54340058076000c54885e30a7a209c25c8101000a13e46fe804d076239d440383c50eb611742e5838f0025006654c8a910bc6000452a802d0f9e181c13f87a3190606943028dd9138e2a346f6802f049226e42eb878c801700c400080250016006c4e387bb06c212c400b8c0b05fe376458f8b1d164e2c6c58a80cb00a623544ea8b130546175c43f860e802f000418a81f48017001c01880250b2e000c0008dd9062a0bfc41788311262302c58f8b1d164e002c68b834b0ee20064307400b8bc614f43388659100a201c40487a50b961b446418b310ade181c15f81a7035e0f140059153002e1c5a003c001004a1a444e982dd0962190431e86790036001c01a880510161df426f82ff004609446088b148047000417f8b270cb6350c58d84f9017e30544478b131df213bc4ea892500462c7201ac0070062009416e86790036274c00180011bb20c5417f8b27163e24c468b8dfd06962c6c3b887a104a2223c397818f1629001e0188003004a2a3c001800114aa0c2448c8a9913a62a442f18599005a1e8c3e78c830c0e069413f822b217e4314003825f137100c60008027804e1472016c5e30cde40a422f802d1a2d00be33787f911ea172c016c2d5029900ae0008702804f0004013800d0053076c4984027860a000400681db129100960128003004d0096013800d0049009e54a800105fe2c8a012c0b512dd006e00f801b151100861ab8140803f000417f8b16803b16e436f401b800200344b18003177a0c0c58b40158caa005200cca55035a2752008c00114a9003e592897105fa2a5a005c1ed1665002600080a2800b12cc27c8455080a39d4402880b0efa137c07c891280030014006800100063862002c00500021c2a002c00f0096003c0028051001e00240008e1e8013006c024800b0546001400081d7210e302c3b8850b0b2e12c4263834b070605c40088009159e0ce45ca400980122b7c19c8ba48013006419c8adb153e0024022401996f22e8400c8b9c8037002c2eb82a30ee2006c03f840a80370a8c4a14005801e012c00240138ce228dc2b740058002004c18981b3000a31a400086730aca006c63185410bba00940b48028800b000400983130cf60b742cb81b30cb6002c2eb800500fe3be414b818b012a01f2002c0130002001418986b9004a00d402d867b20ea12c4467802a8033178c0224005800200641638041000a0074078834b003e082c0f7401f99ee33140138188803b1aec021400580020064005831300820a8c26a803709e228d405e819d003a05642fc8005008e0aba00cc00b0002007c01680190aca006c21d80010032009425c8565004213e401781b30ce500b600082a3210e302c041838309620d2c0b88c55187a31a427c802c803f000400580370072006401284b90aca175c278807f007e19ec01084f9006219cc00f8dfd0bc6016c40284550efa39d407e846e806300040108019004a12e433d81e30b6e02b40728028803f00dc278801f003a00043398001004a006401084f90aca002c01b807f006200bc0b88439167a11ec581403989e201fc2eb82a301061b1437040378026000400c80250b5e12e4018c001004a0084336801909f2159468787dd0a421e648148dfd0ce606cc09d402d81121f7462a401383b2002e005800f80021aea005c00b001e000400989c70071004e005802d000200e40078001006a1e2c28580370062004c4c5818f10b100c64be83151559002e018800f0002002c4e38add138e00f2005c0010062015c005803d15b9002e000800b0cf6367c16e81b3004a016c2cb8c690002159442086950d9a015453e809b15ad00ae22a8355000200aa02dcce717ad015e0008031001e00d42184031801e00c4028c9c70091012e6cf80488063003c000803100e21732018c001151e012c0008051198a00c465180558d2a368a028c00f0002421c258850b00e2233c61685e91879012e0078001006a319a01cc0391345003e00086bb001e01260008c66808f0c64004404180622b7a01ec0011ae100e618a8adc80630c6468a402f8a3e1f6c6a5402d800210ca015c69900532fac562402595760c445f14021980a2b7a00dcbd1153d0066567831117e9005632c8a8e801f000470f8001001e302c3854013862a2a3a007c363001e0a841be400f816e0a74843800f098e0004285878b06fa0d2c008c00b211640a40088c6918921464630401199f233d468b8cf2801f)) (q (ReplayFast.packedGroup 4 0x1c0048dd913f2003c009832514ee00bc0118015005a367c3954013801e27e46ec800d002a1acc01740118012005c83980248013009c004400b802a000e184800b00060082005c3150021001e001800b05fe0c34004800520e6006400d801d1b2e19e45498013000e2a62009cabd158226fc0098a66800f001c005801b061a002400280191b2e198427c8029003e202c6c79078803f006400582ff061a002400285b9003e41cc26c83a7158d00a600384f9001603a417f830d0012001400c8a930b72007c2f38e7508b62a2a00cc0310029001e0188015000e002c18680350011002e0058019005200d62dc80048017004418c800a806307ac1848028805f14f42ce805880470d14011402d8b320092011c53d009d008600081da803f12c400c830d0d220022009c33b0025005e2fd8004802b005400b8918802b000c00a400f803e003c547401f80022c74006800312d20c0c5e1400f800238a2004c009003e000c007401f801a002a003c01905fe007c0038a8c803f003400c8007060a0c2400189528033001c0008b1b0042000c00c82dd0cf20004011801f14ad00a600087531261008e00c8691004600a432a84b1000200b44ea8099014100b636f800480531a4425882dd0cf20004597800314b21964050833915f1006600c80278002) (q (ReplayFast.packedGroup 1 0x140038bcd0002000c593801505f6052a002c0050012003c32a866b0016000c00a800d003a07f46cf85db02d63584865400b8016004c006802a8027) (ReplayFast.packedGroup 0 0x801100062c7c00380328007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34525 : (runProg 6 (evenMask 217) (s34525,get4 s34525 0) p34525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h79 h87 h93 h94 h100 h109 h114 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34525 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z7781,(R u1 Z4 1)⟩,⟨Z982,Z5240,Z982,Z982⟩,⟨Z1937,(R Z5640 u114 114),Z1937,Z1937⟩,⟨Z2888,Z6360,Z2888,Z2888⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4947,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1193,Z5350,Z1193,Z1193⟩,⟨Z2186,(R (R Z5731 u109 109) u127 127),Z2186,Z2186⟩,⟨(R u121 Z3060 121),Z6680,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5061 u36 36) u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1398 28),(R Z5429 u93 93),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2413,(R Z5852 u127 127),Z2413,Z2413⟩,⟨Z3445,Z6825,Z3445,Z3445⟩⟩,⟨⟨Z800,Z5154,Z800,Z800⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5547 u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2651,Z6060,Z2651,Z2651⟩,⟨Z3712,Z7107,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4249 u127 127),Z7851,(R u65 Z32 65)⟩,⟨Z1015,(R (R Z5256 u36 36) u100 100),Z1015,Z1015⟩,⟨Z1975,(R (R Z5660 u36 36) u100 100),Z1975,Z1975⟩,⟨(R Z2929 u128 128),Z6444,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4973 u93 93) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u87 Z1217 87),Z5368,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2225,(R Z5776 u114 114),Z2225,Z2225⟩,⟨(R u126 Z3198 126),Z6723,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z602,Z5081,Z602,Z602⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5868 u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3517,Z6874,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z847 65),Z5176,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R (R Z5574 u93 93) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,Z6148,Z2673,Z2673⟩,⟨Z3763,Z7223,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4633 u109 109) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1078,(R Z5303 u117 117),Z1078,Z1078⟩,⟨(R Z2053 u36 36),(R (R Z5677 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2956 121),Z6508,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4995 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1299 28),(R Z5389 u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u12 Z2258 12),(R Z5802 u114 114),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3322,Z6748,Z3322,Z3322⟩⟩,⟨⟨Z663,(R (R Z5111 u93 93) u117 117),Z663,Z663⟩,⟨(R u62 Z1515 62),(R Z5503 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2518 57),Z5942,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z6894,Z3572,Z3572⟩⟩,⟨⟨Z907,(R Z5200 u109 109),Z907,Z907⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5591 u36 36) u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6220,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3806,Z7411,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z4923 u93 93),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R Z1124 u94 94),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2112 121),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6608,Z3018,Z3018⟩⟩,⟨⟨(R Z489 u76 76),(R Z5038 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1359,(R Z5408 u117 117),Z1359,Z1359⟩,⟨(R Z2316 u46 46),(R (R Z5828 u109 109) u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3372,Z6786,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5128 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u23 23),(R (R (R Z5521 u36 36) u93 93) u100 100),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2625,Z6016,Z2625,Z2625⟩,⟨Z3644,Z6933,Z3644,Z3644⟩⟩,⟨⟨(R u87 Z950 87),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1885,(R Z5617 u109 109),Z1885,Z1885⟩,⟨Z2828,Z6288,Z2828,Z2828⟩,⟨Z3854,Z7576,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3884,Z7793,(R u1 Z10 1)⟩,⟨(R u28 Z988 28),Z5244,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1954,Z5645,Z1954,Z1954⟩,⟨(R (R Z2904 u54 54) u64 64),Z6380,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4951 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1200,(R (R Z5354 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2198,(R Z5752 u127 127),Z2198,Z2198⟩,⟨(R Z3092 u64 64),Z6700,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5067 u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5435 u109 109),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2426,(R (R Z5856 u114 114) u127 127),Z2426,Z2426⟩,⟨Z3458,Z6836,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5158,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5559 u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6084,Z2659,Z2659⟩,⟨Z3722,Z7127,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4273,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1021 u92 92),Z5275,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1986 7),(R (R (R Z5664 u36 36) u100 100) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6460,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4977 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1226,(R Z5374 u109 109),Z1226,Z1226⟩,⟨Z2237,Z5780,Z2237,Z2237⟩,⟨Z3228,Z6731,Z3228,Z3228⟩⟩,⟨⟨Z620,Z5085,Z620,Z620⟩,⟨Z1455,(R Z5456 u109 109),Z1455,Z1455⟩,⟨Z2489,(R Z5872 u127 127),Z2489,Z2489⟩,⟨Z3524,Z6880,Z3524,Z3524⟩⟩,⟨⟨Z877,(R Z5187 u117 117),Z877,Z877⟩,⟨Z1706,(R Z5578 u93 93),Z1706,Z1706⟩,⟨Z2681,Z6162,Z2681,Z2681⟩,⟨Z3780,Z7262,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4904,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1087,(R Z5307 u117 117),Z1087,Z1087⟩,⟨Z2070,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z2070,Z2070⟩,⟨(R u121 Z2960 121),Z6524,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5000 u36 36) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1322,(R (R Z5393 u109 109) u117 117),Z1322,Z1322⟩,⟨Z2274,Z5809,Z2274,Z2274⟩,⟨Z3326,Z6753,Z3326,Z3326⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z5115 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1520 62),(R Z5508 u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2563,Z5964,Z2563,Z2563⟩,⟨Z3593,Z6898,Z3593,Z3593⟩⟩,⟨⟨(R Z914 u114 114),(R Z5204 u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1788 u36 36),(R (R Z5595 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2735,Z6236,Z2735,Z2735⟩,⟨Z3823,Z7460,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4931 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5332 u93 93) u109 109),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 Z2125 121),(R (R (R (R Z5697 u36 36) u100 100) u114 114) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z6632,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z503 12),Z5048,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1384,(R Z5413 u117 117),Z1384,Z1384⟩,⟨(R u126 Z2388 126),(R (R Z5832 u109 109) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z6791,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1607 28),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2631,Z6029,Z2631,Z2631⟩,⟨Z3663,Z7008,Z3663,Z3663⟩⟩,⟨⟨(R Z967 u67 67),(R (R Z5227 u93 93) u109 109),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1895,Z5623,Z1895,Z1895⟩,⟨Z2837,Z6304,Z2837,Z2837⟩,⟨Z3861,Z7587,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4121,Z7817,(R u1 Z15 1)⟩,⟨Z999,(R (R Z5248 u36 36) u100 100),Z999,Z999⟩,⟨Z1963,(R (R Z5649 u117 117) u127 127),Z1963,Z1963⟩,⟨Z2911,Z6408,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z311 7),Z4955,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1205 u23 23),(R (R Z5358 u36 36) u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2212,Z5758,Z2212,Z2212⟩,⟨(R (R Z3123 u92 92) u128 128),Z6712,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5071,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5442 u127 127),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z5860 u114 114),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3489,Z6855,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z5163,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),(R (R Z5564 u93 93) u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2663,Z6108,Z2663,Z2663⟩,⟨Z3738,Z7195,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4323 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,(R Z5284 u127 127),Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6476,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4985 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),(R Z5378 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z5784 u117 117),Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z6737,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R Z5090 u36 36) u100 100),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1469,(R Z5483 u109 109),Z1469,Z1469⟩,⟨Z2498,Z5894,Z2498,Z2498⟩,⟨Z3545,Z6885,Z3545,Z3545⟩⟩,⟨⟨Z885,(R Z5191 u127 127),Z885,Z885⟩,⟨(R Z1734 u36 36),(R (R Z5582 u93 93) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2691 u36 36),Z6180,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3786,Z7274,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4909 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5312 u127 127),Z1103,Z1103⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z5685 u36 36) u100 100) u109 109),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2964 121),Z6576,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z473,Z5016,Z473,Z473⟩,⟨(R (R Z1340 u92 92) u94 94),Z5398,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2291 u76 76),Z5814,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3335,Z6759,Z3335,Z3335⟩⟩,⟨⟨Z691,(R Z5119 u109 109),Z691,Z691⟩,⟨Z1557,(R (R Z5513 u93 93) u109 109),Z1557,Z1557⟩,⟨(R Z2585 u54 54),Z5980,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3610,Z6903,Z3610,Z3610⟩⟩,⟨⟨Z926,(R Z5208 u93 93),Z926,Z926⟩,⟨Z1805,(R Z5602 u114 114),Z1805,Z1805⟩,⟨(R Z2744 u54 54),Z6252,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3827,Z7483,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z259,Z4935,Z259,Z259⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5337 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2161 u46 46),(R (R (R Z5701 u36 36) u100 100) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3032 57),Z6648,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5052 u117 117),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R Z1389 u92 92),(R Z5418 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2394 126),(R (R Z5837 u109 109) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z6807,Z3386,Z3386⟩⟩,⟨⟨Z758,(R (R Z5136 u36 36) u100 100),Z758,Z758⟩,⟨Z1614,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1614,Z1614⟩,⟨Z2640,Z6036,Z2640,Z2640⟩,⟨Z3672,Z7041,Z3672,Z3672⟩⟩,⟨⟨Z973,(R (R Z5231 u93 93) u117 117),Z973,Z973⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5630 u109 109),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R Z2849 u23 23),Z6328,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z3868,Z7632,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4201,Z7844,(R u65 Z21 65)⟩,⟨Z1006,(R (R (R Z5252 u36 36) u100 100) u114 114),Z1006,Z1006⟩,⟨Z1971,(R (R Z5653 u36 36) u100 100),Z1971,Z1971⟩,⟨Z2923,Z6428,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1210 87),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2220,(R Z5768 u114 114),Z2220,Z2220⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6717,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5076 u36 36) u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2459,(R Z5864 u117 117),Z2459,Z2459⟩,⟨Z3501,Z6862,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z830 1),(R Z5170 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1692 65),(R Z5569 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z6124,Z2667,Z2667⟩,⟨Z3758,Z7201,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4453 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u23 23),(R (R Z5291 u109 109) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2030,(R (R (R Z5672 u36 36) u100 100) u109 109),Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6489,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4991 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5383,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2249 12),(R Z5788 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3317,Z6744,Z3317,Z3317⟩⟩,⟨⟨Z653,(R (R (R Z5103 u36 36) u93 93) u100 100),Z653,Z653⟩,⟨(R u62 Z1507 62),(R (R Z5495 u114 114) u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2506 u128 128),Z5910,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3550,Z6889,Z3550,Z3550⟩⟩,⟨⟨Z895,(R (R Z5196 u36 36) u100 100),Z895,Z895⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5586 u93 93) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2710,Z6200,Z2710,Z2710⟩,⟨Z3800,Z7289,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z141,(R Z4915 u114 114),Z141,Z141⟩,⟨Z1115,(R Z5321 u114 114),Z1115,Z1115⟩,⟨(R u57 Z2093 57),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6592,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z485,(R Z5020 u127 127),Z485,Z485⟩,⟨(R u28 Z1349 28),(R (R Z5404 u114 114) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2306,(R (R Z5823 u109 109) u114 114),Z2306,Z2306⟩,⟨Z3352,Z6764,Z3352,Z3352⟩⟩,⟨⟨(R Z703 u94 94),Z5124,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1569,(R (R Z5517 u93 93) u117 117),Z1569,Z1569⟩,⟨Z2619,Z6000,Z2619,Z2619⟩,⟨Z3620,Z6911,Z3620,Z3620⟩⟩,⟨⟨(R Z942 u23 23),(R Z5218 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5612,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6272,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3831,Z7510,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z270,Z4942,Z270,Z270⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5342,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2175,(R (R Z5705 u36 36) u100 100),Z2175,Z2175⟩,⟨(R u121 Z3047 121),Z6664,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z547 12),Z5057,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1393,(R (R Z5425 u93 93) u114 114),Z1393,Z1393⟩,⟨Z2407,(R (R Z5842 u114 114) u127 127),Z2407,Z2407⟩,⟨Z3427,Z6817,Z3427,Z3427⟩⟩,⟨⟨Z774,Z5148,Z774,Z774⟩,⟨Z1640,(R (R Z5536 u93 93) u114 114),Z1640,Z1640⟩,⟨Z2645,Z6044,Z2645,Z2645⟩,⟨Z3696,Z7049,Z3696,Z3696⟩⟩,⟨⟨(R u28 Z978 28),(R (R Z5235 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,(R Z5634 u117 117),Z1924,Z1924⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6344,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3876,Z7704,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7786,(R u1 Z5 1)⟩,⟨(R u28 Z984 28),(R Z5241 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5641 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,Z6368,Z2897,Z2897⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4948 u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1195,(R Z5351 u127 127),Z1195,Z1195⟩,⟨Z2187,(R Z5738 u114 114),Z2187,Z2187⟩,⟨(R Z3069 u127 127),Z6684,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5062,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1399 28),(R (R Z5430 u93 93) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2415,(R (R Z5853 u114 114) u117 117),Z2415,Z2415⟩,⟨Z3452,Z6827,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5155,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5549 u93 93),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2655,Z6068,Z2655,Z2655⟩,⟨Z3713,Z7116,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4257 u93 93),Z7852,(R u65 Z33 65)⟩,⟨(R Z1017 u92 92),(R (R (R Z5257 u36 36) u100 100) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1976,(R (R Z5661 u36 36) u100 100),Z1976,Z1976⟩,⟨(R Z2930 u128 128),Z6448,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4974 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1219,Z5370,Z1219,Z1219⟩,⟨Z2230,(R Z5777 u114 114),Z2230,Z2230⟩,⟨(R u126 Z3204 126),Z6725,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z606,(R Z5082 u114 114),Z606,Z606⟩,⟨(R u28 Z1416 28),(R (R Z5451 u36 36) u100 100),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5869 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3519,Z6877,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),(R Z5181 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R (R Z5575 u93 93) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2675,Z6152,Z2675,Z2675⟩,⟨Z3775,Z7227,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4693 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z5304,Z1079,Z1079⟩,⟨Z2054,(R (R Z5678 u36 36) u100 100),Z2054,Z2054⟩,⟨(R u121 Z2957 121),Z6512,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1300 28),(R Z5390 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u12 Z2261 12),(R (R Z5803 u114 114) u117 117),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3323,Z6749,Z3323,Z3323⟩⟩,⟨⟨Z664,(R Z5112 u93 93),Z664,Z664⟩,⟨(R u62 Z1516 62),(R Z5504 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2547 121),Z5950,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3583,Z6895,Z3583,Z3583⟩⟩,⟨⟨Z911,Z5201,Z911,Z911⟩,⟨Z1765,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1765,Z1765⟩,⟨(R (R Z2718 u100 100) u114 114),Z6224,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3818,Z7442,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z4925 u36 36) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R Z1126 u94 94),(R Z5329 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6612,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z492 u76 76),Z5040,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1367,Z5409,Z1367,Z1367⟩,⟨(R Z2318 u46 46),(R Z5829 u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3373,Z6787,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5129 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u87 Z1584 87),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2626,Z6020,Z2626,Z2626⟩,⟨Z3645,Z6957,Z3645,Z3645⟩⟩,⟨⟨Z952,(R Z5224 u93 93),Z952,Z952⟩,⟨Z1888,(R Z5619 u114 114),Z1888,Z1888⟩,⟨Z2830,Z6292,Z2830,Z2830⟩,⟨Z3858,Z7582,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7795,(R u1 Z12 1)⟩,⟨Z989,Z5245,Z989,Z989⟩,⟨Z1957,(R Z5646 u127 127),Z1957,Z1957⟩,⟨Z2905,Z6392,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z302 7),(R Z4952 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1202,(R (R (R Z5355 u36 36) u100 100) u109 109),Z1202,Z1202⟩,⟨Z2206,Z5754,Z2206,Z2206⟩,⟨Z3105,Z6704,Z3105,Z3105⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5068,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1403 28),(R Z5439 u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2427,(R (R Z5857 u114 114) u117 117),Z2427,Z2427⟩,⟨Z3469,Z6837,Z3469,Z3469⟩⟩,⟨⟨Z811,(R Z5159 u114 114),Z811,Z811⟩,⟨(R u1 Z1668 1),(R (R Z5561 u93 93) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2660,Z6092,Z2660,Z2660⟩,⟨Z3733,Z7144,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4313 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1022 u92 92),(R Z5277 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1987 7),(R (R Z5665 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z6464,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,(R (R Z4978 u93 93) u127 127),Z387,Z387⟩,⟨(R Z1234 u72 72),Z5375,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2238,Z5781,Z2238,Z2238⟩,⟨Z3229,Z6732,Z3229,Z3229⟩⟩,⟨⟨Z621,Z5086,Z621,Z621⟩,⟨Z1459,(R Z5463 u127 127),Z1459,Z1459⟩,⟨Z2491,Z5878,Z2491,Z2491⟩,⟨Z3527,Z6882,Z3527,Z3527⟩⟩,⟨⟨Z879,(R Z5188 u117 117),Z879,Z879⟩,⟨Z1712,(R Z5579 u93 93),Z1712,Z1712⟩,⟨Z2684,Z6168,Z2684,Z2684⟩,⟨Z3782,Z7264,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4905,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5309 u117 117) u127 127),Z1088,Z1088⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R (R Z5682 u36 36) u100 100) u109 109),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z6528,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5394 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2280,(R Z5810 u127 127),Z2280,Z2280⟩,⟨Z3328,Z6755,Z3328,Z3328⟩⟩,⟨⟨Z679,Z5116,Z679,Z679⟩,⟨Z1553,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1553,Z1553⟩,⟨Z2576,Z5968,Z2576,Z2576⟩,⟨Z3594,Z6899,Z3594,Z3594⟩⟩,⟨⟨(R Z915 u114 114),Z5205,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1789 u36 36),(R (R Z5596 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2738,Z6240,Z2738,Z2738⟩,⟨Z3824,Z7466,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4932,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5333 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2136,(R (R (R Z5698 u36 36) u100 100) u117 117),Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z6636,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z519,Z5049,Z519,Z519⟩,⟨Z1385,(R (R Z5414 u117 117) u127 127),Z1385,Z1385⟩,⟨(R u126 Z2390 126),(R (R Z5833 u109 109) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z6794,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5133 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1608,(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),Z1608,Z1608⟩,⟨Z2632,Z6030,Z2632,Z2632⟩,⟨Z3665,Z7036,Z3665,Z3665⟩⟩,⟨⟨Z970,(R Z5228 u93 93),Z970,Z970⟩,⟨Z1897,(R (R Z5626 u109 109) u114 114),Z1897,Z1897⟩,⟨Z2839,Z6308,Z2839,Z2839⟩,⟨Z3862,Z7621,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4123,Z7827,(R u1 Z16 1)⟩,⟨Z1000,(R (R Z5249 u36 36) u100 100),Z1000,Z1000⟩,⟨Z1966,Z5650,Z1966,Z1966⟩,⟨Z2916,Z6416,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z315 7),(R Z4962 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u23 23),(R (R (R Z5359 u36 36) u100 100) u117 117),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2213,Z5759,Z2213,Z2213⟩,⟨Z3124,Z6713,Z3124,Z3124⟩⟩,⟨⟨(R u12 Z561 12),(R Z5072 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u28 Z1407 28),(R (R Z5443 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z5861 u114 114) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3491,Z6857,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z825 1),(R Z5167 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1677 1),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2664,Z6112,Z2664,Z2664⟩,⟨Z3739,Z7198,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4369 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u23 23),(R Z5287 u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1995 7),(R (R Z5669 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6480,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4987 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),Z5379,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R (R Z5785 u117 117) u127 127),Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z6741,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5098 u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1470,(R (R Z5484 u109 109) u117 117),Z1470,Z1470⟩,⟨(R Z2501 u128 128),Z5898,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3546,Z6886,Z3546,Z3546⟩⟩,⟨⟨Z888,(R Z5192 u127 127),Z888,Z888⟩,⟨(R Z1735 u36 36),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2697,Z6184,Z2697,Z2697⟩,⟨Z3787,Z7278,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5314,Z1108,Z1108⟩,⟨Z2083,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6580,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z476,(R Z5017 u117 117),Z476,Z476⟩,⟨Z1341,Z5400,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5816 u127 127),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3337,Z6760,Z3337,Z3337⟩⟩,⟨⟨Z693,Z5120,Z693,Z693⟩,⟨Z1560,(R Z5514 u93 93),Z1560,Z1560⟩,⟨(R Z2586 u54 54),Z5984,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3611,Z6905,Z3611,Z3611⟩⟩,⟨⟨(R Z938 u23 23),Z5209,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5606,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2812 126),Z6260,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3828,Z7484,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z267,(R Z4936 u127 127),Z267,Z267⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5338 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2162 u46 46),(R (R (R Z5702 u36 36) u100 100) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3033 57),Z6652,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5053 u117 117) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1390 u92 92),(R (R (R Z5419 u36 36) u93 93) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,(R Z5838 u114 114),Z2401,Z2401⟩,⟨Z3388,Z6812,Z3388,Z3388⟩⟩,⟨⟨Z762,(R (R (R Z5137 u36 36) u100 100) u127 127),Z762,Z762⟩,⟨(R u28 Z1617 28),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2642,Z6040,Z2642,Z2642⟩,⟨Z3689,Z7046,Z3689,Z3689⟩⟩,⟨⟨(R u28 Z975 28),(R Z5232 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R Z5631 u109 109) u127 127),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R Z2850 u23 23),Z6332,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3873,Z7641,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4205 u36 36) u100 100),Z7848,(R u65 Z22 65)⟩,⟨Z1008,(R (R Z5253 u36 36) u100 100),Z1008,Z1008⟩,⟨Z1972,(R (R Z5654 u36 36) u100 100),Z1972,Z1972⟩,⟨(R Z2925 u128 128),Z6432,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4968 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 Z1212 87),Z5364,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2222,(R Z5770 u117 117),Z2222,Z2222⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6718,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5077,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5447 u36 36) u100 100),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2463,(R (R Z5865 u117 117) u127 127),Z2463,Z2463⟩,⟨Z3503,Z6865,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5171 u109 109) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z5571 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6128,Z2668,Z2668⟩,⟨Z3759,Z7203,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4457,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5293,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2044,(R (R Z5673 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u121 Z2950 121),Z6492,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4992 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5384 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2252 12),(R Z5794 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3318,Z6745,Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z5105 u93 93),Z654,Z654⟩,⟨(R u62 Z1509 62),(R Z5499 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2507,Z5918,Z2507,Z2507⟩,⟨Z3551,Z6890,Z3551,Z3551⟩⟩,⟨⟨Z901,Z5197,Z901,Z901⟩,⟨(R Z1760 u100 100),(R (R Z5588 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6208,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3801,Z7291,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4919,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1118,(R Z5323 u117 117),Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R (R Z5690 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6596,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,(R Z5028 u127 127),Z486,Z486⟩,⟨(R u28 Z1350 28),(R Z5405 u114 114),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2308,(R (R (R Z5824 u109 109) u114 114) u117 117),Z2308,Z2308⟩,⟨Z3353,Z6768,Z3353,Z3353⟩⟩,⟨⟨(R Z704 u94 94),Z5125,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1574 u23 23),(R Z5518 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2620,Z6004,Z2620,Z2620⟩,⟨Z3632,Z6912,Z3632,Z3632⟩⟩,⟨⟨(R Z943 u23 23),Z5219,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5613 u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2825,Z6276,Z2825,Z2825⟩,⟨Z3833,Z7520,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z271,Z4943,Z271,Z271⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5345,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2177,(R (R (R Z5706 u36 36) u100 100) u127 127),Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z6668,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z548 12),Z5058,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 Z1395 28),(R Z5426 u93 93),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2408,Z5845,Z2408,Z2408⟩,⟨Z3428,Z6818,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z776 12),(R Z5149 u109 109),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5537 u93 93),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2646,Z6048,Z2646,Z2646⟩,⟨Z3707,Z7051,Z3707,Z3707⟩⟩,⟨⟨(R u28 Z979 28),Z5236,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,Z5636,Z1925,Z1925⟩,⟨Z2878,Z6348,Z2878,Z2878⟩,⟨Z3877,Z7728,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z7790,(R u1 Z6 1)⟩,⟨(R u28 Z985 28),Z5242,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1951,(R (R Z5642 u114 114) u127 127),Z1951,Z1951⟩,⟨(R (R Z2899 u54 54) u64 64),Z6372,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4949,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1197,(R (R Z5352 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2188,(R Z5741 u114 114),Z2188,Z2188⟩,⟨Z3071,Z6688,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z553 12),Z5063,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R (R Z5431 u36 36) u100 100),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2417,(R Z5854 u114 114),Z2417,Z2417⟩,⟨Z3454,Z6833,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5156 u127 127),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1659,(R (R Z5551 u93 93) u109 109),Z1659,Z1659⟩,⟨Z2656,Z6076,Z2656,Z2656⟩,⟨Z3716,Z7122,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4259 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1018 u92 92),(R Z5264 u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1981 7),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),Z6452,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4975 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1221,(R Z5372 u127 127),Z1221,Z1221⟩,⟨Z2233,(R (R Z5778 u114 114) u127 127),Z2233,Z2233⟩,⟨(R u126 Z3207 126),Z6726,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,Z5083,Z609,Z609⟩,⟨Z1449,(R (R Z5452 u36 36) u100 100),Z1449,Z1449⟩,⟨Z2485,(R (R Z5870 u117 117) u127 127),Z2485,Z2485⟩,⟨Z3521,Z6878,Z3521,Z3521⟩⟩,⟨⟨Z864,Z5184,Z864,Z864⟩,⟨(R u65 Z1703 65),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z6155,Z2677,Z2677⟩,⟨Z3776,Z7244,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4707 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1081,Z5305,Z1081,Z1081⟩,⟨(R Z2055 u36 36),(R (R (R Z5679 u36 36) u100 100) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2958 121),Z6516,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,(R (R (R Z4998 u36 36) u100 100) u117 117),Z440,Z440⟩,⟨(R u28 Z1302 28),(R (R Z5391 u109 109) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2269,(R Z5805 u114 114),Z2269,Z2269⟩,⟨Z3324,Z6750,Z3324,Z3324⟩⟩,⟨⟨(R Z675 u46 46),(R Z5113 u93 93),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1518 62),(R (R Z5505 u117 117) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2548 121),Z5956,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z6896,Z3589,Z3589⟩⟩,⟨⟨(R Z912 u114 114),(R Z5202 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1779,(R (R Z5593 u36 36) u100 100),Z1779,Z1779⟩,⟨Z2731,Z6228,Z2731,Z2731⟩,⟨Z3821,Z7457,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z4927,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R Z1127 u94 94),(R Z5330 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6620,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R (R Z5043 u114 114) u117 117),Z493,Z493⟩,⟨Z1379,Z5410,Z1379,Z1379⟩,⟨(R Z2320 u46 46),(R Z5830 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3375,Z6789,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5130 u36 36) u100 100) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5523 u36 36) u93 93) u100 100),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2629,Z6024,Z2629,Z2629⟩,⟨Z3649,Z6980,Z3649,Z3649⟩⟩,⟨⟨Z958,(R Z5225 u93 93),Z958,Z958⟩,⟨Z1893,Z5620,Z1893,Z1893⟩,⟨Z2833,Z6296,Z2833,Z2833⟩,⟨Z3859,Z7584,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4065 u93 93),Z7796,(R u1 Z13 1)⟩,⟨(R u28 Z990 28),(R Z5246 u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1960,(R Z5647 u117 117),Z1960,Z1960⟩,⟨Z2908,Z6400,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z304 7),Z4953,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u23 23),(R (R Z5356 u36 36) u100 100),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2207,(R Z5755 u114 114),Z2207,Z2207⟩,⟨(R (R Z3119 u92 92) u128 128),Z6708,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5069 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5440,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R Z5858 u114 114) u117 117),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3472,Z6838,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z5160,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,Z6100,Z2661,Z2661⟩,⟨Z3735,Z7171,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5281 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2942 57),Z6468,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4979 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5376 u114 114),Z1235,Z1235⟩,⟨Z2239,(R Z5782 u127 127),Z2239,Z2239⟩,⟨Z3230,Z6733,Z3230,Z3230⟩⟩,⟨⟨Z623,(R Z5087 u127 127),Z623,Z623⟩,⟨Z1461,(R Z5469 u117 117),Z1461,Z1461⟩,⟨Z2493,Z5886,Z2493,Z2493⟩,⟨Z3531,Z6883,Z3531,Z3531⟩⟩,⟨⟨Z882,(R (R Z5189 u117 117) u127 127),Z882,Z882⟩,⟨Z1720,(R (R Z5580 u93 93) u127 127),Z1720,Z1720⟩,⟨(R Z2689 u36 36),Z6172,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3783,Z7266,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4907 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u54 54),Z5310,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2962 121),Z6532,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R Z5008 u117 117),Z459,Z459⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5396 u109 109) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2289 u100 100),(R Z5812 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3331,Z6757,Z3331,Z3331⟩⟩,⟨⟨Z680,Z5117,Z680,Z680⟩,⟨Z1554,(R Z5510 u93 93),Z1554,Z1554⟩,⟨(R Z2581 u54 54),Z5972,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3595,Z6900,Z3595,Z3595⟩⟩,⟨⟨(R Z916 u114 114),Z5206,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1790 u36 36),(R (R (R Z5597 u36 36) u100 100) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2740 u54 54),Z6244,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3825,Z7472,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5334 u93 93) u114 114),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2157 u46 46),(R (R Z5699 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3030 57),Z6640,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,(R Z5050 u127 127),Z535,Z535⟩,⟨Z1386,(R Z5416 u127 127),Z1386,Z1386⟩,⟨(R u126 Z2391 126),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,Z6795,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5134 u36 36) u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1611 28),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2634,Z6031,Z2634,Z2634⟩,⟨Z3668,Z7038,Z3668,Z3668⟩⟩,⟨⟨Z971,(R (R Z5229 u93 93) u114 114),Z971,Z971⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R Z5627 u109 109),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R Z2847 u23 23),Z6316,(R Z2847 u23 23),(R Z2847 u23 23)⟩,⟨Z3863,Z7627,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4143 u36 36) u100 100),Z7832,(R u1 Z17 1)⟩,⟨Z1002,(R (R (R Z5250 u36 36) u100 100) u109 109),Z1002,Z1002⟩,⟨Z1968,(R Z5651 u127 127),Z1968,Z1968⟩,⟨Z2917,Z6420,Z2917,Z2917⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4965 u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1207 u23 23),(R (R Z5360 u36 36) u100 100),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2217,(R Z5760 u127 127),Z2217,Z2217⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6714,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5074 u93 93),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5444 u36 36) u100 100),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R Z5862 u114 114) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3498,Z6858,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5168 u109 109) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1678 1),(R (R Z5566 u93 93) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2665,Z6116,Z2665,Z2665⟩,⟨Z3754,Z7199,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4405 u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u23 23),(R (R Z5288 u109 109) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1996 7),(R (R Z5670 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6484,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4989,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5381 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z5786,Z2245,Z2245⟩,⟨(R Z3234 u64 64),Z6742,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z5100,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1471,(R (R Z5487 u109 109) u127 127),Z1471,Z1471⟩,⟨(R Z2503 u128 128),Z5902,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3547,Z6887,Z3547,Z3547⟩⟩,⟨⟨Z891,(R Z5194 u93 93),Z891,Z891⟩,⟨Z1743,(R Z5584 u93 93),Z1743,Z1743⟩,⟨Z2699,Z6188,Z2699,Z2699⟩,⟨Z3789,Z7283,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4913 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R (R Z5315 u36 36) u100 100),Z1109,Z1109⟩,⟨(R u57 Z2086 57),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6584,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z483,Z5018,Z483,Z483⟩,⟨(R u28 Z1346 28),(R Z5402 u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5819 u109 109) u117 117),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3341,Z6761,Z3341,Z3341⟩⟩,⟨⟨(R Z701 u94 94),(R Z5121 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1563,(R (R Z5515 u93 93) u114 114),Z1563,Z1563⟩,⟨Z2613,Z5988,Z2613,Z2613⟩,⟨Z3613,Z6906,Z3613,Z3613⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5210 u36 36) u100 100),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5609 u109 109),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2813 126),Z6264,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3829,Z7490,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4940 u36 36) u100 100),Z268,Z268⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5339 u93 93) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2166,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z6656,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5055 u127 127),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1391 u92 92),(R Z5420 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2402,(R Z5840 u114 114),Z2402,Z2402⟩,⟨Z3390,Z6814,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z770 12),Z5141,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u28 Z1623 28),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2643,Z6041,Z2643,Z2643⟩,⟨Z3690,Z7047,Z3690,Z3690⟩⟩,⟨⟨Z976,(R Z5233 u93 93),Z976,Z976⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5632 u114 114),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R Z2851 u23 23),Z6336,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3874,Z7659,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4207 u36 36) u100 100),Z7849,(R u65 Z23 65)⟩,⟨Z1009,(R (R (R Z5254 u36 36) u100 100) u117 117),Z1009,Z1009⟩,⟨Z1973,(R (R (R Z5655 u36 36) u100 100) u109 109),Z1973,Z1973⟩,⟨(R Z2926 u128 128),Z6436,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4971 u93 93) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u87 Z1213 87),Z5366,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2223,Z5772,Z2223,Z2223⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6719,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5078,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1412 28),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2472,Z5866,Z2472,Z2472⟩,⟨Z3505,Z6869,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R Z5174 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R (R Z5572 u93 93) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2670,Z6136,Z2670,Z2670⟩,⟨Z3761,Z7204,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4487 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z5299 u114 114) u117 117),Z1076,Z1076⟩,⟨Z2050,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2050,Z2050⟩,⟨(R u121 Z2954 121),Z6500,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4993 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5385,Z1288,Z1288⟩,⟨Z2254,(R Z5796 u114 114),Z2254,Z2254⟩,⟨Z3319,Z6746,Z3319,Z3319⟩⟩,⟨⟨Z655,(R (R Z5107 u93 93) u109 109),Z655,Z655⟩,⟨(R u62 Z1510 62),Z5500,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2509 57),Z5926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z6892,Z3564,Z3564⟩⟩,⟨⟨Z902,Z5198,Z902,Z902⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5589 u36 36) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2714 u114 114),Z6212,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3803,Z7292,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z4920 u127 127),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1121,Z5325,Z1121,Z1121⟩,⟨(R u57 Z2099 57),(R (R Z5691 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6600,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5032 u109 109) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1352,(R Z5406 u114 114),Z1352,Z1352⟩,⟨Z2310,(R (R Z5825 u109 109) u114 114),Z2310,Z2310⟩,⟨Z3357,Z6780,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z5126 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u23 23),(R Z5519 u93 93),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2622,Z6008,Z2622,Z2622⟩,⟨Z3633,Z6913,Z3633,Z3633⟩⟩,⟨⟨Z945,(R Z5221 u127 127),Z945,Z945⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2826,Z6280,Z2826,Z2826⟩,⟨Z3835,Z7538,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z290,Z4945,Z290,Z290⟩,⟨(R u87 Z1177 87),(R Z5346 u114 114),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2183,(R (R (R Z5707 u36 36) u100 100) u127 127),Z2183,Z2183⟩,⟨(R u121 Z3058 121),Z6672,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5059 u93 93),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 Z1396 28),(R (R Z5427 u93 93) u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2409,(R Z5848 u117 117),Z2409,Z2409⟩,⟨Z3441,Z6821,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z777 12),(R Z5151 u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5542 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2647,Z6052,Z2647,Z2647⟩,⟨Z3708,Z7052,Z3708,Z3708⟩⟩,⟨⟨Z980,Z5237,Z980,Z980⟩,⟨Z1928,(R Z5638 u114 114),Z1928,Z1928⟩,⟨Z2884,Z6352,Z2884,Z2884⟩,⟨Z3878,Z7732,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7791,(R u1 Z7 1)⟩,⟨(R u28 Z987 28),(R Z5243 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1953,(R Z5643 u117 117),Z1953,Z1953⟩,⟨(R (R Z2900 u54 54) u64 64),Z6376,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4950,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1198,(R (R Z5353 u36 36) u100 100),Z1198,Z1198⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨(R u28 Z3091 28),Z6696,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5065 u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1401 28),Z5432,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2425,(R Z5855 u114 114),Z2425,Z2425⟩,⟨Z3456,Z6835,Z3456,Z3456⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5157 u109 109),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5558 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6080,Z2658,Z2658⟩,⟨Z3719,Z7126,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4267 u36 36) u100 100),Z35,Z35⟩,⟨(R Z1020 u92 92),(R Z5271 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1984 7),(R (R Z5663 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),Z6457,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4976 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z5373,Z1223,Z1223⟩,⟨Z2236,(R Z5779 u117 117),Z2236,Z2236⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6727,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z615,(R Z5084 u117 117),Z615,Z615⟩,⟨Z1450,(R (R (R Z5453 u36 36) u100 100) u127 127),Z1450,Z1450⟩,⟨Z2487,(R (R Z5871 u117 117) u127 127),Z2487,Z2487⟩,⟨Z3522,Z6879,Z3522,Z3522⟩⟩,⟨⟨Z873,Z5185,Z873,Z873⟩,⟨(R u65 Z1704 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2679,Z6160,Z2679,Z2679⟩,⟨Z3778,Z7261,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4709 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5306 u127 127),Z1082,Z1082⟩,⟨(R Z2056 u36 36),(R (R (R Z5680 u36 36) u100 100) u109 109),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2959 121),Z6520,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4999 u36 36) u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1313,(R Z5392 u109 109),Z1313,Z1313⟩,⟨Z2271,(R Z5807 u117 117),Z2271,Z2271⟩,⟨Z3325,Z6752,Z3325,Z3325⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z5114 u93 93) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1519 62),(R Z5507 u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2556 u114 114) u117 117),Z5960,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3591,Z6897,Z3591,Z3591⟩⟩,⟨⟨(R Z913 u114 114),Z5203,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1787 u36 36),(R (R (R Z5594 u36 36) u100 100) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2732,Z6232,Z2732,Z2732⟩,⟨Z3822,Z7458,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4929 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5331 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z6628,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z5047 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1381,(R Z5411 u127 127),Z1381,Z1381⟩,⟨(R u126 Z2386 126),(R (R Z5831 u109 109) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z6790,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5131 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z1606,Z1606⟩,⟨Z2630,Z6028,Z2630,Z2630⟩,⟨Z3651,Z6990,Z3651,Z3651⟩⟩,⟨⟨(R u87 Z961 87),(R Z5226 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1894,(R Z5621 u117 117),Z1894,Z1894⟩,⟨Z2836,Z6300,Z2836,Z2836⟩,⟨Z3860,Z7586,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4069,Z7808,(R u1 Z14 1)⟩,⟨Z997,(R (R Z5247 u36 36) u100 100),Z997,Z997⟩,⟨Z1962,(R Z5648 u117 117),Z1962,Z1962⟩,⟨Z2910,Z6404,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4954 u36 36) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1204 u23 23),(R (R (R Z5357 u36 36) u100 100) u114 114),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z2210,Z5756,Z2210,Z2210⟩,⟨(R (R Z3120 u92 92) u128 128),Z6709,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5070,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1405 28),Z5441,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z5859 u114 114) u117 117) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3475,Z6853,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z817 1),Z5162,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),(R (R Z5563 u93 93) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2662,Z6104,Z2662,Z2662⟩,⟨Z3737,Z7193,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4321 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z5283,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R (R Z5667 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),Z6472,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4983 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5377,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,(R Z5783 u117 117),Z2241,Z2241⟩,⟨Z3231,Z6736,Z3231,Z3231⟩⟩,⟨⟨Z625,Z5089,Z625,Z625⟩,⟨Z1464,(R Z5475 u114 114),Z1464,Z1464⟩,⟨Z2495,Z5890,Z2495,Z2495⟩,⟨Z3534,Z6884,Z3534,Z3534⟩⟩,⟨⟨Z884,Z5190,Z884,Z884⟩,⟨Z1729,(R (R Z5581 u93 93) u117 117),Z1729,Z1729⟩,⟨(R Z2690 u36 36),Z6176,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3784,Z7267,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4908,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1100 u54 54),(R Z5311 u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z5684 u36 36) u100 100) u109 109),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z472,(R Z5015 u114 114),Z472,Z472⟩,⟨(R Z1339 u94 94),(R Z5397 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5813 u117 117) u127 127),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3333,Z6758,Z3333,Z3333⟩⟩,⟨⟨Z689,Z5118,Z689,Z689⟩,⟨Z1556,(R Z5511 u93 93),Z1556,Z1556⟩,⟨(R Z2582 u54 54),Z5976,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3609,Z6902,Z3609,Z3609⟩⟩,⟨⟨Z917,(R Z5207 u127 127),Z917,Z917⟩,⟨Z1791,Z5601,Z1791,Z1791⟩,⟨(R Z2741 u54 54),Z6248,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3826,Z7477,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z247,Z4934,Z247,Z247⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5336 u93 93) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2159 u46 46),(R (R Z5700 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3031 57),Z6644,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5051 u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1388 u92 92),(R Z5417 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2393 126),(R (R Z5836 u109 109) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6806,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5135 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1612 28),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2635,Z6032,Z2635,Z2635⟩,⟨Z3670,Z7040,Z3670,Z3670⟩⟩,⟨⟨(R u28 Z972 28),(R Z5230 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5628 u109 109) u117 117),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R Z2848 u23 23),Z6324,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3866,Z7628,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4197 u93 93),Z7837,(R u1 Z18 1)⟩,⟨Z1003,(R (R Z5251 u36 36) u100 100),Z1003,Z1003⟩,⟨Z1969,(R Z5652 u127 127),Z1969,Z1969⟩,⟨Z2920,Z6424,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z335 7),(R Z4966 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 Z1209 87),(R (R Z5361 u36 36) u100 100),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2219,(R Z5766 u109 109),Z2219,Z2219⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6716,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5075,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1409 28),(R (R Z5445 u36 36) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2454,(R Z5863 u117 117),Z2454,Z2454⟩,⟨Z3500,Z6859,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z828 1),(R Z5169 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1689 65),(R Z5567 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6120,Z2666,Z2666⟩,⟨Z3756,Z7200,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4423 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u23 23),(R Z5290 u109 109),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1997 7),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),Z6488,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4990 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5382 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2246 12),(R Z5787 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3235 u64 64),Z6743,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z652,(R Z5102 u93 93),Z652,Z652⟩,⟨(R u62 Z1504 62),(R Z5490 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2504 u128 128),Z5906,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3548,Z6888,Z3548,Z3548⟩⟩,⟨⟨Z892,Z5195,Z892,Z892⟩,⟨Z1756,(R (R Z5585 u93 93) u127 127),Z1756,Z1756⟩,⟨Z2701,Z6192,Z2701,Z2701⟩,⟨Z3799,Z7288,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R (R Z5688 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6588,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z484,Z5019,Z484,Z484⟩,⟨(R u28 Z1347 28),(R Z5403 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5821 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3351,Z6763,Z3351,Z3351⟩⟩,⟨⟨(R Z702 u94 94),(R Z5123 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1566,(R Z5516 u93 93),Z1566,Z1566⟩,⟨Z2617,Z5996,Z2617,Z2617⟩,⟨Z3615,Z6909,Z3615,Z3615⟩⟩,⟨⟨Z941,Z5217,Z941,Z941⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5611 u114 114),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u126 Z2818 126),Z6268,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3830,Z7499,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z269,Z4941,Z269,Z269⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5340 u36 36) u100 100),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2171,(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z6660,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5056 u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1392 u92 92),(R (R Z5423 u93 93) u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2404,(R Z5841 u114 114),Z2404,Z2404⟩,⟨Z3425,Z6816,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z771 12),Z5146,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1630 u64 64),(R (R Z5534 u93 93) u109 109),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2644,Z6043,Z2644,Z2644⟩,⟨Z3691,Z7048,Z3691,Z3691⟩⟩,⟨⟨Z977,(R (R Z5234 u93 93) u127 127),Z977,Z977⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z5633,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u87 Z2858 87),Z6340,(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨Z3875,Z7687,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4221 u109 109),Z7850,(R u65 Z31 65)⟩,⟨Z1012,(R (R Z5255 u36 36) u100 100),Z1012,Z1012⟩,⟨Z1974,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1974,Z1974⟩,⟨(R Z2928 u128 128),Z6440,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4972 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u87 Z1215 87),(R Z5367 u114 114),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2224,(R (R Z5775 u114 114) u117 117),Z2224,Z2224⟩,⟨(R u126 Z3197 126),Z6720,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,Z5079,Z599,Z599⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R Z5449 u36 36) u100 100),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5867 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3506,Z6872,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z845 65),Z5175,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z6144,Z2671,Z2671⟩,⟨Z3762,Z7216,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4603,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z5301 u114 114),Z1077,Z1077⟩,⟨(R Z2052 u36 36),(R (R (R Z5676 u36 36) u100 100) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2955 121),Z6504,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1290 28),Z5387,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u12 Z2255 12),Z5800,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3320,Z6747,Z3320,Z3320⟩⟩,⟨⟨Z657,(R Z5110 u93 93),Z657,Z657⟩,⟨(R u62 Z1513 62),(R Z5502 u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u57 Z2512 57),Z5930,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z6893,Z3570,Z3570⟩⟩,⟨⟨Z904,Z5199,Z904,Z904⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5590 u36 36) u100 100) u109 109),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6216,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3805,Z7398,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z4921,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R Z1123 u94 94),(R Z5327 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6604,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5036 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,(R (R Z5407 u114 114) u127 127),Z1358,Z1358⟩,⟨Z2313,(R (R Z5826 u109 109) u114 114),Z2313,Z2313⟩,⟨Z3359,Z6784,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5127 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u23 23),(R (R Z5520 u93 93) u127 127),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2623,Z6012,Z2623,Z2623⟩,⟨Z3642,Z6920,Z3642,Z3642⟩⟩,⟨⟨(R u87 Z948 87),(R Z5222 u93 93),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1879,(R Z5616 u127 127),Z1879,Z1879⟩,⟨Z2827,Z6284,Z2827,Z2827⟩,⟨Z3837,Z7567,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z293,(R Z4946 u114 114),Z293,Z293⟩,⟨Z1182,Z5349,Z1182,Z1182⟩,⟨Z2185,(R Z5711 u114 114),Z2185,Z2185⟩,⟨(R u121 Z3059 121),Z6676,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z550 12),Z5060,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5428 u93 93),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2411,Z5850,Z2411,Z2411⟩,⟨Z3443,Z6824,Z3443,Z3443⟩⟩,⟨⟨Z782,(R Z5153 u117 117),Z782,Z782⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5545 u93 93) u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2649,Z6056,Z2649,Z2649⟩,⟨Z3710,Z7105,Z3710,Z3710⟩⟩,⟨⟨(R u28 Z981 28),(R Z5239 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R (R Z5639 u114 114) u117 117),Z1931,Z1931⟩,⟨Z2885,Z6356,Z2885,Z2885⟩,⟨Z3879,Z7775,Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34525 ok34525)
