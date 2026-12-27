import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s24934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962706092076) (lf 57349) (lf 57349)) (node (lf 58827831877675) (lf 8265042170506912530496) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237781) (lf 6494019607249497178132) (lf 121510599237781) (lf 121510599237781)) (lf 210014640652382)) (node (node (lf 1155085) (lf 15033172058) (lf 1155085) (lf 1155085)) (node (lf 1515669) (lf 9150593984532266614870) (lf 1515669) (lf 1515669)) (node (lf 6241869909) (lf 7969903260431649685546) (lf 6241869909) (lf 6241869909)) (lf 3440941)) (node (node (lf 14161240211) (lf 918834384642424872) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 1130514567479771162) (lf 1728707) (lf 1728707)) (lf 1603345245797105732) (lf 3424627)) (node (node (lf 253975) (lf 7822284278442500816950) (lf 253975) (lf 253975)) (node (lf 99740291233317385788735498) (lf 765686708812726280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407076245678) (lf 105557411708939))) (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059404) (lf 9150593972437638709312) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14564384919) (lf 972859988790345750) (lf 14564384919) (lf 14564384919)) (lf 3260681)) (node (node (lf 139275) (lf 1008892084880736284) (lf 139275) (lf 139275)) (node (lf 9076626847213796245654) (lf 1130484879457419272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 111063023091786) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 10256777044239291965446) (lf 1026937269984591912) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 117111747322053) (lf 1130525563401519142) (lf 117111747322053) (lf 117111747322053)) (lf 2023655) (lf 3506557)) (node (node (lf 106113677910173) (lf 100062672404534) (lf 106113677910173) (lf 106113677910173)) (node (lf 130305886822541) (lf 972852292208951304) (lf 130305886822541) (lf 130305886822541)) (lf 2023603) (lf 954873077803057163))) (node (node (node (lf 1122437) (lf 123158187999296) (lf 1122437) (lf 1122437)) (node (lf 385067) (lf 8265096220299510841420) (lf 385067) (lf 385067)) (node (lf 66526426865737) (lf 999900282681540634) (lf 66526426865737) (lf 66526426865737)) (lf 3195157)) (node (node (lf 1187857) (lf 1008892084880883740) (lf 1187857) (lf 1187857)) (node (lf 4362575901) (lf 1130488178260787212) (lf 4362575901) (lf 4362575901)) (lf 122609909481630) (lf 3359067)) (node (node (lf 85772310036618) (lf 8412580083304722071596) (lf 85772310036618) (lf 85772310036618)) (node (lf 15503909059) (lf 1130514570298343492) (lf 15503909059) (lf 15503909059)) (lf 61030211084363) (lf 13691347020)) (node (node (lf 1368227) (lf 1008916274136809530) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 8781316788803793485836) (lf 16040714443) (lf 16040714443)) (lf 974903) (lf 7114276875))) (node (node (node (lf 9740205152083120300038) (lf 125358016593996) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91880723694654925561987088) (lf 1117004865827848268) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1117015867454570696) (lf 882806693175001126) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3178785)) (node (node (lf 11879587985) (lf 8265105201110486532124) (lf 11879587985) (lf 11879587985)) (node (lf 1441187618913386528) (lf 1130534358286712852) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 9445746397716005191840) (lf 3506533)) (node (node (lf 121506840682645) (lf 963864885371519020) (lf 121506840682645) (lf 121506840682645)) (node (lf 1777865) (lf 630578719991365640) (lf 1777865) (lf 1777865)) (lf 7315693613) (lf 85771235967004)) (node (node (lf 1368103) (lf 1117009263874179130) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 7453277316283856453644) (lf 6107619411) (lf 6107619411)) (lf 16711884985) (lf 125354795368476)))) (node (node (node (node (lf 548869) (lf 11543461932) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 8412634137495366893632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990910679573217428) (lf 909808493958610964) (lf 990910679573217428) (lf 990910679573217428)) (lf 2105569)) (node (node (lf 81000833945388945089052676) (lf 16643981402) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405335) (lf 1117015860944044122) (lf 3691405335) (lf 3691405335)) (node (lf 6510321741) (lf 972878686393663536) (lf 6510321741) (lf 6510321741)) (lf 3309873)) (node (node (lf 1243039678052057092) (lf 6040272936) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1613893) (lf 1130494776672829472) (lf 1613893) (lf 1613893)) (lf 15369789637) (lf 3424633)) (node (node (lf 10805829783) (lf 864791191127326774) (lf 10805829783) (lf 10805829783)) (node (lf 113263389532298) (lf 7969786148149640167432) (lf 113263389532298) (lf 113263389532298)) (lf 1941681) (lf 125351036928011))) (node (node (node (lf 1597587) (lf 14227767354) (lf 1597587) (lf 1597587)) (node (lf 11611234445) (lf 8265060189303468556360) (lf 11611234445) (lf 11611234445)) (node (lf 14967038103) (lf 6272640667264605274138) (lf 14967038103) (lf 14967038103)) (lf 3195149)) (node (node (lf 81605370723245044590002182) (lf 7822194192156302082076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711622839) (lf 1130494775062216712) (lf 16711622839) (lf 16711622839)) (node (lf 6510338127) (lf 118759604551760) (lf 6510338127) (lf 6510338127)) (lf 3211601)) (node (node (lf 117658348609682) (lf 819749696221659180) (lf 117658348609682) (lf 117658348609682)) (node (lf 117111478853765) (lf 1130511270018580522) (lf 117111478853765) (lf 117111478853765)) (lf 16577847527) (lf 3441023)) (node (node (lf 123705863938193) (lf 900825483422728250) (lf 123705863938193) (lf 123705863938193)) (node (lf 1062970472097464460) (lf 5534689831825006821388) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1859795) (lf 112159514902604))) (node (node (node (lf 13221601413) (lf 112163608428616) (lf 13221601413) (lf 13221601413)) (node (lf 909359) (lf 963882476483821644) (lf 909359) (lf 909359)) (node (lf 119311441764553) (lf 747685504442744864) (lf 119311441764553) (lf 119311441764553)) (lf 3211543)) (node (node (lf 5435957261) (lf 7527136358968959959068) (lf 5435957261) (lf 5435957261)) (node (lf 532539) (lf 1130500272888872972) (lf 532539) (lf 532539)) (lf 53332689952801) (lf 3490139)) (node (node (lf 18143888236557) (lf 7822320301741961707564) (lf 18143888236557) (lf 18143888236557)) (node (lf 126458200129730) (lf 1130525565817438282) (lf 126458200129730) (lf 126458200129730)) (lf 61030076604459) (lf 15033171979)) (node (node (lf 11476983971) (lf 954875276826345530) (lf 11476983971) (lf 11476983971)) (node (lf 44535523156041) (lf 7969687071156861091852) (lf 44535523156041) (lf 44535523156041)) (lf 16712130743) (lf 125351439925259))) (node (node (node (lf 13422895236) (lf 117661971955796) (lf 13422895236) (lf 13422895236)) (node (lf 12953460911) (lf 1008922871206723668) (lf 12953460911) (lf 12953460911)) (node (lf 51133398212635) (lf 999900283486847014) (lf 51133398212635) (lf 51133398212635)) (lf 3326241)) (node (node (lf 1812111379) (lf 1008892084881145884) (lf 1812111379) (lf 1812111379)) (node (lf 106115221553312) (lf 1130496975025029142) (lf 106115221553312) (lf 106115221553312)) (lf 6913040483) (lf 3457383)) (node (node (lf 990879889489084564) (lf 1008900881645305900) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502109321) (lf 828744803935240200) (lf 119310502109321) (lf 119310502109321)) (lf 1941677) (lf 112159514787880)) (node (node (lf 88859811084653856798556166) (lf 126450683035706) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134467) (lf 972878683977744396) (lf 14430134467) (lf 14430134467)) (lf 761917) (lf 475176)))) (node (node (node (node (lf 286739) (lf 136350985551916) (lf 286739) (lf 286739)) (node (lf 95668988559498) (lf 8265096213702441074752) (lf 95668988559498) (lf 95668988559498)) (node (lf 1761367) (lf 828753600967917590) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 137997837049864) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241755165) (lf 7969876242132420296752) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 117108525670533) (lf 918844280247222312) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042086981) (lf 137999447359520) (lf 55531042086981) (lf 55531042086981)) (lf 1892455) (lf 3539321)) (node (node (lf 14966579351) (lf 8412634131997808754742) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921869) (lf 972878683709308936) (lf 44535388921869) (lf 44535388921869)) (lf 958547) (lf 900825483422728203))) (node (node (node (lf 872488965) (lf 15301640250) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 954873079279550536) (lf 15906218125) (lf 15906218125)) (node (lf 53332287348821) (lf 7231889373497756303386) (lf 53332287348821) (lf 53332287348821)) (lf 3326221)) (node (node (lf 1695889) (lf 774704904928591900) (lf 1695889) (lf 1695889)) (node (lf 4094124059) (lf 1130511267736879112) (lf 4094124059) (lf 4094124059)) (node (lf 6376087583) (lf 1071975470918910040) (lf 6376087583) (lf 6376087583)) (lf 3375445)) (node (node (lf 50029725442067) (lf 918828887084318764) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172896167502018) (lf 1130534359763107882) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15504023753) (lf 11543085067)) (node (node (lf 1008894837821505680) (lf 1008911876090232890) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (lf 958565) (lf 116554273030155))) (node (node (node (lf 73735) (lf 123158724870216) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 112157300310092) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043081) (lf 972878685319921696) (lf 136903762043081) (lf 136903762043081)) (lf 3326231)) (node (node (lf 3288604689) (lf 8412580074508629049372) (lf 3288604689) (lf 3288604689)) (node (lf 483383) (lf 1130534357749841932) (lf 483383) (lf 483383)) (lf 123710025212065) (lf 3375457)) (node (node (lf 51129505521677) (lf 7822338316140471222316) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933703852101) (lf 1130525566756962392) (lf 48933703852101) (lf 48933703852101)) (lf 13355938164705535279146) (lf 16643981323)) (node (node (lf 15235113123) (lf 1035940071326974010) (lf 15235113123) (lf 15235113123)) (node (lf 101553310987325458780586000) (lf 7453205258689818394636) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1117028512710705334) (lf 10469457948))) (node (node (node (lf 106507) (lf 14227947604) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 8412724220483030745172) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 7969876236634862157862) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 10134659219) (lf 1116978477548650524) (lf 10134659219) (lf 10134659219)) (node (lf 1153027619828400288) (lf 137998776270870) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15369789635) (lf 3457387)) (node (node (lf 1302559) (lf 864791188308705334) (lf 1302559) (lf 1302559)) (node (lf 50032947060803) (lf 828750301493461000) (lf 50032947060803) (lf 50032947060803)) (lf 1957999) (lf 94567328596012)) (node (node (lf 127005875298467) (lf 1035951066443415610) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972254741) (lf 7969669061156398088212) (lf 48933972254741) (lf 48933972254741)) (lf 2056413) (lf 737320)))) (node (node (node (node (lf 1138821) (lf 112162400469046) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 1008911876090445888) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564384979) (lf 7453367393773962166294) (lf 14564384979) (lf 14564384979)) (lf 3514795)) (node (node (lf 7526974222789667537028) (lf 16643981418) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669463) (lf 138002266234954) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 999895880608383024) (lf 14832804045) (lf 14832804045)) (lf 3227973)) (node (node (lf 1237015) (lf 1026932871938015272) (lf 1237015) (lf 1237015)) (node (lf 117111478853827) (lf 1130500274633703462) (lf 117111478853827) (lf 117111478853827)) (lf 1892579) (lf 3391869)) (node (node (lf 10625612834976808796176) (lf 9150539923744552026166) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 100344827939109294114947140) (lf 7969876220142187741192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13651122103079349665842) (lf 1008911876090232843))) (node (node (node (lf 4630618117) (lf 109964048269376) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1008916274136957000) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 8191120065332397817882) (lf 66526963769431) (lf 66526963769431)) (lf 3260687)) (node (node (lf 1433759) (lf 864776894657544220) (lf 1433759) (lf 1433759)) (node (lf 4362575931) (lf 1130525561388253192) (lf 4362575931) (lf 4362575931)) (node (lf 123160269340878) (lf 8781623064364780814404) (lf 123160269340878) (lf 123160269340878)) (lf 3359063)) (node (node (lf 85232590957989897477251082) (lf 1035922479140782124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412670172896167501956) (lf 1130534360165761072) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2040037) (lf 475147)) (node (node (lf 1335331) (lf 918844280247222330) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (lf 8121147479) (lf 117654858416139))) (node (node (node (lf 40134926016521) (lf 116561923440716) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 8486529206778466173004) (lf 1450033) (lf 1450033)) (node (lf 9150593986187843240136) (lf 8191327234213792120864) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3277083)) (node (node (lf 10805715085) (lf 8412634117704157593628) (lf 10805715085) (lf 10805715085)) (node (lf 11732417493144888000542) (lf 1130494775867523092) (lf 11732417493144888000542) (lf 11732417493144888000542)) (lf 123709890961569) (lf 3514795)) (node (node (lf 121506840682651) (lf 918828889097732140) (lf 121506840682651) (lf 121506840682651)) (node (lf 1477229061658452036) (lf 5903588682303826657288) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 7315742821) (lf 85765799510027)) (node (node (lf 1417349) (lf 116554273030202) (lf 1417349) (lf 1417349)) (node (lf 12396644407632368042000) (lf 6494019602851450667020) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1693419988264583256) (lf 116558702215196))) (node (node (node (lf 1155211) (lf 125358687682646) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 1008923970718351446) (lf 12282388643) (lf 12282388643)) (node (lf 12765561280206010400794) (lf 999890383050244134) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244331)) (node (node (lf 10403111059) (lf 94561892663336) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 1130494776270176282) (lf 13624713411) (lf 13624713411)) (lf 1876069) (lf 3309935)) (node (node (lf 6375612447) (lf 1008906378532044854) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 747672310303211528) (lf 58829979607107) (lf 58829979607107)) (lf 7449960495) (lf 100064886734902)) (node (node (lf 126456052433063) (lf 125351439925306) (lf 126456052433063) (lf 126456052433063)) (node (lf 119311307530437) (lf 6272613642368306118676) (lf 119311307530437) (lf 119311307530437)) (lf 140754267504860) (lf 16643981352))))) (node (node (node (node (node (lf 90117) (lf 112161729380396) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 9150485886046581620800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 7969786154746709934100) (lf 119311307415701) (lf 119311307415701)) (lf 2105593)) (node (node (lf 24740152582149) (lf 15301640282) (lf 24740152582149) (lf 24740152582149)) (node (lf 12349489300) (lf 1026943867054456922) (lf 12349489300) (lf 12349489300)) (node (lf 6241869901) (lf 882806693846089776) (lf 6241869901) (lf 6241869901)) (lf 3457325)) (node (node (lf 7748434236364146507923) (lf 105557411708968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1859779) (lf 137999044706330) (lf 1859779) (lf 1859779)) (lf 1603345246266892356) (lf 3252619)) (node (node (lf 6375596055) (lf 864791190053584950) (lf 6375596055) (lf 6375596055)) (node (lf 113813212455107) (lf 828759097586614280) (lf 113813212455107) (lf 113813212455107)) (lf 1958125) (lf 112159514787898))) (node (node (node (lf 1335435) (lf 12885426234) (lf 1335435) (lf 1335435)) (node (lf 11068532865974057410572) (lf 8486529200181396406336) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14967038163) (lf 999881586957221910) (lf 14967038163) (lf 14967038163)) (lf 3293449)) (node (node (lf 647185) (lf 774704901707366428) (lf 647185) (lf 647185)) (node (lf 1107986675685179542) (lf 1130485978969063432) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690034775) (lf 972888582535184458) (lf 53332690034775) (lf 53332690034775)) (lf 3195211)) (node (node (lf 84023517546408279781031942) (lf 123151745499176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840344261) (lf 1130534359494672422) (lf 125907840344261) (lf 125907840344261)) (lf 1892519) (lf 3359103)) (node (node (lf 123705863954589) (lf 1116992771199811638) (lf 123705863954589) (lf 123705863954589)) (node (lf 1062970472097464516) (lf 999873890375827464) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2056419) (lf 963880277192015879))) (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 8412670172889455689804) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 7453367395972985421850) (lf 66526963769417) (lf 66526963769417)) (lf 3227925)) (node (node (lf 1140957193) (lf 1026906483658801180) (lf 1140957193) (lf 1140957193)) (node (lf 4094009373) (lf 1130491476795719692) (lf 4094009373) (lf 4094009373)) (lf 1843297) (lf 3391835)) (node (node (lf 86871821664394) (lf 8486367059599694495788) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503909071) (lf 1130534361507938372) (lf 15503909071) (lf 15503909071)) (lf 61030211084331) (lf 14227767303)) (node (node (lf 1400995) (lf 1035937872303685690) (lf 1400995) (lf 1400995)) (node (lf 1827023) (lf 6272586616372495335436) (lf 1827023) (lf 1827023)) (lf 7986798647) (lf 9329000538))) (node (node (node (lf 9664798852) (lf 126457528238156) (lf 9664798852) (lf 9664798852)) (node (lf 11215841098488869093392) (lf 963886874530332756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1117015867454554312) (lf 909828290939273254) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211553)) (node (node (lf 792721505079361672) (lf 8412679153700431380508) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106115288670369) (lf 1130488178931875862) (lf 106115288670369) (lf 106115288670369)) (lf 1153045214564941984) (lf 3539301)) (node (node (lf 121506840682637) (lf 1008900880974168108) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564270217) (lf 7969624018563054534664) (lf 14564270217) (lf 14564270217)) (lf 7315497005) (lf 100064886702120)) (node (node (lf 30239321546787) (lf 1008923970718318650) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430150867) (lf 882806691430170636) (lf 14430150867) (lf 14430150867)) (lf 1153058410315055288) (lf 126454307012636)))) (node (node (node (node (lf 155655) (lf 123156845821996) (lf 155655) (lf 155655)) (node (lf 783720904639398026) (lf 918839884214009920) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972894631594852500) (lf 5903651740395191353366) (lf 972894631594852500) (lf 972894631594852500)) (lf 2105537)) (node (node (lf 81000834017446539126980612) (lf 125359358771296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691307031) (lf 1117018059967332442) (lf 3691307031) (lf 3691307031)) (node (lf 6510321693) (lf 1071957878195994672) (lf 6510321693) (lf 6510321693)) (lf 3244351)) (node (node (lf 10537312403) (lf 123151745237032) (lf 10537312403) (lf 10537312403)) (node (lf 46734412161093) (lf 1130496975696117792) (lf 46734412161093) (lf 46734412161093)) (lf 15906676933) (lf 3449251)) (node (node (lf 14966595743) (lf 7527172402059630149686) (lf 14966595743) (lf 14966595743)) (node (lf 113263322349706) (lf 882806691161735176) (lf 113263322349706) (lf 113263322349706)) (lf 2105521) (lf 126453166161978))) (node (node (node (lf 1597603) (lf 14362001466) (lf 1597603) (lf 1597603)) (node (lf 130303739125901) (lf 918844282260521032) (lf 130303739125901) (lf 130303739125901)) (node (lf 16577650839) (lf 828753601236353050) (lf 16577650839) (lf 16577650839)) (lf 3244301)) (node (node (lf 1187979) (lf 774704903854850076) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 1130496974085505032) (lf 16711688377) (lf 16711688377)) (node (lf 6510338079) (lf 122058139484240) (lf 6510338079) (lf 6510338079)) (lf 3244369)) (node (node (lf 117659959222418) (lf 819749697295401004) (lf 117659959222418) (lf 117659959222418)) (node (lf 125908377247941) (lf 1130514568553513002) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 10470121500)) (node (node (lf 123708011454621) (lf 954868679756480570) (lf 123708011454621) (lf 123708011454621)) (node (lf 8707854107422429315212) (lf 5682263784414951669772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1728691) (lf 1008918476045942860))) (node (node (node (lf 1220741) (lf 116561655005256) (lf 1220741) (lf 1220741)) (node (lf 11879702699) (lf 1008918473160212556) (lf 11879702699) (lf 11879702699)) (node (lf 136903762043093) (lf 792721500716531744) (lf 136903762043093) (lf 136903762043093)) (lf 3227927)) (node (node (lf 2214731785) (lf 7822284264148849655836) (lf 2214731785) (lf 2214731785)) (node (lf 4362526767) (lf 1130514566540247052) (lf 4362526767) (lf 4362526767)) (lf 53332287299617) (lf 3211615)) (node (node (lf 33537319477275) (lf 900814489514475564) (lf 33537319477275) (lf 33537319477275)) (node (lf 126458200178888) (lf 1130534361910591562) (lf 126458200178888) (lf 126458200178888)) (lf 58830516477995) (lf 15033524320)) (node (node (lf 12013854883) (lf 112156226453562) (lf 12013854883) (lf 12013854883)) (node (lf 53331750412361) (lf 8191048000041778364428) (lf 53331750412361) (lf 53331750412361)) (lf 16577781975) (lf 10469310492))) (node (node (node (lf 13422952585) (lf 14227816532) (lf 13422952585) (lf 13422952585)) (node (lf 12953460909) (lf 1026937269984641108) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905995) (lf 1071957877524906022) (lf 52232909905995) (lf 52232909905995)) (lf 3162407)) (node (node (lf 1812127763) (lf 1026906483659063324) (lf 1812127763) (lf 1812127763)) (node (lf 140750441873584) (lf 1130500273559961622) (lf 140750441873584) (lf 140750441873584)) (lf 7181475939) (lf 3359083)) (node (node (lf 990879889489084556) (lf 9150593961442522431532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490495625) (lf 7969669054559328321544) (lf 13490495625) (lf 13490495625)) (lf 15906676941) (lf 9328869416)) (node (node (lf 88859811120682653817520134) (lf 7114276922) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 7969876222341210996748) (lf 14430134419) (lf 14430134419)) (lf 1711431637323710524) (lf 12885426216)))) (node (node (node (node (lf 548883) (lf 12214288438) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 954868681233039424) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 7453250300183650320406) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 112711552835717) (lf 15301689444) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 137998105485324) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 909823887121399856) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 14295474325) (lf 954873077803057192) (lf 14295474325) (lf 14295474325)) (node (lf 97926090784102505085681668) (lf 1130525562998865952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1612353545167495266) (lf 3187075)) (node (node (lf 999887088878043286) (lf 918834386655871030) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 42336231399437) (lf 1071957875511640072) (lf 42336231399437) (lf 42336231399437)) (lf 974947) (lf 954868679756480523))) (node (node (node (lf 1409359877) (lf 15435874362) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907596) (lf 9150539933640156676168) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106603593) (lf 7453250302382673575962) (lf 48934106603593) (lf 48934106603593)) (lf 3162383)) (node (node (lf 1302667) (lf 7084369465202851627036) (lf 1302667) (lf 1302667)) (node (lf 33539064422427) (lf 1130514566271811592) (lf 33539064422427) (lf 33539064422427)) (node (lf 105784551419033653416149022) (lf 7969903274725300846660) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391829)) (node (node (lf 50031738724379) (lf 954857684640153644) (lf 50031738724379) (lf 50031738724379)) (node (lf 7822338331541218279556) (lf 1130514568956166192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2040039) (lf 11543863340)) (node (node (lf 1008911880453079196) (lf 1026926274868150330) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6376005711) (lf 6493920523659648335884) (lf 6376005711) (lf 6376005711)) (lf 958549) (lf 1008922874092453972))) (node (node (node (lf 188423) (lf 125357748158536) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 8412724216084984234060) (lf 16040452267) (lf 16040452267)) (node (lf 123709622493385) (lf 909815091028377632) (lf 123709622493385) (lf 123709622493385)) (lf 3162395)) (node (node (lf 5436088337) (lf 864776897476165660) (lf 5436088337) (lf 5436088337)) (node (lf 483359) (lf 1130485979774369812) (lf 483359) (lf 483359)) (lf 141302345490649) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 918828888023990316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120437257) (lf 1130534362850115672) (lf 44535120437257) (lf 44535120437257)) (lf 13355929156955920744490) (lf 16644137080)) (node (node (lf 1417379) (lf 112157300195386) (lf 1417379) (lf 1417379)) (node (lf 12396576851988690042896) (lf 7969714092754625363980) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2039929) (lf 105563585773596))) (node (node (node (lf 221195) (lf 136353669906516) (lf 221195) (lf 221195)) (node (lf 1499315) (lf 1008922871877861460) (lf 1499315) (lf 1499315)) (node (lf 12765570287955625001034) (lf 909818389563260966) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3424553)) (node (node (lf 10403094675) (lf 8486511165991677591580) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 1130525562327777302) (lf 1597507) (lf 1597507)) (lf 15504007363) (lf 3506539)) (node (node (lf 2214846491) (lf 918834384642457654) (lf 2214846491) (lf 2214846491)) (node (lf 58829040083011) (lf 720650712538939400) (lf 58829040083011) (lf 58829040083011)) (lf 7449960551) (lf 900814488306286603)) (node (node (lf 100067236438178) (lf 123152416636986) (lf 100067236438178) (lf 100067236438178)) (node (lf 102762974726248130400632900) (lf 6272586620770541846548) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105581) (lf 15033172008)))) (node (node (node (node (lf 1204357) (lf 12214550582) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672508940) (lf 1026926274868363328) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14967054551) (lf 7969876227838769135638) (lf 14967054551) (lf 14967054551)) (lf 3178761)) (node (node (lf 7527046280383705464964) (lf 774704900767809564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 828762948696850582) (lf 138003608412254) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832803997) (lf 909834889216999492) (lf 14832803997) (lf 14832803997)) (lf 3260741)) (node (node (lf 10256632915856606773254) (lf 1035940071326973992) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289283) (lf 138001058676774) (lf 117111747289283) (lf 117111747289283)) (lf 15504007335) (lf 3416479)) (node (node (lf 10625756950164884652048) (lf 9150548930943806783542) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 130305886871749) (lf 8781532959386884407304) (lf 130305886871749) (lf 130305886871749)) (lf 2056439) (lf 105560230330379))) (node (node (node (lf 4630683653) (lf 112163071557696) (lf 4630683653) (lf 4630683653)) (node (lf 401455) (lf 109958277054536) (lf 401455) (lf 401455)) (node (lf 66526426882121) (lf 8781415875692177211418) (lf 66526426882121) (lf 66526426882121)) (lf 3293455)) (node (node (lf 1695903) (lf 918820090991296540) (lf 1695903) (lf 1695903)) (node (lf 4094124077) (lf 1130534357481406472) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926440472734) (lf 8781623067663315697738) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490135)) (node (node (lf 85232590957989897410068490) (lf 94565114003500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14430052547) (lf 138002266783818) (lf 14430052547) (lf 14430052547)) (lf 1876169) (lf 1138746)) (node (node (lf 2886000675) (lf 954873077803057210) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 666609716033650700) (lf 7449862223) (lf 7449862223)) (lf 8121147447) (lf 117657073172566))) (node (node (node (lf 9740061023700435124228) (lf 117661435084876) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416622125) (lf 1026932872340865100) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008925627905638600) (lf 828755801064947750) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3293467)) (node (node (lf 11879456909) (lf 8486421093999130017820) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 1130514567077117972) (lf 1581121) (lf 1581121)) (lf 141302345441441) (lf 3375461)) (node (node (lf 86322065875085) (lf 954857685043019820) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270277) (lf 6272523563778688778248) (lf 14564270277) (lf 14564270277)) (lf 7315742797) (lf 864776894657298443)) (node (node (lf 1876141) (lf 1008922871206674490) (lf 1876141) (lf 1876141)) (node (lf 1728595) (lf 828755799320117260) (lf 1728595) (lf 1728595)) (lf 206716307144792) (lf 117658213859356))) (node (node (node (lf 1269899) (lf 126458199326806) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 1026938369496268886) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 828759099868315690) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260715)) (node (node (lf 12013723795) (lf 918828887084204072) (lf 12013723795) (lf 12013723795)) (node (lf 14161584323) (lf 1130496975293464602) (lf 14161584323) (lf 14161584323)) (lf 13134604257418382426180) (lf 3482023)) (node (node (lf 2080595991) (lf 1035927976698921014) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 7969741112153366380552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449927759) (lf 864791188308672523)) (node (node (lf 26940786663433) (lf 1117018059967332410) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510330785989) (lf 7969714097152671875092) (lf 121510330785989) (lf 121510330785989)) (lf 974959) (lf 100067101294636))))) (node (node (node (node (node (lf 155653) (lf 116559775957036) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 918839883140268096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 882806691967041556) (lf 121510330671253) (lf 121510330671253)) (lf 17249018081)) (node (node (lf 42334217805837) (lf 15435874394) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 1035951066443415642) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 909828291610361904) (lf 6241869853) (lf 6241869853)) (lf 3522861)) (node (node (lf 1220629) (lf 112155286781992) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 1130525562596212762) (lf 14161633475) (lf 14161633475)) (lf 15369789637) (lf 3375481)) (node (node (lf 778271) (lf 8265006136212335362102) (lf 778271) (lf 778271)) (node (lf 927853687049044106) (lf 7231916385199915925512) (lf 927853687049044106) (lf 927853687049044106)) (lf 2105583) (lf 6040272907))) (node (node (node (lf 1597579) (lf 13422362682) (lf 1597579) (lf 1597579)) (node (lf 11879686315) (lf 1026926275271098432) (lf 11879686315) (lf 11879686315)) (node (lf 14430134423) (lf 6272613645666841002010) (lf 14430134423) (lf 14430134423)) (lf 3326217)) (node (node (lf 385035) (lf 7084324429206577840156) (lf 385035) (lf 385035)) (node (lf 1107986125593821334) (lf 1130488177992351752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338139) (lf 999910180299456586) (lf 6510338139) (lf 6510338139)) (lf 3457357)) (node (node (lf 118209782145171) (lf 7527091331768779194412) (lf 118209782145171) (lf 118209782145171)) (node (lf 112713432342661) (lf 1130500274902138922) (lf 112713432342661) (lf 112713432342661)) (lf 16040911075) (lf 3383707)) (node (node (lf 123708011454623) (lf 8412724203990356328502) (lf 123708011454623) (lf 123708011454623)) (node (lf 990904631520952460) (lf 8191327221019652587528) (lf 990904631520952460) (lf 990904631520952460)) (lf 2056403) (lf 1008916274136809479))) (node (node (node (lf 10000375941) (lf 12885770304) (lf 10000375941) (lf 10000375941)) (node (lf 385063) (lf 954875278302806092) (lf 385063) (lf 385063)) (node (lf 12691792317210438565960) (lf 7969903251635556663322) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277077)) (node (node (lf 2214731789) (lf 1035913683047759900) (lf 2214731789) (lf 2214731789)) (node (lf 4362559543) (lf 1130494775330652172) (lf 4362559543) (lf 4362559543)) (lf 53332690018385) (lf 3440987)) (node (node (lf 1286173) (lf 864785693569187884) (lf 1286173) (lf 1286173)) (node (lf 117661570236610) (lf 138002265931850) (lf 117661570236610) (lf 117661570236610)) (lf 59930564976683) (lf 14228217940)) (node (node (lf 1466531) (lf 109958276907066) (lf 1466531) (lf 1466531)) (node (lf 1958095) (lf 828747003226963980) (lf 1958095) (lf 1958095)) (lf 16712130791) (lf 123152416636939))) (node (node (node (lf 109960827576452) (lf 13691076684) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681342992) (lf 8265105231896812109908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189259) (lf 101166210482214) (lf 52233044189259) (lf 52233044189259)) (lf 3244321)) (node (node (lf 1204243) (lf 8486466129995403804700) (lf 1204243) (lf 1204243)) (node (lf 141300197695665) (lf 1130491477466808342) (lf 141300197695665) (lf 141300197695665)) (lf 1153045214564909216) (lf 3359079)) (node (node (lf 121506572181645) (lf 1026915279752085548) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646729) (lf 828743704423596040) (lf 1646729) (lf 1646729)) (lf 1941733) (lf 9328607272)) (node (node (lf 56628540153895) (lf 123151745499194) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 909828289194442764) (lf 14295916739) (lf 14295916739)) (lf 893021) (lf 10469851164)))) (node (node (node (node (lf 155659) (lf 125355869110316) (lf 155659) (lf 155659)) (node (lf 95669055742090) (lf 9150503900445091135552) (lf 95669055742090) (lf 95669055742090)) (node (lf 990909030104334484) (lf 6272586621870053474326) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248821441)) (node (node (lf 81000834017453136398098442) (lf 15033253984) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7986405415) (lf 126450951569498) (lf 7986405415) (lf 7986405415)) (node (lf 6241820749) (lf 7453367408067613327408) (lf 6241820749) (lf 6241820749)) (lf 3277119)) (node (node (lf 14295408787) (lf 136347495383080) (lf 14295408787) (lf 14295408787)) (node (lf 55530505183301) (lf 1130500274231050272) (lf 55530505183301) (lf 55530505183301)) (lf 1941733) (lf 3473785)) (node (node (lf 10671579287) (lf 9150485880549023481910) (lf 10671579287) (lf 10671579287)) (node (lf 1679437) (lf 909828288926007304) (lf 1679437) (lf 1679437)) (lf 140753462198448) (lf 7114014727))) (node (node (node (lf 873787397950750852) (lf 737338) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879686285) (lf 7896161336625625464904) (lf 11879686285) (lf 11879686285)) (node (lf 9076798002144061571222) (lf 6494019610548032061466) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260685)) (node (node (lf 1302673) (lf 8412490002516081475612) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 1130500272620437512) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087639) (lf 130854232637520) (lf 6376087639) (lf 6376087639)) (lf 3260753)) (node (node (lf 117659959279767) (lf 864785690750566444) (lf 117659959279767) (lf 117659959279767)) (node (lf 117111747289221) (lf 138000118448170) (lf 117111747289221) (lf 117111747289221)) (lf 16577781927) (lf 327691)) (node (node (lf 123708011454609) (lf 963875879145439290) (lf 123708011454609) (lf 123708011454609)) (node (lf 1062970472097415308) (lf 5903624713299868942348) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1126035161941164210) (lf 1026932871938015243))) (node (node (node (lf 13221666949) (lf 117661166649416) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 1026932871938129996) (lf 11879702695) (lf 11879702695)) (node (lf 123709622509769) (lf 882806692772347936) (lf 123709622509769) (lf 123709622509769)) (lf 3277079)) (node (node (lf 3288473609) (lf 864776896402423836) (lf 3288473609) (lf 3288473609)) (node (lf 532535) (lf 137998105182220) (lf 532535) (lf 532535)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 15944730714125) (lf 8265042159511796252716) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200178882) (lf 138003608223824) (lf 126458200178882) (lf 126458200178882)) (lf 13355938164705535475786) (lf 15435874315)) (node (node (lf 15235080355) (lf 1008918473160097850) (lf 15235080355) (lf 15235080355)) (node (lf 53331750395977) (lf 8781343810401557757964) (lf 53331750395977) (lf 53331750395977)) (lf 16577781943) (lf 94568469331996))) (node (node (node (lf 109960827576452) (lf 123159530176596) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953460881) (lf 116555346821204) (lf 12953460881) (lf 12953460881)) (node (lf 52232909905947) (lf 7453367402570055188518) (lf 52232909905947) (lf 52232909905947)) (lf 3227943)) (node (node (lf 3422773267) (lf 1035913683048022044) (lf 3422773267) (lf 3422773267)) (node (lf 140750441873568) (lf 138001058545686) (lf 140750441873568) (lf 140750441873568)) (lf 7181492323) (lf 3391851)) (node (node (lf 990878240020267148) (lf 1026915280154820652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564270217) (lf 6272586614173472079880) (lf 14564270217) (lf 14564270217)) (lf 15906676909) (lf 125351036780555)) (node (node (lf 88859811120685952419553286) (lf 136347495645242) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 963886882651390098) (lf 909804095912099852) (lf 963886882651390098) (lf 963886882651390098)) (lf 2105595) (lf 13422362664)))) (node (node (node (node (lf 548899) (lf 105565330604086) (lf 548899) (lf 548899)) (node (lf 33538393350187) (lf 9150539929242110165056) (lf 33538393350187) (lf 33538393350187)) (node (lf 12618104422856315822162) (lf 909828289865531414) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3318163)) (node (node (lf 112711552966797) (lf 136354743648356) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 138000521404464) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 7969903263730184568880) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 14295408773) (lf 1026930672914726952) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 1130534359092019232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13208400242012121219110) (lf 3219847)) (node (node (lf 1318945) (lf 9150503894947532996662) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 7453367386077380771848) (lf 44535388872717) (lf 44535388872717)) (lf 974931) (lf 963875879145439243))) (node (node (node (lf 4630585349) (lf 868410) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 8265105225299742343240) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 765696604417376282) (lf 66526426882133) (lf 66526426882133)) (lf 3211535)) (node (node (lf 1433739) (lf 7527091322972686172188) (lf 1433739) (lf 1433739)) (node (lf 3959840811) (lf 137997836746760) (lf 3959840811) (lf 3959840811)) (node (lf 123710025162959) (lf 972885277557784644) (lf 123710025162959) (lf 123710025162959)) (lf 3473749)) (node (node (lf 85231410240267290920763402) (lf 94564040261676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412634141899923931268) (lf 138000521101360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892553) (lf 12214255627)) (node (node (lf 1008911880453079184) (lf 1035933474257109050) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449747535) (lf 828743704692031500) (lf 7449747535) (lf 7449747535)) (lf 991351) (lf 116555346771979))) (node (node (node (lf 319495) (lf 13422641224) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 1008918473831350348) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 972865486348484640) (lf 136904298930389) (lf 136904298930389)) (lf 3195163)) (node (node (lf 5436219409) (lf 8265042150715703230492) (lf 5436219409) (lf 5436219409)) (node (lf 450607) (lf 1130488178797658132) (lf 450607) (lf 450607)) (lf 123710025179297) (lf 3440993)) (node (node (lf 88521223397525) (lf 8265060173910305767468) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166948361) (lf 1130534363252768862) (lf 48933166948361) (lf 48933166948361)) (lf 13355938164155175485482) (lf 85771235426332)) (node (node (lf 15369347235) (lf 1117004865827602490) (lf 15369347235) (lf 15369347235)) (node (lf 12396644407632502292496) (lf 6272640659568023879692) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1693419988264583256) (lf 109961632350236))) (node (node (node (lf 352267) (lf 14362034262) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 9150593983432754987092) (lf 1466531) (lf 1466531)) (node (lf 12765570287955625000986) (lf 7969903258232626429990) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3457321)) (node (node (lf 12013707411) (lf 1008892085552283676) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 1130534358420930582) (lf 5033730115) (lf 5033730115)) (lf 15504007331) (lf 3539307)) (node (node (lf 2214846487) (lf 954863182198292534) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 828753600028393480) (lf 58829979623499) (lf 58829979623499)) (lf 61030076833871) (lf 100059450884103)) (node (node (lf 126455515504802) (lf 1117015860944044090) (lf 126455515504802) (lf 126455515504802)) (node (lf 102762974726248130400632852) (lf 7453178241490100633620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105565) (lf 15301640232)))) (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (node (lf 11068532865974057410602) (lf 105560230543424) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 122610110881943) (lf 909809593470238742) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 7527046286980976582794) (lf 85765799608348) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107986675685277862) (lf 138004682154094) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832738461) (lf 107764488208452) (lf 14832738461) (lf 14832738461)) (lf 3342661)) (node (node (lf 10256777031044682629126) (lf 112157300195368) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840311491) (lf 1130514568285077542) (lf 125907840311491) (lf 125907840311491)) (lf 1958119) (lf 3441021)) (node (node (lf 87046201075363972919820304) (lf 1008906378532306998) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713566560397) (lf 909801896888844296) (lf 112713566560397) (lf 112713566560397)) (lf 2023651) (lf 918844280247222279))) (node (node (node (lf 9463472261) (lf 116561118134336) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 9150593976835685220424) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 909828290133966874) (lf 53332287332425) (lf 53332287332425)) (lf 3326223)) (node (node (lf 1695919) (lf 954848888547131420) (lf 1695919) (lf 1695919)) (node (lf 4094124061) (lf 1130484879725854732) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340830) (lf 1071975465952673872) (lf 123160269340830) (lf 123160269340830)) (lf 3178841)) (node (node (lf 711654513434574986) (lf 7527136367765052981292) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14430101705) (lf 138003608961118) (lf 14430101705) (lf 14430101705)) (lf 2040009) (lf 12885426183)) (node (node (lf 3422904355) (lf 963880277192015930) (lf 3422904355) (lf 3422904355)) (node (lf 1695947) (lf 7969660049559096819724) (lf 1695947) (lf 1695947)) (lf 974951) (lf 123154631229530))) (node (node (node (lf 9740205138888510980100) (lf 13690945612) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622121) (lf 9150611993433217990732) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867454570708) (lf 7453250308979743342630) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3375389)) (node (node (lf 10805715081) (lf 7896161312436369653788) (lf 10805715081) (lf 10805715081)) (node (lf 4362575905) (lf 137998642053140) (lf 4362575905) (lf 4362575905)) (lf 1153045214564942040) (lf 3391845)) (node (node (lf 121506572230797) (lf 8265096202707324796972) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646789) (lf 7231754255613330292744) (lf 1646789) (lf 1646789)) (lf 7315742765) (lf 918820095219302428)) (node (node (lf 1876101) (lf 1026937269984591930) (lf 1876101) (lf 1876101)) (node (lf 5839167571) (lf 7231889365801174908940) (lf 5839167571) (lf 5839167571)) (lf 16712130745) (lf 10469720092))) (node (node (node (lf 1400971) (lf 14362165334) (lf 1400971) (lf 1400971)) (node (lf 1515699) (lf 1035945568885227606) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 101166478917674) (lf 1810525) (lf 1810525)) (lf 3309867)) (node (node (lf 14161207443) (lf 100059450884136) (lf 14161207443) (lf 14161207443)) (node (lf 15235326147) (lf 1130500273828397082) (lf 15235326147) (lf 15235326147)) (lf 1603345246266892386) (lf 3359091)) (node (node (lf 253979) (lf 100062672142390) (lf 253979) (lf 253979)) (node (lf 99740291179273090748661770) (lf 828755799051681800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503516619794991923246) (lf 1008906381418037302)) (node (node (lf 162730942472230) (lf 7822320312737077985344) (lf 162730942472230) (lf 162730942472230)) (node (lf 121510330785941) (lf 828753600833699860) (lf 121510330785941) (lf 121510330785941)) (lf 974943) (lf 11543199788))))) (node (node (node (node (node (lf 286725) (lf 117659287601196) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 8265060184905422045248) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990910679573217476) (lf 101165002522644) (lf 990910679573217476) (lf 990910679573217476)) (lf 17249018049)) (node (node (lf 80999653353768227677749252) (lf 868442) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405351) (lf 123152416637018) (lf 3691405351) (lf 3691405351)) (node (lf 6510321749) (lf 101166881570864) (lf 6510321749) (lf 6510321749)) (lf 3178801)) (node (node (lf 10182981046450943836164) (lf 116553870164008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15235375299) (lf 1130534358689366042) (lf 15235375299) (lf 15235375299)) (lf 1876195) (lf 3408249)) (node (node (lf 10805829787) (lf 8486367065097252634678) (lf 10805829787) (lf 10805829787)) (node (lf 927853687049044106) (lf 792708306576998408) (lf 927853687049044106) (lf 927853687049044106)) (lf 1958065) (lf 9328869434))) (node (node (node (lf 1335443) (lf 13690830906) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 7822338331533634011208) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577716439) (lf 7969714100451206758426) (lf 16577716439) (lf 16577716439)) (lf 3178765)) (node (node (lf 647199) (lf 7527046286976412385308) (lf 647199) (lf 647199)) (node (lf 12953526455) (lf 1130491476527284232) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 1071967774337515594) (lf 6510338135) (lf 6510338135)) (lf 3178833)) (node (node (lf 100066162565266) (lf 7822239236948668891180) (lf 100066162565266) (lf 100066162565266)) (node (lf 125908377215173) (lf 138001058709546) (lf 125908377215173) (lf 125908377215173)) (lf 15504007335) (lf 3408255)) (node (node (lf 106113677893777) (lf 9150593966940080570422) (lf 106113677893777) (lf 106113677893777)) (node (lf 1062962225558880396) (lf 8781623031379431981064) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056371) (lf 112156226453515))) (node (node (node (lf 1155205) (lf 136352327729216) (lf 1155205) (lf 1155205)) (node (lf 7449468967) (lf 9150539935839179931724) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509781) (lf 828753601639006240) (lf 123709622509781) (lf 123709622509781)) (lf 3162391)) (node (node (lf 3288473613) (lf 85769020981276) (lf 3288473613) (lf 3288473613)) (node (lf 4362559535) (lf 1130496974353940492) (lf 4362559535) (lf 4362559535)) (lf 53332690018337) (lf 3473755)) (node (node (lf 18143888236565) (lf 7527172396562072010796) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457663258818) (lf 1130522267282505802) (lf 126457663258818) (lf 126457663258818)) (lf 61030076801067) (lf 14362001415)) (node (node (lf 1859747) (lf 1117002666804314170) (lf 1859747) (lf 1859747)) (node (lf 16040845519) (lf 7453178237092054122508) (lf 16040845519) (lf 16040845519)) (lf 16712130775) (lf 123154631311456))) (node (node (node (lf 109960827576452) (lf 136353133035596) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132681310224) (lf 9150548947436481200212) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52233044189211) (lf 972878685722574886) (lf 52233044189211) (lf 52233044189211)) (lf 3277089)) (node (node (lf 1543675923) (lf 963856089278496796) (lf 1543675923) (lf 1543675923)) (node (lf 141300197695649) (lf 1130494776001740822) (lf 141300197695649) (lf 141300197695649)) (lf 1153045214430691488) (lf 3408231)) (node (node (lf 720662262378037388) (lf 94565114265644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564270277) (lf 7969660047360073564168) (lf 14564270277) (lf 14564270277)) (lf 1941709) (lf 112155286634507)) (node (node (lf 88858040197222780681601030) (lf 125351037190202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916691) (lf 101164465651724) (lf 14295916691) (lf 14295916691)) (lf 892989) (lf 136349911810076)))) (node (node (node (node (lf 286731) (lf 126455380754476) (lf 286731) (lf 286731)) (node (lf 94569476931722) (lf 954868680159297600) (lf 94569476931722) (lf 94569476931722)) (node (lf 990910679573102740) (lf 828747003898052630) (lf 990910679573102740) (lf 990910679573102740)) (lf 3187075)) (node (node (lf 112711552868493) (lf 136354475212896) (lf 112711552868493) (lf 112711552868493)) (node (lf 7986405399) (lf 1117018059967381604) (lf 7986405399) (lf 7986405399)) (node (lf 6241820701) (lf 882802289357127728) (lf 6241820701) (lf 6241820701)) (lf 3309887)) (node (node (lf 10537312389) (lf 1116998268757737512) (lf 10537312389) (lf 10537312389)) (node (lf 55531042054213) (lf 1130514567882424352) (lf 55531042054213) (lf 55531042054213)) (lf 1876165) (lf 3506553)) (node (node (lf 14966579355) (lf 7822338321638029361206) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 101164197216264) (lf 44535388921925) (lf 44535388921925)) (lf 958563) (lf 9329000506))) (node (node (node (lf 1089541) (lf 15033172026) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 8265096218100487585864) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 828755800259641370) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 1433745) (lf 8486276978811053899804) (lf 1433745) (lf 1433745)) (node (lf 4094124075) (lf 138001058430984) (lf 4094124075) (lf 4094124075)) (node (lf 6376087631) (lf 999917876880851032) (lf 6376087631) (lf 6376087631)) (lf 3342673)) (node (node (lf 1269787) (lf 900814488306401324) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 1130525563669954602) (lf 125907840311429) (lf 125907840311429)) (lf 1892581) (lf 11543085063)) (node (node (lf 864779649745649808) (lf 105559156588602) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (lf 991349) (lf 112157300195339))) (node (node (node (lf 1613957) (lf 13422510152) (lf 1613957) (lf 1613957)) (node (lf 16040468655) (lf 1035940071327088716) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930391) (lf 101165807829024) (lf 136904298930391) (lf 136904298930391)) (lf 3293463)) (node (node (lf 5435957257) (lf 8265006121918684200988) (lf 5435957257) (lf 5435957257)) (node (lf 3959873583) (lf 1130525561656688652) (lf 3959873583) (lf 3959873583)) (lf 12986944728738600517664) (lf 3342687)) (node (node (lf 18143888187405) (lf 900814490588217388) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 138004682096720) (lf 1646665) (lf 1646665)) (lf 13355938164705535475754) (lf 1138794)) (node (node (lf 12013887651) (lf 1026932871938015290) (lf 12013887651) (lf 12013887651)) (node (lf 53331750395921) (lf 6272613637970259607564) (lf 53331750395921) (lf 53331750395921)) (lf 16577650871) (lf 100066027552796))) (node (node (node (lf 1138699) (lf 125358553464916) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 1117009263874228308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 882796791798988838) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 5570256915) (lf 85769021243420) (lf 5570256915) (lf 5570256915)) (node (lf 140750441808032) (lf 1130514567211335702) (lf 140750441808032) (lf 140750441808032)) (lf 15504023779) (lf 3441003)) (node (node (lf 990879889489035404) (lf 9150611975841031946284) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 7453178234893030866952) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 7113867275)) (node (node (lf 88859811120685952352403462) (lf 1026943867054456890) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 8191264172823892541452) (lf 1744981) (lf 1744981)) (lf 2056429) (lf 14227767336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109963377180726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 963875879414054976) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419557713788950) (lf 972878684648833046) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3350935)) (node (node (lf 6346382602072256233604) (lf 136354877866086) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669479) (lf 138001863581764) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 972874282441506864) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 954848892909928580) (lf 954875276826345512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 112713432342723) (lf 1130496976098770982) (lf 112713432342723) (lf 112713432342723)) (lf 16040911075) (lf 3375485)) (node (node (lf 53330676293661) (lf 8412670160794827784246) (lf 53330676293661) (lf 53330676293661)) (node (lf 51132458639373) (lf 882780299124572168) (lf 51132458639373) (lf 51132458639373)) (lf 811091) (lf 105559156588555))) (node (node (node (lf 1409392645) (lf 16643981370) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 9150548940839411433544) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 7969759136447480545306) (lf 53332287348809) (lf 53332287348809)) (lf 3244303)) (node (node (lf 1695883) (lf 819740900128636956) (lf 1695883) (lf 1695883)) (node (lf 3959775259) (lf 1130522262853320712) (lf 3959775259) (lf 3959775259)) (node (lf 123710025162911) (lf 8191327254005001420868) (lf 123710025162911) (lf 123710025162911)) (lf 3490133)) (node (node (lf 85232590831888008332066826) (lf 1026915279751823404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670170696942895236) (lf 1130525564072607792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16711999689) (lf 12214951990)) (node (node (lf 1008911880453062800) (lf 105560230330426) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6375989323) (lf 7231790286609372577804) (lf 6375989323) (lf 6375989323)) (lf 8121147495) (lf 1026938369496236039))) (node (node (node (lf 1122313) (lf 136352864600136) (lf 1122313) (lf 1122313)) (node (lf 1071953480082866342) (lf 9150593979034708475980) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 136904298930377) (lf 999887084515360800) (lf 136904298930377) (lf 136904298930377)) (lf 3244315)) (node (node (lf 9731940489) (lf 7896125283639350624284) (lf 9731940489) (lf 9731940489)) (node (lf 450591) (lf 1130491477332590612) (lf 450591) (lf 450591)) (lf 141302345490593) (lf 3490145)) (node (node (lf 88521223397517) (lf 8412634126500250615852) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852041) (lf 5460866824533992112136) (lf 48933703852041) (lf 48933703852041)) (lf 1941613) (lf 819740903416971292)) (node (node (lf 1876131) (lf 963886874261880890) (lf 1876131) (lf 1876131)) (node (lf 12396644407632502259728) (lf 828753600296828940) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 206716307161204) (lf 112160655638556))) (node (node (node (lf 614411) (lf 123159664394326) (lf 614411) (lf 614411)) (node (lf 1466515) (lf 1026937270387376212) (lf 1466515) (lf 1466515)) (node (lf 12765570287955624935450) (lf 972868784883367974) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195179)) (node (node (lf 14161191059) (lf 9150611967044938924060) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 1130491477735243802) (lf 1614019) (lf 1614019)) (lf 1035953273856082082) (lf 3285391)) (node (node (lf 270367) (lf 100061598400566) (lf 270367) (lf 270367)) (node (lf 58829979639883) (lf 7231871349203642138632) (lf 58829979639883) (lf 58829979639883)) (lf 7449960527) (lf 100059450884107)) (node (node (lf 126456052375714) (lf 1035953265466703930) (lf 126456052375714) (lf 126456052375714)) (node (lf 102762974726248130400518164) (lf 7969687075554907602964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1941725) (lf 868392)))) (node (node (node (node (lf 1597573) (lf 12214681654) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 1116998268757950528) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16577667287) (lf 8191264178321450680342) (lf 16577667287) (lf 16577667287)) (lf 3227913)) (node (node (lf 7527046286980775231620) (lf 85767947091996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107986675685277846) (lf 1130480481410842632) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1008927826794610844) (lf 972885284000301124) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3490121)) (node (node (lf 10256777044238822162438) (lf 1117004865827602472) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377182403) (lf 137999850012710) (lf 125908377182403) (lf 125908377182403)) (lf 16040911015) (lf 3473789)) (node (node (lf 10625756967207516225552) (lf 1026920777310224438) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 130305886871693) (lf 7969903241739952013320) (lf 130305886871693) (lf 130305886871693)) (lf 2023635) (lf 918844280247222283))) (node (node (node (lf 10000343173) (lf 12885639232) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 954875277229064268) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 972878684917268506) (lf 66526963769429) (lf 66526963769429)) (lf 3178773)) (node (node (lf 927837191354318986) (lf 85767947239452) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4362575917) (lf 1130485979237498892) (lf 4362575917) (lf 4362575917)) (lf 123160269275294) (lf 3277145)) (node (node (lf 86871888846986) (lf 864785692495446060) (lf 86871888846986) (lf 86871888846986)) (node (lf 15503909065) (lf 138004682702958) (lf 15503909065) (lf 15503909065)) (lf 136354878750920) (lf 12885426187)) (node (node (lf 6644129827) (lf 109957203165242) (lf 6644129827) (lf 6644129827)) (node (lf 14966972619) (lf 8191020978444014092300) (lf 14966972619) (lf 14966972619)) (lf 974935) (lf 125351037190155))) (node (node (node (lf 79791760605864921497911300) (lf 123158993305676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416605737) (lf 1035940071595622476) (lf 35737416605737) (lf 35737416605737)) (node (lf 1117012018962530504) (lf 828759099599880230) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3522845)) (node (node (lf 11879456905) (lf 963856088204754972) (lf 11879456905) (lf 11879456905)) (node (lf 4362477601) (lf 1130525562193559572) (lf 4362477601) (lf 4362477601)) (lf 1013431976714764448) (lf 3424613)) (node (node (lf 88521223348365) (lf 954857686116761644) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495625) (lf 7453115184498247565320) (lf 13490495625) (lf 13490495625)) (lf 7315693645) (lf 85771235835932)) (node (node (lf 125355869618308) (lf 1035944469373550650) (lf 125355869618308) (lf 125355869618308)) (node (lf 6107603027) (lf 7969759128750899150860) (lf 6107603027) (lf 6107603027)) (lf 141303956054201) (lf 123155772080156))) (node (node (node (lf 1663115) (lf 136353804124246) (lf 1663115) (lf 1663115)) (node (lf 1466517) (lf 8486511197877514797142) (lf 1466517) (lf 1466517)) (node (lf 6510321755) (lf 972878685991010346) (lf 6510321755) (lf 6510321755)) (lf 3391789)) (node (node (lf 12013756563) (lf 864791188308672552) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 138001058578458) (lf 1663171) (lf 1663171)) (lf 1603340847750594628) (lf 3391859)) (node (node (lf 6375596059) (lf 7527136373262611120182) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385855918090) (lf 7231889363602151653384) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16040911055) (lf 1026920777309929483)) (node (node (lf 1400875) (lf 900825484630753344) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 7969741118750436147220) (lf 117112149942421) (lf 117112149942421)) (lf 909407) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p24934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c402880b91c9e02a431987130cc237646bf8e109c9f01d40388ae91c722afa726c3b71c97342c5774e49828a0502723c3b7015137ce1458aea9aff05140c38d4b02e22b946bf8df29c8b08fc0dd80750c7219bc05481ef0a2215d42c08d4116a9390e075817b00ea0adc14581351c4a363c32b467d8d9a19f2720cb251c7f01f46ba468f83761a3c16c82b70bfe161c583468f8d161a3c38186cd0cda18ec0f780a90a220eec6a0824f0b0138ee71d8b069c53070c7144e3d82ee337e2648cde9c770adc59846998e061a6271cc079044e083271bcdbf0b0e2c8a71ac7151c6718d40544cdf876602a41eb8cdf0c6538c606580c3161237745624e2f81d2039c57c8d4b15cd38b615b8b249c5701f47054e2980fa08941074e278c3e18aa712c0eb0235388e15b82029c4301d41014df58b5e37d209fc07b0be2093413780ad01b604fc69b80f302dd387615f825f05c1383e6fd8e0f054e387270fc051019605d40cc811b1b1e199270ecad51a9637ec2d3859b053d384e01f8ce89c1b1abc348863095ab38347098ad49c3719f470cc6cd0c5d385e0678b029c2b036c116826e9c270a0457f4e1180f2036c1168dae9c1b383470746178c2e1aba707c8350592211231ec5f102da18f46e04e0d820a38246fd4e0b839209441084e098b4e0a9c1414e078bfe2bd2702c24d03e5380e2eb8e018bd61c1c38d87188ceb1bec33a4dff803600f46fec16f028137ee41a82d1103d37e60568d908c33186435b4df7849a34ea6f9c5f1017202b40c38df304dd37d62da85d69be708b40b74df18e4e1b0e38d86c28e131c2c3844de78c7602a22ecc5af0b6a17641ef84810e0e0fd4359c71b0d65379616d8de71bc937be49d82c9128937b66f389b69bd717fc5824de980aa35340f38da115f5379e16882c913113796166897c9bc706ac1774de19a9a0b341334ddf80f6083c1068027017234da6eec1871af5376e6c282f09a9706346a54dd980f603cc0ad81409b0b03646c246418c821c5430e4dd795f615245804dd58bde163225ec4bd1549374e11b8239162d37461db8dbc9a8702b40598d429b9f0a04550457b80aa18e433780a90af607ba6b8c0a91ae219da1b6c04106d937366858b2a9b971c0c3364dc982362ba26e3c0cd018e2a7a6e2c6650c3f1c0c30f4dc39a162aca6e0c0d700c536fe1dc8dbd9a162c726ddc053015236340914db981aa02a26dbc2f9075936d606880cd154d340601f8d009b671c543144cd39a92098a37ec5990bd6334c37e4db19b3a2d326d7c047012d36b638a86769b5706ac1784d9d878636726d4c079007a025a6d3c0650c7b17c401e803f02d9185e05486170c79369631b80a89b470efc2604da1837208426cfc0270421367621484c09b370ee46858b329b33192c08d4d979a162c026cac05b000a046a6c9c5ef0bda16326c8c03f00c5362e6c580a89b1f1c0c3254d8d8c961c0c31b4d8b8c7233fc08d4689815218ec13286158c2a1a226c4c54915dd361e039807515f5361603c815f1a85360e38986469b03016c6a3c0a91a8e186a32cc6f70cb135fe16d81989abb35743354d7d82f6046a6bdc1571ad135e6389866a9aef1c5432a4d75838608426b9c0a90caa35c638a86349adf19840cd4d6d833202a46b5cd470cc135a603d813e9a8b35140a4807915a1359e056826e9acb03c40934d638c9a1bdc3374d618236016c6afc6471abb1c4c30d4d5b8cc6356638a864099e701fc6794d578c2a19c26aac46f1a7d354e01e80628ddb1c6c3764d5181a60662307c60f169d353e33880a90c2a18ea1b4c36900d1352e03d8d4a9a9b06ec0f34d4b81f2050a130c2611a9302a43438d478e2618ca307c0d504c21a1c307863301520ec469f4d45828a051c0a48ae115a2350e02280969a830edc69fcd0b169534f602080629a7707040f94d39838207d269bc07b028534d61e184c09a670c84698c499080d34be22585e29a5b072c0e685ac8c3318643874d2b84e60a0a693c5c91a4d34a62e486031a4f0aa42f14d25838a00b2691c1c3008e077a690c3e30936044c20446d3899a1acc38d86d29a3f159c2fc46c18e4a1b0268ec6c10e4a1c12380c1ab09cd1b1623a85990d8a1c2c38046b98e4a1ae268dc26d04d202fa68cc027005213da68bc4cd0e121c2c36a4d15803600a41994d138852108c0814d1181be018a1b6c36d00d1343e2fa849505d606ca686c2ff0709342e03f83bd05fe0e2a684c5190b59341e33587130d0d12ee1e18191085212ea682c0b1017606c2681c3470b960d12680c0dd00c933fe37b864c99fb0ef467dc34719f3146429085ac99ef02dc01646df8bd61b7c385871c838b07140e385ac99eb0ef41a24cf3877e0e2a678c495075133be2ce85a9085933b60c584ba99d70ec41ea4ce981ba018a673c0dd06d20192672c0f1022d06de24a83ac836706dc05681b299c715bc2fc4ce181be019a1b5c36b00cd337e38986a6870b01fc1de838499bb17b42f884e6897b2acc2378ab8897312f405d84b899b70fa41f58cd983ba075c0164cd78b4a335624e85f899a71c9438b4cd184a608322a8c55b06ea1542667c5af0bae13f4666c7070dbb1c6c36e4ccb843a33262f586830df61c7a663c56f198b12542fc4cc389060dd423c47238e4a1c8a660c3e507ce00b265fc437079a0d622eac5af0ba9) (q (ReplayFast.packedGroup 6 0x2be403981e3019605c405c80b300a205240cc81ff0cce0adc37b8b170c5a08341098031010d07fe075807303fe04d2331c35b0689097617b834483ff195c32a87030e2a192c331811d0336104426184b883c70b3416d80cb00ae05c402881e303d62be40398e250c8e193438986f70c4e186c31c81ff0152032c05680b300a2097402d802f00622b147088097163208a46e9425d80ae2be403982db019602b405c825d163238441378ac504262ce60188e0683ff0b7c71b8b1883d7015c0b880bb016617c42f781eb1b3607fc57e8e0f1c52161c5838db71bad07fe0b88d9b019601440398e250c9a1bdc31c866f167207fa6cdc0cb03f608e46b04b3980a205c4712864d0dee191c389862703d62ce46cd4e2f8a2216026cdc0cb015a02e4028826f042638bc6cd82470b0e3662717c073017202cc0dc800704222b1c703c149010d366e03981710cde02ec05c81ef0a2216042bd8d999c522cc259cc05102e2389432686f70cf601cc05680b9037608fc13782c78426388a0f5c0cb02e202e402882c700e63894323864d0e261bdc30d86390cde07ac0fd8e1503ff05c405d80b91c8206ec11f80a903de366c28885811671078e16d819500ae17c40b581e3058e01cc2f8819500ae05ac0288171058e389432387130c36193437b866f03d607ec32587030cae03ac0a280b9026a366472081ff1c59366605c8e1483d7032c0b880bb017201446b0805b047208fc12380071c8207ac71c85110b022cc2163c0cb00ae05c405c82c71ac208e411f8afd1c722bea163c057017207ec70a8afc83c7015c0a280cb023205c40288af900e603ac712864d0c961bdc38186390cae04d409b8dbd00e605c42d3859b054a379416383770151015e0b880bb017202cc2d3859b1a96063c0c381e31c0e393c02b82a51c622c845848e6b1cde2c5c6ef82110426009c01581410716051458e80771b320b7c7338b191cc238e437b8ac50c5a021a6ccce6b1c62066470f86671c5e1bdc56c862d1bb2021c56240579c5639e456b8e6900ad2b5e03a80771b99015e7158e4f1c0e061c0b8805100ae2c2c0658e49015218dc56b8703000a3662724ce2b017602e41248d7f16612b5e70381871c562c2c0658e791c9e05c405680b90166014431986370e261c0c31386610c96046c72480e505b60b7c0a08b25028a09bc56b8213010d015e7418e4f1c0e05c40288057000a397a02bce831c9e381c0b880b300a2015c0a080e51cbf046c32686f70c7239ea02bc18700ae3a0472f8e810482051473c8e4f1c0e061c0b88051015218cc31b8ad70e261c0c73e86610c96085c0908e8516193a060a28e7902e201447408e831cf62b5e7278e07030e05c402886330c6e1c4c38186610c96046c09080e715ae3a16253819a95af2b0c6ec8ad69d07061c72b4e81828a061c2f885ed010205bc73e8213027e39fe14082ec9cfb030c0b88051010e18a438a86351cf709040544e799c56393c7038187031e05c405680b9016601445898b2f019601d41208e79015218cc31b87130e06189c330864b1c92046c16d82df01ca00140738b3702822b7c13781451bb2084c0438ace9cf3063c73ace751cef342c5a44e75817602e41dc8d7f16a939ce2a48b489c9f078c05c80b31c9e39bc738cd75162d39be0f1812f1c1e02ec05c8d0b163a15245918e6d8a3a1602735c03100662b146ec8ad89cd30eec7228d409ccb09245984e5585be099a727c285017234ea703cd4b031e2bcc0f18ae71c0e391605d80b91aff147c2c041e3830e063c6a58171017602e402881e31c8a2b9457980cb048a39346bf8e4f015218dc381866d1c522ba40dd81ef0a2216047034da1817202cc6a681e71b422ba26bfcd4b1c8a09140c38ae50196078c2d3859b03c20a9402885ed05de2bac0fd82df0ef635fa722c18700ae39547228e5f819636d45864e459caa078c6a585a70b360784152812f1c1e061c0c78171017602e40288e5f03f62cdc5868e411c8a1bdc32686671cc2399c7244e5f83c605c41228d609b2b02e40598d4d03ce36845854d6180a23654366867103ce00440038d609b2b0144311864f1b2939761dd8d409cab395405c8e5f030e395c0f18d4b0b4e166c0f082a5025e383c0c781710176014472e8e450dee399c7348e151cc939a60c3818f1ca639842c38b549ccf0b244bb4e65825e383c05d818f1cba02cc2f885ef0a9217fc6db8b489cc7342c5874e618cce19340b880b300a2046c09080e5094605040a2819a9cab061c72b8e549cbf061c72b82db1cab39540c78e5d9c522cbc2c38e5b8bfe2cc272cce291615395e06580cf162139560f1812f1c1e061c0c78171017602e40288e450dee19343338e49162617fc729c587162939260b880b300a2046c0cc80e51c91078e14581e29ad702a46b5819e9b6f0e246db838a83c7061c6a580510bda2b94065824503c60bbc6f981fb05be35fc728c2d10f0135fe6a5818715ca0b7c0c78af31c9a05c41b9c0a90c661c4c343826683c7352c6bf8abf0062063c5798e4d048a061c57280cb02e2014405c8e4f015218d438a86110c661c4c330861b0c4e04bc70780ad0166016c0f18373028205140cc808705b62b4e109826e86e7352c0c38ae5017602cc01480e501e60e2c00b8ad315de0dcc0a780889aff352c0c78af31c9a09140c38ae50196) (ReplayFast.packedGroup 6 0x2cc26b8c0510239353e0fc826f050a0b6c16c4d41837e06f42b186fc9a0f068c7158057167b383c6eb8b06870315241c04b3980ae068c7158afb02e201440c88ae91c4a07fc162819895ff090473248fd8c3e1aaa459c241056e004c00a813b06f20822147c3b911fa0eec4594289851e0a2437e499d8bfe2cba459c18b1ced1a3e31980a88d170b7c15b892c8cf3364c335ce45034518be1db8d968af7161c57e41a3817602e473681a283d70adc4f241a38346078e12482451645068e0f581a30312078c05c80b30af62c8c58a8b550c5e35d4598462f80ae2c1c039817100a2350405486350e2a19dc32a80ad056e06ec10182131a8a355409c457b83d6078c02b85ff16422c142bd8b2f056e18bc31dc3b91ced18be2bd8b2f0376015c582807302e2014405486350e2a19dc104860f8a9239da2bdc0b9016635d22bac21304c50a367148d0b1bad0a1e14682870df90dce2a489ea83d7068c0c48e568347068c05c80b303d635d457442c7869a0d1c1b0842c83db353c0f441eb8346078c5798e4d15ce07b402b8ae300e605c405d80b900a208fc0f58af50b02144416381e90ce21b3431d80a9019e2bc2163c1fb0b0e2baa0f5c1a303c617fc57941e38346064457381e303f62bac2c3805715c638a457482b703da01cc122818b15ca032c0b8805103d62bd410486770e2a342c31a8aef077202a20f5c19103462b9c0f181fb15d6161c57a8e2915d2152472541e383460644573818b15ca169c2cd82a503c637946db81ed00ae2b8c0398245019605c402881eb0ce21b3431d80a906ee392a0f5c245059a079a0f1c1a303222b9c0f6805715c601cc122818b15ca032c2d3859b054a05c405d80b900a2078c0f48511058e16045758af51a162bbc1dc80a90c6618d438987150c4e19dc0f58ae9056e152410442c783da015c571807315ca032c0b880510bda09641778ded1c6e2bd42ba837283db02e405981b90376084457441e380a2068c0c8805715c62b9c0c58ae50196078c122866b0e261a1c0f682671be507b60c881a303162b94065805715c601cc573824502e2014433886cd0c7602a433687030cf218bc0f58ae903760adc10485770b0e2bd20f5c05703222b8c039818b15ca032c05c80b3041a38e41098b39157d078e039824502e202ec05c80b31b4219c433686cd0e0618ec34580a905b20adc574821100560e2c57783b115e1068e0b880b900a2169c2cd811903c607ac6de824505160a942bd868f0c1e068c06181ed03160b1c6ca8ac30cda38e43818b0b0d16381a0f6c28b0232015c0c988b301d60a2c12280bb017202cc0288813056e26740f681e70a2206e42c082111cb526760b886710d9a193c09184a7095a36bc0d2899c83470a2c2bd868f0232015c57f8193034622ca57fc171051609142bd868f00e601440c582c71b2a19c4366863b0152394c47ec3b91cc522ce02b8193167a2cdc1718daf1c3225c2307c1e303d636f414581190b4e166c152857b0d1e09140288259019a22cc30782c711fa2d52163c28b0af61a3c2f6818b05de0b1a47ec073048a2bfc59782b711f92bfe0b880bb017202cc108820d0056084c1c5826107722d22307c051048a0a2c2bd80cd11661a3c039805702e202e405988130bfe183c71d8213041922ce05d80b90b02144468381ec8d1f091402b80b9016637446f4866b0e261a1c2ff8b070b0e2bf406682668af70a2c122805702e202ec02881fb0af62bdc6e88aff15fa0b8c7148e170ef61a3c57d457b83f60a2c1228171017602e4028807311662c3472b8e5903760adc16c868b0d1a1c0c37b866d0af607bc7178b14916707ec145818b034635c459e82e3166d068e05c8813056e390472482e31b5e04cc25288b303462612724ce29164d0dce1238051019a0dca71bc239017602e42c0851103d2341e68382669c63044c2064e1f8dfe16626dec1eb0232169c2cd82a51b7938660398245017202cc02882b702662cbc108820d1c7206e41098acf03ce030c01880871c3219c26e9c2c911f935c6039824502e202b405c805103f62cdc1378e291c2a161c1098b2f159e2d545a681bb056e030c1da8d7104050b1e039828b048a05c405680b900a2062c712864d0dee19bc33d8d9503f62c3472c826f03760b1a6e8cb0503162bda6dec28b15b30b2440941eb83c6046402b85a70b362be4584818b054a2c840f58ad91b6f0b3473341eb83c62c240c58b211ba202e408c85a70b360a9402b8af900e605c405d80b300a207ac58b8211041a00ac109838b163a11bc6d7826b1632033411d86889b5f260c16889ae83d7078c584818b1642015c57c82b703d626bc56cc46f1b7907ae0f18b090482062c5908dd1034207ac58c82e3163507ae02b8af900e605c405680b300a203343448213042e36bc56241e382e2374c56c8d9b03c6065405c80b300a217b41228db7041a38c40758e251c3e192c0a281490e0607ac34582ef05b20adc7088ac69c63015c05c80b3041a383c57e8afb0b0e2c1c2a48d969b6f2b646e981950bda07ac13582ee95b3374c0ca811900ae064c0f1817100a22be40758e251b6e387c3258ac5028a051c3818ad90d16350c1148b170482381e15b82d89ba7065408c805703260a2c57c8dd3028e2b641408b1a9ba7015c57c80cb02e202e4059805103fe0adc7384db780ae))) (q (ReplayFast.packedGroup 6 0x195433b86a30c96098c04f8d9d0786052c57742638a860904039817d00a202a431b87030c9604c402b83c3098210440df8a9d15d6098c0de8d9d15dd06fe02b83c30982104402881bf08d303ac08e42638262015c1e184bf098613042088543048201cc0be8051015218dc381864b0c6a1c5433b86330e261a9c15b84a115d606ec1048375037a33ac103cdb115e106fe6ce8af4837b05f40398262813f0adc120817d00e611c423488b30a920df4104878f040e0e342b18011037e06f410985fb026a051416180850dfa2a4c023809e9a8b1c9c3004575878e2d3a2a1cd0b0a8615d41da83b9168915d62a1824902fa04c4039805700a202a431b87030c9615d47158d9d0786052c57445758a8604c46698d45026205f4124807300a202a431b87030c9615d4575c05700a236741e18ae702971304075814a8aeb01f41248051015218dc381864b0c661c4c34380571c7e02f426084111b3a2bac0fd81c30aea083a575c0511be604845754d4580fa04c402b824b1a0f17c42f683c3098212fc05f841b01c2139a669c24900e605f402b8b171b3a0f0c6698ae88a8704c454d8b4b0a862cc403e8e0b1646078c0be807300ae36741e18af519a71304075828b082236ea54dc3c715362a7612a8d7e9537015c1e3817d0b0e18446ce8371162e2c9457481fb0cf30a2c6b046118476091458c437184a639b2131c0eb051636ea098cd0b04c604c40678b4c842b092c71c413184c62d2410a826316aa0ee4039805102fa092405486350e2a195433b86a3026238ac5978549056e2a741048011026904c610a826316aa0ee4039817d00a2092405486350e2a19dc5908131165e152415b81bb041104c61318b21042a2d541dc807302fa014412480a902622cdc0fd807d0492334c10981c3041d04c603e86350e2a184431987130c4e098c0398051049638e41068211159e084c0dc8031050e021c1b88131002d11b62ff8b4e88cf0be406d83ac84c7342c13142878062022a131c21508de17fc5a542159a16098c5a4846908e22a6c33c807300a22d3406783b11a0e08d4127825504a62cdc5908b2f03f606ec0be80a90c6a18dc38a87030cee19b466982091a9a086410a854b050d098e6838255049e08d4233846d08de05fc33c80731a8a342c13145478a8e02a254cc7130d4e0f4a131c05115322d145998b1d019e0ecc0dd81fb015207b431986350c6e1c4c38a87030d0e19dc33682630412079c2ae821509da0a1a6a2cd0704a611bc6e64d43959608cc345c2170d15341e1e28e6c8cf30adc6d0866b80fa094c6ba45478c6e187c02f414b8822047202bc66b0296062c02b80cf03ff2d3c2ff8b4c834735045a5414b9cae015e0d180bb0172015c6858d7f1a0d015e02b81a31c56361c0b880bb017201440a581ff0312062c56f8d43015218d438a86550cee1a8c6bf8d0b1b2a37a4144cdd715e907fe0a58057034638ac6c38171017602e40288d5503222b7c33585471a160a2433c86550e2a18d40548d71056e27ac0ff8577162919e615b8138851302e405d81a315be015c7158d8702e2014414486790151151e335814b1b12351415b89eb0aee151a6a2cd890cd602e405d81a31aaa2b7c0c8814b00ae38ac6c38171015a014405486350e2a195433b86a31a8a342c6f4cdbd1baf03ac15b813a9ba3002402e4dbd95de22cc1c04d898cd602e405d81a31aaa2b7c0c88e2b051236f26aac1a31aaa02e405d8ade9aab19ac0d18d430296015c7158d8702e2014405486350e2a19dc32a8d8702e2355409c82b71b2935560b880ad1b2a351415b89eb1a1617fc7394d45962a351415b821302760044101414b80ae068c7158d8702e202ec05c8051029606240c58adf1b42350c15b80a90c6a1c5432a86770d4619ac685828f0c1e355407581349aab2a746a0c5ff16912a7624282b70a9211bc23888b3040e08241be8a9b0bf60b0c6a0460f95e611bc577428f9aaa2d520a5c1a302e202ec05c860f0322052c56f8a9d1672342c6bf82b71ae207fc1474d7195ea0ee457741ff80a207fa59cce2b1afe0a2256fce2b1afe2bfa54ec14b0c1e064402b81a31c56361c0b880bb0172014405486350e2a195433b8d0b1afe19e454e8135002203ac1048d8915e92a76307814b056e19e631b87030c9618cc3898661034638ac59c8b0a8297052c3358679051f0a3c58a4679828a19e40a485470772342c56f45479a7e150e1d88b4e851337341dc8b308297068c715866b15fe183c0c8866b0266051402b81a31c56361c0b880ad0166014405486330c6a18dc38987150e06198432a86770d46192c6de8d0b02962c5458788b30a920df4103838d010a084c04e8ac2829704c42428145032219e40b88051029605246e88d711c4a10441f082850972130c0cf8a9d1bca150c2a3854915320a2254ec285153a34fc6f2854b0a8a0a226e8ce11157d36f602b81a31c56361c0b88051015218dc381864b01722ba471282851a752b7e7088aca8c1f068c6a18e2b1b42015c6c3817100a20adc12080a915be18d438a86550cee19ac09a8011041236f43078b549a8702ec05c8d7f1cba39d256fc145034638ac6d08241056e015c6c3817100a202a431a87150cee19ac6de8b551626342c0a3814916922b7c56785491a86084c1034dbd88de17fc69f4da19b9a11bc5974d95933a) (q (ReplayFast.packedGroup 6 0x3b470780570aea0efc5818b45028615240138211165907fe2c381ff03d702f405b858700ae07ac146866d8286009c31dc52303e9150e2ff8e7683d703b41e181bf0b0e078c06780bd016e015c1468d4b0286009c07282111a160ebc0768e0f00a207ac03a80a90c6e1c0c32585fb0a922c742a18aee8bf7014457a8543164507ae1d780bd016e01440f58b1715d201dc14580a91b1a3722146c0ed1c1e0a3458345998a922ba22a1c28b023513fe58a8d7b15a111b61228b1688d301ec6b4814301e602fc06d80e102dd07ae076805716022cac6cf8142837f06040c28af31a962c12098c0a9153218ca076c0ed019e030c0668b350bf60adc098882c81db03b40df413985be26ba076c1eb02720ebc076813100ae169c2cd8a9d056e2c7c6858b45076e081c6d8828b054a25da162cdb71b5d07ae0df813903d637341db8a9b165d07ae1d78370827306fc076817d00e6014416281eb047602a431a87150cee19546a680ed026201cc15b8787027604e400880e9028a080c109821715ba2b3454e804b0162025a0f5c1eb037f06fc6c9421980a202a431b87030cda18cc389868703f637820f5c219058a03b409881eb163d086616280ed163e2cb4122807d04a60844106817d0372084c10c42c581da06fc59a40ed8262015c2d3859b01da0ebc1da83b1051234fc2a18d0b1b3a2c7454d82a515de098615b828b12ed07ae0fd81ea81db06fc2f685ef01da163210cc07300a202a431b87030cda04c40fd826103ce0a146db40ed81da03be1e28a9c81db05f42368571026201cc028823b015218cc31a87130e2a186c32a8677058a0adc4f5846902760d4c00880ef01da080c10c851d13d213b42de85130dca1b9c392871b0db61bfc27f859913ce143c54b42c588da08ec1e28371058a14741a78353068e0bdc594446d8ae206fc098807300a22a540be8d0b078a0dc45998a9d164a38b430889eb0a3a02a42a589e90c6a16f438a85130caa1b9c09d871b01de03b470f4469826201cc028813b000a0172162c07300a202a431b87030cda18d438a86550c661c4c343861b02622c5c0fd805f000a001c09d81e7058a099a0f5c2b7121106fe0df8e2b049a07ac1d78b391afe397409880570c760dca0f5c17d03d606fc1268e2b026201cc02883811afe2b7c05486370e06192c236846887030f0c1e283810bfe0dca1c0c3c5169d07ae0be8381037e0934039805115be02a431b87030c9607ac54e8469849a38ac098805706e61304234863b856e1e1c683446988220144214846915d10dce5978b551a160adc1b98b4883d7161c1c081bf049a38ac098812f00ae07ac07080bf0f0e17fc71d41eb894217fc0f5438182fa06fc715858715fe01cc02880a9026222cc2ff8381056e27ac2b9852313d10e061e18b2e837f06fc09880570b4e166c1c0863b0b0e342c6ce82a51ae22d3c6df828b0aee268231dc5871cba18ec5aa438182fa01cc02883810b0e078c05486370e06192c5758381037e0f0c02b858703c6130420884a1037a081a1c0c1bf0b0e07fa10ac7150d4506fe0df83b50762161c69f41bf82fa0854098807300ae01442f885ed0702130425f84110b0e078c05486350c6e1c5438186550cee1a8c32581bf15d6342c6ce841b037a36f42738cd301c235d603e824b017d2d4603f838887030f0c10ac21505130ecc1d88e76842b2d442c381e31bd2342c039817d00a202a431a87150d4604c46ba83571b1208541c0817d00e604c431a87150caa0adc09d80e500ae0a245a98421025136261a7807302fa014405486370e0619b431a87150caa04c41798013002a0d1c6c4813a9aeb342c31a87150d4619540be813100e636846cc82b7027205141c0805703d635d459f4d999a16085631a87150d4604c403982151b3135d60708dd09a83014405486330e26186c02f800703d92d461d7813100e601440be83c503c602a431a87150d46342c4598b51042a0e061c08d40842b17fc5a48b2f06f608541c88ace96a3014409883c5075e01cc0be81e3015222cc02b86350e2a19546f48d7506ae0d3c31b87030cda0bcc009801502760adc5a884110692362628882d103dd2d461d780bd016e06f42ff8af3165e2d4410884211b1122ce31a87150cee19540be80731a7e36644598dd69bd32c842ff8b229aeb342c31a87150d4636846ba8dd78c6a1c54351865502fa0ebc05880b7026201cc69f8d9906f60adc1c6838f072204e45a18ad1028a012404c4d75875e02f405b813100e617fc6ba8b4907022cba6d0c6330e26186c6d04dd185c606ba0f5c5ed0be2138c0988b55162a366426481ea9b4301446e84d89804e04a26b0c0a91b1a04726a6ce2b1659274603f838a8297274c2b989d0826304c402b814b0182033406180cf166a17ec15b8acd00f20f0c5498d0b1a993556145854912f9353625085a70b362d146d88207163e0a94145858712fa15245a74a93849a02fa2fdcacd042a2cb204fc6550cee1a8c04f414b9a16052a2a1c3b5153a34fa238c35307a1052e2a182b702fa04c4039805700a2052c1d784c1082211c46ce8aef01d6047432686f70cf617ec54e8b4b076a2d122fdcaef04822c740dd828b041235842bb81fb1696161c59944718a86052c15b83771069098e6e2819e8297150c120817d026201cc02b8051015218d431b87150e06) (ReplayFast.packedGroup 6 0x2c345648b37029211bc45f41e3964a2b1c5858b2f02920b7c23788cc8273015c5558aad154e12f415b8138837b005c0de82b5162e0adc0f1838116322c5c58f85f10bde08cc1d48ac50722085c49841e3856a2c5c15b8017163206f42f885ed05de078c58480d7007a0b7c4d7846f06e62c8215ac017037a0de415a441d876236e21c0c03d19d10de60208ce8856b005c0de86110be217b417781e301ae00f415a8373878e12fc26084e700cb113403242b580aa05f403982b5056e06ec1bc86350e2a19dc101821306e50de61bc8b3516222d340688e4686f30ec405480d501a62c321b9c03d01ae01e42f885ef1b52026c6d3835f07450ad62f685f109c62c945858b2f165a0b7c23784c91431078e2f6801705de17c42d3859b0bde0ea40b581e3078e12fc26084e7083a0abe152837883c717bc11985f10bda138c0f182b7070211bc45f89cb13ca26bc49a8085032e2b0a0f1c5ed0be2138c5928ac716162cbc596839105be132450341bd8c2205f4039805715522ad45558aad00aa03541d882b7037602a431a86390e2a1bdc32a86770d1a080c1098217153e01e402381bd1b0a0364550809701d2051409a41bd856e05f402b85f10bda2a9c1b982df078e12fc2608e0709ce0a2c20e8aa2802f005c0de8e29167906f612c857a832701046884017802e02e405980570b4e166c2c381e303262acc58e8465054a2bbc14581bd055e2caa0decb1d00aa2d2c0398171056e06ec4be85ff0aee15cc5a481ef031619c436684691bcd064e71480170326169c2cd8465054a161c0de428f80aa390a0dec2b5031602b46a983788327169c2cd8465054a161c00b80b90166064c0de821101da068a0decd95056e06f44be89770a920a3a232c0170322161c0d180ad1a79020e14580eb048a015415b81bb12ee07bc25680830ce10e2605680571aa62aaa1bcc5f10bde0ea40b58389056e0dc4232828b163e2c241bc8ac488cb2b945788379157d0e265968b0b162e2b1c574839102920a2c45a4381959e2c4c5a6837982920e4445d43738bda17c42718057097a2ae455a8aa7099227921b8c97d12ee0dd44b942b580ae2aac15b82b4802f38a400b42af842203b606f80ec8347015c55d81198bfe2ae2076c01d00c5005e00b858702fa2cf200bcd870232161c59e82af0b4e166c1528371056e005c58e8aef169601540dd80eb051625f42ff8573169207bc1e184c10ce21044041c6cd0c9e048a00bc2b70b4e166c1528371056a037c00b81a3010627ac076854905162c8a041c2b7056a037c00b8083097e1304208841b06e62c8c5738dbf013e014c07587150c9204721b9c2b70be217b414580ed15da37944db82e309cd068e2d3859b054a0f0c0d181bd81060dcc16285ff05c62cfa041c46f0c1e0a2c5904017856e1dd43bc897712fa0ddc23780ed0a920de40758b2316aa0f0c0dd84c1082206f4091864d0c961bdc38186130cf6195c00b8203026a00bc0418213028a025c56842b580ae2aa45518d5515750abe2c38b3d02320dc45958b1715d22cc41dc899d0786130420881bd0786130420d84bf00ae2aac06f85f10bda17bc59684e701922b1c01e82af06d60e8a157c03d00f2037c04c815f0c7909862fe82af056a0e22103c5a70b360a9402b8aa9154612f413041198be217b42328587167a13fc06f8d9d023211b4235842109ba06d208cc4650b0e0dc46ce8b3d1b0e0e042a182b71b3a04641dc85490f1a27ac237809f16261c5431a80a901a6081a1c0cd9d051e2d542f885ed070111ae2d3859b08d50e062718575169d068e0d185ed0be2138c1d7837107022c845aa8b13169a0dcc02a80d31c6a027a1c0c46f070215d615b85ff13ca132458a44ff80ae2acc55d82b70a9227ac6ce84bc88d70b8c14e846b024d11b6094846b803633a2234cb4501a62c3a233c057154e034c55a44658b0e36746ca406d808601b21c5c03d1b810dc6120846c858f1bdc322421987622c0a02bcd0b00ad07ae16f819881db166457a405780ae07ac6c94057878a2a741e280570432130425f81eb01da01ec0a18e6d04a600a400d80270be217b42f7851d08360d1c273853b1af608cc0ef421983d60f14076807b1a96015c0a180290a3a166c2d282c681db1844076805715fa2c0457c80cd03f60864260842915c6060433c421981da0dc457d807715fa03340df8b050c5e08621c4c46b08ca1bf2146c51f03e907fe120823b164907ae2c380570be217bc0f584691c56093414681ff00fe0e241c58467152511a6685858703c607ac0768e0f00ae014427f807b1a9635a40a1828d028a00a407280f3049611a426084110bf615d42a48b1d15de2b6c0dd841b051600cc5a3811f0c8e193438986f70c7e19bc08381ef07e2144437f8b408aeb352c5958ae9030215d22fdc0570982014457a8ae116622c8c0c0828b006606ec20d85fb16a6191c32687130dee18fc337810703de0fc42888b430dff0d741a34469849603b40df84690a8615d603d8057028603946a580ed1c1e014403b83b90a922c5c574828b0236193437b86390152032c0618b0b1af62b1a234c0ed037e01ec02b814301ca352c0288b3116aa17ec03a8e5d0c9a1bdc31c8469015113fe0768057160e07fc03e824b1a0e37aa234c0cb018613fa146c5f108d107fe0768b3c83d707ac0ff80bd016e)))) (q (q (ReplayFast.packedGroup 6 0xfca281c5b10a0513ee2d884fa89fb16c427e464b8e1619ca26ac71b09a9191e38d867e8c871c0c32146458e261a3a31fc7130d4118f634a86928c731a5434246378d2a197a31ac6d90dad18ce36c86c88c5f1b6435d46298db21ada309c6d90d3d184637d86f08c1f1bec37445fd8df61a922fdc7250dd517ae39286e48b331a44367457b8d221aba2bac6910d39152e36686f88a8b1bdc35f45438dee199a27fc7150d2d138639085ea89ab1c642f544bd8e2e17aa235c71f0bd511a638e85ea88cf03ac0298d7c88cb171c697409b80f2026a1c3c07f070d084603e8210841701f4105420d80fa0832107c07d041d026603c8098812f01e404b409d80f2027209ec07b0279050603d8140883b0dbc00a41bf82fa06fa02bc0571b850f2617f8cf48713010467043818086339a1bbc057156d0dce02b8ab486e3015c55942c580ae2ac2157c0571559098602b8aaa8433015c554420380ae2a9a0ffc057154106e602b8a9e8333015c55241438312359209fc6fb0d05046606c80790132025c0d88119035d04e60c481268233183466340ed8ade0e8a054c6a707a9027e0c584d503610196631828b1829005e3898652802b019459d80171a96019404f81870b4e166c14f8dfb002a38ac03d8143004e07cc12a82ae802b005c2d3859b1a96019414f8dfb0bda0054175809f030e35ec2f885ef02720ea40dc409f802e019404f82d880cb005400b807b00ae01940c38143003633a45598077030e35a40aa81451af6352c02b8aad1546371c54f8aa10476014c0c080370152021c31487150c6a107455a40a980ae084c10b8ddf1555019600b805701da00540328e2b03fe17b41778017013e01dc6a58057155a36d45518aa700a6060416f81191542039c09f818f15720edc05486330c6e1c4c38186610c96067c08d811d050a128c162413f80ae352c551805300ee35a40a281990cca199c38186f70c9618e408e80a908220ebc1db84c11571046602b8aab155a2a442f78dd901e62a7c1198d37042e37bc49f818f125a15142a582611571019600b805700ca03b604f8ab280cb005c6a585a70b360a942f6801505de019404fc09f043217c40318dc1015a080a04fc0f31bf234da032c2c51bf60ddc03b86111a96027c02b8aa9155a36d4551828b030202a431b87030c96373c073811a802b0194126801700f600540c3866c802b019400b8d4b0b4e166c00a829f1bed00560328017002a37ec702801d004e34dc056806300ca38ac02b8ab31556161c2a48aba802b005406f80ed002d0056032801700ae2acc2c38abb00ae38ac5558549077209046a58aa300a62a9c0bb8077049a2ad423380a90c6a1c5433b86a3054e04fc1098205002a0df41c88e15153d019600b80651a96169c2cd82a500f6061c0a1801b1ad205546bd8dfb1a96169c08c8282837306e4162413982722bb216cc057155d046607082e300c60b1402b85f10bde2aa45598aa305160dd41d48118855f2c9c2a48b3e843300fc03d85f11bfd080e0b78d6880cb005c6a585a70b360a9403241b986ea046209cc28b1635046609c897e80cb019406f80ed80f617c40318d53003600fc6fe409f80a6015457340659bf601ec02b8ab30b0e2aec2a48aab049608440138d37031e046200bc0171c5601940778b3c80cb019404f408384aa0a32032c065002e161c101808301c209340dc801d01d9020e15b824d00ae2acc55d80830a92062c3c78d068407005c03280571c56080a0f1c189017d06e60708062834707040ef406580ca027e6c980ef002d0196032809f03c6015c55980df002e161c5a58e2b165605f457f824d1b0e2d1423483b5015206e40d141e380a60abc57741a381be093431a86390e2a1bdc33b868d1c46068c56941b980ae2acc0dc80ed83c607d204fc0171c56361c2c380ed013d068e15b80df02fa093416d826b1c0e353c14281bd003a3812076c24d01da18ea04fc17d1c562bfc02b8abb15560ee42a482b713d61e3404f87150c6a119c05440658b0e064c0d14017802e019402b83791549005e0328b01002e184457e85ed05de2bdc10c8d92855f06446ce421995f2086403b80d102ee015405486390dee1a3431987130d0e0b7c72a868904260abc57d82b580fa3342157c057154a2b54100821705b22b040f280d7055e26d2103c2530b01078e02081bc82730b241b8408380ae0462032c5ed002e3754335817d002e169c2cd8065017202ec2c0851102722c7459581e30312062c1528aef01062d220f1c057156602ec05c8581015a17b41778b0f055e078a09cc065027206240c582b506f2081a15ac05704070de4555413980ca02ec05c8581015a005c2d3859b0bda0bbc09c8191054a080c1c482b7055e015c5548aad154e2a8c16f828b12e10abe01e81bc8407169c2cd80650272064415741bd8a6a019a032c0170c2205f40398057037a2acc58e8b2b00aa06ec15b806507022cac5998057156617c42f782331596085c06382030cee1c5431a80a9168a0ea449883c9072a24bc1af8b4080cb2cac15b805715662ccc2f885ed05de2c3c16f81e301ae00f41b989af00ae2acc2f885ed169212b425289ad1362019427041e396562ccc2f78d42827317b400b82ef02720e2c2f885ef046605ac0f182b7056a11942378b130d162b3a232c9af126a0b7c10b8ac2856b) (q (ReplayFast.packedGroup 6 0x7a60f4805e8e670b9c3998779016a006401181f30eca1d840f289210f151d863b8807f00f2006403e802318b62f5c631821718be16240ef850f074e3194630838f0f051d7e01181de8ebb1624175475788a22c2a3aac5ab05051d4e2278b0a8e97045c141473b8c520fca39bc49d07511cce168873685cf0b9c39d87328e8b114c203473b80f201f41358b1485cf0b9c39d474180f201ec24d811302d91cae03c807b0e811abe2498447152116562a58de685cf0aac3a98b0900f201f403d859505ce2c4c35787550e561d8458f84990ed61da4099808517851cae3aa801905c633a458c87628d5f01f405a802303e602cc055807905021abc39582e303621d8c24a87450eba1d2c04287c716b607ec5ea474b80fe01f43ab8b1d0ebd1cae3b08b108d5f02ac35742e784261d2c173872a8ec702d401181f300fa01ec6068c29185a2db41458762963304cc3b5476383f61d8a3e3c07900fa2f640a68c0085cf0b9c2fc801900461f1a395cb0905561d4c2ca872a8ebb1d7409987a88e571cac589c2010e9d1f1e2b281de8e570a043b0872a8f8701fc03c83a88f6713ac27e476180fa2c4c3b08149029a2fe23b0cb1300f201f45d88147179d1d2e03f80148e8b1f0c3b0459580f201ec2ca8741892e06ac0b545958b2a1d0424e8b188b2b02d401181f3057616bc2b187b30b2a126c3a2874b087e1df623487090bb51d2e03f807d0efa1ef458e87c68b2b1ecc2b182bb00f201ec0b6810502261d143a585af087e138423486290b291ece03c807b08fa1234244816d02261eca590c3df07e92c7e0108019022d2c76100837518260a2c62e4b1980f201ec58bc28102d92c562b48232962701e403e807b178630940a78bf296230b443ab47c382661f0a587c4a508e92c36018805d1c4e0a1a585c5c70bc52c2601080b3024d2a9e55383f292e716bc4b94b07829a2f4a582c251039207d2581c9170382248629781de922f093469c49139242245c186891283a3073c0e885ac960301d411b8de68dff0bdc37f4afd818e03445ac4afb81b6089c04d4af981c2062c05f4af7993e0d4c6544af5980e0d4c6024af3878a0d2a578c24b04152bbe112820c95db33342eb4aeb89d613ea574c391071e2eda573cdf108e92b9606c8bba95c700c41c8808895bf085c56f4ae186ae0d4c60d4adf810e386c7104add82f603ac09a467b807619ea320c35507e2190402e4adb81ce03ac5d546418c82041a56ac0531ac12b4e027802c95a313cc2e685ac959f02f405881f5003a019a566c41b15930f0c1a54aab877a2aaa562c447089a0cca117c22f1587036c04d4ac185da05842fc44af895e15dc3004abf893a02540b74abb8e46180255cc4e909f917ae2f586da956f181c2fc4ab5892617e2559c493080d2ac613582f0955f03cc09e4aad8b3617e2555c2ff068d0ce62b485f886630cc400f83389553180c2fc4aa78c521382552c6050bf12a8e252847f099d2a863838df4953f1acc36e84fb0b2e0fca23dc4ad08f52a6e2b285f895330f8c2054a978c1a137254ac60909cd2a4e23586110aa52a461f18408940f18242fc49a18c1a06ac176492f894a11da36ac92f0da9267638785d4862b0c5427f86a892ff182c2fc45958e120fd42ca85d4822304442064971891625c2459c481116525ce70085d492e301cc03882c1032e054a497c7090ba922d630685f891670f7c23c478f80ee0ee4322478d80f2036405f466385ee198a3c3c04901311dd65a889d105f206da392cd830c4d1c8624b816e8e3f00f404c44e5831a03e409e44df89ca17d426f471d81fe04f238dc04306d51c660c681268e2f0604145811a8e2b03cc0c3815502791c4e0ef827505051a4e17b84290d251c2e0648039072a022a381c02901ea03dc1a685298a4a14a42d644f789ee16b237ecc1d0766307a37dc49b0bf10a6614982990df30c0c18085ac8def12541d141e99aba07a2378c2e50bf11bae1ef84728dd30d8c03346e58c160bb236cc3c306991b5e1da8ca70a3a1bfa367c3b30c891b360188353072a0174364ce2701111afe1ab805d0d7718942bd83d68b17162c2fc46b79b0635ba357c01900c51a9623f84688d47093c13746a1817206ba34fc4990bf11a7622483e31a651a5e094802906891a56321862a8d270f0c1a24691872a0222347c49908111a36265819a8d1714741a6468981b206ba343c2f706651a1601583348d07141c0ef467f8c8a35ba33dc3f1020d19de2088511069919ce1e282f7068d19be337812681531914054467185ee0d7419b466f81f60a0a336c34f19f50bf617b833685f70bf417d85ac8463011c11883a10135199e0bf86448cbf0a8c094462380b6188c30a8266823301140af81188547173c14e429b8536168415141ed80aa07b232bc2ff19f9195603a8e2288e3033c2384653893a343a326c1751b350a1e038828680bf014402f405b80a2016a02ec05100b9018602880608a0316c4280413580e604d20f3c05503cd022e038808a840b01d4102413780e604da09dc0730275021e038808686fb01dc1be41ef80aa07ba0f4c05503d1048e0298122823b014c08e411f80a6047a090c0530241046e029811a86f701dc1bd437f80ee0dfa044c07101110236038808c87ef16cc1fb43f58b660fd2104c0750411175e2d785d68bb716bc2ed43f38b66) (ReplayFast.packedGroup 6 0x21426f4c3e919b137961df8b509b8f0fa42d64d8986de0c241d14d45855234aa661c43310ed2c3e21b88688da70c2c1e6843d0da62d2a51fca69009205b235ac4d51a8917f66c48a3e87330f7c1ba843d06160f341f983990bfa1ad2553c30b154d264e4c985630ab624aa4c9c9930aba2492540c30b1695257e54085630ab6257a540ca450aba2542534c16902da036404d4a0587be330a4ffc9ff0616281251fca69091211fc51f4a699482120c5344a6f9b8e156c2ae895294ab0f7c587496992d2156c2ae895492d329542b18968946b10fc22088509467121c2408a8893fb284422189fc945f121c2408a18945b223c42b843d10e510c65178431145a28ca1fbc48707ed28be5178a351501299623f8a6e945f299453a843b145d28d621a844114692a0651e84331501299e60b8c67172232245a18c509467299c21b8a329bc310e4221884c9baf214421d88769bab21f41ba885a9ba3122423f885c9b9f05a40b680d9036937360838d5b033537260d382ee9b8f259c2b18a50942f129c50b4dc38aca2aa26e0c4ad167136fe1f1844b080d36f61e283449b73121c23f8a6c9b6f0be41c24db5808a025a6d8c48b08fe23ba27ac5cd09ea16b26d4c04501b6025a6d3c49901220cb41d64da188fe227a467c8cd08fe233a377c6ef12d9367e2d7877c9b3b172c2d64d7f8ab235fa69fc5691a7d345e68b85da95db15645768aea8f17158426a473b861e1e2c39d86e09b3712042468a4c9b3335bc5a84d978902121c5434d95887a0c3c1f94d8d8ae616f43004aa787be2a9a6c4c481091a121c5254d8781b2025a6bfc55d128135f624a84dc9af7129c300446b891a11aa2dbc4e90b6e333a350c0e10d4209ba553c5b3154d35c62b8858c860f0c1418349578ab2255a6b7c0bd016235ba4b6c4ed0ae615324acc96d0ac2157c4ac496d92da158c52d49578aba156c4ab4d6f84de357a6b2c0470131358e2ad855914b9358666685da9abf0f042c64d4d8dbe13f268ec43b10a5329e0cb87e48dab1b54267411189320cb40884a93804e00a410880bd13a1184605c80bb1a391646097816a8b1f0c8c59b45538782094c68e44799526163c2c885530c2211e2549c4bd15261b046534d1d8422307e01589d08e53353439446ef8b6a307c3774a2d8872110c516447387be11cc2da8d1c9abb0fac2d64a7f895a29fa6aacaf71721347668e85d687ef10fc1fb4d53817206d22aac4ed0ae615526a7c45709b935363848df49a87061c05f4d3f84d62d62687c4d5154128de2d88d0e886310f421f8431146d34d621e8431109934be2b989f09a1f15642758a929a0f129c55d40878476021a084c03b02112f560678bd499fb037403541198bde0462133c0d504cd33d6065819a8e070f1438144178b72105a591c17f16451e2e2ac878a8d230324348447b87c211ea497c47f125d1b3606486cc8e8b124c3a24c078396301a112c04f04490dee1d8837a8b53063c2d44ce9831e04f2113c0db044d2d1e01b8b46966f127459b4ab18c162ac2673c189025133862ac8aea95fb033457e471981f21c62143c0c3050d334e03980771b2d33460a080291ad232a605d8c5d93a200522cec51b0b391d4e302875284570e7c1158c5d0136007400f820b017a0e1a653c59708f1317605780b1041600ac1c34c2d878e094c05f4c298786106c3314c2788a6137260fc7090bad306e0d58782982b11242034c138ac22ae2606c24d03f104261f88108980f0a440fb4c05838207da58acd5f00b92c1e0dd8b14882f10d41ee8416933b26745838c269803124c2044bf990d612143ec4bf38b9e17341a4491186220c3c4884bd9884634d25eac35709960f5a38fc0d70e3d2f4e01f8ce4844b089428781c303bd2f3e0c78aae979313d40164abb8b6a2aea5acc60b0b190dee17a838f06f52d5628e8ade8b530efc25f459d8b3a168c2d48d2d049a07d2113c22716a7012404b4b4f80d601a4058801f068913ee2db84e909f6175a5a6c49908192d2e24083df07e52d260ba80d115a926760a78147179118be2cf85ab054910562dc84150c5e26725a3c14f018a02225a2c5cf05491a5601b80c50d292d0e145864c8c331824271441d8c32176a02dc0cd03f608e43228ad50c36001402d41ed837607b21b8c41d06e12d065ce839316c12aee2ea8abb0e092cfe275855909f92cf61228678967712645484695829e1a5259cc5b50c012cde2b7809507592cd624d8e308d2b022434a8106966715842814b318ada17e2597c4ff06252cb60f78d6302451b4655d86d0965308941374b13807a2c4a1b4c04306d12c9e00f8025005633042054b2599ee0d1a56fc3c5068d196e2918d388cb302ec05881b48cab02c40578580826b0be41c34087856e085c0438135000a004456f40878cb6196433e862d0caa001c0434b2388de04ea56fc23715bd2c6602981831bcd0c1e18385ac962b08fc0f74b1381ae019a2cac5950af91b1e2d683c1060e0e1a308c6110d8d2c4609482a48d8b07d401180be89f71c1c36e84fa84e3121413881330d892c261f18a9f8b9e16b23bcc55f0ef1248601f80688f8f0f9419a478b861e2baa3c1c49709c51de618684fa8ee30c3c54f476b8bee05ac0b48045013511ce23f84a508e51da62b7809504651d962b082bf04be088a3b1c1e50ec3316c631854918d5))) (q (q (ReplayFast.packedGroup 6 0x27a448489eb09da1452147c14b08c605640b081a1093a11f40a28e2905c6249c1418d2b04ee0a3a493ca0d145a28d4493892490e70e64447428f9bee049c61f8c6718fe0a3c60b43999132222443988570732219a0a5c1db093a11f4305814b145a283451a892505de249e15d85af04b239144af82011995249649589da8297182c0a582ec8efb16bc2528a6f124e252c15d877c8297127423e82a708c6052c377c98d111d052e30582ef0a5e161c0a58969125224944f889f306de1bba4c9c37518ea2e7c0fd8c949297256c4a58d0712a525364b489291249110649589c10882276a495c43f1a6924a62d785db0efa1c1c35982bb12ba25544a68a8112c524964e689e5140e32ec4f9414b8bb61c1c36185af02960b444c9877d057624920a5c5db0e1e18d43828723124e129439484cd02960f344e28d8d1385249e4e589eb137e27a41e685731979249650f82d10562249c4948925140a24aa4c6c9a3094a269c168898c934727b416889a28d2f039c08e41638aca01e434b860b147a058c0d589bd1836337422f84b7096a346c1774a3d8aca126c08985f90b4a143c20641638d2e182c5898565008e076c51e81a70342057c0b18463013617e41bb8cd70b36169c7048431050637ac1718139002a00a46af89d0947b075c0ed80470c16159451e85f9041e09842318377145a2834722820115120b62553c82f087e20a2544c60b0aca17e4140850f03fe0b141f88828947b182c24e809b01b60bba50fca1f126a129439442058a920812518c02b004e32a469b46978aca143c34b849b0226103420785a507c626f423045858b0a375c575496b92d60afc51849bb93762852518c5fd14ae28f453a8a890ac62a9a4ddcbeb1bd125265c88c8903f6319a34bc50f0a5e2c4c2b281db0d2e18244de81dd03ae083c130894905020b624a4c373058a07fc72b837706a20fc44dd8a310402252272bc4971cae06a404d83a300af0dbc02b4e57959a1e0a71ac0ad1c69299e1e183468d2f1a5c287852f0aca299a34bc0470d2e076c297809b01620d1a54fc2730cbd28561398a9e8cbf197c14d46978aca143c2978a670d2e10f40ed801f0aca00a4297809b0bfa02b406d8d370caa16342fa8a690502285451682bf0b5e39142ae8d0e8d2f15940ed850f0a5e1a5c533c49d15560e8a34bc02b003e00a4589809b015e02b405880d901b619540fa8d3716a2163400a85f502d20a0413f846314ce1be421586969307260c25289849bf332bc2ff8cb09bc317d46ebcd5f16a1374e66c8b0f02160a0a4fac0e702ea2b52481c2f7161d23fe4818dd311fd25d64ba89f49b5f37846eb4d35888626ea697c9d90592283a628c0fd0b592fae2e78d5c942b118c5068a14968b042c0164b0f84ea09dc016498984f22622575c585149700542fc4a15996228541648a1e944302ec1a34a1f927215cc49d4a1595d62512506ce471459262613d802c92070b341688902930f09540fa497d909610fc428405b80aa016a4bdc97b087a25f44cc497b92f60b344c642dd9bea2aec38782c90c6a052c5038489099a0b74267497d9576261c168897c930f26242b9898692fb26dc2b989b492f737d438282c9059a1c8c4be8d8d12f5281e69789f285bb16d416482dd12e6052c1e6855b13890e662ad83989407173c1f5827b0b5928065008600937b125c50349998bfa26645104995957626f44ca8beb149612944e644bf897e12e40c88b4494030b341648979094a25da39bc0950e6d27f62d5829c937b26fc25689bc887b27f45018a15087a28824fec9fd088210fc500497592ea176a4ccc999141927d64c085db0e0e1acc5a58dae93c3322416f8c5093ab20ec41c883d0da620fa43bcdf9110212b443b49c79a6a2c3a4d5c1630bf126064c082d11355269e4f089ed13aa27d436989c69333287c2528a20932b275c25689d8931b268c4ca8999131a1b4c4d34975859a1c1c16486b312ea2d2c4bb4e55892e2a92573c0f501ee16b22e0c5b50b8126b64d78ae7135928365068a1f142a1b4c5014e538bc23272683c3cd061610f465a47298e522ce2525ca4b1a0e2922727c86b086a21d2726c5b515d9392e438843510f9390e72188728eeb1dd46784e4987521dd63ba838319e5391e402844110013916438844110a921a622088689c87215c219887e9a67125c1908d33081e0f9472185f3075a0e8c0af8cf309bd390e24b84e709ba057c67983a499770dd465d4e4185ee0d222a6c4eb0a9938ee2da87b29c7306ac24b8df3889a2a524cdc4971be517062df85c1133538de15582ec95cf16fc25683e115ce180271ac0b109812a0e2408a829c63126c2044e2f887221e25e4c43f10dd13ce2e585ad09e62f22716c56706420e8a713c4f50059389602783351c4700ac0ef46698af619a2710c4eb0ab2333a6b0cd6109f9387e18485028f6715643d94e1b887221d270cc5670759333670683d08f67175466687b29c2f0ab41414e0f80fe02fa705c12f02d1381e30986e09bff112c5484dfd893a37ca368c6d1099d37e625284a710e9285e2528a169be7159c5544aeb8ae6250a36fc6df15d5088611086390dc537c6243847f14d537be06e816e8a2b079428a495985f60cd24abc95712b137b6082842f07e937ae2168cb3878612fa5f5c30b196a32cc1c88bea961f2c3c4254cc39986) (ReplayFast.packedGroup 6 0x39c36b4d53876a1afa586c0c31619353e1c78a4b0a922fde354821506f9292e1c78a4a8d7f033c35f4ad99c1a0f4a55ac18f1ad1205656c881492f30b2416689788f971fcc3f581970f952a560fa82a482a305443b2421f87c6367209fc13f043d0eae2b583aa933b182455a47bd933a2fda3d5c45315290eae24c832b07551ea63de87ab08fe1ea23dec48309121ef26a4c453180134d60a4819a9a5f100c19b4d1595560ea2543c569155128662ad849109a922f650c8485090222f250cc8bf091e2762460c8c113ca122c45f48c1890a11fc46048cf919e122c2428a1891eb36c447a8485150d341e161848b09a9339e0c982f099bb039c0c1811c99af0ac423a4ccb9b662d1a65ec1810d2d32ee06789928dbf156436f426781aa099a65cc5cd054932de20d83c8860b0c144e8421d8576087265ace5319691a1600e868499230d4c6484cb189320cac203494b929600b24b4c3c712d12dce06680d101aa2dca0cec4c90339312e06780cb18952ce62528b389953039c0ba8dcc818f00f40634ca398ba0be400a4c9f8936103260ac3e3182927f62cf89fc992b094c1084c898932103a63fc5b3091e135263ac191098130fe00f806697ef2ef45fb814917f5306e075811c97d707441054be9877e04d25e1c1c905192e7e6688198972300c402e4af780362bda096c19102592c5e03a80731785099e11e8d4904cd2bde01483348aeb15d43184aeb8c0a139a346c0d30d192a7e05780629513373c0c481688d4703e43514a81877a0bfc1a64a6f8346295e13982a700960a0a266c3bb076a133252ac0f1025507e612a81f894970ec41e94a478926182461349ef822634aa402c5ab0b4210b2365c80b087e201209bc4b3026e35dc36549a593de0b444d24a3d89320eb250fccc1080d28360f0829c940f0a9c6954a01857a13524ffc60b05dd27ce547855f14c127c60c3813c93c303541e9454780a2151a4eac5230dfd131e263817919e919060198640939b0fc418949cb803e0e1a4e2c28b18cd270e066805e9383188402e49bf891213524d6c4951a9d099e11e82668a9b15642a649a7893238b24d1c60d183526660788ce68daf014c6c543a787621b5a1d2c3a70bee0e924cac1750d2d264e1a9803500b91e2e2d8878a931b16c426a4469890611a24c1c04d1a2a045a4c0c03f00cd25ee36e850292eb0134199496b84ee0a0a4b4c24f15f10eae03c807f0755257e0928a670859253609282a0929726245f540c781ae026a043c0c7010d24a60d58720825f076c0974927815e354a246c5cf1b8d110632a858c873307746e9412f8a5e04ba0b1c16f02d6042c246414b84e62b42097c399085e04bc2b2814b022610242d289bd124d052e1cc842f025e058c2b289290882052c51644418c12392426e414b8732052c220843c92530e640a58565125228b430489bd1b320052494c12f029615944a586091251252e1cc814b087a17f42d78a0d146a0afc687856310b10876100821c873315941cc86090296058c4a581b719e20c746b789d0929715941cc8609025e052c494cd99125124ae6eb8014925315943048a4a87330e642978927825e044c482816302de052c32c8346920f0f9c66c4905863e1df61f2840c8b0b172c6ae4399825e058c2b2850f075a0e62246c07b00590e660a58585091a26641cc896a891b123453a8489148d1236243848d14ad162e0b6816f030e34da2c2c565025e058c2c2850f0756145457584630b160a044908ca3193e31fc5f48cb117220e4c2a48af71455162e0b1812f08c615942c2850f075614bc57585db0e1e18d40b781950bfa25343be84ce8b0b04bc0b185650b0a143c1d6458582c604bc1c280290b161594231858516a202ec1df8df91a6e2c5a377c905091a241a2c5c12f0296058c2b281d50dde00542c54925815602d4137487381c206d2377c56513a22d4418e83ac87ef32dc2ff8cb883ab02f40ea412f8a5e052c2fa849707ee159409786590b1a19546a9858087ef125c097814b01c2242c0da42dd808601a2097c14b092e126c097843d088228b2097c12f0936125c24e847d10e504be2b28497093a0b7428785070296176c38287231bc2126c23e85f102c616d4492812f14020b24139846313c20a040b3899500f626ea097cabb0bb61c1c36186b307ee04140b3807b025e249c13989bb135a285c3774927957626044c1897505a227fc52a89b0924b17d46b84441859211021fbc3f70dde26c21fbc4a51a5e27fc1fb46a3831a04a216ec49d092e126c23e814b12160b743518d2b02162a7c29789168d47249c231852f0d4632c42ff897a85bb052c485849b093a125c23e85f102c609f414081671a6e00a41c2852f0d46141c1568beb08c610c44398877129a0b744ea490b8172359a377c96912511a8e32a86a283ab02c4137414b82c6182c0a58497035607520a5c1630296182c2b2849b0bf207540d3806b0d23015c00a460f80721a420a5c60b0aca052c14785f88a2b070c107428f9a1600520eace7f02dd052e0b18565029609ac0ea82330422094c69f414b8296127423e860b051e0bac2b2860b0a1e14bc2318379054e301428a8a0d145a16bc51a892512be0aec68745158dde375c2ed870d0c1e16342b88abb0a2a25a4494890b13e627344c989e48a2b16d42d784a514de252c68782bb12ee)) (q (ReplayFast.packedGroup 6 0xd141f5841101f22ea40e680e5157a060c1d98dbb00e62cb45d58baf01fe14b200cc10119fe188400c8b5701462ebc07d8bb31776072e732899313aa2eda07dc02701f609340e540a380322d5c0808cff0c42193c6ab834f039a0a3415b8bb3014603ea00cc37906be0d8c5d68bbb177a2c545d980fb0032373a15bc35d0e2e2eea146c1fb1386001c0f3411f81f22ea40728411023d040607c8ba901ca060408d40fb81f22ea402981cd01ca00a4080824d04962ebc5d8818100ea03ec30b8da4820303e45d481cd01ca00a401080a5157a02fc6f480c101c22d5c5d6817502361b5c67f8073000618845d5805d01fe040433641cb9cba0a345e0412387860f146cc40fb9b1e372c0918677160d03e60e680e5005203e45d58073067a28ec6798bc1049e094c12a8bb317622ebc73282b700aa03ec3ce8bbf03962ee459183b71ae503ee6798bc101fa03ec55e852899e703f407d8abd19f20cf407c80fb017a00a41a68d1314692fde1b2834694770cf405e80f9175603f407d802902fe2efc55e842919f20d3219ec33d078a0cf407e80fb157a14a42c0833c8f3b10a472c433d867a185e6c08bba867b2f0407c8bab02fa0cf45d78055039a00a40138211176206ec15b8617041215245dc8cf31469185e03981cd1b5a3974719433d9b620cf2296c5270a5a16b219ec02703e507360e68249178107360e68235004e0a320e6cbaf047e2ec411a80270421072e1e089d08393029409441c380a213141d98d810c8a1a9c238818d0f3900760e18abd13622efc0e581cd1ade2ef42628bc103922ec4015801d067a0d1c4ea834f176e342c1da8bb918121e742a482f517ed0cf65e08bb1048601d46c080b1077a0cf45dc85491c9212c626283b500a20d5c51d83d70962185a0e1c02b069a2a0472c834917722f041e18bbf075e0d841b2835d177a2d5c5db8ae9098a0bd423886a9042a0df40e18549176134460c080531b0234446a0861b0c3e360c090811b0822003466f8d5f178135066c08abd13262edc17d805d069e0d5c5de859d0a4635bc1a44d118302014c6c08003000a046c6c789170a562f0466fc3b50492369261fc055176201d430d8645167706045d4817d175603e40528d36938707ec4e14b15976e132c1b28b1516ae2f0401a8d52962b132c0ca8d81078a0d9428e86ff16ae2edc4c986210a86367416f819e8f3b36045dc8c0907620f4200cc3c5014a093c6f480191a2115f6065805c840b090c10243bb8776007c6888bb306f22eb406882ff177201dc17b8bb717760e9460483b106da2ef4265835107a21e746f086a68777299c1dd8523175d0eee1e1834508522ea42088a670a222eec1dd8d810a3a15f45e043bb97760ed45aa8bc0814b0eec5ab80a5069e399a1ddc0a5069e2eec6c08e61175e02ec1ab8353177a2edc37f86631852144428e841108422efc5e08ba9077615f61238e52814b2eec6c08e61175e02941da83b307622f045df8bb90322063c17f8ba917560a2c2be8b5708ce33fc3108adb945a1c5e4c98bb68afb2eec05283b117720ecc5df857d177a0d8c65b457d9cc22ebc5dd80a507662efc0c88ba903162eb40c78adb07622ee46c084cb0e2e19442bd83d9031b0e3468640a59776360461f857d16ae029472d8bad1cc22ebc02a8171048a06345d4819119be2efa0c6ce61175e01545dd8d81014a05c41228da51b960a2c0f780110dad02965dd8d811cc22ebc05d807700e602945dc8bab05fe06340c78ba9177e394c2088413068a0d8c5de457d977636047308baf0afa01cc001800d175606345d48b150e2d15f67308baf16762f046a082390af9350659d8bc11776360461f8e61175e05c46a081fb0af92cee5dd8d811cc22ebc02a81710176091c6d2861f132601745db802f000a0bdc1ae850f068a19c419a841116762b54735c4211751396e5dd8d811cc22ebc0b88189030e396c5d44e638b0e2f026c0c0cf01a6398a61fc5111b022d5c1b280bb015a30fc1a34d819b023984734c245175d360628880bb1b021bfc5db4d81977639845d7805502e200d44c98d810c3607946c1864500e600345d5811b031a2ea272dcbab15b609141458e5a9ccf02b403543bb87760edc5e08bb905fe2d526c0ce61175e01540b88d8100e62eac0c6867883a307441084e6581a20334731cbad06f22d5a730c0b90cb5397e249840c9cbb0ed45dd4e5b80e61b5a72cc3c50699395e2bd865083c703840f14d99946a2f022bec5871765152e5e083b501aa144411a80bd08220cfc6cc8ba900a606047298baf04a22ec4580854b0afa15246858bb89ca70604029828b165a36946dd8dcb002207ba596c00d001e2cb26ccc3411b3139260338b5698a303ec6284e2d824e2ea2704c429177d37e61b28523159e0d1a6f4c0df017d37860bb823b0c892b4e17d8ad29ba706440944bc3846a08dc11c823d17622ebc5e18bc09b9f0ed45e04dcd85c62ed202fc0cf00bd371e06a83d69b630a545da4305877e0c120f6c07503d936760bb8bac83d3000c00781e88cf319e45d44d99868a10a451ac5ff177d28b61ae8b548ed7159c3b5497d945a25f451a844310d9362e6958d778096045a6b7c41f083216b24d8c423084e34b24c2c98505a226c26b3c49d074530266b38c0907262eea6b3c395071e2ee26afc3c5010614ac015834c9abb) (ReplayFast.packedGroup 6 0x12744bf8e1481c7205416682d11045028e01f86e8805f17d40b7401d81a61b3a00cc24d1bee281c137400f9a160e92003c007014639a2003c007001e030400e8b57003204040718ae5005e03ec5d74101823e2ecc00e8b5703f60402071c01d023e038c007411f80323974731402f803a2d5c1d983b5177e2f0429581ca8033001c5d4800f018202c400e8b5700a206040178bb31776048c5d7828b003100be017801d16ae06ec0fd811f03822eba0ddc00f018200745ab8007175206040918b3d175d048e01781c1001e02bc0f9411f801e02bc00e8b5703f607cc5d7402f805e04065d780a3801e02bc32d405f83822b4a017c285000e2ea40c0800f018202c400e8b5700a22cf40fd8bb31776006600c86451b4a1b5c30d8dcb0022264c0f78bb70a221bfa00cc00f1776001c5d480c1003a2d5c03a800d1762046c1128cff176e18844c94007800e2ebc051802f001e00640708bad018200745ab805102ee09143228075176200745ab800f003203845d68bbb018208945db89930b0e18945e0857b1cba017c5ea8bbc805f1af430d800f003203845d68bbb03921044060801d16ae017c5de8357099615f44c98445005e2edc1f780a58a1e19c202fc421039100660e48421177a00745ab801906ae2eea00cc1c908522efc2108bbd003a2d5c5d98007175e003c06081010d562eec1d984c507ad001e00380a51b62049a007c00f003206045d440198392003c0c0818503ed003e5dd81cd0032047c5d78239003a2d5c0fd8e65000e02940918bb7006a0d4c02f85470c36003c6bc81e7050a0a52091c1bb176201f45dd81cd0032047c5d78239003a2d5c0fd8e6500a2029417b81231b4a01dc5dc83bd017e094c0f685110a9607a41a783c883db01dc5dc83bd0dfd048e0dd8bb100fa2eec00c80a5047e048c1a380bf068a094c2a541bb9776073400c811f175e08e400e8b5703f639940288075037607b45808da50a2219f430f805f176e0bdc11f8aab15be2ee45e0854904ce0b24104423f803a2d5c00c811f175e0d3c080405f806a0d4c02f41cd8032047c5d782391cca00745ab81fb014603ea0e1c51d15e5028e00380a5025210a4051411f83862eec08f8251176209545e080bd0032399400e8b5713aa148c5db8aab052e2ee20e1c11f046a09445d88bbb00ea00745ab85230386072c5df411f9776148c0e68523014a0f143624019803a2d5c5d98019175e148c08f401997762ecc052824b00320ed41d88bc11772093c7074019976600641238bb1047e2eec6c0801d16ae014459d80751b4a372c5838285000e029414ac28b1c59092e1238bb1047e00745ab8bbb1b022ecc00c8051075e0f0c1de83c5177e2ee45e081850a9201d42ca4247803a2d5c5da8bbb1b022ecc02880a51aea092c11283c3077a0f141718bb7177e2ee45e08bad06a601dc1238e3c8523245c6fb852f14dd00665dd80190522092e1258b288523360400c858717820a445d78511052a2aac5dc83b900ee091c00e8b57176206ec2a48297176e0bdc37f834914ce07545df8213040a12c433e8bbd163239aa14bc3b906a60bd46a74295869e0a445d785871782091c1ae8bbb176e0a5c0528d75003a2d5c01a8bbb1b020a445d783b5187e017200cc291175e144400e8b57014a161c1348bc11776091c14a835d176e00d414b8d7500310a5e1e183bd177e2ee403b81c2852b029414983c31469006600e8b57069e2eec6c083b5187e15f400c41c386ba2edc1b08bbd069e00745ab818503850a4e05f8025068d0a462888916851b34b40fa41f79c122ea200ec01d17820d945aa801f00d100765dd83b50ae2064c5d98bc31b020a345d48365176a00745d781f700ee2ee41e48aab0822144472941f786ca07dc1dd8bbe83ef2eec6c083b5051a2ea4029819317662f0c1bc8bad02ea0d9426480a9071a07dc6868bb883ef2eec16e8ae8803b0d945dd8abd0a4637e45678c07003a0c0c1a5848d03ed072600381c8851b001c0528abd176a0d940358b4f024e01a405884250526007c67d41cd803a18ea0e5c11f07862af45d981cd069a104421489b11752072c30d8d8303ee0a140c08120839b07345de83571b0200ac17982f705fe2edc5dc83b1160a261c5d88d4f178107361b08acc823f30345dd8bb5050a0a5414b82911a222ea2080c1fb1cca187c03040fb9752060433c40f985ee28b200ccdcd1759001e00380f9175200641458bae8033148c00c40a397760ecc5df4019977600a400c8347069e360407d8b570146029c1ae8bb7132618942bd83d3071a343460440a3805200641a680f901f62d5c6c084111752039408e80a319fe0ed43108adb178103ee014801917ed028e0148019068e0d3c1a6841101f22ea40e680e5023a2b5467f80031381006607c8ba9039a03941d783c3077a2efc5dc8bbb030601dc6c08ad51776360407c8ba900a60ebc1e18bbf030607341de8bb900ee191430d80290822104c1a48bbd06b60d8c5db899316ad001e00383c3177e03e45d483af03062eec6c080e5039a0ef45dc80770dad001e5dd802900320d1c2888345039a36040518bbf08362ef41dd8b570202047c1ab8bb30c9e33fc07d8d570c422ebc02e800703dd04060148019068a028c5df841b177a073408f864f19fe355c1ab862103960a345d740a39b0200a400c83470a22))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea623e87a9113b101c20783e51775226e44d889d058623e2461c37919cd22b645688c3058624da456c2bb057a22b2468c8d111860b044d94c0b901a0aec41848d185720af44684c099c5e222a5dbc88b09161f82437cbb710dd301e08683e519b12b0e1908b56920f044c64f81dd120d08b61168ac29677302c2488c089287112454c493992860afc15c893894ff0d6c2164a6b85d60bb40d08d1a9283366c521848314d52316603894083df07bc2528a7e8cef18242298677167522be46288af057a24e2462c2c3057623123ffc2bb0ffd2c6658c8b0f0505306e3278d7f1449305e141824b1aed303600f80969457091c16c494f81b208ca483c1d71981241624d8113120a241c20449479456251c2ad894e945715742b18a2a8d3f15bc34f4c0b91d6120c46c4c09890a293244dc2bd0576226a603c2b9057e24da601c0f11ba52ffe205894b092611825fdcae7022d2fde023804b02dd257e1f5895e949f12142488a4e93af275c21c89da97e32a041d2495f8b9e257a5f3cd6504652f8e66c84f10a3d2466278891897932aac1d24bb982520a7a4dacbb910f125064a082bb1365250e4a182bb136924b668c8a028cb32f2444543d387a6196415e82c312592f1e015801f03bd29665a28a589787266414d403f807e10325e0c24b07d92ed61418bb51b152eee08a8bba8cb30b041e943878cb20e1a4f2c481090e27925dfc0f302812ef615389ee810b158c0424bbb821a00b25dcc43510dd2ede247848111d52ed607882a097670fa42794bb1857e19b25d7c4a1104b124c4124911888e2442412c44709b9205e40b82d110492eb63048bab892a139a5d4c5b51c412e9e15d878a974b209416488389677044c59d8c0082d7025424e816a972f18346f14679835619e25b3c6f919f52d7e1f184f296af10345a9c3e707ca07645a7c1d3005908be0b78049045d2d165a28b4196820e441c78be29683326c1ca8be4869b0d345a0838f072a2d7a5a2cbe719420e4c64e4a89881a28ec1f184608f8f044c51d8c01009e1f1a351c6a315112d0e13e8a649677044c59d4b3d962a0a9259dc5ab1c2d027606d809c8dcf1bb43734b2d87660f4210ec21d167d1b8e6938ded1a89087610e86e29653065c4284b238ace06da590c31b1a612c660878b44962f03c40944b1598a204a21a6c34d16b92c1e249845e960b157c2344b038bea0bc2580c60b10d92ba63068daa95cb159c4bf4adf85162daa56dc16115612b3e2fa858c957b044c51d456d8ada395223ac48108e92a7e0bc819a938b271460b4a9182261d5464f4a7d8926309a53ac49309b91eae24987aa94cb013c3894a3b8936103a51cc0b1013515fe2bf8ca2850f0e441434a358a92321231cc07b1a85087631c821c808301041234a338c121632516c07100ee2f1a510ce3509bd01060e08535008127861d8839107a2383404549d588a6271e249840e92973304206448d891a252a4e1c56f036d26c603a80771901010602089b093830f1c26049bb876a0f5a4d8ca9f03e926b6273818b09b905f60c0817d02ee302a4c9c5af1c05261e1e0838692cb01f4616466780e6199a4a2c4130dad24665338cee922b0624372890a922736bc42b43bf831e0efc69b802913a10ea61d48b5307451de627487788b2b12942ca48d5828235a40148a208dbf16c436f486991aa121451c441d883a21a2081c1250205029602780a492230f8c55948b98a321bfa120c2450482316a367c6cf111907462d085a70b560742436c4991a3d1ba60b986e885e700d41794869890e36522dfc5bf1af508762ae821c909b0ed44f0484588a634ca043c17d010d20561148d228def159c37b479d819a312a3bec0c317211dae30289ac852f057c14b475780e22c5a25fc3c7097d0e9e1d783a68da7386c4444595890e1b4a27ac5951c8509e613c84f48e6f0bdc3be471787920ea2380c0d90f0d1bee0258d248dd3031469a46d782f6306a07dc22d01f51b463048d7c8d9f329c42246c59c0e32fa2a3c44b0a8d1af62b486fa8cfb126c60a46798c1a125c2734677892e1c0223ac3df164211d40828e0a81db0f24076466d8b5e343a2f0c5e11561196e304849509c507a630581e88c9f15642b08944810b0b0c04284911992088a30bc53b025d16562ca843b10d116564258435109915d64e38cc310d9152e0268d2e8a8f0f8c5488407009a14ae17b83348a3f09cc4dd44c78c0e0aac3ab403980720c4c2ba8088895305d40cd43cb88860f2c2548d168963181c71b41f98a3e07e21e9c3d3114a0ae445143d3857e0aec45c43bb98062fc45b38bfb16862ffa1a6cb9707222e5219ec33d069a24621d6c6f906890d36489833d0616245219ec91112250cb606c809c85e70d542638dc50af90b763468d5b0cf50ade025804702d9052e0a58e26852f036404cc04501310a5637c834884df2c3c62e85ac84cf129436842558ac6157c4b24253887e25ca128cb83190e0d4c641424d8ad21daa125c0270036077a123c04100d108fe2b38609198908961968b4c841317d41d641f784e60a9c50382eb053a012c58141f385820ae445f41ef94fa129c54241ed817207d20f4c26b05d5079e5d285ff174d07360c381b083970c8464441c98c86041a0ddc2bf0f15048e5198a6514e9047e2b7873682030ecc0c2864481f7036c023809b1c22) (q (ReplayFast.packedGroup 6 0x14fc0a081c103f209ac19c857f1b2509c66db801483f3006418f82ab04fa05040e0860b1c4a159c43683770792198c05883a8838314fc2f8849907f6167c7124141863e0a9c40b8019063e0a04155860b05ce0a9c0a0840d16ae169443683db038222542d884ad1132208441b88890fce13ac2e082708383255c2d785b50baa1c1c38481c10cda29e450c88f8838322c43d988ac82830c7c14082ab0032124c2308b271b7a34fc18f828100320aac2498461054e102c1f38b2703820d1468285f71b7a2d647088499070a11f428a814113620b543de87e6838317dc0e081f885ab118416d8c711b7a0d1402a8b591a0a38443de87cf0fbe1f5c16a87da8e2722b433641f99c0a07e45ac459f8a5234fa22cc2c30cd90ff66608bfe863f091c0f4859f0e6600641fe84930c1a1d54027898f063e013c2498e250e2611642dd498f88062bbc14185a715351d561fe81e90032124c3aa860d12260bac3068493131e2f1c3488a9a931f2c8c1c283710b1226722cfc01907fa18340f48a071226167c20185bb0a1e38922ddc5670b75167e00c827307fa124c306859f153614bc2cd887f0539167e1fe81e90c1a00644c78ab30b3e07da530cb4514c1263e00c83fd08aa07a45378c7d0a7d21fe48b82ea895b21fc2568888922738446ed4801968a24021fec91308c210dc1bb83fd0a1e182c54d81e908fa355440043fd8032182c4898461086e0ddc43681e9178e0ff4027833487fb244c29f81e90032118421b83770c16263c08a81df05d616244bf83fd0a420712489c53303d214e45e38348886f10dc489431f83ae0c7c4e24aef809e100c38949c5961e2eea3aac755081910de6d78436931f1d54205481f97322d8c1ca8ba0901f0d5464e47fb8ff62de41aa8c6e8ff70d5c1a88b768ba3263c4c842f18556181c178431b9aaa205a096c80f03ca1fea095c04d066d00661238019103e04b409585f70aca2f1c1a2831b1a0904ae09585d102562d64577827d103e04b44e284f506ee14bc294824b178e0fb2577c60b02560baa4e2c60b05562bca096c1db025a076440f860b055614cc2f185a10506045c0148348903f04ac305845f05560baa095c0190c1609ac1718589052204ac14d8aef15e613d41bb89c512fe11f43e7c821103e1f3c5c987fa95e714e42f185a1182d2bbe22f845b0a72136460b85a715511f665ca86e504720332372cc91192d0066305801905dd17465798b58825b14fc28e8d3e80331b94155845f09ea0ddc13e8c77140e09ac1368e1104d2006457785d1047e137c0968ab51bca1ef43f287cf0fa21f343eb8b1d0fb9174622f84f506ee174400d801f03ba14fc40b85190a420d143ec85ac8ba3117c27a837718f60d242e886f8900321543ea880110ae2e4e1618b9298f7117c27a83770a5e205c0ef824b0a420eb40e287d981760f6c09e87bd0fce1f643ef841d0fc131de140804b04fe2ac408b8c17005214bc1a44c7198e22dea37dc04b038a16b437d84f103bd31c6638835318ed313e1a98c64975b2eb46274b7d8a1e32b251ac0c51ad5188e31181fb16f9188e63d8a351915033606681fb0c4532c643e84ad110d24765a2891c995b388c19b4ca78052007c08b4ca38a420eb264fc0af017206c2095c12b04e62a1263ec2730b9b173414e4b9b8df233dc1d64b95806600c4003488f8196067a2a4cb7f173615245ca42e7854e0b9a18dc3c3152d0896201831b044910de447843710fd31366568ca10a9231f25ddcbbb050519c60278670975b0d4c6264a858506012c67249338a4e0a8246bca49090a235a474c489090612444744923892a182436886f7135a368a344c4950c122eb42dd89ad0d11232e2498ab30c12291c4d68bd890f310ec43c48a19142124424188aa9143229c24289528eeb24d424089328b7f232c2428a0e8a9b1b743768ce11b1215322ddc7750da1133e4798485150913364508485124511666c284e6879f2a041d142d788b2319a16ac4890b7610e42ea870f0c6a1c1439184a70b7e345c26782d705aa13341e78d6c99372c4c5ba4c87891e321a5c9c55d1b3d2a0e2ad8a0894e329c46f88a8296fb2e345c9854916f9321e24088cc981b30341d24225844a0a0a642c48f09021f72641c5d30a7613d2640c55d0ab6200a603c3ab19620cac6038c8898a310bc2434a1994f22864242885c94f31f7423487d691c323842428a78989720f421f8840987f347443c4c2d8fbe10e43ed4c2790b610ec4244a558ab22952532ca651459163e2c7812e94cb2a443a0831f0731298e0358b13124237ba52ac55b10c128b60898a651521288e29a8a228cb7065432d49bb8aba341a112c5ab044924662778918920f03544dd429184d60a420cec0d3033924163a08906890f1d04482426780e628b2129c47f04cd05fe2438252826f05fc09b496b81a2378200ec1790039231e1228e52833b05e40ce412b94aa25ac09548b191620b0c15d88c6916324ec15e88b0936f0afc15c87fc8fa71f4c16082b90fa11f4e3e982bd1045234e53189b7057a234a531c2c10572231a528c43b10f906de18b81b692b307644ac498f861e263a4e4c30f061a272246ec8dd090a298a13acd9714a1089613a8bbb044a2c3a4ecc9d908fe276a538cdf114e129466dc8a729367122c42f48f9890a1244528432986520c645dd8cc11a91) (ReplayFast.packedGroup 6 0x11940fc80850ca60bc2042c53304da02141a38d0b181907e60278b7c8383019402c80190382281c52b821f03b6182c436853f0b9e07e210fc0190382295c503806500b2173c139822f044a2a1410f8bfa845f0f8c08681c50df60eac0ef422584e6305a0e0c0590c16070417541ff8c461d820e0c06500b209ac3998225155607fc1418e1103820e920ffc22504d601940ff8da900962aac5be83a4844b09ac39982690c1607fc02c80190b960d0c68d8915044a0a0c2d582ed08c62be4216422580b209ac39980190b9607fc13f8c1704fe336c37d85ad01e2087e231891883ff2c0403241f984e62fec542893280cb019429c8533034209ac0428bc7068d021668284b080cb016400c81a104d601945038a5704e6173c0428463150a305c48c8bfa810b173c13983e31612071434140658342019424f81fe80cb182c02c80651a0a0bb2032c1a100b209b4135873304d202fc48a8085050634340e0826b00b200646fb83e3081a11f454c842f0f9e0b440328827106a0dd441641c1809e240a042c1a100b209ac134826d0e6602fc48a8df7003202743058115021a0bb457c8d0d043e0f8c402842d09e6340c01582f70f5202140d6cb45035902160f381c1044a07e40428b41101d08960f3834d03f1070601781c0843f10040ffc58912fd07e640c81e510c5079e3fd8c708383200444d891d168a246c47d891f0b8615744b941a18c1601641754143828619ba0ccc1390ff607ec5c783511715059e5a28848827304e40b3835506ae323a0b3cb8706a22e1209cc6e51711021e690897d06ed0166147808700b203ee24e8ae480b3021c155812f02720b8c043805903f20cc43788113045d016609c808705ce006402c80cd8382268a02cc139054e0aac00c80870332118c4be828104fa09a469d82e3082214fc2c485870a22033437880fb07b611f40b387190846205c02c81e68273021c09c82ab025d06661f18b348273006404382ab05ce14fc3058dc905de068429183430a3a02fc69f851504ad021e1478086825b100c4c14087810e0b9c00c827d1c2204b40ee81d70a1e04e45e4801904fa04b42838d6f010e006417382e30332137c0e0c4b7096a346a0ccc281003204b42878a99010e143424f86f0825b021c1538df71c220a0413e82e505560064208853f0a2216242c3897f08fa04b4436823f08c625f406683db0ce2108c21283a506de079c02c8851109e215c239884a80b331c40b0819900b20a2c463881d079620820ccc7f50fe61fbc20e87f8825b09ac29f82e31c4a066454c812c835b262c16889b8833314646b7412d819a127c21184de819b172c6844087851e0334043801905ce09f40ee81d70272143c28681db16b2195404b8bc8819b0aac0438567044a14fa043c12d043e06b46b28281063e076c0668cd103320abc0ff81b90a2a05340438260819b0c7c286850f03b6075c0ee812d043e06b46b28019034a0a04357827d05ce0aac15382db027222d460284d916b22d541e282930df2081c11a881707da1fec0e082d506ae0d545ca80cd191d0b5616a835116fe2e1410b8b5c863f04b4306831f0bde24aa18fc01904fa04b4155853f0b96183428e85190b1a35bc2d685f708462a5a10fc12d0c1a0bba09cc4ef063504b613e82e7055600644ff8c9f1a0a087c231897d06ee04e40ee81d70a0e143418d812c82730ddc10f828104fa0b9c15582a7003214fc09c81d303b234fc28b831a82730cc469d82db04960cb409c83a9102e31c418f81fb0dc9087e140827d05ce00641fb81dd03ae141c287850d129617c410f812d8b022d62042c7cf010a07943f140858f9e07ec09683fb03ca16bc042886287f7225c0f287ce87ef0064155853f0b9609f417383f715ee1a141388ad287ef00641f182ab0c1614fc140827d081a17dc2f885290b190ea61d48b7a87db31c421587d90753207c56f8818863f31c43ec881f15be240218dc585176600b216acb8716c2085c5c042258a3a2d620e0ce471021069e0148336821f147429f402f8ff2110c3f94019821e0064490806b1626069c06f802f05dd05866108ae116d5043e0878161038214e4087801902c2070415582251342116a112c1f905561d040898225050638942d38a868383006422f8461022606ac494812f009214ac089849b02d2182c4368abf1462077a0b0c10f003207040b041f98936127419841c18c160aac2f185390b3616846fe828302260cc20b0c10f0c1600640b0812f0382044c0fc840883830064097810f0c1613d419883771a3d05860878019093612740978330821f0064087816103820aac2998a911592268c22d41c18792006422f84610e82044c39b81ab0dee2d5c4948bf714720d120b0c60b021e00640b08a910cf215d41bb875d0bf10586305810f00320a9c1558281025e28ec29f84f506ee17e419c85890b06159c5e388170a460d1463883c303ce1b940fd833d07ed043e00c849b092e116c0878019028314e4097410f8282006424d84970aea043c695831a821f050400c849b0be2042c087816115622f1c0ef83ed038a14841a441418032126c2f882ab04fa14fc28c85210a3a16b437c8d3f17810066123860b063e0b9c1558019050207040a0842f086e124c600840f03f316941f2804f10da0cd20e0c1d70a1e07741fe4141863e09f430582ab0032))) (q (q (ReplayFast.packedGroup 6 0x49e2c3812705d614f40b3c8370592211a093c60909ba17dc36884df034a375c29d82eb0a7a0b9429a84970ae20f141038d6908e606b444b85bd02cd043e30484dd0be2137c0cc834f024e043a0ccc34f00320bac30484dd0be229d426f8cfd03b60774093829916fa161c07785070386147c24f827d05b60664185449f869e2d540148019055a125c3a542eb8c1213742f885d3093e137c368860909ba125c23e85f70b0e12c400c853b05d60ff426689570e2513360e98c9508e50bae30482a705d512c6368860909ba125c26f85870bee19ac239847d07a612c44ab866c835f107411281ae896316bc29d8df5128e380224fc34f00320a6408785070386147c071410f869e043a216c61f0ef90a660128b54824f070c5aa8b0b0b8e00a41f4842d03120a64093413781d211bc09b41d78552075a18ac55b12d90a56168883684f30064156426d871e292c17a8314841317cc104411f893638c451d83e704d904460898111093613e415b81130e82044427c829503b2126c29a87370669044624f811109f20ff413c8d0b023e077a13cc28f04f1127e1fe8d0b0ace369c24d87c3198207c41f185ab0b4a359c1ff80fb137a1a8c65c42db85b623fa1d6c3470a4233ec21183ac88d716cc2354397864e2412111c5b10ac61b7432384d516660e5c11141cb88a6072a22fc3b1071e11c21a6c03500ba32ec0658c4883af0064156853303ae091c34841d784fa00640eb82ac82db05bc22f816c852b126c5ab41a78036069a0ebc5dd052900fe033871b007d0106020829c809734ac02581d7069a147a185c90f059224320d6c8f713f62a2c18581ad026630ca1a6c4f10b9e26241a6802c891f2e8c63c8c57193219346114473929e2f9a232cb130749117e0c38872887f173c21f410384f6040a197c6e70a9d0c7618e832f13110bb6305853510fd0a6e2e78273053907b614d899905d902ce13980b70b9202cc23283e30bda17d42d688b91b7d02ce2e480b2817309cc05c8d2b03a607b205cc27304960a7469c829f017204a20f6c29f053a07b458b4441888201aa21fc27b129910e618686c50ef110ce347833508150f761ee84330e750f6e47483da886b174c221847f1ba2213c34e86d2881f122c23f843911bd08ce517840e82070fac081407d80fa01e411940b384e600840598bb8864b024c19289c2885738ac14e441d817202ec2c0440f941e11fc508440d893a1d040898ac288130c8455e440186ce2cda182c495064229f4229874513aa139c1828d8507490ff65d48dfa84d309a41fdc32107d90fde266848b1b410fb622988ca86230c444bd43db93661f5a1e6c02912bd0f2e1f28b208757034c71e43a9890e1f1a1bbc88d087221f21b7cd7116710336066899286b30c44281434d824a0a7a19ec0c913c10ce642c843510b50cb629a8018856f092c0d0c2b70b16011c0d0431f85f60bc2149c29310210c3e444837510cd0c2e52e8a8b06ea2a3a178c1c509ed0ade15b8a6885671b0c37684d505662812116c04704590b9e33b801885670acc2a842e59ac627ca171c1e513d10a5e14b882e85b709f44a442d58a760062150c1d903a6271214bc43910550a4e4058439100d09b62c5826d147d06b60d68a8e85230a5c273428b808a045a0fbc09701b6089208ac561114d04360868115005a0bec0fb40cd8b260332134c269091e12144ad427f93ae10d421f89e284db01240d042699152120445542599016122c3e6425792f22612117c55f0ac2200a112c6551465087e12a8a4c843b157c2b0893c84032b3c1d141f98ace0c8451e412b8806329c09541f7822a287a0e0c481091e237a0d6c9fb040225ba0d0c58b013602b469b416789d2144c2f584fc8287321c2df4141965220e2066c5b11a99021e5d68b70810b20fc252884080cb32145fc405997860ba200cc2470032016403280cd003202142e7806500b227bc13981410bda021c58581430522108415041438bda0baa0a0c065028201640328085140e059c52b875f0285059e3058adb0671050e00c80850b9e0194503810b04e6295c02c81a30df61094150408580ca00640428059019b1cac0668ae8810b0a3c042408788c6021a042c05903d2021204ec1d303b22c62042c065028206840328059010a0a0c305858915810216125805900ca1ccc13f8bc7161e011c11280bb024e182c00c82ed032a2d0c2d582690b422fac0fc8df704b2161c2c48cd51a1637ac21784630a66059c042809d14b2050c0d683cd196906b64e782d11321050e19e81c10ec606b204ec957013a140c37086130c6a0d641e68aa310b902760a181f6810b255c04e821f105e021428186e10c5222345a5821d12c508963058a6a843f276c4ae821d14e507e60328059145907de186830f12a107065a285d0835b29dc1858a5a82872724186830f043a291204ec3a5168a294a042c30d061e2902032c28f00ca183402c82eb003202142e7827300ca183402c809d03ee244466381db12b102762e7827314ae281c5fd8a850b3a0a82042c0650c1a01641758065047e183402c80190ea609ac04e87330382069468d8143096a20940fc8a9b03ae136440282831a1a0f144c18af1035a35540428c4d06ae0d442a441f98ea60d0c29f41c180ca016430682ec810b3914530406580b20b640e0806500b207a400c8ae50c0e) (ReplayFast.packedGroup 6 0xf2465b8411084231a4255811d1821028e000835301462dd2060c40318c200041ca8bd702260262057c0011b2102b665d838f05ea2cbc30e40ab9baa21d2047c4b9011d029e17a8312811f21dc634408d81922b64044408b89ca30aa01cc3b5076631ac4b48c68803b00040314005872a00e2001c36300d600060008bd701ae2dd406d8c5f000631a40458c4718ca095c00e8c5b0452001200ec05100ea0402002c005015e029a000c00318d2022c6238c6509920ecc12b80c100e202ac1e886a90d4e1ab46d98543011e06740448001006200745ba819318be096c046408f811e2ff40458c47015a0c2a055cc65072a02ac630408f98ca000c634808b188e13241d98257018200dc0a7808f18c202ac666808881573194058838d072204d4631408b800a02c405680af0f1a03845eb8c5f0116084c10b8c5b014f073c105408b814e18ac05680af01621e345eb80dd16ea00c463280c10e160a1c0458c6118c60e3409a40a7815a02bc058878d17ae037411b8b74811f0e54666860e800738d40028c650822000c630808f16ea32ec30d86211b06150c20d842918ce304436b8c2b197a060407f8bfd014e1c5462340a7899633d40a28ce8811f000c6308411000a319406080ad01ae03745eb8c47083610a46338c11099605d42668bfd011e18ac3168d8f0a861b5c2548c2b028a1c72047cc650c1e05140a48bcf1855000e6328003076a03e46354003816202bc055800317ae023c62380dd15f2317c11d80a703020cf2053cb7500a201c412b80c10c8a186c3be408f832a023c5ba80df05d2029c1b48c66814f023c5ba80df18be0b7c11d817700062f5c63284cb00e21cf451a408f82ee000c5eb80710822095c63280c100a200c420d8c670996023c2be861b0c42360c322854305961ba467a8121185605142728c108007095c63280c101ae036c06c8b7518be311c16f81770836319c047800303c5023e26582630af90016632808f056a2f5c0538c610466001458d83b5076231ac6318423084e0e743634005856a2f5c13a8c6705d62dd406c8c4718ca132c35f800518d6029c2154005800a000c1198411056a2f5c06c8c4701b6317c047823d16920cf62148c10846738d404741e380a225ac11940a784ea319c1758b75056a2f5c06c8c4718ca132c06d8c5f04ae0d3431086250a8615ec0f180a705be223a15ac33d015602c404780af056a311c57c8c5f05d62dd412b84f116190eae1d88c62867b023c632838d07550ad61758b750062023c12b8c650afa18746d983ad18c20cf415a43ad85d62dd401882570afa18746d98c65015a0e543078b47098d0bae05680d701ba2f5c62383ad028a053c0a482eb17f90eb606b8bd718ca0eb4630839504ea319c06e8c470996095c060860f0c620f5e2bd83d8875b023c0588b1b05ee0d7c1d643ab8722318c1ca8be918c10cf61c6839105b72fa463142b5818202b45a384c7011109d604780b11636106c1b08ca31591023e63280b1163631a404784c518ce0d8413a8ca3069509d61b0841f08322d9a11bc2570859040611b83aa811f31a4080827518c60bfc16d8bd701b6317c11e823718d6316c4c3808f05690b6e634810104ea318c16d8b7501be317c11e823718d6154c62d42db98ca0ecc12b80c10d76095c3be427598ca0ecc12b82750d56187c11d8c5f01b6037c16d8bd684eb095c63280c107a20e445eb80db1b8e317a080cc6518d20ecc0808bd701ae03640f18b75188e319412b80c100a21aac353861f003a000c02e41e384ae319406083d68203319463483b304ae030403881011822014c0c1849e820301c46328c690766030405880af015609d462380dd03c62dd462f80510202095c63280c10d4e0f444838395085631aa13ac07118ca31a41d98257015e09d420884dd003a01440008b7501be317c2758c63067a13c61098217041a316a275c05116ea0d941e444dd84ae3194060861b0d4e0f441ca839118c2318c1e4835f17222dd213acc6902f201c463283b304ae030413a849f8c8a1a9c1b683d084eb065412b805116ea0d943d187a50842137a12bcc6501622c6c1a7827518ce0d5c1a88b7518c2037c06b80dd05ee03e462f8bd7188e0d1463584cb047a1374634825702f233ec24f842500a6304226ecc6504ea319c1ab8b7501be317c1a88c6101f231ac11e83b5069e02c417b83450822037462384cb01ae2f5c03880c1015a1a4c608805302ea133433f84c786162ff212bcc6504ea319c1a88c6106ae2dd402182f70156262406e8c470996037c26f82e904ad127e63283b300e20304054836d871a0e446868c6284eb02c424f851d06da09d224fc49f098d13360a786b71329131e63584b18bfe31a224fcc65185231841a9836d16e911ce1aa842b81f23182185c14502920bae5578c2a85cb2c341098217056a316a16dc77d16e909d65ba8c6506a61bfc63042338d4e2f52091c2330bfa159c09182d514e1048e23e82750246181c1558ab711860b6213ac5b51c4209d2151c66b0ed108ce11989e513b108ce16482328533169c2cd82a90083010416c420793120a8a0eec5390b1d06b63088d368333126c0898b5680b338ac1398a07054e38a421585cf00b102e615485c90032066429b80b88333131c00c4127819619fa087c609021e049c0cc8d27102d066608782eb10ae)) (q (ReplayFast.packedGroup 6 0xa82033c00918c2005c01f8001163601fc63484d718ca04ec7098b750072019c5eb407f80c230ac0188c670002251467f862101ae0024630807b99763192033cdb5198e0262030c71500c200c426f803e80c3005c5e74035806a15f2004c00902422dd2004cc6500122f5c03d836d007300c463383570efa18942bd86210a86030c00b803f09860f441d983b5076231a46358c6319d201fc1728c2b18be1ba401c8c46801300c46338017000236d404c839d071a319463183b102422dd4067835700ce1aac354861f042a017403080091c2208a41be80f903fd01ee17b803118ce000407280f101e63044615817b00f62f5c1ae80db023a19442bd8067014f01b45ba4067802e319400080990062319c01f84c3019e0d5c033407b85ee0d740788c1101e630ac0bd80e50062319c01f84c301b604746c78cff0cca18843748c471a022dd43be804d86ae3192018c017007e2c6c03d803101da3184026840305ee029c17e897501ea12542b587171a2a13bc2c240ed98ca00c40008d9116ea00741d983b118d232dc6314031800200fc00b8d9116ea01ec5eb80310186130c1a7835b00ba3194630862502760f5a03dcc65007e000400b8099092a36d403d8453088e100c076407b807e000400b8099092a36d46c88b75163601ec630801d076631a42698ce280f7005c02282f706b6029c19b80f301ee30aa00ec017007e130c09d8cbb11fa11c200bc03f0986051400b8bd7008a057c0ad8c47185605cc03d8c6118ca034c0cd86650c3e32ec00e8b7481471c6c5ba407b802e2f5c01f8001163608c44de4067871a0e741d583d0802f00fc0a284c30146318409a8b75002e311c0a48c2b00f63194033834f06ae0bdc63383990a95019e061877d00ce18846348543153d052600b8081007e125c2c84017826a2dd401880a318c201340a2803f02aa30ac00b8c1113323194075836d013d03ae6328b7506ae1084633401781d605ec5ba80c300a201c463281491b06005c08e83b10822318c1ae83c8829331945ba80310186189c30d8ae301121df4631838d069e0d5c17c8c67158a0f2200bc17b1b06005c3228467059e2b7209ac0a318c20486000804d06d5028e0a2800101ae1b34632409f8efa030c364406781a600c43be861d1b660224571838d05b500fe01f8c6106ba019a01fc03f18ce3194000809f18d213141d980a3188e36445ba8cbb05e618940a2857b027611c2051c0010242027c634803f18ce31940518c1100ce251467f862119760d945ba40a3800206246c880a2813f027c6238e130269050639286d6826b000404f8c4703163194051cb75014606c204fc09f0976304204fc09f020302bc5ba409f98ca00fc63384cb01a6019c1a78cbb0c4218942a1857b0952051409d83d8807f3194000809f01ae04046308c4701a6019c1a78cbb0c4a15ec09a813b007e31a42648b2c827700041c6839501322f5a01fc03f194e019c20d845d0a6e1b6209ac10118c232ec3108543188e034c01f8001163605143668bd702b60594615817303361324634841b026a1172080c36700cd027e6328067013e0d9c630409f813e384c5ba409f800201440678cbb0c36360c00b80a3013e06c463481710312061c1d98c1118561b5c07584670cce0b3c41784a30275028e0a2815f0301019e01f800100ce3184080898116ea028c623845b0822319465d861b1b06108460886d7024330ac0aa81cc814704040338c610242028c6324121824200640a087d4824300044c08b750242019c630814518ca05240c0c6cd17ad05260ca80011636056c0b28135849a2aa2090c101007e118a080cc67007e25f4080860316150406633803f0ae9037e3468c6480cf013401f8b1b05fa0bdc199838d00ce30ac06f80a7004e03d40788c11020213bc2c28ae70b8a10c416b410185ee2aac1a4834714ce19cc6318411017a0ebc63486d708de192410a837f04221d8207bc0f1182205ec07b80f505ee2c6c2828cfb19f2195c57383af07860d246318c6518d2104420f846f0dae319c32884c50b3212ca053cb1f009a029c17e40df807e013417b82fd01be008c010852f1649037e01f804d05fa0bdc1cc40c18ec22152033c03f00cd029e17b8cd880cf013417e807b01e60bdc1cc804d022d00fe63280c118ce029c033803f10a1036e2088413068a0f0c634403f81b60bdc632810116ea030463380a7007e30440338001099613146238c690786062c1a2841101be30ac36b8cff0c421df45eb815f0361037e0aa8bce81b704045ba8c650182319c053803f1822019c1f78c611976186c6c180db09960374623841101bd036e65d86250af618842a2844508be104406d4101814e00044c0406780020d441ab8c6116ea0134033403f814e03046338c65000204041a8835718c22dd41ff8405007d04060608c6718ca029c25d80ff98d2131442840e193022dd206fc6d70e2a30aa053c0c118ce3194053835d18c20d945ba8cbb0c4a15ec06e845f18c62a04686851d071a31ac1da847081bb132c2628c4718d20f0c67640a78d3a0d3c63283ef00020d941ae8b7518c219f401a8cbb1a1a026430e8c63168a13fc05340c186c2030206bcd9116e9030663280d7071a030206dc3c918c5035e632840318c2028c1f7800110a226045ba80351976186c30e8d8309fe0c4c00982f518c6) (ReplayFast.packedGroup 6 0x26ac0ab84d7185604dc63440318986000c5ba800b188e2c6c6c3803106ae2cc426d8c66806b130c0018b7518ca033c6858c6301f231ac1dc800917fa00cc01a83c318d21afc633803d10b633ac72b806c807b000c5ba8c651a16318c07c8c6b077200245fe803309861afc63382f7007e111c055403585ee00241a280990dfd000e030836500122ff46308d0b18c631941c7800318ce0fc41a8803508ca289a01acc611a16318c632800318ce0d44004838f153232244e380dd145100c60058c471a16318c0048bfd0066033c00e805d18c218942bd83d1071a0e443808bd6802332ec06780a28017002c63284c901a6010c5eb803118c2000401a838d0f0e051400881951a16318c0048bfd05ee00fc1f7849b02d2352c6088ca90066326a01ac04317ae004401a8051193500d60058c650992034c6858c63076e05e403b80a900862f5c0188c610092004403c800b18ca13240698d0b18c60edc0bc8035182200f4635823d0486317c62d8227028a0f54334819a807b0bdc33983c51b7a172c292842504dd00d60048bfd01ce002c63284c901a6342c63183b702f20f5435586ad1b1e150c08d82cb033d00c6008804317ae002c63284c91a16318c00e8c9a8023002c63284c901a6342c63183b700122ff41a7835d18c200ec17a838f003a0f445ba86ab06c61a644e68c668017342c631800b07623192005c09f18ce0044635800b08e62dd4021808917ad002e0088c6b02ee027c6338c691a16318c03b800917fa00040058b750066032c2be804d0c4209042a189650062132c632400b80122ff4634801118d60004022800b007a09044b2818f1856051c0748177013e319c632804305ba02945eb400b813e319c6858c6300122ff4029800b182231940218bd7006a31841f8838f011500f6634801118d60f1c0bb809f18ce342c631807700122ff40008de70c2a010c5eb8079007a02340a28147012e30ac109818f017e093c62f82df04c902360bb8d0b18c601dc322866101bd0046008804317ad013602880a68023027c6338011009a0232008c24902ee342c631807700122ff40088b7500a200cc06580a79a8e15f2008c011014b318401ac35f162500461248177013e319c6858c6300ee00245fe83f1006a2dd40088053001630440528bd70112022c1c78c648117342c63182f500122ff401d83130d360b1c0838145028e022a052c3930d2900466858c6300ee027c6338177049200d45ba800917fa00440448bd7018a0e4c6658e328023027c6338011008b034c63240119a16318c03b8177049200d45ba82f500122ff41f8803b1b4a38cc3c786430d3236b43308313071a0e4c5eb803d0e3e031c0a28213008a19ec62f801115f6081462d403580a20d540658d470069027e6348d0b18c630a46308c6501a6027c1a7836316ea32ec051c6250af6292a04fc009083630a41e183450602027c72f8016813f2b34299841b08c102365ba8089869e2c4a03fc07302e6051c09340679396026a030c0010e35010e0048bfd029e001201bc35500270fc4425400598ca03240048bfd006e019c633804318c20d441f8860f000a18ac00981c88087019c6338c65019200245fe803700020bdc0308c6307220ec4044808d0c620d3c1ab857b16ea0f5402181bd098a299c634406180c20004051800917fa00dc0c6809e80cf3194033807f019200245fe803706c6106c2108c69182201b407386491b6635643078089020e31841c683ef00861a1a03fc06718ca03240048bfd006e02041b183c918c60e441d880890c4e18c431f857b07aa01fc1c08c29188e1324634407f89860d8c1e48c6318ca31841d2837b097231a4251885a80cf31940048bfd006e2dd43668c6100fe027c1c88c6300ce0d6c1e4407f98ca2dd43668c6101920d3c03082f71852318c1d38c6915c60e4431586311b1e15ec1ea84c300da3904299846080db00245fe841108423374608406786ce10440048bfd00c232dc2108c691822060c34b8cff0c421df41b48b7480c30d3c000806700c2029a033c34f000231a403f806d00cd01fe03f8d0c813314bc357833080ff0d3c1e48411077a00041c6839d18ca2f5c06483b300fe304403680ea80ff01c40048bfd0002039c0c18ad50d2e08d432486391b662d1c623406796ea0d3c1e4841100122ff40198c2b1a1a0e341ce8c6501d62f5c0648c11029a05040444061869e32dc0268c66808b03440f54017814a005a01fc38d07220ccc0248bd680730bdc1ae8345075e31945ba800917fa00cc26186bf18cd00c60048bfd0322062c0c78c11188e30ac0a384a8802f005c63084c318ca000c5ba801d18c60d841e4401d997623f422f401780122ff400b8c1101ce31846328c67003a2dd465d861d1ab2042200ecc6118ca319c1a8800917fa0fc41b2884a802f005c0c4846d0312318463284c316362dd465d86250af6117c6318a810a42146458a401789be0f0c63a4009807e005c018800918c2007460880f118ca04ec0228bd316ea00e41458bd6808b124c48884071332137c0c88bd8803b31940578b75008a03cc615800918c22c6c00e8cbb076a186c6358d830e06104436b4045801231840188c67000201141a7835501c101160308c2b00ce0404623800918c200c400b803f0986000401a86210a861ba45eb8079008a36d404c81170796)))) (q (q (ReplayFast.packedGroup 6 0x20b425286010e4e01e4418854d106901e629c804480db0024417847f105901a64198573106901864198009105e0114030804d0a7220c421c882b00c601142258829001220bc228804d0b2a20b2031c0450006011441182cd1a52204a030c53d00890026022860500c2208c0048d27059a204a004c0611046002402287d3092e26dc41a85e908aa115c2278829009a298c41581d707ba0b642b6883080c3000c0224009808a14f4026800110620024413830d106a20b424186de80130a3c2b380090089017600187d280b7124c194889c808b01144188837106a00ec000882e80ab157c1884045906e37d438386dd167e20d201dc05d154200ec02a805b0089015602a855903b620c46fa87050e460b244218019110614d42528d8d1121017602a855900c2018c0ee883105920172031caa1007601542ac8017101901862ad85591902076c430405595421b7459f8aa10076174c02a880d0c2e2a8401d8055101a16bc261825909aa0b541e9405580aa2a8436185af03b6218424484d51062220c1ba82b1125d015655085af0986076c02a87e1176e2804418405583b620c40ed8aa10b5e015426a82b900bb210c13582a31a7d01560ed84c302460b242068019108500ee2d7855d00ba0aec26a847f042601542618213007501762d789bb0426130c01d87d0808b20243fe8aa108fe1cbc39884c300ba0114365405d8d8611fc2da85af1576345c36a85790aee034c16482d30c8a19846a88a010266150423b40458ba616bc261842f08860a4c026869d1902280469087cc8077157402e85b50b5e1b7435986c300c220b423f84d5057e208c00c834f167e302c1cb8aa71052345c2ec86d516960114069803b04d901862ae85d30b5e0aec26a8123086a11fc55d8573110a185c088888280bb16d42528809105a157415d817f10d60b4440d82c9177a021202dc4a50b5e2a8402ac7dd13762022028c875090a1f6a026c019174900be026802e808309cc07d82a70081013600187eb05921fa2024ce1f157900be3fc802f0fea37d438386dd167e1fda017c0010a720124017853b0fd901263fc85db0e1e18d43f9853b025e00643e58aa30fe1011e1f181c50219011624086ea8087018c32a853500d100fe2b38688807b159c10040379bea1c1c3618cd70cd900d6190869d08a60c141048db51b0a2882018c843059220c200ec3210932114c224811303462d34351862e802f14e430b40138b7a15cc0184001800214ec297801300520d1c00c81db03a9004e3048017003a14ec0008539006e14bc555803506e200640ed892517c6038a000c0010aca28ca000c53b0a5e2aac01f8539006a007400980170c12130c2c38673038603bc5aa84e309be1e0c208841f0842007c18183e90be216b45fd804504fa2c0c0008047007a010c024403d80aa00f40718251010e2bd4142823900fe193446a8c0e808f2e345c18b6516e22da403b8b73047227d2021c04d0f3a014402d8047008631b202dc043191901460218c18808f060c023404d98a6324c5ce8c73183a05d4023c1fb0e5a016a022c0470dfa01241d98c5319262e746398ca1008a1932024c27d1949011e1d883b7091e32ac022c28504f1010e65d83530d7500fe00e80170926186201ec84f10aa0dd44244039861e226201bc4e3160e137a01ac53b0aca182429783890881007601b82d5096a004c00e84b70a0e379400a803501c500760ed853b0032159430489250a5e00742c640378a5e14ec56440358a3e1302009c5390c2e125400940178a7214ec00b8495025e004e0ed8012802f0b542b28609002e1364268810f0b1a125c0ed86a08067157433640178a76006429c80170a7633f4287852f0c12130c7148587122e08b454d801515fe0b141b98261037208646f28395051206fc03a80c900aa02a2018c4ed0ab60cbc289401d816a02dc2c040178c1215942c6852f0a76159409781ae8027159c287852f1c32011c0fb40119bfa370c198400b83aa242c6ba4009892a2a92002cc050001000e29e801880030004001835d18c1000e0028c6700020d3c0048bfd00062dd40198d0b18c60fc40568c64800b00041a7800316ea342c631835b18ca0044630400180062dd40008c61189e002c6348005000231840018b75002601b467f862100f5004e002800118c200245fe8c671532004a005c005000231840018b7500122ff420d842318ce102c01b400598ca342c631800118c2000c5ba8cbb003a186c261863f09720dec2528c6880030bdc0008411068a36f463583c3096100060018b7500a2342c631807701f231ac63280cf002e00c40028c6500062dd4633835701fe31940018b7518ce0d5c01a8017000a0bdc0058c471a16318c00480010316108c42481b11c6200fa01ac01700062dd463280cf1a16318c07c8c6b077200245fe80330016311c000838d006a319c1ab805d0c4a15ec42683d118be1314634818b078635d4060403580062dd463280cf1a16318c0288077006330a42108c69182201b40c18d8f19bd005e047800581f20bdc0018d0b163600147208017068a00e4290851907f202f42d6887d03a21d82002c0350016311c685800917fa1abc0188bd719e200142858145029a069c4f88c2a806300243578035092a130c6328d0b18c603e463583b90016311c5fe8b1b00920e8417e8031028a) (q (ReplayFast.packedGroup 6 0x3432005c00b19a6180c35e8123012a004c00686b1005e1e9c3cb87850f620ae42d984bd0abe14e43df402f8c0600bc3c0879305a20f7c371877a805f0b2439c40138f320b24417400d801a00463cb82c90f090036360807300ee24ba005c15d0015001e24b800700172a1c03b807100ea334c0058ac700da2b2a005ccd31462025456b8211002a02f45a840078c0a01dc0388075000e334c6ef8ac7165637741df8782800f000c72a853d0ace004424b8007089e075c14182770341001e0088e550aae05140398075075201fc03d8007018e002c017822b186e30c41aa8b6c8017125c0ab8aea800f395400883a900f6125c0a2807100ea05bc00381a919fa003400580870a6602243a6876700261dba03dc50b06610036050800d00e201d45ad8bdf0c822f72017c0a1001a01cc03b8c4516de2fd43208c4280233954302802f0022115c03e808517560e6c0aa8266802300bc0898497002100be72a899b00f6056c01780890b12021a044c73f04be1cc2043c07700e234345f0407f80e201d43c887730fda1e843cf82bf04be04fc235407b933601ec4cd849700fe39543028291089e075c0398075010e08ac617408780e601dc61e4085892e057c273407f9caa125c302853708ae01f45d5876b135a055408c8bf10786099c19d89d080fb181422b8497052201ec0aa84e680f7343413340798f020b343bb406d952606b2030ccd119a5000e0018750803b01b400e83fd177a01e400e83fd1bea1c1c0308561042613e42d785b7054e09cc53785cd115e236c4df88f280f300741fe85b500da01842b0821309f201e400c82a704e629bc34e85b7199e173461688e511e6165c253841480f300741fe8bbd00d9007603685610426174c03c807b1bea1c1c36e807d093613e4089824b0b16140c0488309157a0074544407d80da01e424d821309f2044c15b407b80f201b410985d3055a299203cc5610b6a084c1e98993119e0b24460406d80f20ff410984f9140e0a9c537810504e601b409185610b6a37d43368ccf0b6e1c1c15d85970d6609fc1fa85cd13bd01b6091856107fa01e400c8a07020a01b42db82bb154e176c6b087070b2e1acc1fa833f13bd01e603682bf189601e403685db0e0e1b741098c130a6a24e203cc1230ac2174c03c8bb1087901e609185db0e0e2e9c03682bf1c7626a438381230ac21dc4509406d8b6a048c2b0899280c305141fe82c30ac2084c27c80cd091609cc03082a714de0ff42db85cd099d01861618561019a37d438387110c7a0fdc46780611c3901a60b689271c7e1da2032c69f00ca2cc42a3406586ba30542fb806500fa250c140833b0541019613580e3008f09cc0ed80470d3a019418c8069070a0052034c27303b6011c03285cf07c60cfc18f40658b9e0f8c60a85f1067e0cec178405b8c161af2023c1db00b6011c29f405b83b209cc2e7805b00ca01a202dc05b00da15bc24c82730f862d7a036c27300ca173c0368281053901b602d85cf04e60f8c56881db066a019454c8421054901a609282a480cb016c139851b1611016e1a0834318b9011e02d8047065609c4023805b04e61424584404780ca09cc6ff844b0b9e0a6415480b3008d019602d844b04e6173c1f185f1080a0bec1788537009e10ca02dc44b1b7e17d46934051824a0fac02881030b9e2ad453f405186ba006c010802700b604ac0968051050228aa02dc3cd0502091c1f5827b087e0b642964051863a1424246404987fa196201bc051085e174c03280370092016c604848703b630b4149855d08b1016e0008049006e0194028805b0cda21e402683fb14a9016e01b8879009a0194217805b11a22114089811f00c61d040e9832880b700dc43c804d00ca016c0d281ab115a291c4e08d3e80b721e43d5804c809301941bb842f14a2013401b8893064e2acc1f383e50e9e336201bc06500a201a41bb8a51009a00dc336855f07f6219201bc06914a20134443837700ca01442f3804907c232c401b8834809337d438386dd0f76179c217804900b6239c0e982c312c101a62ac8065085e01a46fa87070dba0122034c0690ab201443368c2d057a0a5a034c0651c9a10bc18483ed124601341868c2680cb392c6418ba913690146034807b00da120c032842f00a2219442d85b900f22bb2034c065085e014403c806900a2019403d8845009a10ec2f284fb022221ea03dc065085e01a4028807b108a121c61f407b80ca10bc028848700da120c430407986122af2036c06d0b6a175c38386dd167e221a036c06500a2314444140659c9e120c19c806508fa174c4da84f50ad60c8c29883ce80cb2ea4725405180ca01442dc85d70e0e1b740368b3f0fc901b624288870b723882032c42f00ca01b403c88df11c6120c60388d680f301b424884851492301c53d406d83822372032c069085e10ec03284851c9e01b460383fb10a501b6242849110b901963ee806509061f5c60387e080d301a46d7806d085e048c44084830812217a036c5d308fe1b4a034c877081e238421d88690e5223d42b98535099d018e3a0819880c30afc2b0864702a2263202ec05d0a66011202ec045106601a403087d100ba018c03c883080c701b42de882d0b62018c2178009105e011425282530d6a06540cb8561104617843fe40619066018441380690ace16f4004882f093a) (ReplayFast.packedGroup 6 0x2d4c08f40198766061450b82e10006014c3a184170e8d005e25c80170da220ba00bc6d105922102008cd0b134d003600c80e2800b182c135856906de00060008005107d000600c853d000100160008005059a0d3c008881a800b14f40264001800e16d400b8e21002e00340038005008600cc01a8001025e0e5c0914043800a185c4f3400d801a005c0038df50e0e1b740ed8b3f1105003649a800d059224fa01ac00d00bd005e4f582c9143a003600b8035000e0ff42888df50e0e1b74027800c806b001c00b83fd006a0a9c00c82ed053500d60028007002e0ff415389a1177a12e422e8e4f195e0cb40f740179106005c002c005002b14f401740139a7e09ac02182ae800b001c02c80130a7637d4383805d000a005402f8809006a1e2a02fc9e70592286a00ac05904e6004c00a805d054e281c305891303f2305a02cc3fd00be011e29d802e806b179400a805d0b6a0ff46fa80130e0e016400e8e21006a018200ac04700ca0f6c0008b3b0b6e005429a806280cb011c002866c808f00bc02e853b008d018e52788ec80c300144778c7f14d901760ed805d07fa017e4cf82d113cd017602e85d30592011202ec04f107d016612c8269114100d601a81ca800b017c0f98061057a24244d7805913da02e4002853305c625da02cc061057a017402c89ea80c307cc02f88cd11d601844788df50e0e1b7459f88ee80c3227c02f80b9000a14cc45b81e511d9017e0ed805d11560af449a405d85760b0c45f40599bea1c1c36e8b3f13ce076c49a4033857600ca027c2a703d1012e08a88d8808f087c12a856112a501061e2868a8073025420085ba805f006400980e2800708ec06a8002804f2a0c5124025901a15744494021907a120449f401f890a135200dcbe703a6325200ac01307f9000e001813080270134008c01105ee09cc5f9801f002a004c00d802e8027004c17b828f17e609cc0278b9a80270bdc5f982730026097405e863b0549004e17b8bf304e6004c00dc0bd06862a52009c2f7051e280c00d802104e60d1c27781a7008e004a00ac01105ee2fcc1398027004a049407e83c9002a16b2012c025084a0a3c50a40278022009c28c8e40804f004400f81251172168c17b8bf304e602dc569401f8022071c01382f717e609cc00f8025084a0a3c2d6402584ba02ec094401f85ee2fcc139801f068e07c4152401f804e008c17b8bf304e60ef400a805f05490046001801100520c0c00f8273004a00ac17f8015091a0c040a5834b017604a405e81f50cbe02c403583af0df2172400c82850a7e000409781db08c210dc0da8281027a075404b81e702720eec0b0817d15fa09146ae401197e609cc00883c9068a0d2400a80bb0a46146459e401197e609cc008842108320a94020834318ba00e2020caab068e005405e828c80230044154802f016e0d0c29f83cd19b100be1a38c5d005d00e613984211ade149c65c402f84e633e421285231971004e18d84ef03bd0046123827305b20044009853f06920d1c05b804a80272fcc13986030a66349c1a48421053d004667c852313f9003659f8a8d1826259a002c2ab0a660012003c167000e0cb444b400785aa225400388670abe2ae436d85fb113200e44b6400780ba182c2b38007093a2ab402082d11041001e00c80070d3a0a54410801904e60a9c2e782ed1769001e444805d0fce04cc30584ad05a220841538a0711862efc5cf8c41047e12e2001c0030ba60114164800680170c2403140078e7e0b54001800707fa1dfc1688788800f01cc0388075054e281c02c8bdb1bb230ba001c0030e7e002c00387308017002c166873480171d442e4800b058201c403a82a904e614e4299874d001a1584274822109f9003603880750eda097c10d86810c9628340fe4007801a1d243a88605001601cc03b807100ea00bc37a86f30c6e18cc033800100221214459847b08ee128400382c108f228dc0a9855b0cb61eb2003c7510c0a001c03080030f26004c3ca401180060042017c7510c0a0194017806780e601dc3e08485116611ec23b87b5175e1ee2017c07700ea00ba032c75100ee01d4319800100ca00be2aa802e80cb001c03080030f361f043e482c1090a16c4270855f047e1eba009c49300c9003600580030e7e000c4b8800d0cb9002e00380030eb20b243ad40078ea2000c00380670552019c005807300ee01c45f280131879019e03680668017002c033800b00db0b2403c400b80da002c2d485c919a601bc03980711a8a042c1548273178a0c1c66c881480db002c2d4807300ea01b403382a9185d019e033878080db0b2402e406785a21dea009c15b1a89002e005801302b601ec6a2806c8027004c03d806700d901ee1668e5080db1dec164877680cf01c403a82a917b5004e036800b8016004c106820f017a307a009c07300ea30e4009807500e630ec03387c50ae600ba033c07300ea1d5c0058c3519a613242628c25186e036403389ab073e026c00f838680cf01cc03a85df185d004e03980751872180c0058012805f14cc3a6401387821d5c669807300ea30d400984c9184a03644d5839f00cd002e005807b005e01dc038826717de2b2c543815917a22fb4264874880f7002c03d807100ea2b1c6fe8d0c80f7154c036802f001601cc0388bcb0bfe2f32017c00b1966063c0c5826702d6))) (q (q (ReplayFast.packedGroup 5 0x38c002800d1c7237d438386c30d66268c25080370ba60b9c0d5849708ea265c16889dc800b0074002804f001600c2002c0e300320124071800b0bb61c14391800513490076017801d0936044c00882b6803b005c6fa8707001616bc0918c0b09a9005e0058024801f27e42ae89368017005c6fa87070dba002c59f87090002003c2d788d31609005e02283fc8017003c6fa8017003a1c1c36e855f0016140a00cc04300b5003e1fe800f003a0064027883a8033003c5d482c913a5005e6fa87070dba005c0268b3f001e219200bcdf50e0e1b7459f8870801f0ff46fa87110c7a1c1435c87070dba00742b7802f04e60044007802b062e2cfc0108ca7140e008c36788d305fe0e941d18e110bea163404184bf067606cc008834f071a174c01b845d002e315400c8c5880470c5c01481b7047e00fc37b8e110b3611341c18a330a6a2a7420e8b1080430c5c59b400f9bea1c1c36e8b3f005e00b424a801d00220ff40118033001e15bc01083a313a20f047088a32805b0074017801107fa008c0198021003a00bc1fe80230066074c0078093005a0e2c27c804503661b3c1018d0b1c2200f429a892d0081003e0178011003a0ff401180330042003a022c04f0039008600e81d9005e37d438386b30dba0c2401085010a0600dc2cb85e507e621c2019c09d00720a9c0ec8095093a074c140806902c5008e6fa87070dba2cfc3a7402180a22d3a00ec01d07fa13e400fc60b140e295c1538a6f178e077c011820703d9007600f801d00aa2a8402285af0066193c01084d48067007402a8aa1008a16bc02584d505921dd200ec05507fa37d4388863d0e1a19d455086470dba011400e8497005e09cc02b80330376016459f8c131c3a097c3b281fd032a088c04081e10c3237cc52f8721180632e202cc2c90ddd015e00e823f166600741848b230dee0e2c02b405580be016402a800080b3017400e405589f2255c6fa8709008a16bc02c8b0500660b244984033805e37d438386dd006620f402a8b3f1415017601780338e8200ca025c5590ac213e40318c1a803f011401780610022012c1178df50e0e16bc00f8000809700bc030801109f201742af804a80bb16bc0228df50e120184017801100ca017416488ba80cb087402e88c880c3011427c800100c212140328c1b0cd901962428df50e0e01142d781bb003e1564031c2c9127501866fa8707008a0184031878b0592228a031c2c9117901860a1878b1149017e008802e80bb11a400040598d4a11a44aa4053890219b2022c5d3008a26dc3ff404d8abe0d62019c4530065010e34881930bda0de4177403584d62e5a019c1131c62) (ReplayFast.packedGroup 3 0x28cc29a8571044a1ca46e0801b1a7a12840c2838d047e12541928a9700260dcc22687b700050026006800900160b24421400d8076002c4454005801637d438386ed000200644fc8005139e0dd418a802f0a6a27da002c019000a0004006800f007200ba007cdf50e12002c2d788c5001e11a402989cf00be2772006c00d003a001200cc00d000a006400ec035003d00660028019001600046fa87070b5e00bc01c805d1282007426a82b9107a289450482b30ae6288a00ec00b0592009a00cc00b0002231400c801d0592306a00ec02f0022014c164883c803337d4384800b0b5e255c02e846900a6290a006c0010016)) (q (ReplayFast.packedGroup 1 0x1400588ac80070004002800b115a0014001800b10de19b2001c0170003002c4498569001a37d438287230b6a00140058001095e0024135802f069e) (ReplayFast.packedGroup 0 0xa8007008e00bc004800300020014005801112ae2cec33640098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24934 : (runProg 6 (evenMask 217) (s24934,get4 s24934 0) p24934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h31 h63 h64 h76 h82 h84 h90 h93 h94 h99 h104 h109 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4772 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,Z5591,Z1032,Z1032⟩,⟨Z2175,Z7107,Z2175,Z2175⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z247,(R (R (R Z4876 u12 12) u76 76) u109 109),Z247,Z247⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5800,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2354 62),Z7674,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3530⟩,⟨⟨(R u65 Z431 65),(R Z5091 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6272,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R Z2584 u18 18) u52 52),Z3837⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5433,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1897,(R Z6824 u104 104),Z1897,Z1897⟩,(R (R Z2877 u117 117) u127 127),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4811 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u18 18),Z5636,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u99 Z2224 99),(R Z7283 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3355⟩,⟨⟨(R u7 Z302 7),(R Z4914 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1391,Z5960,Z1391,Z1391⟩,⟨Z2401,(R (R Z7754 u28 28) u104 104),Z2401,Z2401⟩,Z3661⟩,⟨⟨(R Z518 u12 12),(R Z5151 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1749,Z6440,Z1749,Z1749⟩,(R u116 (R u99 Z2647 99) 116),Z3878⟩,⟨⟨Z787,(R (R Z5484 u109 109) u117 117),Z787,Z787⟩,⟨Z1969,(R Z6874 u104 104),Z1969,Z1969⟩,(R u121 Z2957 121),Z4475⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4831 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5710,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2256,(R Z7359 u28 28),Z2256,Z2256⟩,Z3413⟩,⟨⟨Z334,(R Z4972 u93 93),Z334,Z334⟩,⟨(R u62 Z1516 62),Z6040,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2453 u109 109) u127 127),Z3733⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5241,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u99 Z1805 99),Z6608,(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2722,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5525 u93 93),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z2019 71),Z6900,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4853 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1203,(R Z5748 u117 117),Z1203,Z1203⟩,⟨(R Z2293 u76 76),(R Z7589 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3469⟩,⟨⟨(R u71 Z368 71),Z5022,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6168,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2503,Z3782⟩,⟨⟨Z691,(R Z5281 u117 117),Z691,Z691⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z6726 u104 104),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R u62 Z2790 62),(R Z4108 u117 117)⟩,⟨⟨Z917,(R Z5549 u93 93),Z917,Z917⟩,⟨(R u57 Z2095 57),Z6986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3117 116),(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z5602,Z1049,Z1049⟩,⟨(R Z2185 u122 122),(R Z7158 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z269,(R (R (R Z4881 u12 12) u76 76) u109 109),Z269,Z269⟩,⟨(R u31 Z1353 31),(R Z5821 u109 109),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u62 Z2362 62),(R Z7693 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3550⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1712,Z6300,Z1712,Z1712⟩,(R u82 Z2596 82),Z3860⟩,⟨⟨(R u71 Z736 71),(R Z5439 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6835,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u120 (R u116 Z2917 116) 120),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1108 82),Z5656,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u99 Z2233 99),Z7320,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3373⟩,⟨⟨(R u7 Z317 7),Z4927,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1424 90),Z5980,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2409 63),(R (R Z7759 u28 28) u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3690⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5214 u109 109),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1753,Z6464,Z1753,Z1753⟩,(R u99 Z2656 99),Z3883⟩,⟨⟨Z799,(R Z5509 u93 93),Z799,Z799⟩,⟨(R Z1974 u104 104),Z6884,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2961 121),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4838 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5717 u109 109),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2270,(R Z7418 u104 104),Z2270,Z2270⟩,Z3424⟩,⟨⟨(R u7 Z338 7),Z4980,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z6060,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2463,Z3739⟩,⟨⟨Z654,Z5248,Z654,Z654⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6664,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2735,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5532 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2031,Z6928,Z2031,Z2031⟩,(R u121 Z3048 121),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4859 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R Z5761 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2304,(R Z7594 u28 28),Z2304,Z2304⟩,Z3475⟩,⟨⟨(R u1 Z392 1),(R Z5029 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1653 u94 94) u95 95),Z6188,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,(R u57 Z2509 57),Z3789⟩,⟨⟨(R Z701 u94 94),(R Z5294 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1859,(R Z6754 u28 28),Z1859,Z1859⟩,(R u126 (R u120 Z2813 120) 126),(R Z4148 u84 84)⟩,⟨⟨Z940,(R (R Z5561 u93 93) u109 109),Z940,Z940⟩,⟨(R u121 Z2123 121),(R Z6997 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 Z3193 62),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4782 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5610,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2189,(R Z7217 u28 28),Z2189,Z2189⟩,Z3319⟩,⟨⟨Z291,(R (R Z4889 u12 12) u76 76),Z291,Z291⟩,⟨Z1369,Z5874,Z1369,Z1369⟩,⟨(R u62 Z2368 62),Z7708,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3613⟩,⟨⟨Z484,(R Z5127 u84 84),Z484,Z484⟩,⟨Z1729,(R Z6332 u104 104),Z1729,Z1729⟩,Z2613,Z3864⟩,⟨⟨(R u71 Z749 71),Z5458,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1928,(R Z6844 u28 28),Z1928,Z1928⟩,(R u57 Z2936 57),Z4423⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1121 82),(R Z5668 u117 117),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2243,Z7335,Z2243,Z2243⟩,Z3380⟩,⟨⟨(R u71 Z322 71),(R Z4933 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u31 Z1450 31),Z6000,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u63 Z2417 63),(R Z7765 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3707⟩,⟨⟨Z606,(R Z5224 u93 93),Z606,Z606⟩,⟨Z1759,Z6492,Z1759,Z1759⟩,(R u116 Z2695 116),(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z5514 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4842 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5728 u109 109) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2276,(R Z7449 u28 28),Z2276,Z2276⟩,Z3430⟩,⟨⟨(R u7 Z342 7),Z4985,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z6100,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,Z2484,Z3758⟩,⟨⟨Z667,Z5258,Z667,Z667⟩,⟨Z1829,Z6692,Z1829,Z1829⟩,(R Z2743 u61 61),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5537 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2052,Z6940,Z2052,Z2052⟩,(R Z3069 u127 127),(R (R (R Z4737 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z5768,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z7608,Z2313,Z2313⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z5034 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1658 u94 94),(R Z6216 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z2541 121),Z3806⟩,⟨⟨Z705,(R Z5418 u93 93),Z705,Z705⟩,⟨Z1876,(R Z6783 u28 28),Z1876,Z1876⟩,Z2825,(R Z4200 u93 93)⟩,⟨⟨Z958,(R Z5567 u93 93),Z958,Z958⟩,⟨Z2151,Z7049,Z2151,Z2151⟩,(R u126 Z3198 126),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4802 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1080,(R Z5625 u109 109),Z1080,Z1080⟩,⟨(R u99 Z2217 99),Z7266,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3337⟩,⟨⟨Z295,(R (R (R Z4899 u12 12) u76 76) u117 117),Z295,Z295⟩,⟨Z1377,Z5930,Z1377,Z1377⟩,⟨(R u126 Z2391 126),(R Z7724 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3635⟩,⟨⟨Z493,(R Z5142 u84 84),Z493,Z493⟩,⟨Z1740,Z6408,Z1740,Z1740⟩,(R u116 (R u99 Z2642 99) 116),Z3874⟩,⟨⟨(R Z779 u12 12),Z5471,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1945,Z6859,Z1945,Z1945⟩,(R (R u57 Z2948 57) u61 61),Z4443⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4826 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5680 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z7340,Z2248,Z2248⟩,Z3386⟩,⟨⟨(R u71 Z330 71),(R Z4966 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1504 62),Z6020,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7814,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3716⟩,⟨⟨Z623,(R Z5230 u93 93),Z623,Z623⟩,⟨Z1764,Z6532,Z1764,Z1764⟩,(R u120 (R u116 Z2703 116) 120),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨Z811,(R Z5521 u93 93),Z811,Z811⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3021 57),(R Z4607 u117 117)⟩⟩,⟨⟨⟨Z160,(R (R Z4849 u12 12) u76 76),Z160,Z160⟩,⟨Z1182,Z5738,Z1182,Z1182⟩,⟨Z2289,Z7483,Z2289,Z2289⟩,Z3446⟩,⟨⟨(R u71 Z362 71),Z5006,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u31 Z1574 31),Z6120,(R u31 Z1574 31),(R u31 Z1574 31)⟩,Z2493,Z3763⟩,⟨⟨Z682,(R Z5264 u117 117),Z682,Z682⟩,⟨(R (R Z1839 u35 35) u52 52),Z6716,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u62 Z2777 62),(R Z4067 u93 93)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5543 u93 93) u109 109),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z2056 u56 56),Z6971,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4870 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5789 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u61 61),(R Z7624 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3521⟩,⟨⟨(R u65 Z424 65),(R (R Z5059 u84 84) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z6244,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2560,Z3824⟩,⟨⟨(R u7 Z714 7),(R Z5424 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,(R Z6813 u104 104),Z1888,Z1888⟩,(R u63 Z2840 63),(R Z4316 u93 93)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5573 u93 93) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2164,Z7070,Z2164,Z2164⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4773 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,Z5596,Z1044,Z1044⟩,⟨Z2177,Z7124,Z2177,Z2177⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z259,(R (R (R Z4877 u12 12) u76 76) u109 109),Z259,Z259⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5817 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2356 62),(R Z7689 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3531⟩,⟨⟨Z436,(R (R Z5102 u84 84) u93 93),Z436,Z436⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6276 u104 104),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2586 u18 18) u52 52),Z3854⟩,⟨⟨(R u7 Z723 7),(R Z5435 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1898,(R Z6829 u28 28),Z1898,Z1898⟩,(R u120 (R u116 Z2905 116) 120),(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u18 18),Z5638,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u99 Z2226 99),(R Z7284 u104 104),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3357⟩,⟨⟨(R u7 Z306 7),(R Z4923 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1392 u95 95),Z5964,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2402,(R Z7755 u28 28),Z2402,Z2402⟩,Z3663⟩,⟨⟨Z519,(R (R Z5165 u84 84) u109 109),Z519,Z519⟩,⟨Z1750,Z6448,Z1750,Z1750⟩,(R u116 (R u99 Z2649 99) 116),Z3880⟩,⟨⟨Z788,(R Z5486 u109 109),Z788,Z788⟩,⟨(R Z1971 u104 104),(R Z6875 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2958 121),Z4477⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4832 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),Z5711,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,Z7371,Z2259,Z2259⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R Z4973 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1520 62),Z6044,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2454,Z3735⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5242,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u99 Z1808 99),Z6628,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2723,(R (R Z4009 u12 12) u76 76)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5527 u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6920,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z3033 57),(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4854 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1205 u56 56),(R Z5753 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2294 u76 76),(R Z7591 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3470⟩,⟨⟨(R Z386 u104 104),Z5023,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1649,Z6172,Z1649,Z1649⟩,(R Z2504 u104 104),Z3783⟩,⟨⟨Z693,(R Z5285 u109 109),Z693,Z693⟩,⟨(R u99 Z1853 99),Z6727,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u62 Z2792 62),(R Z4132 u84 84)⟩,⟨⟨Z919,(R Z5552 u93 93),Z919,Z919⟩,⟨(R u121 Z2112 121),(R Z6993 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3120 u122 122),(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4777 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1072 u117 117),(R Z5604 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2186 u122 122),Z7173,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z270,(R (R Z4883 u12 12) u76 76),Z270,Z270⟩,⟨(R u31 Z1358 31),(R Z5826 u109 109),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2364 62),(R Z7696 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3609⟩,⟨⟨(R u90 Z472 90),(R (R Z5108 u84 84) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1723,Z6304,Z1723,Z1723⟩,(R u116 Z2598 116),Z3861⟩,⟨⟨(R u71 Z740 71),Z5443,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6840 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u120 (R u116 Z2922 116) 120),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,(R Z5659 u117 117),Z1112,Z1112⟩,⟨(R u99 Z2235 99),(R Z7322 u28 28),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3375⟩,⟨⟨(R u71 Z318 71),(R Z4929 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1433 90),Z5984,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2411 63),(R (R Z7760 u28 28) u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3691⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5218 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1755,Z6472,Z1755,Z1755⟩,(R u99 Z2658 99),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z800,(R Z5511 u93 93),Z800,Z800⟩,⟨Z1975,Z6885,Z1975,Z1975⟩,(R u121 Z2963 121),Z4528⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4839 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1158 71),(R Z5725 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2271,(R Z7439 u104 104),Z2271,Z2271⟩,Z3425⟩,⟨⟨(R u7 Z339 7),Z4981,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u31 Z1558 31),Z6080,(R u31 Z1558 31),(R u31 Z1558 31)⟩,Z2472,Z3752⟩,⟨⟨Z655,(R Z5250 u109 109),Z655,Z655⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6672,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2738,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z5534 u93 93) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2035,Z6929,Z2035,Z2035⟩,(R u121 Z3058 121),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z4860 u12 12) u76 76) u109 109),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1223 120),(R Z5762 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2306,(R Z7596 u28 28),Z2306,Z2306⟩,Z3498⟩,⟨⟨(R u1 Z398 1),(R Z5030 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1654 u94 94) u95 95),Z6192,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,(R u57 Z2512 57),Z3801⟩,⟨⟨(R Z702 u94 94),Z5296,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u116 Z1860 116),Z6760,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z2815 126),(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z941,(R (R (R Z5562 u93 93) u109 109) u117 117),Z941,Z941⟩,⟨(R u121 Z2125 121),Z7012,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z5613 u117 117),Z1076,Z1076⟩,⟨Z2196,Z7232,Z2196,Z2196⟩,Z3323⟩,⟨⟨Z292,(R (R (R Z4890 u12 12) u76 76) u117 117),Z292,Z292⟩,⟨Z1370,Z5878,Z1370,Z1370⟩,⟨(R u126 Z2386 126),(R Z7718 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨(R u90 Z485 90),(R Z5128 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1734,Z6340,Z1734,Z1734⟩,(R (R Z2634 u35 35) u52 52),Z3866⟩,⟨⟨(R Z754 u95 95),(R Z5460 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1931,(R Z6847 u28 28),Z1931,Z1931⟩,(R u57 Z2939 57),Z4431⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),Z5670,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2244,Z7337,Z2244,Z2244⟩,Z3382⟩,⟨⟨(R u71 Z324 71),Z4953,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1455,Z6008,Z1455,Z1455⟩,⟨Z2423,Z7804,Z2423,Z2423⟩,Z3708⟩,⟨⟨Z609,(R Z5225 u93 93),Z609,Z609⟩,⟨Z1760,Z6512,Z1760,Z1760⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),(R Z5515 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1986 7),Z6890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2971 57) 62),Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4843 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z5732,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2279,(R Z7474 u104 104),Z2279,Z2279⟩,Z3441⟩,⟨⟨(R u7 Z343 7),(R Z4987 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z6104,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2486,Z3759⟩,⟨⟨Z676,(R Z5260 u109 109),Z676,Z676⟩,⟨Z1831,Z6700,Z1831,Z1831⟩,(R Z2744 u61 61),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5538 u93 93) u117 117),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z2053 u56 56),Z6942,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3071,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4866 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5770 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2316 u61 61),(R Z7618 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3510⟩,⟨⟨(R u65 Z418 65),Z5037,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,Z6224,Z1659,Z1659⟩,(R u121 Z2547 121),Z3808⟩,⟨⟨(R u7 Z707 7),(R Z5420 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1877,(R Z6788 u104 104),Z1877,Z1877⟩,(R u63 Z2836 63),Z4207⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5568 u93 93) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2157,Z7056,Z2157,Z2157⟩,(R u126 Z3201 126),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1097 u18 18),(R Z5626 u109 109),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u99 Z2220 99),Z7268,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3351⟩,⟨⟨Z296,(R Z4904 u84 84),Z296,Z296⟩,⟨(R Z1388 u95 95),Z5942,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2393 126),(R Z7742 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3637⟩,⟨⟨(R Z514 u12 12),(R Z5143 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1743,(R Z6412 u28 28),Z1743,Z1743⟩,(R u116 Z2643 116),Z3875⟩,⟨⟨(R Z780 u12 12),Z5479,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1956,Z6862,Z1956,Z1956⟩,(R u121 Z2954 121),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4827 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5683 u109 109) u117 117),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2250,Z7342,Z2250,Z2250⟩,Z3388⟩,⟨⟨(R u71 Z331 71),(R Z4968 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1509 62),Z6028,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2449 u109 109),Z7839,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3722⟩,⟨⟨Z625,(R (R Z5231 u93 93) u117 117),Z625,Z625⟩,⟨(R u99 Z1793 99),(R Z6548 u28 28),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u120 (R u116 Z2704 116) 120),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5522 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R Z6896 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57),(R Z4608 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4850 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1184,(R Z5739 u117 117),Z1184,Z1184⟩,⟨(R Z2290 u76 76),(R Z7568 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3447⟩,⟨⟨(R u71 Z363 71),Z5007,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,Z6148,Z1606,Z1606⟩,Z2499,Z3775⟩,⟨⟨Z683,(R Z5269 u109 109),Z683,Z683⟩,⟨(R u99 Z1846 99),Z6719,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u62 Z2780 62),Z4071⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5544 u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2083,(R Z6972 u28 28),Z2083,Z2083⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4871 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5790 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),(R Z7633 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3522⟩,⟨⟨(R u65 Z427 65),(R Z5062 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1694 65),Z6248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2581 u52 52),Z3830⟩,⟨⟨(R u7 Z716 7),(R Z5426 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,Z6814,Z1893,Z1893⟩,(R u63 Z2842 63),Z4319⟩,⟨⟨Z976,(R Z5575 u93 93),Z976,Z976⟩,⟨Z2167,Z7078,Z2167,Z2167⟩,(R u63 (R u31 Z3229 31) 63),(R (R Z4769 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4774 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R Z5600 u109 109),Z1046,Z1046⟩,⟨Z2180,(R Z7129 u28 28),Z2180,Z2180⟩,(R u126 Z3302 126)⟩,⟨⟨Z267,(R (R (R Z4878 u12 12) u76 76) u109 109),Z267,Z267⟩,⟨Z1341,(R Z5818 u109 109),Z1341,Z1341⟩,⟨(R u62 Z2358 62),(R Z7691 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3534⟩,⟨⟨Z440,(R (R Z5104 u84 84) u93 93),Z440,Z440⟩,⟨(R u65 Z1703 65),Z6284,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2589 116),Z3858⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5436,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1919 u109 109),Z6831,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1103 82),(R Z5639 u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u99 Z2230 99),Z7295,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3359⟩,⟨⟨(R u7 Z309 7),Z4924,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1393 u95 95),Z5968,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 Z2404 63),(R Z7756 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3675⟩,⟨⟨Z535,Z5211,Z535,Z535⟩,⟨Z1751,Z6452,Z1751,Z1751⟩,(R u99 Z2651 99),Z3881⟩,⟨⟨Z794,Z5488,Z794,Z794⟩,⟨(R Z1972 u104 104),Z6878,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2959 121),Z4485⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5713 u117 117),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2264 u12 12),Z7384,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3417⟩,⟨⟨(R u7 Z336 7),(R Z4974 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 Z1554 31),Z6052,(R u31 Z1554 31),(R u31 Z1554 31)⟩,Z2459,Z3737⟩,⟨⟨Z652,(R Z5243 u117 117),Z652,Z652⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z6656 u104 104),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2729,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5528 u93 93) u117 117),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6922 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z3046 121),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z4855 u12 12) u76 76) u117 117),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1206 u56 56),Z5754,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2297,(R (R Z7592 u28 28) u104 104),Z2297,Z2297⟩,Z3471⟩,⟨⟨Z387,Z5024,Z387,Z387⟩,⟨Z1650,Z6176,Z1650,Z1650⟩,(R Z2505 u104 104),Z3784⟩,⟨⟨Z696,(R Z5286 u109 109),Z696,Z696⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z6738 u28 28),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z926,(R (R Z5559 u93 93) u109 109),Z926,Z926⟩,⟨(R u121 Z2117 121),(R Z6995 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3191 62),(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4778 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5606,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2187 u122 122),Z7176,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3306 126)⟩,⟨⟨Z271,(R (R (R Z4885 u12 12) u76 76) u117 117),Z271,Z271⟩,⟨(R u31 Z1359 31),(R (R Z5828 u109 109) u117 117),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u62 Z2365 62),Z7706,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3610⟩,⟨⟨(R u90 Z476 90),(R (R Z5113 u84 84) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1724,Z6308,Z1724,Z1724⟩,(R u116 (R u82 Z2599 82) 116),Z3862⟩,⟨⟨(R u71 Z742 71),Z5452,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1924,(R Z6842 u28 28),Z1924,Z1924⟩,(R u120 (R Z2928 u104 104) 120),(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u82 Z1114 82),Z5663,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2238,Z7332,Z2238,Z2238⟩,Z3376⟩,⟨⟨(R u71 Z320 71),Z4931,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5988,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 Z2413 63),(R (R Z7762 u28 28) u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3692⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5222 u93 93),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1756,(R Z6476 u104 104),Z1756,Z1756⟩,(R u99 Z2659 99),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z804,(R Z5512 u93 93),Z804,Z804⟩,⟨(R Z1976 u104 104),Z6886,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R u121 Z2964 121) u122 122),Z4531⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4840 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R Z5726 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2273,(R Z7445 u28 28),Z2273,Z2273⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R Z4983 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z6084 u104 104),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,(R Z2475 u64 64),Z3756⟩,⟨⟨Z657,Z5251,Z657,Z657⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6680 u104 104),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R Z2740 u61 61),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5535 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2041,Z6931,Z2041,Z2041⟩,(R u121 Z3059 121),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4861 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 Z1228 120),(R (R Z5764 u109 109) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2308,Z7606,Z2308,Z2308⟩,Z3501⟩,⟨⟨(R u1 Z404 1),(R Z5031 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z6196 u28 28),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,(R u57 Z2518 57),Z3803⟩,⟨⟨(R Z703 u94 94),(R Z5299 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 Z1864 116),Z6767,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u126 Z2816 126),(R Z4167 u84 84)⟩,⟨⟨Z942,(R (R Z5564 u93 93) u109 109),Z942,Z942⟩,⟨(R Z2131 u109 109),(R Z7022 u104 104),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3195 126),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4800 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1078,Z5615,Z1078,Z1078⟩,⟨(R Z2210 u35 35),(R Z7251 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3326⟩,⟨⟨Z293,(R (R Z4892 u12 12) u76 76),Z293,Z293⟩,⟨Z1375,Z5910,Z1375,Z1375⟩,⟨(R u126 Z2388 126),Z7719,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨(R u90 Z486 90),(R Z5132 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1735,Z6348,Z1735,Z1735⟩,(R Z2635 u52 52),Z3868⟩,⟨⟨Z758,Z5462,Z758,Z758⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,(R u57 Z2940 57),Z4435⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z5673,Z1129,Z1129⟩,⟨Z2245,(R Z7338 u104 104),Z2245,Z2245⟩,Z3384⟩,⟨⟨(R u71 Z325 71),Z4955,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u31 Z1458 31),(R Z6012 u104 104),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2432,(R Z7808 u104 104),Z2432,Z2432⟩,Z3712⟩,⟨⟨Z620,(R (R Z5227 u93 93) u109 109),Z620,Z620⟩,⟨Z1761,(R Z6516 u104 104),Z1761,Z1761⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z3991 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5516 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1987 7),(R Z6891 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5734 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,(R Z7479 u104 104),Z2280,Z2280⟩,Z3443⟩,⟨⟨(R u7 Z344 7),Z4995,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z6108,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,Z2487,Z3760⟩,⟨⟨Z679,Z5261,Z679,Z679⟩,⟨Z1833,Z6708,Z1833,Z1833⟩,(R Z2745 u61 61),(R Z4052 u84 84)⟩,⟨⟨(R u82 Z897 82),(R Z5540 u93 93),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z2054 u56 56),Z6959,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5772,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2318 u61 61),Z7619,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3512⟩,⟨⟨(R u65 Z421 65),(R Z5038 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),Z6232,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2548 121),Z3809⟩,⟨⟨(R u7 Z710 7),(R Z5421 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,(R Z6808 u28 28),Z1879,Z1879⟩,Z2837,(R Z4313 u93 93)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5570 u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2159,Z7062,Z2159,Z2159⟩,(R u126 Z3202 126),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4806 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u18 18),(R (R Z5628 u109 109) u117 117),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2222,(R Z7278 u104 104),Z2222,Z2222⟩,Z3352⟩,⟨⟨Z297,(R (R Z4907 u84 84) u93 93),Z297,Z297⟩,⟨(R Z1389 u95 95),Z5950,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2394 126),(R (R Z7743 u28 28) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3641⟩,⟨⟨(R Z515 u12 12),(R (R Z5144 u84 84) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1744,Z6428,Z1744,Z1744⟩,(R u116 (R u99 Z2645 99) 116),Z3876⟩,⟨⟨Z782,(R Z5481 u109 109),Z782,Z782⟩,⟨Z1957,(R Z6869 u104 104),Z1957,Z1957⟩,(R u121 Z2955 121),Z4469⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4828 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),Z5691,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,(R Z7356 u28 28),Z2253,Z2253⟩,Z3390⟩,⟨⟨(R u71 Z332 71),(R Z4969 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1510 62),Z6032,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7845 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3725⟩,⟨⟨(R Z646 u93 93),Z5236,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 Z1796 99),(R Z6560 u28 28),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z3997 u12 12) u76 76)⟩,⟨⟨(R u1 Z828 1),(R Z5523 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6897,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4851 u12 12) u76 76) u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1187,Z5741,Z1187,Z1187⟩,⟨(R Z2291 u76 76),Z7572,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3451⟩,⟨⟨(R u71 Z365 71),Z5012,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u31 Z1609 31),(R Z6152 u104 104),(R u31 Z1609 31),(R u31 Z1609 31)⟩,(R Z2501 u104 104),Z3776⟩,⟨⟨Z687,Z5270,Z687,Z687⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6723,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u62 Z2781 62),Z4080⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5545 u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u57 Z2086 57),Z6974,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z3106 116),(R (R (R Z4743 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5791 u109 109),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2348,(R (R Z7647 u28 28) u104 104),Z2348,Z2348⟩,Z3524⟩,⟨⟨(R u65 Z428 65),(R (R Z5088 u84 84) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1695 65),Z6252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2582 u18 18) u52 52),Z3833⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5427 u93 93) u117 117),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1894,(R Z6819 u28 28),Z1894,Z1894⟩,(R Z2848 u56 56),Z4344⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5588,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2169,(R Z7097 u28 28),Z2169,Z2169⟩,(R u63 (R u31 Z3230 31) 63),(R (R (R Z4770 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4775 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1047,Z5601,Z1047,Z1047⟩,⟨(R Z2183 u122 122),(R (R Z7132 u28 28) u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3303 126)⟩,⟨⟨Z268,(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),Z268,Z268⟩,⟨(R u31 Z1352 31),(R (R Z5819 u109 109) u117 117),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u62 Z2360 62),(R (R Z7692 u28 28) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3545⟩,⟨⟨(R Z462 u12 12),(R (R Z5105 u84 84) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1704 65),Z6292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R u82 Z2590 82) 116),Z3859⟩,⟨⟨(R u71 Z733 71),Z5438,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1920 u117 117),(R Z6834 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5653,Z1105,Z1105⟩,⟨(R u99 Z2232 99),Z7303,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3372⟩,⟨⟨(R u7 Z315 7),Z4926,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1421 90),Z5972,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2407 63),(R Z7758 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3689⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5212,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1752,(R Z6456 u28 28),Z1752,Z1752⟩,(R u99 Z2655 99),Z3882⟩,⟨⟨Z798,Z5492,Z798,Z798⟩,⟨(R Z1973 u104 104),Z6880,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2960 121),(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4836 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1148 7),Z5715,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2269,(R Z7413 u28 28),Z2269,Z2269⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R (R Z4975 u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 Z1555 31),Z6056,(R u31 Z1555 31),(R u31 Z1555 31)⟩,Z2461,Z3738⟩,⟨⟨Z653,Z5247,Z653,Z653⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6660,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2732,(R (R Z4013 u12 12) u76 76)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5530 u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u71 Z2023 71),Z6926,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3047 121),(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4857 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1207 u56 56),Z5759,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2299,(R Z7593 u28 28),Z2299,Z2299⟩,Z3472⟩,⟨⟨(R u1 Z389 1),(R Z5025 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1651,Z6184,Z1651,Z1651⟩,(R Z2506 u104 104),Z3786⟩,⟨⟨(R Z699 u94 94),(R (R Z5288 u109 109) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u116 Z1858 116),Z6744,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u126 (R u120 Z2812 120) 126),(R Z4147 u84 84)⟩,⟨⟨Z938,(R (R Z5560 u93 93) u109 109),Z938,Z938⟩,⟨(R u121 Z2119 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3192 62),(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4779 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5609 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2188 u122 122),(R Z7178 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3318⟩,⟨⟨Z289,(R (R Z4887 u12 12) u76 76),Z289,Z289⟩,⟨(R u31 Z1360 31),(R Z5858 u117 117),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u62 Z2367 62),(R Z7707 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3611⟩,⟨⟨(R u90 Z483 90),(R Z5125 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1726,Z6328,Z1726,Z1726⟩,(R u116 (R u82 Z2602 82) 116),Z3863⟩,⟨⟨(R u71 Z746 71),Z5454,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,(R (R Z6843 u28 28) u104 104),Z1925,Z1925⟩,(R u57 Z2935 57),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4819 u12 12) u76 76) u93 93),Z35,Z35⟩,⟨Z1118,Z5665,Z1118,Z1118⟩,⟨Z2242,(R Z7333 u28 28),Z2242,Z2242⟩,Z3378⟩,⟨⟨(R u71 Z321 71),Z4932,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 Z1449 31),(R Z5992 u28 28),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u63 Z2415 63),(R Z7763 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3696⟩,⟨⟨Z599,(R Z5223 u93 93),Z599,Z599⟩,⟨Z1757,Z6484,Z1757,Z1757⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z3981 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R Z5513 u93 93) u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1977,Z6888,Z1977,Z1977⟩,(R u62 (R u57 Z2966 57) 62),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1165 71),(R Z5727 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2274,(R (R Z7448 u28 28) u104 104),Z2274,Z2274⟩,Z3428⟩,⟨⟨(R u7 Z341 7),Z4984,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u31 Z1564 31),Z6092,(R u31 Z1564 31),(R u31 Z1564 31)⟩,(R Z2477 u64 64),Z3757⟩,⟨⟨Z663,(R Z5254 u117 117),Z663,Z663⟩,⟨Z1818,(R Z6688 u104 104),Z1818,Z1818⟩,(R Z2741 u61 61),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5536 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2045,Z6934,Z2045,Z2045⟩,(R u121 Z3060 121),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4862 u12 12) u76 76),Z194,Z194⟩,⟨(R Z1229 u84 84),(R Z5766 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R Z7607 u104 104),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u1 Z405 1),(R (R Z5032 u109 109) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1656 u94 94) u95 95),Z6212,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,(R u121 Z2535 121),Z3805⟩,⟨⟨(R Z704 u94 94),Z5301,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1871,Z6773,Z1871,Z1871⟩,(R u126 Z2818 126),(R (R Z4175 u84 84) u117 117)⟩,⟨⟨Z943,(R Z5566 u93 93),Z943,Z943⟩,⟨Z2136,Z7024,Z2136,Z2136⟩,(R u126 Z3197 126),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4801 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R Z5617 u109 109),Z1079,Z1079⟩,⟨(R Z2213 u35 35),(R Z7253 u28 28),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3328⟩,⟨⟨Z294,(R (R Z4896 u12 12) u76 76),Z294,Z294⟩,⟨Z1376,Z5922,Z1376,Z1376⟩,⟨(R u126 Z2390 126),(R Z7723 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3633⟩,⟨⟨(R Z488 u76 76),(R Z5138 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1739,Z6404,Z1739,Z1739⟩,(R u116 Z2640 116),Z3873⟩,⟨⟨Z774,Z5467,Z774,Z774⟩,⟨Z1942,(R Z6858 u104 104),Z1942,Z1942⟩,(R u57 Z2945 57),(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5678,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,Z7339,Z2247,Z2247⟩,Z3385⟩,⟨⟨(R u71 Z326 71),(R Z4958 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 Z1461 31),Z6016,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2434,Z7812,Z2434,Z2434⟩,Z3713⟩,⟨⟨Z621,(R Z5229 u93 93),Z621,Z621⟩,⟨Z1762,Z6524,Z1762,Z1762⟩,(R u116 Z2700 116),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R (R Z5517 u93 93) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1992 7),Z6893,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57),Z4597⟩⟩,⟨⟨⟨Z141,(R (R Z4847 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1177 u95 95),Z5736,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2285,(R Z7480 u104 104),Z2285,Z2285⟩,Z3445⟩,⟨⟨(R u71 Z361 71),Z5003,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z6112,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,Z2490,Z3762⟩,⟨⟨Z680,Z5262,Z680,Z680⟩,⟨Z1836,Z6713,Z1836,Z1836⟩,Z2772,Z4064⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5542 u93 93),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z2055 u56 56),(R Z6961 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4869 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5775 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2319 u61 61),(R Z7623 u104 104),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3519⟩,⟨⟨(R u65 Z422 65),Z5045,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6236,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R Z2556 u117 117),Z3823⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5423 u93 93) u109 109),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1885,Z6810,Z1885,Z1885⟩,(R u63 Z2839 63),(R Z4315 u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5572 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2162,Z7064,Z2162,Z2162⟩,(R u126 Z3207 126),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,(R Z5630 u109 109),Z1100,Z1100⟩,⟨(R u99 Z2223 99),Z7280,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3353⟩,⟨⟨Z298,(R (R Z4913 u84 84) u109 109),Z298,Z298⟩,⟨(R Z1390 u95 95),Z5956,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2396 u109 109),(R Z7744 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3658⟩,⟨⟨(R Z517 u12 12),(R Z5146 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1746,(R Z6432 u104 104),Z1746,Z1746⟩,(R u116 Z2646 116),Z3877⟩,⟨⟨(R Z783 u12 12),(R Z5482 u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1960,Z6870,Z1960,Z1960⟩,(R u121 Z2956 121),Z4471⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z5709 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,(R Z7358 u28 28),Z2254,Z2254⟩,Z3412⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4971 u93 93) u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u62 Z1515 62),Z6036,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2451 u109 109) u127 127),Z3729⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5239 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u99 Z1799 99),(R Z6568 u28 28),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R u1 Z830 1),(R (R Z5524 u93 93) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2018 71),Z6898,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4627 u109 109)⟩⟩,⟨⟨⟨Z164,(R (R Z4852 u12 12) u76 76),Z164,Z164⟩,⟨Z1193,(R Z5743 u117 117),Z1193,Z1193⟩,⟨(R Z2292 u76 76),(R Z7578 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3458⟩,⟨⟨(R u71 Z366 71),(R Z5021 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 Z1614 31),Z6160,(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R Z2502 u104 104),Z3778⟩,⟨⟨Z689,(R Z5273 u117 117),Z689,Z689⟩,⟨(R u99 Z1848 99),Z6725,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u62 Z2789 62),(R Z4092 u109 109)⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5546 u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u57 Z2089 57),Z6978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3116,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4874 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5797,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u62 Z2351 62),(R Z7648 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3528⟩,⟨⟨(R u65 Z430 65),(R Z5089 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6256 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R Z2583 u18 18) u52 52),Z3835⟩,⟨⟨(R u7 Z720 7),Z5432,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1895,Z6821,Z1895,Z1895⟩,(R u120 Z2857 120),Z4347⟩,⟨⟨Z1023,(R Z5590 u109 109),Z1023,Z1023⟩,⟨Z2171,Z7103,Z2171,Z2171⟩,(R u63 (R u31 Z3231 31) 63),(R (R Z4771 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24934 ok24934)
