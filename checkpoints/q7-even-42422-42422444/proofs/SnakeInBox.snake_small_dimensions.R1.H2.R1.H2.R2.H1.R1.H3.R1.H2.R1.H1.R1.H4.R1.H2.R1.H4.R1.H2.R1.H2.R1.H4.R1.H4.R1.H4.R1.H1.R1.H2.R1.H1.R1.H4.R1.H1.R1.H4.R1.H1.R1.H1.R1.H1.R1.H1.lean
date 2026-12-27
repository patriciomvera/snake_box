import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s38296 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981868290979348504) (lf 90117) (lf 90117)) (node (lf 123705863938201) (lf 8855274919476792344620) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829979639883) (lf 118760007442494) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 1071975469710950438) (lf 7449960527) (lf 7449960527))) (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (node (lf 15637749897) (lf 8486421107193269551156) (lf 15637749897) (lf 15637749897)) (node (lf 123709085573325) (lf 6272559594774731063308) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 999917878491463760) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 7527091320773662916632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390276241) (lf 116560715481146) (lf 97318390276241) (lf 97318390276241)) (node (lf 1826911) (lf 7010483405318030360596) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 120407060603027) (lf 85769960734748) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058061467672) (lf 112158239801420) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 128108608643271) (lf 7674728322658879438870) (lf 128108608643271) (lf 128108608643271)) (lf 3473761))) (node (node (node (lf 89070240874630) (lf 1053934681110429736) (lf 89070240874630) (lf 89070240874630)) (node (lf 12013854883) (lf 8633995055385167888428) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 7674521149379438624776) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 1071984266072408106) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 1080976068271767563) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 98964100268084) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839151123) (lf 972859992279531532) (lf 5839151123) (lf 5839151123)) (lf 3318163)) (node (node (lf 1237015) (lf 8412634115505134338072) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 13690912844) (lf 12550840499) (lf 12550840499)) (node (lf 1008928926708908190) (lf 7305793440084505690132) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277113)) (node (node (lf 10478020867438799962132) (lf 8633913988392851816488) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094124061) (lf 1008922871206690900) (lf 4094124061) (lf 4094124061)) (node (lf 8781695141208057757862) (lf 972881983451938842) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506539))) (node (node (node (lf 79790579942186610048679940) (lf 954862086109429812) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125356406538402) (lf 8412724198492798189612) (lf 125356406538402) (lf 125356406538402)) (node (lf 1695823) (lf 972868788104249352) (lf 1695823) (lf 1695823)) (node (lf 132506789224625) (lf 7305793463174249873470) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940489) (lf 123153356161035) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 8855491096656953032756) (lf 96768634470540) (lf 96768634470540)) (node (lf 118761551708308) (lf 7231916387398939181068) (lf 118761551708308) (lf 118761551708308)) (lf 3244303)) (node (node (lf 1677910037) (lf 756690507358601244) (lf 1677910037) (lf 1677910037)) (node (lf 3691405335) (lf 14630469718) (lf 3691405335) (lf 3691405335)) (node (lf 123709622460577) (lf 7010483406417541988374) (lf 123709622460577) (lf 123709622460577)) (lf 3457353)) (node (node (lf 4228128799) (lf 981877083784003624) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 1053965465221333078) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13355938164705535475786) (lf 7674701306558673305632) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 981886982677020730) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486285992611741450374) (lf 7822257255745224917044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972619) (lf 8191237149027105013768) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 8191291225207982391364) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 8855139800492854706200) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 7822338321638029361206) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 8781587004781436207116) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 119307817394313) (lf 8633913981795782049820) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 131956428636256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876069) (lf 7010555464011580047382) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 14966579351) (lf 8412526040109193527340) (lf 14966579351) (lf 14966579351)) (node (lf 5839052867) (lf 1035953266674679908) (lf 5839052867) (lf 5839052867)) (node (lf 7315742797) (lf 7010555472807673069606) (lf 7315742797) (lf 7315742797)) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 810733703893778460) (lf 286731) (lf 286731)) (node (lf 8264866511433774596240) (lf 11543429164) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 99740291233317385788735498) (lf 1071971068376105040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 7305703380186586021930) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 15436177510) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 954862082821095476) (lf 58827026571307) (lf 58827026571307)) (node (lf 132505178579089) (lf 7305577262904345001996) (lf 132505178579089) (lf 132505178579089)) (node (lf 892989) (lf 1071984268622544976) (lf 892989) (lf 892989))) (node (node (lf 99516339626131) (lf 837753101628162072) (lf 99516339626131) (lf 99516339626131)) (node (lf 797232803100295312) (lf 125356808634426) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510338135) (lf 972865490374623252) (lf 6510338135) (lf 6510338135)) (lf 3178801)) (node (node (lf 120409073868947) (lf 94569274638376) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834534455804051482) (lf 8412724216084984234060) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 131407277777063) (lf 972886381230080022) (lf 131407277777063) (lf 131407277777063)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 11543085063) (lf 4630618117) (lf 4630618117)) (node (lf 11611218083) (lf 8486457131592242069548) (lf 11611218083) (lf 11611218083)) (node (lf 12249124497688531386380) (lf 972862191034384392) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856716849) (lf 7674728336952530599984) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 116557293224020) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913990596238000266) (lf 8634058110177997701172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119860996235410) (lf 7010456379322219577356) (lf 119860996235410) (lf 119860996235410)) (lf 3383707)) (node (node (lf 84023517546408279781031942) (lf 954846691940007960) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 53332689952801) (lf 972886381095862292) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 88521223397525) (lf 119858042454056) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 132506789404901) (lf 972886381498515482) (lf 132506789404901) (lf 132506789404901)) (lf 3342703))) (node (node (node (lf 92368641532038) (lf 1080962875676033076) (lf 92368641532038) (lf 92368641532038)) (node (lf 56628540153895) (lf 8634103141776224976940) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 972886383914434622) (lf 958547) (lf 958547))) (node (node (lf 10805715081) (lf 1053968765970890854) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 8633913996089433210934) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672326) (lf 1044931879968833548) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227925)) (node (node (lf 2214797333) (lf 8043555121041219354652) (lf 2214797333) (lf 2214797333)) (node (lf 7986405415) (lf 15704342614) (lf 7986405415) (lf 7986405415)) (node (lf 1859683) (lf 972865490508840982) (lf 1859683) (lf 1859683)) (lf 3293515)) (node (node (lf 6375596059) (lf 8486484150990983086120) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 131949449314390) (lf 1613893) (lf 1613893)) (node (lf 13355938164155175485482) (lf 8191237162221244547104) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506553))) (node (node (node (lf 81000834017453136398098442) (lf 13690830855) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1384489) (lf 12080300084) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 1044943974328483848) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 972891882009526342) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 8633832914803465977880) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 8043735279319965663286) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275482) (lf 1071984264059142156) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211553)) (node (node (lf 972861642219094152) (lf 10469687324) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3691421721) (lf 131956697071716) (lf 3691421721) (lf 3691421721)) (node (lf 1603345245797105732) (lf 972874286601994262) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3490135)) (node (node (lf 53328528793629) (lf 100067101294636) (lf 53328528793629) (lf 53328528793629)) (node (lf 126457663250566) (lf 1053968764695822438) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584194605) (lf 972881984257245222) (lf 7584194605) (lf 7584194605)) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 1008892087498440732) (lf 548899) (lf 548899)) (node (lf 1008894837687255184) (lf 126455380754476) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129207314800843) (lf 5903624711100845686792) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192058063) (lf 972885283060613162) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 983047) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 8486457135990288580660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118928) (lf 8191020978444014092300) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 210014640652350) (lf 1071984269562069086) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108525703317) (lf 119856968712216) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026295952) (lf 12483231802) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6376087631) (lf 972870987932844052) (lf 6376087631) (lf 6376087631)) (lf 3309873)) (node (node (lf 8043618171440365453450) (lf 98967321215016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 8634103159368411021388) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526599) (lf 8781587010278994346006) (lf 131407143526599) (lf 131407143526599)) (lf 3359079))) (node (node (node (lf 581639) (lf 1053936880133685292) (lf 581639) (lf 581639)) (node (lf 15369347235) (lf 981879282807259180) (lf 15369347235) (lf 15369347235)) (node (lf 114912724082829) (lf 7674566185375712411656) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194345) (lf 8781541988576371720240) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288473613) (lf 1035947770391609434) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 8486511179185817124916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531287650685304852) (lf 7305631306099873546252) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3293449)) (node (node (lf 100615985488019) (lf 8265123213309972791320) (lf 100615985488019) (lf 100615985488019)) (node (lf 6863008549520194945170) (lf 14227783764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 193520556703776) (lf 8781587009179482718228) (lf 193520556703776) (lf 193520556703776)) (lf 3350935)) (node (node (lf 720662262378037388) (lf 128654135607336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732412989545260630046) (lf 8855464092651374805076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131957033582820) (lf 6494019613846566944800) (lf 131957033582820) (lf 131957033582820)) (lf 3457393))) (node (node (node (lf 352267) (lf 12214255623) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 8855491092258906521644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 1044931879700398088) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 999917877283504190) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 1080992562758418538) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 12214517814) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038389123694614) (lf 972885281047347212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293463)) (node (node (lf 84122774184073) (lf 774704905868115996) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 125358956118106) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181459523) (lf 6494001593950499291158) (lf 7181459523) (lf 7181459523)) (lf 3457357)) (node (node (lf 10805829787) (lf 8634112146776456478760) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1026940569861783642) (lf 55531042086981) (lf 55531042086981)) (node (lf 129207851638955) (lf 8191246169420499304480) (lf 129207851638955) (lf 129207851638955)) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 14228185172) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670217) (lf 126455917625396) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192783) (lf 999917873659625480) (lf 62128917192783) (lf 62128917192783)) (node (lf 991351) (lf 127557845958726) (lf 991351) (lf 991351))) (node (node (lf 14161240211) (lf 8043555118842196099096) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 954863184614424630) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245066907) (lf 7305586274501646270484) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623129) (lf 131957099724906) (lf 8120623129) (lf 8120623129)) (node (lf 127558718603460) (lf 7305766419586253045782) (lf 127558718603460) (lf 127558718603460)) (lf 3473755)) (node (node (lf 87046200935750735069642768) (lf 8264961094718503436332) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294601) (lf 720652914045222924) (lf 4765294601) (lf 4765294601)) (node (lf 110016382146554406048989228) (lf 972885282792177702) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 810731504870522904)))) (node (node (node (node (lf 1335431) (lf 11274616843) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 7822338316140471222316) (lf 1400995) (lf 1400995)) (node (lf 1053962173263995018) (lf 6493929528659879837704) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1080995317913796814) (lf 8781587021274110623786) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433739) (lf 1026932874555457612) (lf 1433739) (lf 1433739)) (node (lf 129204227498147) (lf 1008905279020646452) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 7231799293808627335180) (lf 1728595) (lf 1728595)) (lf 1966304)) (node (node (lf 954848893111279762) (lf 128653061865496) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3959857203) (lf 8855464078357723643962) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195679) (lf 7674638249566820237332) (lf 123710025195679) (lf 123710025195679)) (lf 3424565)) (node (node (lf 18143888236557) (lf 7527091329569755938856) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 8855491109851092566092) (lf 102816283967642) (lf 102816283967642)) (node (lf 135805726941351) (lf 7010483408616565243930) (lf 135805726941351) (lf 135805726941351)) (lf 3359083))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (node (lf 15369412777) (lf 8412697176895033917484) (lf 15369412777) (lf 15369412777)) (node (lf 936861435992506508) (lf 7010510420318724866056) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194289) (lf 999917876343980080) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957257) (lf 1035951068926492768) (lf 5435957257) (lf 5435957257)) (node (lf 11068532865974057410572) (lf 1026919679140855860) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119311307530389) (lf 6494019602851450667020) (lf 119311307530389) (lf 119311307530389)) (lf 3260685)) (node (node (lf 819742003801809030) (lf 1026904285978066968) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11363716799950764785684) (lf 126458065109076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101321425) (lf 8781650059574266019860) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 87971467526284) (lf 8412634124301227360296) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015844192430) (lf 1053958869091172436) (lf 105015844192430) (lf 105015844192430)) (node (lf 1925227) (lf 972874287273082912) (lf 1925227) (lf 1925227)) (lf 3424627))) (node (node (node (lf 1400971) (lf 100064887242806) (lf 1400971) (lf 1400971)) (node (lf 100617059360931) (lf 7527091336166825705524) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448519) (lf 972881982243979272) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 972886384317087812) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 6715317487938654404632) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (node (lf 123159866671256) (lf 8781541968785162420236) (lf 123159866671256) (lf 123159866671256)) (lf 3293467)) (node (node (lf 119307280507017) (lf 100066027552796) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968320663) (lf 14630715482) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789603) (lf 6494019608349008805910) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 10671579287) (lf 98967589650476) (lf 10671579287) (lf 10671579287)) (node (lf 15302557893) (lf 1035951067651424352) (lf 15302557893) (lf 15302557893)) (node (lf 129207784521898) (lf 8781587015776552484896) (lf 129207784521898) (lf 129207784521898)) (lf 3506557))) (node (node (node (lf 7527046286980976582794) (lf 14630838362) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128104984289447) (lf 7822338320538517733428) (lf 128104984289447) (lf 128104984289447)) (node (lf 7584096337) (lf 5534689831825006821388) (lf 7584096337) (lf 7584096337)) (node (lf 974951) (lf 1071984267951456326) (lf 974951) (lf 974951))) (node (node (lf 29139004497941) (lf 810731501582188568) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795094032) (lf 1008906380142968886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122060489244826) (lf 8781325800401094754324) (lf 122060489244826) (lf 122060489244826)) (lf 3309863)) (node (node (lf 87421711769747) (lf 918820093944234012) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120508441) (lf 8855392030659290234956) (lf 8120508441) (lf 8120508441)) (node (lf 13208400242012121219110) (lf 1044939577221431318) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342687)) (node (node (lf 88521357631641) (lf 819749698234925100) (lf 88521357631641) (lf 88521357631641)) (node (lf 180324605132808) (lf 936836691275677728) (lf 180324605132808) (lf 180324605132808)) (node (lf 7584211047) (lf 972891879862042662) (lf 7584211047) (lf 7584211047)) (lf 10201686040))))) (node (node (node (node (node (lf 155653) (lf 1008889888743620632) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 837764096744439852) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 936857581996605510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960495) (lf 1044957170481479718) (lf 7449960495) (lf 7449960495))) (node (node (lf 253963) (lf 15301640203) (lf 253963) (lf 253963)) (node (lf 128104984289417) (lf 8633995059783214399540) (lf 128104984289417) (lf 128104984289417)) (node (lf 132505178595533) (lf 6493920523659648335884) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 127557846040656) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 8412535036313332006936) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 12482953274) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332690034775) (lf 7231844334202947633172) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)) (node (node (lf 120409073885339) (lf 8855464061865049227292) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 8634058123372137234508) (lf 1531963) (lf 1531963)) (node (lf 128108608643239) (lf 972885281718435862) (lf 128108608643239) (lf 128108608643239)) (lf 3490145))) (node (node (node (lf 872488965) (lf 1080956277062172683) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8855355984270085161004) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 972859992011096072) (lf 42336231399437) (lf 42336231399437)) (node (lf 1076488969238724782) (lf 972881984928333872) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 1080976070084001868) (lf 1433759) (lf 1433759)) (node (lf 6862972516324592599178) (lf 8265123228703135580212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 1044917586317459468) (lf 14698586323) (lf 14698586323)) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 8855355973274968883224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 119860458373196) (lf 12148170915) (lf 12148170915)) (node (lf 123160269275294) (lf 8191237155624174780436) (lf 123160269275294) (lf 123160269275294)) (lf 3359035)) (node (node (lf 10478020867438799962124) (lf 112161460944936) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074925) (lf 116556286312532) (lf 4094074925) (lf 4094074925)) (node (lf 9076843046387410583718) (lf 8191210137324945391642) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 981883683873701940) (lf 92919001391241) (lf 92919001391241)) (node (lf 125356406571170) (lf 8486511174787770613804) (lf 125356406571170) (lf 125356406571170)) (node (lf 5436465227) (lf 1044926382142177288) (lf 5436465227) (lf 5436465227)) (node (lf 16174948529) (lf 7674728344649111994430) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805715085) (lf 123154631426144) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1053941276905127988) (lf 1433647) (lf 1433647)) (node (lf 117112082825364) (lf 7305703363693911605260) (lf 117112082825364) (lf 117112082825364)) (lf 3260687)) (node (node (lf 18143619768329) (lf 6715389547731715719196) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309031) (lf 15033172054) (lf 4228309031) (lf 4228309031)) (node (lf 15101272225) (lf 7231844335302459260950) (lf 15101272225) (lf 15101272225)) (lf 3490121)) (node (node (lf 6375612447) (lf 1026913080728797224) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 123153356161110) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164705535475754) (lf 972881983854592032) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3424633))) (node (node (node (lf 80999653353768227677749252) (lf 1008908580441292858) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322021408760414342) (lf 837768494790950964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714443) (lf 1044942874816839688) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 999917877686157380) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 702645112806801432) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 8265060179407863906358) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 999917873928060940) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 720660063086346376) (lf 837755300651417628) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 15033368672) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 59930162520133) (lf 7231916392896497319958) (lf 59930162520133) (lf 59930162520133)) (lf 3359063)) (node (node (lf 14966841503) (lf 8633886968994110799916) (lf 14966841503) (lf 14966841503)) (node (lf 6912925767) (lf 8855491123045232099428) (lf 6912925767) (lf 6912925767)) (node (lf 7315742765) (lf 972874287675736102) (lf 7315742765) (lf 7315742765)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 10470088732) (lf 548875) (lf 548875)) (node (lf 1008894837821505688) (lf 119858310889516) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 120410416455883) (lf 1071978764957499486) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090855) (lf 7674638261661448142890) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81605370723245044590002182) (lf 15704580202) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 8043735278220454035508) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 7453151215494289850380) (lf 132506252353681) (lf 132506252353681)) (node (lf 208914994790460) (lf 127558248759390) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117108525670547) (lf 112160387203096) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328744) (lf 126456320278586) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510338127) (lf 1044923084412551188) (lf 6510338127) (lf 6510338127)) (lf 3211569)) (node (node (lf 6862900449933387776138) (lf 7527046293573482151976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11584825526706189451290) (lf 8486511192379956658252) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 135805324288199) (lf 8781541974282720559126) (lf 135805324288199) (lf 135805324288199)) (lf 3424613))) (node (node (node (lf 73735) (lf 11543830572) (lf 73735) (lf 73735)) (node (lf 12148088995) (lf 8634031084182186917932) (lf 12148088995) (lf 12148088995)) (node (lf 12249124496039062568972) (lf 7010483398720960593928) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792662171728) (lf 972885283463266352) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187857) (lf 128652189450326) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 8855419039062914973748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 7674539165976971395084) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 87421443301523) (lf 981868287690981400) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388627) (lf 128656551526476) (lf 12282388627) (lf 12282388627)) (node (lf 193520556818512) (lf 8191246162823429537812) (lf 193520556818512) (lf 193520556818512)) (lf 3162431)) (node (node (lf 88521223397517) (lf 123156577386536) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341815) (lf 8486511196778003169364) (lf 4228341815) (lf 4228341815)) (node (lf 128108608659625) (lf 999917874867585050) (lf 128108608659625) (lf 128108608659625)) (lf 3375473))) (node (node (node (lf 92369178402950) (lf 1080962874132037643) (lf 92369178402950) (lf 92369178402950)) (node (lf 88858040197222780681601030) (lf 8855464070661142249516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 7305703361494888349704) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 8191246185913173721150) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 1080990363735162982) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 837769594302578742) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 972881982512414732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162391)) (node (node (lf 1677893641) (lf 8412490002516081475612) (lf 1677893641) (lf 1677893641)) (node (lf 34638307581975) (lf 16107044950) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 8191075027137100775446) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 4228112407) (lf 8634058103580927934504) (lf 4228112407) (lf 4228112407)) (node (lf 5704884293) (lf 8634085152666482901082) (lf 5704884293) (lf 5704884293)) (node (lf 131407411962059) (lf 8781532972581023940640) (lf 131407411962059) (lf 131407411962059)) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 13691314252) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670247) (lf 119858847760436) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297862) (lf 972891877848776712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958549) (lf 8191291226307494019142) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 8265096208204882935862) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224209946) (lf 5903633724897170210836) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244321)) (node (node (lf 972865490711134344) (lf 119857237147676) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120623157) (lf 15301804132) (lf 8120623157) (lf 8120623157)) (node (lf 1603345246266892356) (lf 1044931880639922198) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3359067)) (node (node (lf 53328528777241) (lf 7527091331768779194412) (lf 53328528777241) (lf 53328528777241)) (node (lf 15436669062) (lf 1080990362460094566) (lf 15436669062) (lf 15436669062)) (node (lf 7315693645) (lf 1044939578295173158) (lf 7315693645) (lf 7315693645)) (lf 702645113813434392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053928084040663068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 128654404042796) (lf 1335331) (lf 1335331)) (node (lf 981897982156300426) (lf 972858892499451912) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507192058031) (lf 7674737340853250474026) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 1106040) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 8634031088580233429044) (lf 102816082665643) (lf 102816082665643)) (node (lf 8855446076609906966672) (lf 1044916486805815308) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 210014640521278)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961228892078224) (lf 918836586618650682) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6376054815) (lf 7010555462912068419604) (lf 6376054815) (lf 6376054815)) (lf 3309875)) (node (node (lf 8043618172539877081226) (lf 7527082322370501181480) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 8855464088253328293964) (lf 104466155454634) (lf 104466155454634)) (node (lf 131407143526567) (lf 999917874599149590) (lf 131407143526567) (lf 131407143526567)) (lf 3408231))) (node (node (node (lf 1122439) (lf 1080958477897957420) (lf 1122439) (lf 1122439)) (node (lf 15369412771) (lf 1008900880974135340) (lf 15369412771) (lf 15369412771)) (node (lf 112713566560397) (lf 972865489569316872) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074449) (lf 972891880533131312) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957261) (lf 119855828107354) (lf 5435957261) (lf 5435957261)) (node (lf 59926672416811) (lf 1008905280631341108) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308434414017740820) (lf 7674566187574735667212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 981868289704280088) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (node (lf 123710025179345) (lf 999917874464931860) (lf 123710025179345) (lf 123710025179345)) (lf 3547567)) (node (node (lf 87971467575444) (lf 131952670539816) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911309487) (lf 1026937271326900308) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108541542568) (lf 7010555469509138186272) (lf 128108541542568) (lf 128108541542568)) (lf 3482023))) (node (node (node (lf 614411) (lf 12214919222) (lf 614411) (lf 614411)) (node (lf 100616656707747) (lf 1053936878858616876) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449731143) (lf 7231979435594699227144) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 127557845893182) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 128652189565034) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493337) (lf 8781532961585907662860) (lf 123709622493337) (lf 123709622493337)) (lf 3326231)) (node (node (lf 119307280507029) (lf 98966515908636) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 126458467762266) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181459491) (lf 7010510428015306260502) (lf 7181459491) (lf 7181459491)) (lf 3490125)) (node (node (lf 10805829783) (lf 8855473075661373751336) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 1035947769116541018) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857656139978) (lf 8781541979780278698016) (lf 130857656139978) (lf 130857656139978)) (lf 3416479))) (node (node (node (lf 774704907479523466) (lf 14228217940) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879653543) (lf 128654940913716) (lf 11879653543) (lf 11879653543)) (node (lf 6510223437) (lf 127557845450760) (lf 6510223437) (lf 6510223437)) (node (lf 8121147495) (lf 1071975471858434118) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 8264916047727113371672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 1035927976699150390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245001371) (lf 7674521155976508391444) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 50031738740763) (lf 128653330300956) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557105689) (lf 15704457322) (lf 3557105689) (lf 3557105689)) (node (lf 1892455) (lf 7674701301061115166742) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 10625756950164884652056) (lf 8412535047308448284716) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5436399625) (lf 792710508083281932) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 7674737338654227218470) (lf 1957999) (lf 1957999)) (lf 819738704393715736)))) (node (node (node (node (lf 1204363) (lf 11275427880) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 8043699245025388494892) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212746) (lf 7010438362724686807048) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1080995317913796782) (lf 999917875941326890) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695883) (lf 1035940073810214988) (lf 1695883) (lf 1695883)) (node (lf 129205167038635) (lf 1035926877187522612) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 7305586270103599759372) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 954862087250813074) (lf 131951596797976) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3959873587) (lf 1026922977675739194) (lf 3959873587) (lf 3959873587)) (node (lf 123160269373646) (lf 972874286467776532) (lf 123160269373646) (lf 123160269373646)) (lf 3522869)) (node (node (lf 15944730714125) (lf 8264961092519480180776) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 1053954471044661324) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407143297191) (lf 972868789312208922) (lf 131407143297191) (lf 131407143297191)) (lf 3391851))) (node (node (node (lf 1122313) (lf 12080021515) (lf 1122313) (lf 1122313)) (node (lf 15369412781) (lf 8634058105779951190060) (lf 15369412781) (lf 15369412781)) (node (lf 114362968260748) (lf 7231871349203642138632) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507191877809) (lf 127557845778480) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 1053965467167572064) (lf 3288604689) (lf 3288604689)) (node (lf 11879686315) (lf 8634112153373526245428) (lf 11879686315) (lf 11879686315)) (node (lf 117112149942421) (lf 7305676342096147333132) (lf 117112149942421) (lf 117112149942421)) (lf 3293453)) (node (node (lf 819742003734659206) (lf 1053925883742339096) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170901) (lf 128657088397396) (lf 12148170901) (lf 12148170901)) (node (lf 123710025113761) (lf 7010456384819777716246) (lf 123710025113761) (lf 123710025113761)) (lf 3293511)) (node (node (lf 1302559) (lf 8855355982071061905448) (lf 1302559) (lf 1302559)) (node (lf 105015844192414) (lf 1080980466855444564) (lf 105015844192414) (lf 105015844192414)) (node (lf 61030211084387) (lf 1044931881311010848) (lf 61030211084387) (lf 61030211084387)) (lf 3506547))) (node (node (node (lf 1663115) (lf 12483354682) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 819754093999734836) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 1044939576281907208) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 8191246189211708604484) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 85772107743256) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (node (lf 14564360344) (lf 7674755338759085572108) (lf 14564360344) (lf 14564360344)) (lf 3326235)) (node (node (lf 88520954912905) (lf 7527091322972686172188) (lf 88520954912905) (lf 88520954912905)) (node (lf 855784546461073558) (lf 125359358771296) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772475619) (lf 7305676347593705472022) (lf 15772475619) (lf 15772475619)) (lf 3424597)) (node (node (lf 12819095707) (lf 7527082324569524437036) (lf 12819095707) (lf 12819095707)) (node (lf 125358554316997) (lf 1053965466160939104) (lf 125358554316997) (lf 125358554316997)) (node (lf 1071985919098699946) (lf 999917875270238240) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539325))) (node (node (node (lf 918828892453707914) (lf 14630871130) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 128104447402121) (lf 918833285802065972) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223377) (lf 5682263784414951669772) (lf 6510223377) (lf 6510223377)) (node (lf 974935) (lf 8191291228506517274698) (lf 974935) (lf 974935))) (node (node (lf 46731190542357) (lf 8486313005409049673752) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 8634103147273783115830) (lf 97318524526761) (lf 97318524526761)) (node (lf 122060489179290) (lf 7010456383720266088468) (lf 122060489179290) (lf 122060489179290)) (lf 3326247)) (node (node (lf 102815008792731) (lf 954848890963263516) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405152774043533336) (lf 954875279242330188) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 13208400238163494748198) (lf 8781505945485701529622) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375457)) (node (node (lf 123705863954589) (lf 102266124582956) (lf 123705863954589) (lf 123705863954589)) (node (lf 180325276221448) (lf 936845487368699952) (lf 180325276221448) (lf 180325276221448)) (node (lf 7584211023) (lf 1044949473899970598) (lf 7584211023) (lf 7584211023)) (lf 954846692946640920))))) (node (node (node (node (node (lf 286725) (lf 1035911486239457304) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 112161729380396) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291179273090748661770) (lf 936859781019861066) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927759) (lf 7010555475006696325162) (lf 7449927759) (lf 7449927759))) (node (node (lf 385055) (lf 15301959780) (lf 385055) (lf 385055)) (node (lf 1044931881915957384) (lf 8855355988668131672116) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353741) (lf 7010429357724455305228) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577773750) (lf 1071975472529522768) (lf 16577773750) (lf 16577773750))) (node (node (lf 99516071190675) (lf 819738703118647320) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833297) (lf 119859250413626) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338139) (lf 7305631310497920057364) (lf 6510338139) (lf 6510338139)) (lf 3391789)) (node (node (lf 120407194820755) (lf 1026906485001322524) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 8855419052257054507084) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805726957799) (lf 8781532967083465801750) (lf 135805726957799) (lf 135805726957799)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 92368305848360) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 918828890037256236) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 8191029983444245594120) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 1044939578966261808) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 8412697181293080428596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 8781325796003048243212) (lf 14295916691) (lf 14295916691)) (lf 3482023)) (node (node (lf 84023517438318590189256710) (lf 918817894920978456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 122610177917086) (lf 8781532965983954173972) (lf 122610177917086) (lf 122610177917086)) (lf 3391803)) (node (node (lf 10478020865789331144716) (lf 116559507521576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 8265123246295321624660) (lf 4094074909) (lf 4094074909)) (node (lf 9076870068535266164902) (lf 1044939577489866778) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391))) (node (node (node (lf 756688309946753158) (lf 1008905281637974068) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 125356406571176) (lf 8634085127377715462188) (lf 125356406571176) (lf 125356406571176)) (node (lf 5436465223) (lf 972870987127537672) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367650955440) (lf 972885284402790462) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879456909) (lf 1080989264223535204) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1080962874669400116) (lf 3288719403) (lf 3288719403)) (node (lf 118761551593620) (lf 7674638245168773726220) (lf 118761551593620) (lf 118761551593620)) (lf 3293455)) (node (node (lf 2214797335) (lf 94568469331996) (lf 2214797335) (lf 2214797335)) (node (lf 4228309015) (lf 15301640278) (lf 4228309015) (lf 4228309015)) (node (lf 15101206689) (lf 7305631311597431685142) (lf 15101206689) (lf 15101206689)) (lf 3195211)) (node (node (lf 2080595991) (lf 1053934678895673384) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 126451891093590) (lf 5033730115) (lf 5033730115)) (node (lf 13355938164705535279146) (lf 1044939577892519968) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3449251))) (node (node (node (lf 81000833945388945089052676) (lf 1053944576715079738) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486322024707362447494) (lf 112162266251316) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14966972615) (lf 972886380290555912) (lf 14966972615) (lf 14966972615)) (node (lf 135255098540210) (lf 127557845942340) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013707411) (lf 6715371531134182948888) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 8633995060882726027318) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 127557845483532) (lf 50033349713947) (lf 50033349713947)) (lf 3522845)) (node (node (lf 7969714099905612644488) (lf 112160655638556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 126459138850916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13134604257418382426180) (lf 7305703369191469744150) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408215)) (node (node (lf 8191210140627843104918) (lf 8855247897879028072492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 1053967665184194660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194661) (lf 1044931881713664038) (lf 7584194661) (lf 7584194661)) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 286739) (lf 286739)) (node (lf 1008894837821505680) (lf 123156845821996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129206509478091) (lf 5460866824533992112136) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090831) (lf 1044939578563608618) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187979) (lf 15704612970) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 8265096207105371308084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670284) (lf 7674512144379207122956) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7449862207) (lf 1071978771601277022) (lf 7449862207) (lf 7449862207))) (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 128655343566906) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376087639) (lf 8781370836397368541204) (lf 6376087639) (lf 6376087639)) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 8855211866882985787432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 8634085144969901506636) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805324288167) (lf 7674755344256643710998) (lf 135805324288167) (lf 135805324288167)) (lf 3457381))) (node (node (node (lf 188423) (lf 11543863340) (lf 188423) (lf 188423)) (node (lf 15369314467) (lf 8855392013067104190508) (lf 15369314467) (lf 15369314467)) (node (lf 12249124497688531337228) (lf 7231844327605877866504) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657386792662171696) (lf 7674737344151785357360) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1140957193) (lf 9329115222) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 981883682867068980) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 7010483400919983849484) (lf 46734814781461) (lf 46734814781461)) (lf 3227913)) (node (node (lf 100615582834835) (lf 1008889885857857560) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 131955086458956) (lf 12550824099) (lf 12550824099)) (node (lf 193520556818464) (lf 8781541973183208931348) (lf 193520556818464) (lf 193520556818464)) (lf 3244351)) (node (node (lf 86322065875085) (lf 125355600674856) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 1008922872817385556) (lf 4228341807) (lf 4228341807)) (node (lf 132506789404841) (lf 127557845598234) (lf 132506789404841) (lf 132506789404841)) (lf 3408241))) (node (node (node (lf 106507) (lf 98965107179572) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 1026915281094344748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 7674638242969750470664) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1044946176975650878) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 126452897874022) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 12618104419007622332438) (lf 1044939576550342668) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227927)) (node (node (lf 2214797321) (lf 8633850931400998748188) (lf 2214797321) (lf 2214797321)) (node (lf 105015642841255) (lf 983126) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181475939) (lf 1044923084546768918) (lf 7181475939) (lf 7181475939)) (lf 3375437)) (node (node (lf 6375596055) (lf 1008898683561574440) (lf 6375596055) (lf 6375596055)) (node (lf 6778626117) (lf 1008926171352268890) (lf 6778626117) (lf 6778626117)) (node (lf 131407411962027) (lf 7674737335355692335136) (lf 131407411962027) (lf 131407411962027)) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 13690830859) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663433) (lf 123157382692916) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 8191291192222633558024) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 1044949476047454278) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 7822194189957278826520) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 8412670160794827784246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558295504352788506) (lf 6493929535256949604372) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277089)) (node (node (lf 972865490711117960) (lf 123155772080156) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691323417) (lf 128658296356966) (lf 3691323417) (lf 3691323417)) (node (lf 15369789637) (lf 8781442895090918227990) (lf 15369789637) (lf 15369789637)) (lf 3391835)) (node (node (lf 53328528777233) (lf 7822239236948668891180) (lf 53328528777233) (lf 53328528777233)) (node (lf 126457663250566) (lf 1080992561483350122) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315693613) (lf 7305793449980110340134) (lf 7315693613) (lf 7315693613)) (lf 702645114081869848)))) (node (node (node (node (lf 1138823) (lf 85771236081692) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 131952938975276) (lf 2886000675) (lf 2886000675)) (node (lf 1053955576194228362) (lf 5903633718300100444168) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407411994831) (lf 972886382572257322) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 983051) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 954862085102796852) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898670224) (lf 8781316788803793485836) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 210014103650366)) (node (node (lf 117110136348821) (lf 125354526933016) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 954865383637680186) (lf 1466419) (lf 1466419)) (node (lf 105784551419033653416149022) (lf 7231916391796985692180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375413)) (node (node (lf 1286173) (lf 8264952085320225423400) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 1026932873280389196) (lf 104466155454618) (lf 104466155454618)) (node (lf 127008828350631) (lf 127557845565462) (lf 127008828350631) (lf 127008828350631)) (lf 3424615))) (node (node (node (lf 1237127) (lf 94567329103916) (lf 1237127) (lf 1237127)) (node (lf 12148121769) (lf 1026915279752052780) (lf 12148121769) (lf 12148121769)) (node (lf 114912724033677) (lf 8191075019440519381000) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074417) (lf 1044949474571059248) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731785) (lf 119856096542810) (lf 2214731785) (lf 2214731785)) (node (lf 11068532865974057410602) (lf 8634103146174271488052) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1531287650685190164) (lf 1044923083875680268) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3195149)) (node (node (lf 711652314142883974) (lf 8855446045267516456984) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187605) (lf 123159530176596) (lf 3557187605) (lf 3557187605)) (node (lf 15101321433) (lf 127557845549076) (lf 15101321433) (lf 15101321433)) (lf 3211591)) (node (node (lf 87971467575436) (lf 11275272232) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911309471) (lf 1035944470581657684) (lf 105015911309471) (lf 105015911309471)) (node (lf 131957033582760) (lf 7231916398394055458848) (lf 131957033582760) (lf 131957033582760)) (lf 3359091))) (node (node (node (lf 1155211) (lf 12214255627) (lf 1155211) (lf 1155211)) (node (lf 100617059377319) (lf 1080958476622889004) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449862223) (lf 7305766411889671651336) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1071975471321563198) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 131949449314315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 15034163412) (lf 7674737324360576057356) (lf 15034163412) (lf 15034163412)) (lf 3195163)) (node (node (lf 88520954929289) (lf 7822230220953321111580) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 128657491050586) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504023779) (lf 972868789043773462) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 12819112095) (lf 1035920281325846568) (lf 12819112095) (lf 12819112095)) (node (lf 14228750533) (lf 1053962167626055770) (lf 14228750533) (lf 14228750533)) (node (lf 130857656139946) (lf 972891879459389472) (lf 130857656139946) (lf 130857656139946)) (lf 3441021))) (node (node (node (lf 918820095555379338) (lf 1106006) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11342766217) (lf 131953475846196) (lf 11342766217) (lf 11342766217)) (node (lf 7583965261) (lf 1071975467697684488) (lf 7583965261) (lf 7583965261)) (node (lf 8121147479) (lf 1044957172628963398) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 774702706844860440) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 100063611895862) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120410684874907) (lf 972859992816402452) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 85231410240267290920763402) (lf 131951865233436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606761) (lf 16107110512) (lf 8120606761) (lf 8120606761)) (node (lf 61029808136231) (lf 972881983183503382) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 10625756950164884619280) (lf 8633895976193365557292) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436383241) (lf 936831193717538838) (lf 5436383241) (lf 5436383241)) (node (lf 62129856929895) (lf 972886382303821862) (lf 62129856929895) (lf 62129856929895)) (lf 837753102903230488)))) (node (node (node (node (lf 1335435) (lf 1035920282332479528) (lf 1335435) (lf 1335435)) (node (lf 1859747) (lf 8265060173910305767468) (lf 1859747) (lf 1859747)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 127557845729322) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302663) (lf 1053954472319729740) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 1053941275965440052) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 7453160222693544607756) (lf 6107603027) (lf 6107603027)) (lf 3252619)) (node (node (lf 954862087519248530) (lf 10201530392) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 92484965266054652776169490) (lf 1053944575440011322) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1008928926708908190) (lf 1044931880505704468) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178809)) (node (node (lf 18143888187405) (lf 8855256902879259574312) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124085) (lf 1080976068808933452) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266394310) (lf 6494019610548032061466) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441003))) (node (node (node (lf 2751602697) (lf 12080734260) (lf 2751602697) (lf 2751602697)) (node (lf 98967590600866) (lf 8855419034664868462636) (lf 98967590600866) (lf 98967590600866)) (node (lf 112713499443340) (lf 7305658325498614562824) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175145169) (lf 1071975470382039088) (lf 16175145169) (lf 16175145169))) (node (node (lf 5436088337) (lf 123153356161031) (lf 5436088337) (lf 5436088337)) (node (lf 11611234445) (lf 8855473082258443518004) (lf 11611234445) (lf 11611234445)) (node (lf 119311307415701) (lf 7453250294686092181516) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 1253401) (lf 1080947481506611224) (lf 1253401) (lf 1253401)) (node (lf 12148162708) (lf 131955623329876) (lf 12148162708) (lf 12148162708)) (node (lf 15101321377) (lf 8191048005539336503318) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 2214846491) (lf 918826691014000680) (lf 2214846491) (lf 2214846491)) (node (lf 105015844126878) (lf 1053962166686400598) (lf 105015844126878) (lf 105015844126878)) (node (lf 61030076801099) (lf 7231979448788838760480) (lf 61030076801099) (lf 61030076801099)) (lf 3252619))) (node (node (node (lf 1155085) (lf 12483387450) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 8264961099116549947444) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 7674728314962298044424) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 8781541999571487998020) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 7822122132363240767512) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (node (lf 15034163352) (lf 972891878117212172) (lf 15034163352) (lf 15034163352)) (lf 3375389)) (node (node (lf 119307817394325) (lf 8412535038512355262492) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161190) (lf 126458870415456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504007331) (lf 972870988067061782) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 14966579355) (lf 7822230229749414133804) (lf 14966579355) (lf 14966579355)) (node (lf 125358554316997) (lf 1080987063925211232) (lf 125358554316997) (lf 125358554316997)) (node (lf 7584194667) (lf 127557845647392) (lf 7584194667) (lf 7584194667)) (lf 3359103))) (node (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (node (lf 11879653513) (lf 8043699249423435006004) (lf 11879653513) (lf 11879653513)) (node (lf 7583965201) (lf 5903624713299868942348) (lf 7583965201) (lf 7583965201)) (node (lf 974903) (lf 999917878088810570) (lf 974903) (lf 974903))) (node (node (lf 46732801155093) (lf 810731503863889944) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 1026920778652483638) (lf 132503030849709) (lf 132503030849709)) (node (lf 120410617757850) (lf 1044919785877618708) (lf 120410617757850) (lf 120410617757850)) (lf 3195179)) (node (node (lf 120407194837147) (lf 1053928081825906716) (lf 120407194837147) (lf 120407194837147)) (node (lf 1405189058061565976) (lf 981896874993303628) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 13208400242012120989734) (lf 7305793441184017317910) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408225)) (node (node (lf 123705863954585) (lf 8412553061706957799468) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 127555160940592) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 999917875672891430) (lf 7584210991) (lf 7584210991)) (lf 83571944112152))))) (node (node (node (node (node (lf 155659) (lf 83572212826136) (lf 155659) (lf 155659)) (node (lf 725166411895472272) (lf 116559775957036) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291233317385855918090) (lf 999913474338046032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449927727) (lf 7231916403891613597738) (lf 7449927727) (lf 7449927727))) (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 918833288083767348) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 7231790286609372577804) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161204) (lf 1044957173300052048) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030800529) (lf 123157785346106) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332690001999) (lf 7674566191972782178324) (lf 53332690001999) (lf 53332690001999)) (lf 3457325)) (node (node (lf 120409073901723) (lf 1053928082765594652) (lf 120409073901723) (lf 120409073901723)) (node (lf 11584834534455804051498) (lf 981896877006602316) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 131407277777095) (lf 7674737329858134196246) (lf 131407277777095) (lf 131407277777095)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8412670155297269645356) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531386436) (lf 1044917586049024008) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856946257) (lf 7305793455477668479024) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1695919) (lf 1053958870366240852) (lf 1695919) (lf 1695919)) (node (lf 8633913991695816810634) (lf 8486484157588052852788) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698569875) (lf 6272586616372495335436) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 84023517546408279848181766) (lf 8486457120597125791768) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550856883) (lf 125358016593996) (lf 12550856883) (lf 12550856883)) (node (lf 1843297) (lf 7674737328758622568468) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 10478020867438799912972) (lf 11274993704) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094009373) (lf 981901275053113428) (lf 4094009373) (lf 4094009373)) (node (lf 9076870067985174806694) (lf 972885281986871322) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935))) (node (node (node (lf 83572548509830) (lf 1053941277911760948) (lf 83572548509830) (lf 83572548509830)) (node (lf 1368103) (lf 1008900882584829996) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 7010555456314998652936) (lf 6376005711) (lf 6376005711)) (node (lf 974965) (lf 7674737351848366751806) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 125353654681700) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 972874285930905612) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 1677910025) (lf 774704903586414620) (lf 1677910025) (lf 1677910025)) (node (lf 3691307031) (lf 15435874390) (lf 3691307031) (lf 3691307031)) (node (lf 1013431976446263456) (lf 7674566193072293806102) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244363)) (node (node (lf 4228112411) (lf 92367030501416) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 128650914381910) (lf 5033746499) (lf 5033746499)) (node (lf 13355929156955920744490) (lf 972885282389524512) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3473785))) (node (node (node (lf 81000834017446539126980612) (lf 102263910498362) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 116560312827956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 8191246156226359771144) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 1071975471724216388) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 92369177608216) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 918834387595395126) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275530) (lf 1071975467966119948) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178785)) (node (node (lf 972865490711134356) (lf 116558702215196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3691421737) (lf 128658162139236) (lf 3691421737) (lf 3691421737)) (node (lf 1603345246266892386) (lf 7674638250666331865110) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3424599)) (node (node (lf 1318945) (lf 810742498980167724) (lf 1318945) (lf 1318945)) (node (lf 13826056326) (lf 1080989262948466788) (lf 13826056326) (lf 13826056326)) (node (lf 7584194637) (lf 7305766428382346068006) (lf 7584194637) (lf 7584194637)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 954848891969896476) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 125355869110316) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129207314784459) (lf 5534689829625983565832) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090799) (lf 8781505956480817807402) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 8412670159695316156468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 972858892767887372) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210014640652382) (lf 130857454731374) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516339658901) (lf 10201251864) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 131953878499386) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909938719) (lf 7305676346494193844244) (lf 52232909938719) (lf 52232909938719)) (lf 3260721)) (node (node (lf 8043618172539944263818) (lf 774711502937882664) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 1008918474770874444) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608413863) (lf 972891878788300822) (lf 128108608413863) (lf 128108608413863)) (lf 3506533))) (node (node (node (lf 319495) (lf 1026915282369413164) (lf 319495) (lf 319495)) (node (lf 12148121763) (lf 954857687056285740) (lf 12148121763) (lf 12148121763)) (node (lf 114912724082885) (lf 7305631303900850290696) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792527724592) (lf 972886382974910512) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350187) (lf 8412724202890844700724) (lf 33538393350187) (lf 33538393350187)) (node (lf 1531287650685304900) (lf 7231844329804901122060) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3260681)) (node (node (lf 100615985504407) (lf 83570937479192) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824083) (lf 13691191372) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401457250336) (lf 972891878654083092) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309887)) (node (node (lf 88521223348365) (lf 126455112319016) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341791) (lf 8634103163766457532500) (lf 4228341791) (lf 4228341791)) (node (lf 132506789388457) (lf 972868789714862112) (lf 132506789388457) (lf 132506789388457)) (lf 3441009))) (node (node (node (lf 221195) (lf 98965375615028) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 1035922480349102124) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 972874285662470152) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 972891881472655422) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 126453166309478) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248573974) (lf 7674728317161321299980) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3277079)) (node (node (lf 88520954929301) (lf 8855211860285916020764) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 123159932829786) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 8781370837496880168982) (lf 7181492323) (lf 7181492323)) (lf 3391821)) (node (node (lf 6375858207) (lf 1026913082071089192) (lf 6375858207) (lf 6375858207)) (node (lf 6778691653) (lf 8855464095949909688410) (lf 6778691653) (lf 6778691653)) (node (lf 131407411765419) (lf 972886381901168672) (lf 131407411765419) (lf 131407411765419)) (lf 3375485))) (node (node (node (lf 112711552868493) (lf 13691347020) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782921) (lf 125356405981236) (lf 2751782921) (lf 2751782921)) (node (lf 6510223439) (lf 1044949471886704648) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 999917877820375110) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 774702704563159064) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8634031089679745056822) (lf 1450033) (lf 1450033)) (node (lf 12765570287405265141786) (lf 7231799298206673846292) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293473)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (node (lf 8120623145) (lf 15436021862) (lf 8120623145) (lf 8120623145)) (node (lf 15638241477) (lf 7231979443291280621590) (lf 15638241477) (lf 15638241477)) (lf 3440987)) (node (node (lf 10625473221738958618640) (lf 8043600165833586163756) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436399685) (lf 666609718516678668) (lf 5436399685) (lf 5436399685)) (node (lf 7315497005) (lf 7674728331454972461094) (lf 7315497005) (lf 7315497005)) (lf 774702708119928856)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 11543707692) (lf 1368227) (lf 1368227)) (node (lf 8634058124478226456714) (lf 6124994647185017716744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994799) (lf 8781541985277836836906) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302667) (lf 1138808) (lf 1302667) (lf 1302667)) (node (lf 102815948431523) (lf 981883680853770292) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898653840) (lf 6493929530858903093260) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1974497)) (node (node (lf 810733705035423890) (lf 126454038577176) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3691421747) (lf 102262635151418) (lf 3691421747) (lf 3691421747)) (node (lf 123710025195727) (lf 7305703368091958116372) (lf 123710025195727) (lf 123710025195727)) (lf 3391797)) (node (node (lf 18143888236565) (lf 100066832859176) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 1035940072535146572) (lf 104466155389082) (lf 104466155389082)) (node (lf 135805726941383) (lf 1071975468637208598) (lf 135805726941383) (lf 135805726941383)) (lf 3457383))) (node (node (node (lf 1368199) (lf 12080021511) (lf 1368199) (lf 1368199)) (node (lf 15369347241) (lf 94566053756972) (lf 15369347241) (lf 15369347241)) (node (lf 114362968260804) (lf 1044923083607244808) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175194321) (lf 8781587024572645507120) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473609) (lf 1026943869403299936) (lf 3288473609) (lf 3288473609)) (node (lf 11068532865973856059404) (lf 8855464075059188760628) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311307530437) (lf 972868788372684812) (lf 119311307530437) (lf 119311307530437)) (lf 3244301)) (node (node (lf 819738705199775878) (lf 1008889887468552216) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074901) (lf 125358553464916) (lf 4094074901) (lf 4094074901)) (node (lf 123710025179297) (lf 1071975468502990868) (lf 123710025179297) (lf 123710025179297)) (lf 3227975)) (node (node (lf 86321998758028) (lf 7822338313941447966760) (lf 86321998758028) (lf 86321998758028)) (node (lf 860289795624386718) (lf 8855491114249139077204) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131957033566376) (lf 7305703374689027883040) (lf 131957033566376) (lf 131957033566376)) (lf 3391859))) (node (node (node (lf 1269899) (lf 12214951990) (lf 1269899) (lf 1269899)) (node (lf 127005875314855) (lf 100067638165556) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448523) (lf 7674701293364533772296) (lf 14027448523) (lf 14027448523)) (node (lf 13651122103079349665842) (lf 1071984267414585406) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 131950724448368) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 123159866671256) (lf 972886380558991372) (lf 123159866671256) (lf 123159866671256)) (lf 3277083)) (node (node (lf 119307817394327) (lf 810733702887145500) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322647) (lf 131956025983066) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772459235) (lf 1044926383081701398) (lf 15772459235) (lf 15772459235)) (lf 3375445)) (node (node (lf 14966595743) (lf 8855491090059883266088) (lf 14966595743) (lf 14966595743)) (node (lf 15302492357) (lf 1026943868396666976) (lf 15302492357) (lf 15302492357)) (node (lf 130857655943338) (lf 8191291205416773091360) (lf 130857655943338) (lf 130857655943338)) (lf 3473789))) (node (node (node (lf 918828891648401546) (lf 1138774) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15637749927) (lf 12080578612) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192781) (lf 1044957168468213768) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 8781650087062056714310) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 98966247473176) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 8265123229802647207990) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060489244874) (lf 1044917586854330388) (lf 122060489244874) (lf 122060489244874)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 10469965852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120606745) (lf 8634031101774372962380) (lf 8120606745) (lf 8120606745)) (node (lf 13208400242012121219142) (lf 8191210135125922136086) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3318163)) (node (node (lf 10625756950164750401552) (lf 8855256905078282829868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 180325276237892) (lf 936833392740794394) (lf 180325276237892) (lf 180325276237892)) (node (lf 7584211051) (lf 8191246172719034187814) (lf 7584211051) (lf 7584211051)) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 1035920282600914984) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 8412634126500250615852) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913600174) (lf 1071975469979385898) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433735) (lf 1080976068271767559) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 1080962874132316212) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107619411) (lf 7674521151578461880332) (lf 6107619411) (lf 6107619411)) (lf 3260675)) (node (node (lf 954862087519273109) (lf 8265060162915189489688) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12282405043) (lf 116561923440716) (lf 12282405043) (lf 12282405043)) (node (lf 123160269373598) (lf 7231979442191768993812) (lf 123160269373598) (lf 123160269373598)) (lf 3227961)) (node (node (lf 33537319477269) (lf 102265856147496) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124077) (lf 981901273039814740) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266394278) (lf 1044931880908357658) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457387))) (node (node (node (lf 2751668233) (lf 918833289090400308) (lf 2751668233) (lf 2751668233)) (node (lf 125355869667490) (lf 981879284820557868) (lf 125355869667490) (lf 125355869667490)) (node (lf 114362968211596) (lf 7674593206973476683784) (lf 114362968211596) (lf 114362968211596)) (node (lf 16175145137) (lf 1071984266475061296) (lf 16175145137) (lf 16175145137))) (node (node (lf 5436219409) (lf 123154362990688) (lf 5436219409) (lf 5436219409)) (node (lf 11879686285) (lf 1035926878395613236) (lf 11879686285) (lf 11879686285)) (node (lf 118761551708356) (lf 7010555458514021908492) (lf 118761551708356) (lf 118761551708356)) (lf 3211535)) (node (node (lf 18143619768341) (lf 92369446043676) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 14228062292) (lf 1499191) (lf 1499191)) (node (lf 15101272273) (lf 6493974572352735019030) (lf 15101272273) (lf 15101272273)) (lf 3408201)) (node (node (lf 2214846487) (lf 8412670153098246389800) (lf 2214846487) (lf 2214846487)) (node (lf 105015575691422) (lf 119854821228630) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030076604459) (lf 7305766425083811184672) (lf 61030076604459) (lf 61030076604459)) (lf 3375481))) (node (node (node (lf 42333143965709) (lf 918836587893719098) (lf 42333143965709) (lf 42333143965709)) (node (lf 6715398561535624495238) (lf 102266661453876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893198023) (lf 972885280778911752) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 972891881875308612) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 8412417942723020161048) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 12214796342) (lf 16040468655) (lf 16040468655)) (node (lf 123159866671256) (lf 8191291194421656813580) (lf 123159866671256) (lf 123159866671256)) (lf 3391773)) (node (node (lf 119307280490633) (lf 102265050841116) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220161174) (lf 128657893703776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15772442787) (lf 8781415873493153955862) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 12819095703) (lf 810742496698466348) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8634112179761805312100) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 1071975469308297248) (lf 7315742821) (lf 7315742821)) (lf 3383707))) (node (node (node (lf 385041) (lf 15301640199) (lf 385041) (lf 385041)) (node (lf 15637815465) (lf 8412634130898297126964) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461298487312) (lf 6124985642184786214924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 127557845991498) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 1053942376416755766) (lf 132503030849705) (lf 132503030849705)) (node (lf 999919527894007962) (lf 8781343814799604269076) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244331)) (node (node (lf 102814874558611) (lf 1080949679992782876) (lf 102814874558611) (lf 102814874558611)) (node (lf 11511308763640348606488) (lf 1080976068271849548) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 131407277777123) (lf 7453367393773962166294) (lf 131407277777123) (lf 131407277777123)) (lf 3440993)) (node (node (lf 88521223381137) (lf 8633913990591875072044) (lf 88521223381137) (lf 88521223381137)) (node (lf 58829979623499) (lf 936853183950094398) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 127557845696550) (lf 7449960551) (lf 7449960551)) (lf 981868290710913048))))))
set_option maxRecDepth 524288 in
private def p38296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc024500581c60082801c12d01e5400610b823e8dfb1bf41484fff85ca188a272c4e51d711b0e064804681171b0c0454ffd86de2c427cdc0d30d9b116c05446c19f36019a022c15100891af6015808b00561af436087cb0f7a1aac3668041024609a419f825e8e6b1b5439a4fef80563fba1f6c03707d93f3e7e781f49fd70f1c7f54f819f02022a7afc2cd1ebd1f360698ffa8e8b1f343a24ffb80b20b64054441780b6105a7c1c3050151275e0458f830249106e02d841a93a7274c2ff89d69ff300dc16d80a89feb071c0278ff49fef0d2c37c4ff581ba0d2c7d64ff38b7a3ae27f8c02300cd3fbe13682f91df23d7a7b3cf6701153fb624480a88d8f1b1c0454feb8b7e10227f4c6bd01153f9e7b0824c9fcb051c37c47b78fa61edc32b4f8f8c820c427b6c143016a09b416386f980563e3c3bb86f9049600340028f6c9f1f00ac35886d11f1d3e067c0824e861b19041864fe3855a0c22381c7770e053dd602c8f749fc300d40f081349fbf0864160473d8e621cf27cdcf9b01153f7615e8fdb843208f235fc6bf01153f6610b823c9faf024418446ad8d5a1ada146c38505193f5624f850309d11ec601b87b09fa70b741de4fd180a20a32392c7d30e493f3e7c286ea9f9b1c0c3bb86ba87db163c1f64fcb8ce21414786407380aa031415f80728d471a8c3aa4fc985b6097a7e3c68b0f821f4c3e84fc58122027402246a78d4e1d7a3d8c2db0f613f0e3f0876d8fa61db23e1c7c50f851b16362808a8eb31f4c3ac4fc184ae0d727dfc1df06c13ef633d85090d253eee0ed83c09f730c6c1d583889ef7030c7bd47dd8fbe1f747a4415582aa012a7dbc45d01513ed60608f989ee7024404b80728dfb022c7b986fc9f6708542ba82509f631ef437a46ad8f7a1ab27d7c14303dd3eb6016808b1f0604a2391c7df0e453eae0ea8fa981a21504107470b814a0f0217ac6fd0e160bd235ac7cd0d693ae632b868b1d721ed27d3cfa10d253e963338fa39e923e863458eb90fb91aa635487dd0d253e7e75387869ed3159c32b8f690f0d3e763e686fc9f033e0437a4f93805e3e4a7cdc6bd0f961aca7ccc05500e51a8e04586a30d8d3e5e360808a8e6f1ef439b4f9588c214927c9c21504993e461e384c707c91a7606e8f7e8d3700b405b8271028e022c35e86c10d361a7435586cd1f1f010400181229efb3df40454f8d8d6a1c2e3e6870a9f17016c7c4c45701513e1e7c1808a9eff3dfc0454f858f7a1b327c1c6cd1f031ef43604f7f8d863bcc0914f7d8d8a1c4617b86a18d421c427bdc055035e01ca365c7cb0d953d76020808b1eba1aaa36bc7a50dad3de60e28122808f00cc02346f18f961bc27bbc03300891b563e686d49eeb08641554f738f9a1afa7b3cf670d893dc60f7808b1eba1b9a0c7c057031d3dbe07081328d9f1b3c3d286f69edb048c0208f6b8d961f2c3554f698fbe1ed2771c05b1dc53d9e1258f658d421be27b1c7e10f371f4c3cd4f618df2022c35086c48327015c0c94f5f842a092a0c9c0e903253d763e586bc9eb7024404983c09eb300dc17387b1842e097a025c03300951a9635287b09eaf19c43488ea99d521a1a7aac5050a553d4e23684369ea3015c0c943bb88ca14921dcc3bb01460ee2786c4791e191c5638a87229e9f088411186648d4f1a9c3e44f4d83d614b27a5c6730d0d3d2633886929e8f07fc0dc47178fa61c5a7a2c10f1e7d3d0e068820c9e8319fc1f184c89e7f0c7c19e4f3d83c60ef479dc0a70a453ce677380209e6f19f43494f35821e3cce190833c9e6314ac3ac87d30ef93cbe0ff811103653cb608884c08e2b1f7c38a4f2b86421ee6089833c8ed71ee432b475b8f8a1d6a36ec76b0fbe1b72794c0ef0cc91c9e3b987850e4d3c9e3ab8f258fbe1daa791c76b0fbe1efa790c0cf06113c7e2648f1d8eae1d8e3ef87629e370e541cb832d05491c663e287189e3301b410181b49e2f0b8c1514f1585c20a92789c3d3086d3c4620784369e1f1f743ef87aa9e1b1a1c785c52b092f1f0c3e2877e891b123404a84969e1319ac24d84ae9e0f086c782c21907313c0e1ca839900b2086417182a49e0300cc065827d00893bfe019828100953bf602d845f08353bee07081169df31bc43e587088e571f2c3954209812a029410443e780720f9a77bc0330192056c0234ef58e723bce3d286ce9de30fa42c0858b0cc93bbe04d80a100413bb62f28eeb8cd215ac774c68b0f161f143ea4ee7843608743324ee58072117c1f34ee388c2106a770c46901513b7e07384a89dbb03240198161008d3b6e07081188423023c04e820c84170844048820a9db3028c1064ed78066032c13e80489dab00cc14080489da7041411780209da30b7c3104ecf80b6117c2094ec580b63b12766c4590a3f00e41f4451b8a3e029428d4ecb806603340244ec983ae14ec22d85209d8f00cc06680469d8b10bc22b84129d8711641f34ec18466008275fc3ff0bc23af62738ebb8d161dac75cc7df0f9d3ade10f82a29d6b1f043c4c7d30f113ace15a8eb18d161c1c3d987d69d5f198c32d825706c13ab6331865b03b2076c1af4eab87fe13b2754c7bf1d4f1f7c3ee4ea581e20632751c3a714293a8625280209d3f087c17082669d3b140c74dc49f09cd3a662398e929d2f179c21346878cce1a1a74ac47508f22e3a749c3e307ed) (ReplayFast.packedGroup 6 0x43ae3d186a50c5d43a60638076a1cf10cc1ea50e58ebe1f3a871c5050a59438625184c0a1bf060c86ec3210731436e3ac878921b3159432884aea1af143427750bd8bba42f286ac4a30985434e0388183036d43462f9868ea19f1d3c3be50cd8bc617163da87910b89432e3d187990b8d432632f90c787aa15c2862c22d0041430e0c190c1881e13f285fc29b073142f62fb85c4a17701bc21d50b98aae174a85bc40f09ed42d637187ce8e9b1e443a650b38eb21424858c77d0a5542be0c184f8a15b141427550ab893a1dbc854c75b0961429e17183bca14b156401050a38f221ed2850c46d0a55427e25884af01ea0f240dc843f03ce11b4298509d894613da7c1c2fd1f05426e10181fb0151426607f81a4a12f0a6c2ea50958f6a0c64391838aa1273f1c343509185360e4a847c7510ee1423614d908b86420e4a844c3190715421e10c82a4a107014c0269082a10b1f0c3ce508388ee10a27ddc45b091602a26d1c54d0b8d35de24e84ec9a7b0b8c1c88fba8e7700bc39d87371eca3e5c004824c9a7734ec0e28d769a7734f469d81cd1b4534f60e581c7039e34f26bbc1c9038e35da65fc2cb05ae32fa840c1d701a21b3277ac02d098e1eec77a81288d97009c01680af20fe04fc359c6cb0d6541fe0ce8062a0fb0b241d8507b8ab6174a83cc2c920ef1b1439783b0a0eb00a4360507383b203a40c5507189e23a92186c27f061941be1a2812283e3018c35a81f0a0db03bc190818a8507032c141506b83960d2c09150698ade0f5a833c0e303a206a40c550658316063c07884f69ecf013c01782d3038e3d9a37fc2cd042a0e141a586fe8b2f157c01045918b22165c33250638696407a37ec051059e0e1437e506183aa0ef282fc76b0ede139a141c28300911bfe37f8290a0bb12742734f8f81a63e3a82dc03503be02a282cc5570ae1415e1348048a0ab0d0c7af50538a961592828c3bd209f0efc19383989fd33fa4031504d85ba078c7cd4ee183c63b82825c6210c3e41262ad85d8a08f1834054501981c204ea374c1df006a406235ac6b50dd141162349034869f0d5c1a786649dc30bac77046c988ca147a080c06302021b2435b5043868e3de4367824ea083116c291503f88ca0f9a81ec3471ef140ee18c8386a07310940325037898e04a281ac2eb0c4140ce1158020a0633c1c11e502f8bb2155c2af8242a05b0e0c1e0502b9dce090a814c4670a3d1bfe3ed86fea04f18a417c502583be038409942f5858a0bd4147502385d60ef2810cee90ac93fd600f80eb067a090a7f8c7690cad3fbe06080489fd706f47f4c6b90dda07ba7f3c0c7086a01da7d9c56f07b13e460208f6b1ef13e0617583be9edb03240ad8f769de31f3c751c7830a553a5e068848e8fbf109c3a987ce8fb73ec47af436382863de21adc35b0cba0d8a35ec0370d791b0602686c08fb300bc7f347d7805e3e023eac0391de11f4e1638fee851b014414647d185920be23e5c0531fd51f161698ff48f7b00c47d947bb889a3e4209fc1bf027d1ece0df8f6c8f5301347f84041805601022b4c6690ad105d60278174849700bc1254067809a019a147c051051d05de027817680c70134031440580a610121f2c03107c909460178250849b00bc126424f805e093a094c02d025104960168124824f00b40934123805a048a201c0530805101e029840680cb01340324069809a01a23d3c4771d2d0ce63368338896b19ac25a44b38cd612ca258c66b09610a4602882908813014c20444af8cd612ba3cfcea312e915ae334856a8acb19a42b245678cd2159a022c03500891dae3e2876a8f2b1f143ca47678f8a1d9a3c5c7c50f151e163e987ba8e9f1f4c3a747058fa61c1236fc7d30dbd1c7e3de871e8d931ef436447338f963fa2394c7330e511c6e399871a8dcb1ccc37247838f0a1e0a3b9c7850ee51da63c287688ebf1e143af47538f0a1d4a3a1c7850e851b8e3c286e28f331ecc3cf47978f661e5a3a8c7b30ea11d063d987408f1b1ecc3c6469f8fbe1a7a3c8c7df0f311cc63ef87908be31cc42f847798e621ea23bbc7310ef11d563988754863b1ddc18e47a58eee1e9a390c7a50e411bb63d286ec8d171f6c34547cf8fb21a2a3ddc7d10d151ed63e7868a8f471f5c34547138faa1a2a32bc7bb0cad1a7e3da86568be31e8c2f8431d8e260c72009c69f0025407e1c281c7059e0ec27afc02f1ebd3de606e802d1ef10fb622c83ec9f9300dc7e44f1580b23c5278bc0591e2d3b0e01c8ec28827016c209407b80aa01ea03bc05500ed097e01b825e882b016c20a441980b61062133c03704cd098e01b826284c300dc1304265806e0992155c05905550a8e02c82a2854b016415242a780b20a9a75bc0591d6d0aa602c82a8826700d40994139806a04e209dc035027501d602a807480f3015403c4137806a04da09ac03502693a9602b8ea4831b015c0c6418b80ae062a0c8c05703210fae01c83eaa03b033476a4e9f806e3a7a80dc0c1008d40661758fb69edf074c01a814f1edd405e10086988e0f1ecc38350158aae1762809c0bb05e50fa600b83e8a023150424a4fe584da3f92396cf850e591cbe3bb872e9fcb02dc7f2500f838a40361a386f88deb1bd43de872c94631424518474b8e621d2a805c34704d6265a09fc0d9027e048a804c05703ba3e6a803c0cb0093)) (q (ReplayFast.packedGroup 6 0x10291fc14d016a010230dc46109e6148230cc619014e186a883c54b227617e4883523d8cb2197c13c8f4f05b6098267acc13028e33d291dc5eb0ac9479e2ba91e6a4730fbc6365237835601d291ac49d095d489e24e9226a24f449c29852338a66138428e52318c161682917c4f3031948b60df80bb13ad48ae19f8d3ca45306747f4c0af1fd1489e3ac84ae98df134c1034c698142023c21a848f0d2e1242032c19d015e0192618c5710cbe130a617cc2d18620fbc6174c63807200cc6348c6307de31ba610c3ef18414896898862aa4470d2c3d946a38d4611fa910c5f90aed487e3538686a43b02dc13682c70e66275c35580030081486e1f88e64a4330fcc7415217842a1f627c9c2cd1f2548560c191e88e731ce439b8ef31f2e001c09252138a9a177c2b3474387f61d0c3e44ff78e8a1bca2d2c2d31fed16862d286590b41484627984330361483e32a864f09914836338868ea417103c2e9520980e210fa8a4c1c52291481e04e808f027a083c60a51518eb24542902c5ed0ad5305601a8033182931de1f98c76a3fb027c04e8037006a47f41ad520387520d92900c09d0a4530566758c150292303e0a28c0e982b00d46758033182330540a08c1099d705340a5814719d504a612886cf02513a462ba8e90a3ff177c75c51fd86c20c9c1de51fb830606ca404c2bb06111fae40487ea900b20141f187fca3f300dc01a831f06c147de3fb881706e620e28fac039006e47ce2aa85a29fe319fc7f88f40a3e3126c7a0852b0ec61dea8f7c5cf0ba2167283ec1c120f947b616387d8a01b051c80651eb81de03940d951e9864e0e528f3c2d504994796777851ea3c7163c8a751e1814a02540ab820e9f9b025404986229ee310cc209474983823dc2278c4f11ea11c0e7a7825e8d73101430487a50e91018e1c282b100c605d4001800d1f99018e36c86d70e061ae4146800500c5477e27181769f9b0b147e651dd838a0374094506f839603640a0906ea3b7053c09a51d9859a09428ebc1b50372038c7a851d588c6172c20a48418f461e642e0480f8f321dc23fdc13506c91fae3f587fb01fe1fc2404c841101203f4407484181f603e442051d3806e098400e80a8a39f17ac8e751d1879e44da8e7c3cd0ac947360ea91248627177428283130ca219342e08f630d1d0c4e28285dd062646d28e5c5e523930f3c86d51c78ca212b42b251bf874e46fa8e2c40f0879470e3a9878ea383155c14a85d4a37f17bc03091bd8f461d4421651bb881a10ea8dcc43f0a7e12fa8dbc5e50bee153487885c0a36b141427351b380e20b028d8c4d321c1412602d8059209146be3c587aea35b1d5c8d5c763099546a602d80550875469e07d9108a32719ac8c951a588ea18aa211c54b0cd23ae2210c05b00ae13ea20fc421193e107c64c44218842108c6c048af8a1a142445751a3813602343198494a34311dc778519f8a0213ea8ced1270a5931760a38c5ca3373a9c348519980b6016480a80552315465e32b91958ebe12ba44cc5ef1131464e18d83ab1b3146463c2918f8f8246363388686a3170f6421e483180b601642f585e1105e4054418518981ea06da8c3c68b0dca06928c2c05b00aa121421d51838a9a159a44cc05b00b2178c2f68898a3030a2c2e1517f87fe139a8bec49d096145ee02d805722f51d861ff85c68e371c6c3b0517b894613f28bcc023008115fe2bf8664a2ef1e8c352862aa2eb0eac42b51739f421a426ccc39f22b1227602d80590bba179c2f28899913a405444c4d0180aa015c654c197195132b604b801b0275065e0cb8d01033632b2654cca91b3145c624a843aa2df1414274516d9b42370c0cc8ccaa2d7015402b8201036945a602a80570369459e35384b0a2cb015402b81b6a2c71dac3f150a9a1521c4a872d0e5095d33ee3339092995333ec0ce8ca8832f065c0cc8c8490c31414430516185c2087c1304f6b9ed6048a8afc2db042e09cc13049b7937e0f344db515d8c961944264515b8bc617fc3c287e1227d45662f1828b0f6a1c8c1c35157844a089c3325155865a19941138398a2a73a74281876d22a31df4296514f842e09dc130514d8a460244249514b8a6e148a8a4c0dd13ad451e029844d0e65451616981cf1f2d450e73185291b8d45060ed8391031544fe33c8690a27b0b6415d8de584320a8a628d13d18a209bc6f2513d84d609c4621513b8bca442a3eec7dd0f7d44e67478dff0aea39c289bc54d0ac944d689280a900ae0e62899c62d22631a943e3512f9f8613a2896c0d1018632327e6c2b11f993f461fa8d829f9b018c7e68fd0a257071406e8174a2531ab403151278f061f3a892c05905c602a2891c0d901ba31ea890c0ef1ea1275e01689d6a23f1a0c332511d80de0b0288dc1d901d204ea88cc45f0a3d3e1e0df8f87024d445e1c88f16a22b170c889c3a9050e0e4a189c7730fce1dc43cc85f70b82192c347430b8626024c1854e0f851617dc7075111864e0e4a288c5110c021a3a887c07103713b462348ed0a21b0d146aa510b8a96159a884c49b0961441e2bc87310f0d43fe24d90fe9ed3152c7b451058a123ef4881c52d22031e0c3f350ff9f7a12c43ad87e2a1fb043c19e50fb81c6062a87cc5f70d2143de17183bea1eb145c20a50f3894612fa878c56521df1e2c3ce50eda1ca12d23a6c74d0855) (q (ReplayFast.packedGroup 6 0x236c9628912a13315c431e843e90933c943bd46dd96b625bc59b8b51215a1b7484c438b90920e2a981c99f06de2b1a980d01902d542261ce90889a3f006404f82aa9093102c02d8d1f21a6347c03881b709f2039c42452ff8146083a869c1811091347e038829303060a5c86981b509f2039c8ed865b0cc6347c1ca91cd03aa00dc42652fda53e2cf295ec3e30aed0e2e1c592bd09f2129c97745c98a9e17fc2e452fb8bee3aa297cc5090a594bbe02d884984324bba2ddc5bb0d1d171655a92af1092171297bc3cf1e114bd61e4846d087d4bce3af87c923194bc61f385a6a5df0aac04f8020a5db04842655093956a424a95ec4f9094e198c32d92bd07294bae2fb8f56a5d34abc94f8be6a57b0a5c14992bca5cf25dc972c36b12b14af6205805b1a3e416c95e8020a5a72cec5af897301fe43fc5a452bd806e0274426c361077d21262fb8ab6908b1e643f28690833f29b44a98a6921fe067c882438b88160a1c02d83fd07161a5c424907325722984422866d255a213494f840b20e64ae402d8a6125762dd41b5835b15b9213695d8b7306d60d6c56d484587fa0a1c4228a729093016c42492ab25c12126424829703121a5c02d83fd109a0082952c5e523212136336828711164a7c4474849852e062434b805b10924aac0104849852e0624143805b07fa0084423884d1092199c94f4f878cda4b4a68fc08f00412556333866b15292116533866b1089249e2fc913e8717102c02d838b124e41cc95c92bb14c229b45b1836b06b62b52493c05b10fa4b82452c8a5116f0e944b648a596b619b49574715805a3e1a1c5c2bd081622dc972907325724aec95b838b0e2a125421786370c7a4a6c2b882370aaa012488c84d502ca304c89c89268e2b0e2c97292b700b6102c95c8a61257622dc38a849520e610bc31e929b0ae208dc33086590aaa01241b2911909aa304c0b288a501fe34a447dc90f07c6245a38ac38b25ca4adc20592b9257641cc45b87150929211653a85dd25491c5621786370c7a4a6c2b882370aaa012488c84d5182605a489c88fa87174b9495b805b08164ae453088b7085e05bc14383fd092a18dc1c5895524de21121c5c3fd0cd64a749568d1f255e4af407f8b0906320e2c38a83389a3f19ac95e8d1f079e2d9a68fc0ff1a3e34943468d22a5cb016c97092b7011e00d4019929b09aa0594971d2070fed1fc601a8033240e058c3f852e1852e06240105085a10a3d2a96fd0ef0acd4b762ee8be6a5b70dd449f52d9935a0dd45b552d796e64b561ba89b0a5a74abc94f8b68a59f0e944b948b7916e10fc1ec8699259e44f4968c56f0c894b3e1728f74a59b1f04343529f8bba4a7a965c1eb12294b2652f83a112a522de14b818900b64adc010808f25361fae01a8033116e1faa963ca67074a259a959c669255d1fae01a803302ca1fac95952c581fe4aca955c839074a202a422c66d166e2cec4228b00a12b4b0c9559094a5872dac960c36b15ad4aae2ef92aaa57f01240b152bda55a25bc4af884512e54a76951929ca12b4254588836b158d4aee10f82e105554ae604980910556007c0c552b781c6047295ac7c30d0d22ee1ad8684916f058c26c48a591b20dac47148458bbe4252408c8b71176211440888a50bbe461a530c2e32282076c00b80a892ab2a3c4aa8a61152619a42ef854d0742432a957c5df255d4ace6848d2f0a5234ca958c5ff15794abe2a690caa55b0e741d2895ea30f19ac1d280ff230d4aae5b992a986d62b6a953cbed0bca2f92952c95314be29d41d0929ea54729cc2ef8a6ea5432b14561929fa14642f294eca7714e629bc8c6854d210a171a55ad29d156a177455b529d8bca177c560529b83a2083235cc44f0d71018e164806283e302bc0f8529983c204ea37ec1c70df9403e137900e9feb03847fa52218cf24882806c26f20194a5e05f9026a28b00bc8a2514d88b6453277ac1cd1de93f961638fe48fa702dc3e9526b8bca159a90dc5df24d5477e90d8e70862717dc18951d18392477a81cc5df23a102ce0599038a297075c8a5430d81a60c3283fc02720fd435e24f90d6a107179c841428d859e0a323e8c0bb0fa11f2e22587ca8f7b0b443de47bb80621eea94ac2751fb1186e0ee861aa45f07749174065804e01928edc1d323b54a4e2ef9136827f00b409f47a9815a1ea2278c1dd09e148f62c1923c906317bc418507183ba41c275bc2e11d6d4a269448076a5230a940538414a51f060c27d528d83064a2e27c866307314a2604a8414a50f11a417280a8a50b060c92652839e4a13b2940c32706b949fe07e9108a4fb1e2c2b3527b8cf61a3a93cc5ed221549de00f824084c7085c13152758bca1592939c66306c149c619083948f6309cc3d85019827240640b64079818e01e28ecc21523b149be58083a112cd49b61d08968a4d70f4489b5269874a0e9c4f34c1399d6308c0a08c12a4cf034c0678546a4cb1a0c1f552638d0615542ce526184fa497e0658310a4bb0e6415d8f02a43331cc90c8e70a4b703fc87f5259976a0f445cb5129804644a292bd1af0c5913c607884f0a4ab030403a525381c2054408c525184fe0aec2b7924f843208fa926c4a309f1492e0ee90faa4931994923c55d00413aa63388ea90d1d49161cc83c0a487161c8144f15843e3c52920c2d306861f5a894c0ad2252) (ReplayFast.packedGroup 6 0x82218c697255610c49638b3b0cda20469c48b3688630e2c945869702de4b6495b938500ba10c41088810a70b006416092e7860609023f5c4310c860b02108c2110fd54b6602d838b08164a2c0c38697255606240b78f83270200841608229043601741c983b325ae4b9c8c385df25b14aae02d838b251606249c292ab0042086c1c983a914da29dc8c687bf1d4e3ef453453898a9a177c9c3c7a30f1a159a9c2c95527074a8c8c88a76908315342ef8840a7033e0c88e80a8a6ff03c4777841aa6fb10bc22b84bf0946106a968c5b124313a763e0876d1d39298653092d126f729842e29349052e01c49bc915300b63a84261811123721372489c37712254de602d93779d4213049bac10b0041454e02d84bd004205fc0db45c5852e016c53093491d4217141e99153057a46e2958d2b11ead4a962ff8e7692fb2f545f68bc712fa2fa28a9ca610b8a2b1614b805b26923a841e984c3097e137455bc10700411716530828707fa2adc56286970b893c8e28684e6958b0a5c02d8a6126923a848a94ab7956e0a5c5309349050e0ff479192cf158a4b2c336832f072a0ea49ba92a516cd4dd65ea92a7178e4c4e33d850d1f4d4ba6880852a9e471a5c79150938836115c21f4ac5a12a2b143389092a53b0a1c94e515394c20a4c14b8ab7050e3c8c8a9934925d20cbc20d8395014a0efc26e92ef820e400a974c2972597016c0105153a692016c1fe84bf09820f24010810722a6368c3ce878b2525454e5378b5b22a64ab6965896e9e4729845b983fd1e454a7e0548f8300de122406a4f87814a0efa791cb5f0ce21a1c3e0876d2559125e29684970d0d2ade14b8a612692016c7508a61052e4d247919005156e0f4c26180e3031a045c04880a509a612549894ab794c23c8c14383fd25de17162e28ab725d20e944b5897512d217dc2868ea8956f29dc94f8ab68b8b3e1c2e2500580b6401426052efa59e3c8c5398b7316ce19b4952d2a516e14ab65aa8e9d16913c8e530829726920a1c02d869725de3c8c80292cf0d1205bc1fe84c307924a7445b83a512d642b44b792ad0edd4b3e9678a72a6e7074410692b9812a106a791c69725720ff4959816f16b62dac7918b50a5df0a5c02d83d3200a130a95cc69702de0ff45af8b7316aa3c8e79190aca1a74dac0c64a6180b6128c27c937321a62982956c78b226d17162e292b30cce2ae284ac6670cd22ae2530c4a309f24dcc839805b08164ae453092bb02de0a1c97780e309860f4c9ba92ad0cda0d6c84a52ef894613e49b992eea6eb0ff494e537380b60e449708037006a0d6c9b8c83926df224c1b58852a6db1c6499a536b814a106a9b2c2e326bf076c1de535b8eda42c29aac39d16212ade55a8ab692fb17e473b438b871625f4968534f86ea26a285ed34f14d525f64be838b26920a5c9aa935b26ca42f434c935f26c30ddc486535386d62b3a85ed36526c24d5414b9349050e0ff434c935f12224d4c85e8377123524461bb8910a6d30dac56953679b462d429b2cb3f26c20a1c1fe8b5926a642f45ba5361a6c22cea9b1c37712314d869aa8b73052e01c49a483fd16aa4d045af837712324d7e02d8201221e4d760818020a6b70e2c9ad897c9b47177c6d1535b852e4d0a9acc49b16814d5e07a910ea6ab0a5c143934314e629ac53383fd26a642f453a4ab78b8e153485e8ab6a6a7127403883fd0f3a1e843ad87731aee05bc0db80f509660f249a3535183f202a29a7d34114d94d3612b85a0a69707fc08d534380e21a5c9a193498142106a9a3d209268b115c20d534380b6106c0108095014a05fc0db81b50206083a84fc7c10f921d643c1909e955f1a5c5575341893a4c7c3b7876d0eb61df484f533f8ee61f9c34752c9a55a4b2299dca5f02e2254a99cc75f0f1d4c8e231841aa5a3086415592b5814e106a4bec38b050e0ff4968897d258e25fc95a83a5259e25ac85e849d26621e7297ec49d263e4cc43b752b5976e29cc85e929f8ce24ad43ce4bb7a66629da4bfd32314e925f6968828707fa4ce4336897d12fe4a7c59d497f8cda0a1c1fe92fd176d25f699c866d25a20e2c14383fd267625fc94f83fd16aa12748c687c10eb21db425884e701fe14344be497f87fa2d5c24e918d0f821d643b684b109ce03fc286897ea67b12c432a8338a67719b414383fd16ea4a7c5b9533987fa0a1c968895514e64a7c53a53378bf23d5a950c1d901d20632562cac51586177495053358ca60ce2974c66d25d24cce1d28976a6631d6c19b84b0a65f0ea485ac16f0729069e85a81a6a15742ac98f532d9d764c7a995c7ad0c5539de2868e76a65319e42fc868ea64f0ed41af532596e217e45b65323874a25d273bc3e31ced4c866868d390a5234c2985c2d320192e7e2828509173d4ac62fb92b0a5a34b44985531f893a46d298eca6b14ce29b453b931b893a46d4791cf2323194c6625784c907de14aa968c46309060aec9685315893a4c546bb4a5d86de297298bd1b5262b3c9c25752d1a5a24c4e15e843ea61f2d8c9878b5ca62303841b04a9b8ce21a1c7ab87c10bfe1db454d8e9d154d4c3e2ff8f56a61b0f3c86d87c0a5a34b441ec5309a6122f6a985c38b08354c262828bd4a2a719b498492af074a25ac8a98968a6132d448a98b44a60f0dbc4d852c582c64b12982c5df16b54b1626e8c13121a)))) (q (q (ReplayFast.packedGroup 6 0x4efc9de8b5f27a3178c9e853bd86ea4f442f189b10b5e13549de8b48a7a319ac9cb53bf941a0dd44c485af09aa28249dec5091d154a760cf866b13b229cc948927f8bc64642872c6610ae1277633590e4902319ac93f87ce8dbb20444ee819f16e62dac33583fd0dba4a341438a1714ee0e8c95746dd96d6177c335895712a20e8c3d1878d0dba4a4a548c3a91f4d20464ee819f253a204434b8b6712e6060c27c866314262d245af8395074617b49de48118d2e4a744ee8811270a102c0cf83fd277e4f440c1928d09f20a1c24c86631b460e543ce82e30eb60a9400c8a91239a06cc07a84b0a7a34efc9e193cf874625129dfc96f030613e43318a0f16b62d141ca83a30bc64ef628483a91f494a764ee83fd12a64a74946534b818a1912548c06d036a4d2c0db49dd833e27745488b6701fe0e943358a130bda4e5e38987190eb64cf293fc75f24fd4e5638993538f1640e2940c16f07520e6a548c19f13ba0e949e180ff074a19ac50785e30e261d6c8848b44951f444c3484a298bfe2afa4f1cf15250127763359291270520469a9928d13c6259c4f18b3b13c64c740cf83fd1022105422b8463278e277433683a51452178c3d1879927762ce2514ca19145217849e449dd93ba4e845488955074e4f22408c9e3033e204454a866d074a4e245d9481190222a3a570c36b15c1204633383a5102127b61b589ec951f199c9d989dd14f22a3c1d3854d15074edc38949e3a6a64a344f18973033e4d4c94689e312a64c74541841508ae118c9e3866b07fa25141d185e30f461e648c3d3bb12e12a0e0cf9353251a278c4a9928d15060e8c4b2884d12dd2a0e9468944909b178442649e3a6a6067c9ca89e314264a2c595816f0bde01848c349e38cd60ff454189e30bde0e9c03087cf0ea60f2c2155395a6a64c740cf93bf272e105422b8463278e0e9433583fd277a4f342f087a30f324e549dd8a4ea79b28945cb93cb8bc64f263d1879927754ef622b8463278e0e9433593bd0bc61e8c3cc939507fa4eec59453c78b52168432292630f614ef650285e1074a4ef29e2c36b13d54e5e9df9353033e4e5a9e0c16f09f14e5e9cb8a1727664a2c0b7918700c22cba9cbd3b3272e4f029cad28b00c24e529e1c66b27114e5e1b58697251605bc8c38061164a4e5c56653c18cd60e949d987130f16281490d8a0ea767177c9d953bf833e29dc9d089d9074e4ef63359190a777153c2ff85c0a743178c2f089daa5230e9c4ec484d8cd64e82112d29125123c5402d8415030606d405380a51dde13e40db8f1b044a196c8ed884ca7730e8c50353b78f16473a9dac68325012e465c885ed0bd628825c8ca490bde2e429d9c5e30bc2287a9a9c19f25224d4a9d8ceb1056d4a4600f9290a75f01843e7875308554eb62b885af04794d4e20a82191ddd4b169d483bea09f2cfc686d35314cd067e0cf8b3b209e4b140cf8d0d258e299c59f866d163e17843da8ea70d2e2cd41b58acf064e0e4c1d48fbd1661067e34b819e971317842ef8b26833f067c5c48a6d16c608dc9d5c375135529fe2f085df14fd067e2938b89033e08dc96bd2d714e5067e82792c50a4e2e2411b819f12ee4b6c4a953a981260bf49d3c0750581067e6868b890cd6413c962819f165e29dc2f080ff074a1f3c3af93a5a2122d320cfc2370cd6067c07f83a5271a17843e783750ebe44244d3419f846e26440cf93a386de295a0cfca650bc2067a8e1c5ff14e12e2682792c523862d7c4b68b890cd629b45ad93a316494e560b79186971317842ef8b88a387413c96291c3259e25cc3358a7316ce2cac07f85eb2729470e82792c5238625dc9c8866b16d62cbc53b93a3874a4e863d1939f8f1a486a9c8c5e10bbe2e528e1cd0d209e4b148e1939112de25942a6939d87a24e6e91d93999d6a46329c8c66b01fe0e949cb93910bc21f3c960875f07a212d29cbc3a501fe19ac19383930752496c5a28b210bbe4e561e890eca5471d7c25a51c387fa29bc9518a6507a2067c52b836f13220c0c160805d2436470c215419f864e0e4c1d48a69033e14247d25393a1b6463a9c8c36b15994e3e1b789909a1b413c9c74cff99fe34340cc8c94a71f0a5c9c292b6a71b0dd44d1538b8aaa16a48635385894e062427c537388ae10528a8c50922a244229b5c50923394c7622f8414a5a7393c72483ef1c894b160c184f92516129c14b92b79dde1052827c38b251a084236ec3cf12dd0846108936b25a6413c36e838b04221a5c3f592b7064e0cbc1df813b023a024c17e820d263a0b0295bc6970fd60e640c69373256e03a49c282c11dae4b129c2c697263b08dc7f792c4a5a71a5c10883fd2639413e1c582112692016c7d1c39317530cb4197802092d7063482746dd8d2e1b74108936a916f0c9c1da83928dbb0e2c10886dd072e0e6419392b5077d1b761c5821102de0634197839307521b749638a67167622dc5d28ba9175a2e842ef850d1f4922de3368b33166e2cfc28285df1f451b7633593850dba22dc5af8b4f16862d6c286867b27151b761fe838b270a007c96986dd074a4bf44b546dd8cd64b9c160805d27121b729c2d38514d94e2e2ef8fa6a70b19ac5358a692546141433d819f1f4d4b661c9843183b60632108c38b00b64a2c0c484310d2e4aac43e87eb00b64a2c0c492ab256e1a5c10852ab8462) (q (ReplayFast.packedGroup 6 0x18421581a514fb0f2407a84c28f2b1e540cf928514ee19b45b58977074a4e223cac795033e128c27c8187270a4a1402d8a6114fa29fc405802104524b6a53fc3a514fe4b963339388a2230c9c1d9839294ff016c440802104522aba53ec40b00b620e40109381065a08a41c9899107664e8a3cac19f09464e1494283fd0f2a19b453f939116d625dc1d2871310821c643c585ff16de4a4c88883c915be130c18b8a7ca58b4eec5ec5111864e128c3418665082a15747774a7f8f2a067c53f819f250a4b0425184f9030e4b941fe866d263a0e9442092b30be617fc14393a9258a0e4c32e8661065a3aec88853d188ae2e26231864494ff4a149c283fd14fe0c9c251805b1712202c84293d512e12e265c493b78cda0e948c84a7f97120c9c33684a300b60ff4440896f074a1ed43c893bb27aa2d923caca77033e4a1434b8a7f263a128c27c818707fa4f5c5328a6f14da295c2a68795276e4ea496283930cba19841968ebb0be64f449ecc50914d14ede2a683fd050e368c9db879c8f2b15343388a7123864eec9a683430f3a1e542bc53d7864e067c9c284a300b60ff441c8a6f210a29c49eac68324914cbe282876f0fc642b41c5d32f1e91067e1c5819f16754d362ff93bb1ec644fa108c2932365067e1c5819f07fa4d3434b8b33166a14149ea934504224ed45038b390bc64e729eacefd07fa105c58f845708c617849e3939d16714ed677e9323278d4d3634b934ca73f0efc1c9534d87164e7c0cf83fd276a177c2a68b33167e2cd4282939d16724f442f9934c9e173c2c8c653d18b823d8c906534d8716067c77e836b06ea2b3c4d285ad26994f3e02d80a7014a00841df832f07254ed61c58b36a10b177c84293baa73f0e2c533539da7763d8c67f53538bda1e129a1d195226d4d061e79039232b46543c7532d893a2efe24d8bbea5234a444a95321874a4f3a97ec5e314990d061a084caa2230dac56c4e9d9d3a1a1a75dc59d0b4e16b412f438b8d2e0e2c0cf8b5516e62d7c1fe931a9a7317b45094a7d81ea0ce21c5c697033e0e2c53e8efd0836118c20c8483278e0ff475d8b591a722d8a75dc3fd1d7619ac8888a0d0746178c552c7a30f324eec5ae45c98a9e1274335876d0f361edc6bb8aa50b914abe0b782870731444633585bb154f282c1d185e30f461e6455350bd8752444275dca6b14da4c7c2828ebb0ee62afc3f38cfe9d774c7c28287730fce470c9064a7d94fa0e2a69cd31f0a0a1dcc3f38b6f19ff17fc33c868e94fb067c53e4aa7a7762d4a53ec211083127c624e89dc842308440cf8231268527be1b589f0914b0dac4f7465787a2436a2ddc49d0ce219ac98f8505215633fc3b983350fce16ec32b483784ae4ed2288c3a327110e2e1c588a5033e0ff42888a7d154e177c67f8837141933fe335931f25fa3aea553c66b16b6283c98f92fd0bc63aea53eca0b16a220de1d193c28a2329ac4ec8a6f14ee20ec41b8a6d0ce24c7c28290ab0ee21dcc3b687990fce1df46d185111e9214b42958289029202f43a4438b833e29f4553838b16c6067c1fe8b6b16b24c7c9a9876e871733fc108838b23660c0c9d54cff833e0ff4108838b00e246cc9a08303269d2a9e1fe8aa716c62dac5ac931f0ede1e2c90d8b2e954f33fc5a7849d16b62a9c5924cff8cd633fc97e931f0ee62e243e74cff96a215349ce8b2294fb067c53e819f07fa084403890bc94fb29f455c8a87155a12745534a7d94de153453e849d154e299253ed39d14f92a9e1e884af273e1d72452c19f114a0ff434b8a7316be03fc8558b54954b0a1c5534a3382de0e5a452c19527aa084455283a50cd6067c77e83fd114a28cc20d848308c64f1c34b8a170bc61ed4792879127762f6498f8bd2946722940ca93d504222a940cf869707fa0e9407f866b1466177c95787130f6a0a1c38c8f2506720c541cc816f1aee2d62519c66b17ae29345e885e3265922960cf9323033e3bf455280ff074a4f540ca82112786229420d80a7012a029424193c70d2e4f440ca820d01fe3bf450885ff19fe0a944b5832f0732038c0748d2d1a7233e499084c7146533fe0ca801f023a3e640c68cfe914b0ff44525367864e0e6445b818c9483178c50748a5874a03fc335869725820c9c52085e30f6a3c944528287073205bc6bb8b50914b19ac1d287b50f2203fc0ca88a521564d9a520ca39215629029eac19f08312abe1ba89ac954f05bc18a8398954b0654335819f154a177c20c821125224e524b5c18d12d52a960ca866b033e3bf41fe841904224a4455787b51e4a1e44552841b0906118c9e3869727762a9c98f8ab0955f178c4ec4aa5954a4c7c557496b92d60e5a951c78b221549fe1438da2a18b4a8c3c749e18a121a3a4b6c7c70f2e15da36ec5df0bc627820cfc19f0dba25b49df8966975f153c2ff92bc92db25b436e805b270a2cfc533887106ea43144d2496d833e1b744b683a5175d2bae1b58aea975f281c336927f175e2ee49e9c5ed232149fe59f866d24fd25b653386dd8d2e4f4c0cf93bf0dba19ac4b68973128a178c1d187cf12d24c663c187690ebe19ec24d850926314f4e36e819f12a64efe0c184f9277b198c78146dd8d2e1b729cbc327253b1a0c1b046dd833e1b74934929d01fe4ef43358b730bc64e5a9dec19f142d4a7653b86dd833e1b7494e83a501fe) (ReplayFast.packedGroup 6 0x4a0e0cf84a309f20684942888b254a10bc967928314fe4b1653992af8cda2dcc5b393d314254a9602d92e10fd54a0e0cf84a3085e130c0d084f91116016c2058187091202a49be938509ba054c01082590d0a3ce212cc25907660d6a85ec54b0cf242f28aac3a314212a9e1d18a0c8dbb0e8c37144ef809205aa0d0c697034213bc20c45c587462542277c5c514ee067c0d093491dfa016c36e84ef154e3a8420d8297012a120c8d9920906063f0e31f84b700924862553c6dd09de01c40cf81a10b8a4d2402d83fd154e177c5eb92090792454c20d832d052e029c0528399249205bc5ac92930f0e3c943c884eb0a0a4b125ebc19f1d8a4f7c9be4aa7833e4d1c038934907fa2f445eb850526f61fac9049153065a3b9c78383930cde05bc1d489e38d263f0c85644ef8dba067c33685c503424d2402d83fd265e2a9c24c86630836029c0528ea12506278c1df8f1b072605bc1438da30f421dcc5ac8ab109dd278e2ef841b08c6198c32d84991dfa0ff497289e30752455495792b293c7278c1c952838342106c23184830cc612642e29283276a2daa941c1a10b8a3bf41fe92b507260e641d4816f22aa178c51f8a4f254a28da8aac7b525064552553d32f0cda0ff43ca8b6b0bbe153438987b51e4a2d645538b628f2b4d149e7832d0f294cbe1d18a16a2ab4d345e94f558d061574332479587a64ad4261843f035a0e6236ec19f0b8a06841fe86dd0bbe1e549bd93330cda1ed47928b5916c614148da90ad0c9a05bc8698fa68f2b4c8433685df0e261e2c3c2877d27ae2d645b18f550f2943c61df8f1a9eab11b47aa5085818a3e6236ec1a10b8a067c36e937b08622dac54d84c326ce4d24562c23127b52ac6286850517852a6e1e993c892d72b140cf46dd833e17140d0882916d517160d08419033e17140d086971dfa0ff49f5801f065a106c05380a50906118c36e829712d64d1c90491b3079218fc10b85a114d629bc2ef93bb25262ac43c5932e8dbb06849f5841b08c6120c05280a7065a067c2e2869726923bf402d83fd0dba2a6c2ef908507924eec8788a70a10b0cb420d8463014a029c77e843f210a455432d865f273e29c29c0cf150725455602d84c3035a3c6c8aa83bf0d0629c254dca6f0836120c19683fd276a4ad4536839307522a6a878d3810a9a0a1c8788da2a777153487893baa73f169c9728f15273d42161fe9084a5cb197c32d92e4a7d7067c0d086972692016c9f58ea127da01c49bc915327bd4fb60cf81a127d617149bd8aaf14de016c9a48ea107a6130c9ed9367864e4d9c0718398a7d7067c0d0934900b61b74750934927d610cc8a953eba692016c9f4d37509854f9e0d684c2a7c70e641ca82e305494f7e261811109b94f3e9a492b527be106c19393cea7bf4ad420d839902fe3bba9edd3cf08351b760cf85c5034220a436e929127454f2e1b5837711fd17160d085c508314b6e239852a8b8b2abc2e250cb8a9a42f62b390759d6a1a1a557c54d0bbe4f7a218c663094a41d42188398954f46d4283c6550a0d171634b819f0b8a068496d8aa726f64d1c8d98303155d2a9e33383fd154e2d445ad8a0f148214141d187b51f4a3c941d490ad236a05bc32890cb072d2a9e33383fd268a4ed495a8aa706d60dd41bb93cb0a0a4f6c1d185e321794f6e1e9898911d616bc9e6c111186142f69ce8fa5217a2b629e5ca0d16ba2b541d190bd22b54b6e0cf896f105208dc96d534787a64d1a95ad2b5210d4e062ae92490726196c1df92e584b6169a8a9d15326f1492600f832d24920e4c34183bea1970a1c86545c58b8a0e9497250d387520e5a83ac663094a434c1cd45c5834210640ca819f20ea17149c093c906ee4b0448a9367094a041c26153c98866106c16080a7014a0c0c93b896aa76f19841c95381832a4d2402d83d3046e08c475084c306d60dd41bb899711ce041c9b35075833e06544148a41276d3f1e5ad850516a120a61e993450f2b10fc20d80951f311b8e38985078e321e2c19c8a7d0ac906860cf9385250a1e540d0850714ee4adc336931d07fa4c8420a845708c64f1c9e685e127922dba283c1a114ee067c0d08795270a016c28388932555141e1fe83d3250a4c843368a7f142e4f2c5b741a18f2a067c02d86e30342141c9f1928500b64f6c283c3d314fe4a143339385107229c495592911f8e3d2a0d0c795033e1b8c1e98a7f0946130c07a928509f2102c20e818702de016c34485e327024f8c4a2882910561a5c5088a0d1e961f043e387c90dbe1d043c181a50342017405781e9087e11b42448a090a5602a42838e93058641d29f1d38500b608dc9558375102d4e069c2805b10724aac4ec51879ef610fa53fc5550b5215c2371c6670f2a067c94283fd263a1b8c53f895327024c8420a87b508ae118c3c893c7230d4e069c292b694ff17844b246e38f2a1b8c9db93850bc2178c95b8a048dc7067c2519285270a13e4333879502de4e0437192b725211b8e1fe87cf0dc61d4c53f92b784624ada9c0c5e114c91e563ca938114ee4f8c3368511142d4f962848b4ca7c74e045b553e18a9a4f7e9cc8566a7bb0ddc48a53818f2a067c9c09285264229049d153dba6424e8a9ebc3c9252529062ef8a40a7530f5c25f53a38cce46429c0c795033e4a149489380a7070dc452b53818cce4e0a53fca6513b2))) (q (ReplayFast.packedGroup 6 0x4a962a785f50b85296e33b867514b52126295884909d54a7e9ef84be945320a4514528388c2148a93dc321244b045419e4fc38a12141454b4fc1a7423f0a45dc8bb0cc939de1ff85c695873a8c1ca8aad83aa06ca514c6990a363f0453f8401155a137425f84c50932197c33181150ae23c0c1f5863102de28a2556c51b1f8229fc20081110986126432f86630ae23c0c1f5863102de3cac514d22515862ab45508a291cee2afa912d18d0f821db45398a651d5629aa7e0cfc103420c8411981151e064dfc26151bf872a0e5c02c8ba8a313015c02c8396a2a7023404b820f22d144565d4802121af05fc9f1416583fe06e40608164a12719dc33a8ad09e272dcc5ac8ebf165d39869e58e6115bd3a8e0d981b70186083a730c36912392a96849843c94774e041b24401880220a6251818309fa4a14230917b1796148a3c0c3d30829100628d84008e570cb42ac866486270ffc18944018f020f4c87284008dc320a42f085e30bba288a34ec02d0d3910063c083d3154a1004370866d265e2d642e383ff165d1b862008b7288631f3c2848ea288031e041e983c9154a10c41c18e61091a1b842008a3b1cf60e8c51e85f708ee1caa73dc66d232128ee5c285f708f21cae912918c880319c4282840107461cac44fc3ff1cf51cae7868a2288031414338866d032a171c3da87cf1f4e014c1ff84011d4e1e0c906852b0a5a0ddc2fb8603017a227c3a446e18cda06543708a3b07464642370c6710cda141437083a30f6a1f3c7d3919d1d4e1e0c1b583770382483429582d7017a0ec40f7872b0dcd39867308f1321ae19b43e7878316462d04867c50925b53c8e2a785ff222a44fa789c5051e260e8c50283ff08e6109c867852a9e271414338866d032a171c3da87cf1f4e014c1ff84011d4e1e0c9068603233a14ac1bb886908f61d22730c66d0dca222c38987c3255239847a58b6c8f0310c479187811e26294652885e30bba2952789cfc1146728cc2f085e3144928ce52985ef17351e063c08f2316b11e067918aa5086214148c48a3307461b943c0915306260ffc50247819e2646fc23687810d4a28542fb862a94674624282866d0f461ed43e787991d4e3c943c191bf24f6171c1ff8b9d0bee1a3c34a864b0c9a0ea42e184e9050e28ca93dc66d0f9e1e0c2828bed173611dc29551bfa1423c4a8c4c5050cda29fc7e0932f0f6a3a9c5b985c719fe0ffc5cb49f78bc617744fb51538a0a288c1ff848d1cf711cc73d4f2388622a9434c8fc11e4643967e190d38bc2178c5024b83947617bc5c14fc3942617bc5954f239f8229fc7918fc321a6435e1d18a0aa1a719b43da8ea716a633fc7e5c50916813f0e2828fc30746281450883ff27393f0e282866d0b8e1ed41ff8ea719fe2ca27e0cf13087a18f42b8865f0cc24f9c7814f23a5aa16bc446888b1e4615c27a6c6831f813c8e32f855927d13c6e286927a954b2a9434c4e918a1a48325ebc5f90c552a965a7843117ae2d7c5068aa507fe2c92552caa51cd72d8c1b58ad4954b178c1d1866d10fa2a94730c3270b5215543418f030cca015c7508e0384b631b62d1859f17c7119c1f34bd787a610f402a887d07a63c4c5eb863d21c92f5e1e98f130c7a15c432f86591e0605fc79c443180b610c4230861b0a422f2e05181e31e3510c619984308b8f1ed479287a30f32141485691b502de194432685c71f4e0a1c8694bc18a123aa25dec50d0d1d13b60b784ec9733127c7914b718cda1c4c3d187190e0e0ce415b805d23112b1607a81e7036510a623b806108512a6e5b885e9142529868848b4894a32fb42f48a52949314247a64a21a2761e343e38f4a93c711cc8df482990522e642f78a5092d707ac8ce48298bce17a451047eb8ece1dba3cac7950bd21794524479597c617b452846e19f962942218c69903431a5c0d041a59cc239ac1f88c6c8343069420c81a114e606845b9819f034a1b843ca84310342298454d84c326ce4aa23cac6e100e2067c0d281a126923bf43ca8bd517b614149bd87eb0582482431c863f22a6085c2d08e031cea3a445f447958dc201c40cf81a503424d241fe86710f2a2f5c9049153065a0a5c1cc839302de0ea45af8b550a0a278a3cac07126923bf402d8ea108360a5c04a8483058248241148fc28dc31b840d092af0dcb0e8c50946e1834a4d140cf83d303424d243709209086225ac2619367158910c69a4805b08620a5c75046e190524ad49e7832d07320e4c1d4816f0f2a12641fe92a50f821efc3b68ea709da1b847de8bbc8dc32f2c86b8bc0834b1a5c0d08a730342067c94292cf034a4e143708b730cda2d9c59585eb23211b8695b8415014e421c5af86e5065a3bba0d2d2830342067c251928509f2222c967840b270a016c95581a508664b140c38f8325c20b020d2c19f03424a149c284a309f2016c205928325562d7c44592cf098612fc010811702be05740a98a73065a128c261843f00ba03d40b786e11eaa069497086e587260ea49a341a58cda25cc0d286e50d164aa49cf8be48dc3061c0b784a30dc24a7c12c86851dcd1b86336805d12e62d9c0d286e10dca1f0c345918d273f17b452952ab8946222c1e992ab14fe130c25f843f1f32008408b8093018a0cb42ac81530c46191433285af1fb21a141ad83a916be4d1e5a48fbd0fc61f0c952d18d16e5) (q (ReplayFast.packedGroup 6 0x2b845918a9315c3004c1908f0315c205bc24e8505171a1dbc3b987c30eb61f9c67f8a79095e0f2453f918d172d2b861908f0302de2b8459183211e0605bc5498ae18a0a2e343b7876d0f861df453c852b08f246345ce4a93879611cc5228b40951b0c847814a8b9e4a13a253cc50513d929168598f0893df03d419e49ed879611cc798923491831dbc3ad9234917b0f2491a48a587962772423c1832061210e1cc90f70729171e0c185c68ea71cc43d545c7864e3c0a2dec5f70b771e143f0868e8aa7118420a45518cea487c78444e587963c2214ecbd722623d2a0bac7c70f2e15e2009c013053a29b42728a6b1f82299424e83cb08e605d491a83ff0eb2210c85844e580261004533442ba6b646d2009c5bb053a004a0bac3cb08e612bc21387510eb9004e2008847002605d41d1842b147e294c512849d07fe0f2c98b442b87462294215849d0a0a4cc43bf92da88570e8c9e241758cda05d451987cf0ebe10ac5c383cb08e612d489391bd01ea079c02e81b8885719b43da8ea70f9e1dcc5c6842b079627c2215c66d17362b9c2e3867d0a0a0c5c27285bd0d1d05d673d80f786d603dc2f785e113e903de57285e313d5004e2008847032a291400983a313de291a009c66d07061f3c3a9875f0ee627b457c8b8f118222f49878bcd17b6447c18b83cb0cfa3afc75c83ff08564aac0e485530aa2009c07b81750dae004a4f6c66d0f9e1d7c1b58ae315ee0f2c91a4847908e27b4574836b174d27b653c8a8b074627b45174a8b8cda2a2c5dc8e7716f52a2e3368ae106d639dc5774a7994f217bc2f08a2a94f32ddc2f18a18908f2bac5d645bb8b760c9c14e884714da29ac53c876f14e629941ff931e94f31d6c91a83cb14c9211e2008a7915162a4c54683ff0a0a11cc95a88488b770a742dd8846a2b71274274511f971e4c3c5e68eab17b5211e200911f146619b4193932f244e456c9d68846a77706cc0db80c300ed4eb63e7877302de2e345ac515b946619b43e78773064e0e641c9816f07522e345c3915b07962e0c24c89dca44f28cc33687cf0ee610045c7930f179a2f6c95a8eaaa23f28cc3368ba7175a2ee45178b7b074639da3ffc3cb164516ee336829d0ffe0f2488f85bb244d3c9e7938b8ca44f46348c887c1244e286a8b7c64d13b9447e336829d08024ee459a8b3b1666281c58f83ff0bc6171a5c1c555223d16ee1d18aa70dca281450583ff0b75286e5c185e10bc6286a5c6c49d22dd291652285e10bc62872522cb8d0bde29123ffc7ff0d314e7e2ac91148fff0c9c97087ff0cb2156488a8035006e0d823ffc32725c24eec53f8401275a08b49cf83a90e5619bc34387c906ea1ffc98c89a6a77710049dd855910e244529ddc401275a08b440253b5a65e29da9c7d38f14ad4e862f48cfaa73f3f6c11e937f865a0e4a8adc66d17aa28fc5e983a322b5266e1b5899aa61f2f3424e8baca55712cc5d652499e0a45c656f836713693c161ba836b132d2f2e1ba88e6853b0a749df81831452148c20584fd094e028404d80210cc63c12514c097179522de22d840b086d211e10c93e28fbb1f748c6480586ea26923ffd30f16bd1ff602a805b011a026c8b847f18936277214ec51b0802135434c87f1053a146c2008699033e1ff426a88391452201214ec19f064e4b8414e839902fe06a408d92ab006600d40b547f18ffa100426a88470ffe00cc01a808f013a1fc40b4820e8fff100426a87ff1009211e423937f22ca0a7428d84010d32067c3fe84d5064e22dc1cc9249273e4d1c95552498802459414e8327073205fc2548393076622dc28d819f0fe206e49559115249210d480d938187d648629bfc56f108d4d9e7418ddd0a523a2a395c01f09521caa95bc1b32236059a3fec7fd256e3982402d1530a36100434c819f1752445400f85590952046c332880515861a1410c817b042e0e4c9248f81014e4b161f385a0a56f1ff428d84010d32067c26a936f14531ffc95b8a2922294ade02b809701320efc8df4a29865a086495b8399258a446c0b548058b5218f4342843b0e56015488a47ffa2ca2ea488a8f03045a446c51447fd880213549b3937f002e046c01c8037006a146c90393970ffa1ffc402850d1cdd4dfe9b3832725c2146c2008699033e211c88a801f02361a641938ac302f64e7c0dc901b003e04d425493d507d6146c12c937f27014e7e0d5820f091210ea9c0c4d5037210d490c537f8c7a18c4235937b887601b40545367864e146c2008699033e13549558019006600d49f19347035205aa9a3c035006605a2955d2ab1dbe0c9c97091150e564adc10c92c507260d5c0b552e180ae00749f152c59e06015c0d69115087608b476552b783f23dec0ff81a9087646fc1cc848322494aae1939165222a007c2ac84a90cca0c9c10c822d07260d5c514c16902ca0122423c51b108e1a6214ed087013e0a7488a48478802067c21e843700aa190c31e85710ab208f488a8033006e0a12200d27b1452211c2004e7d87fe29aa423c4a3250a060c27e84610f01210e2828aa8880328a41e984190802146c53692b71f864aac0b78f2f22a613745d48e7d1086211c1ff883e9e5f04447978077036d4ade2008a2907a629b495592b582de3c0a955cfc314ca11cc9558a97153a0ffc42452aba55629aa957c6670f094aae7ea850326b5) (ReplayFast.packedGroup 6 0x4baa5aac6830b3d08963ca8225226642ca1a0cb5516ae17dc7ab918d07521f041a08392a2674c348c650f1893a4d62859d3e116753f2e2fb913323190896112930f064e0c8418a8fcb216615345b950b3a76a19a45ac8a53225e3ae27e5c3270cc6004c0c190af09fa146402d90f1013e2ea2591c5f525792ba63c4932a844b3f2c57b8b3f044a2d645978b2316e50896009869716e6060c1cc8287072a0ea459f8013044a140428b841509fa126485985f715d22e72514c17b14512a2e54587b49f972dcc0098697261e46ac5ac8b750bee2d3433d8fcaa3572cfc0098183072a0e6414382e316e214640fd90af251e06cc24c83fd01ea368c3ce875b079e12ca897c67b0cfa2bd2895c5f70cf61434562868ea16b0ecc1da8b709f97143473d868f02de1f841a083989cf719ec286849f225e1a3a5c8c0950a492dc6970801303064f8c78c80190152102c28b928e94b71e3489d4a53893a127c5d148298bea3f2a407c487090202a2371c50d14b5037e4078eaa8027004c06f8b5b0dc6037c0098b668dc71b8c06f801314a620a24f7d3dd14dd20a60098a4113de20a4371866701be004c5b8922513df1b8c06f80131722290433389ef16e329bc75f8b4516a23d4c52d49ef966e27bc5a84a53864e0c8445ed2c114dd1b8e06f801316d5037e5b886e301be0c9c73546e381be1b8c5b888bd064e4aa245ecb71117a1b8c06f8327062a198c334930f15fe294c1d1867d1cf62f542828fa70dba1c4c1a286510ece132c5e348bd96e2037c19388bd0dc64aa25b8c0df0dc60c8453946dd8cd21b72371caaf0dc513ae2e0880f09d51b8e5b8932f117a15342ef80df062a198c33486e29cf7037c3318e7a96e3037c1908a7681bf037c5af8aaf16e13e9632f8c6c96e3037c5b14ac58bbe447a3fdd0d707260e5478a817b0ff5296e24f87cf26261dcc1d490b509d128ae3b18ea7093e143426586930242480a3f5c18307290e2e286838a8a0f195427440df81be2b1428387eb0cd21b9469c85051f4a1f3c5a483a90ee642d47ea47eb955e141a1c5c7c10f7e1db4753838b09d10d06143879b1e4d037e51580df14e50c769c188f681bf2b142838a2b06820cfc2a684e10cd23f0c3388a69093e037c1d48393072a3c540b787eb042704841ad40df893e06541c1927f1f7a05bc3f087e327c61edc3b3821301be132c18e86d922550d062a68ac509c2141c515866914b63f0c52b8a69093e0d047de83a9072a05bc1a287ea86831f843f187b70ece0d02562cac51052282c2f68ac51052141c33890cb16a92b165628b7114160e8c59993c316a92dc628381831cf60e541cc849907520a1c5b891ab0bbe284a8d5ca07141214247de8fa526621f8a5b8c3a30bda060c3348b710e26194c93e4ac594562b144148a6aa0633d5488a4e61a3561efa562ca2b14d628ac0c18395075229a45628a668c9f398453b4507a62e22f49878a2b0cd229dc99787130f6a3c942829031050e193c0b784e909321944283464f8cd21e143f0839507524c4c3498a370c9e2dc298bc8bd10522d62515d225117a4c5c5155339a5260ffc3c38f2509d528ee09a8b4d24fe0ea451d5317972227bc5578b54a62b177c8654a2b967622f451593e0a4370efc17582e70b4122f600988bd16d52d3e18b867d0ed522f65b98b3f261e22f49da8669272922f645e8b62951b0f44862921a917b2cfc45e8b590a0a2a340b783cf169d4c3e2f685df14a54b7e9b48a6a9f9717b433493891f964b7c3d64a2b8bda177c51552df8f12460a95ac7630f7d2d3e5a78b58a3370f7c2ce47eb8fd613a2847d08f084d1eae8cd87aaa55719a473b527f8cf6127c286912f0d25435e00f90d6954f2a9c5365227862e1a043b55103a2061a4a8adc32f27c5447e7cf9182a20b28c41d18fc2958b441456290fea1673c9c7b18694a16328141d18a64a06314141c98399075205bc7d3864d09d13f2e2a6862d055e4b7c79347958f2a17742f185df149528c62828a3092571414284892a9ea714147e54845908a3c9a798c5ff14213c9e2a685c29d7f0e8c50742258306089427d4e7b830642bc27e8a29250539de774913698c70f3c91a4bcda3964caa5c8c1831e052e360ff80d48fd71fac2654b779aee203c2e04b4f9182456a59acf251fa92c8e1ff83d1246a4c543ae816f0f3249fc1cc45118cd2144257bd3b317212bbe334938895d74ce42b54ae987a24d0a572c475084d171e34084ca8027004c0c193bf1452171c421866315274a0c27e48bd83062a3243cc0a5091d21261bc890a8b930dbc47f440187fa3d4a009c401002621f445e44018b92004c20088711179172600985c916aa27bc5b945c98026212434c85c910f222f61908f0302fe4b8476045c98a0a27bc45e85e3152616a431e8a4f0cf233fc3f087590b922b8491a49ef8a0a127419089ef0ede1f8c5c68f4915c705bc1d4927093df1d6c4f748bd8a0a2a4c2d4863d117a2dba570c3fd079210da45eccff273a1f841fe8759117a10da549c50506424b84781816f171a1dbc3b6875b0efa48d429583c907ea11b42b88c63273d21262008849166a21245a78b5f00260c844248f0302de2c941ff83cb26292126200801306423c0c0b78a9316662cec58f850507fe11cc4244a9380260c84781816f15262d5424e8f27064227be4f784b09527))))) (q (q (q (ReplayFast.packedGroup 6 0x148a8c8c1ff26a1460e1958b8301e203b4073835f20c206c2895c203145608ec14c829500b2460c8958021232247d28ebc1b7023605760da815d036d46463418a3aa25708ec2c4912b00413efe1ae8fbf0779460e1018299052a3bbc310517182ae06ca89bc4d5243144565668acf13da2b4a45dc20f0361080e51585570bb2016c2318237047608c4101860b0c1e098488a84130c720b04895806b004202a40c084a709f23b840f081d723d622ea895cf051475447e449881706de214a88ac6392365080e1018698a1eb0d6c51d50d7965e2d644f68b3e97970ddc5e550878a4613e2609c37513652c1e9d58b628dfb085437e4a8188e62a0253cca6d14d6299453c8a66958308dc51d4a9f960e2c1498d8b008407155c2ec846300b628ac34b82370462080c55d8ac108262a7c341861723ea304a54fc69708c6104c54f805b0c42027c010818109f214d49bc90c69583155c2ec84630d2e28ac11b8203157608c456086210b123c14209805b18252fee5fd90ea9e0b00d404e8d81877a0d6a609d09b0042304c0c08d7d80d606d2609c0a902fa14640108b57894e13e2560c697046e185c2da4845908a29aa101c0712366103c16f83110122080c8eb4abb846e08ec51d4a9f88c6016c32d84a70042027c8fa862094771fec51d4a2b8aae0a6c2ea8a2b03064a2c1cb82eb03c64142540c3cb1cbd28ae2ab829b0baa17642318a2b082528ee8b88a769457155c14d85d900b6175403891b305be18e411b82310622023c067897d804205fc0da483f87320e4c0bd8f808ff73c149c746e387463baa1a0cee30875096624e8a8a844b421c84541fb9b0230741f98d7c8033089400c81fb0cc60c9c12c84c102222aea12cc2250026134c0fd8327003248949e58013064e28aa0fdc0130d2e006411281fb0f2a096426283c9231a1f043c4856a84b300643ca93e1044a044412c936300310c7688d81b284b307ec3ca8019244a08943348259063a1b948c8431d8a9a0d0426283c906390d060888a75231a1f043c49137079212fc32d8b570ff50c769cc856484b3489453981fb0f2a00649128225231a1f043c4913707921314088831c83f71e5400c82250026134c4be825926c607ec1a04259802608944be81fb107e134c3ca8019244a19a43718259231a1efc75387c10f1207ec89b83c90ce2130c32d87fb07524bac3498aab0a1a2a7a4bec2250026134c3ca801912fa4d8c960834092fb089400c922514e64b045359203108b1434534483f844a004c26987950032489425c8a3b03f6211441f9363068220fe334918d0f821efc3c4879b1d4e09642a68f23150225f48e7883e9503473c5404abba44a2a769e5831c84b31b9412c4a3b844a004c269801914764d8c51d8019044a004c26992c10f2a0d061bb8341123644ac4874a3b8032089442292c1097248948c687bf1d4e28ec4458ac115522a744be850d26522aea51dc01900260894912884509724c341ca93e307523d549584a2b89a60c72422c013044a134c00c93cb0dc7089400984d30032489418e401980261a5c00c43bb830613f212ccaa90dc62a7200cd2a9064e48949da8795044a19a400c81fb223e089491293b50f2a211433482592656131212cc79500324aa4193822503f6435c4228013022209641dd816f02f6460c51d84bf0d060f2494987871d4e1e447918b6e87770c9c1ca81b5076a43a403b8b910a8d096619381a91e0507ee00984a3030643d200ccb73044a4aa419392c125c21e54422801316b200640888201098213140d981b91126196c1e4843502f601b488a85470a0214941dd846925ca16c490c804904a60d741d48a2b25250066954832721ae21140fd8019036606e40bd901b026a304c48e401983f6004c11292a9064e4b0486b92e1108a00640bd81ad026a224c88a8259101e151c7ca843a80330c9c86b92e100260e549f183991e3206d41da83b300323c548928135101e4e5c2a3846520364b420fdc013044a4aa419390d725c2211410181fb026a4994260865b0ff60d84449804707664454407825b07d64b42932c01303f6080c19392e103520e549f183990766006478a880f06c24e5c023926525a14b060098183250a0e549f183991e3228a428b801922494aa61129225108a4aa4960911b0c9e04440b352c1a58206ca954c0130402193a372c6e514e5211600986971089460e1939316a1eb4a1487a84fc908b460c4228893255121160098845044a134c86b8395072605ec78a813506b64bea8c1c225002648942699183064e193a8c1c013044a21141ca810b09a605ec09a83931e2a48941ad864ea063024c04883be908b4894422822500260c9c8c148458752089400985350a864bec1da903110894cae1e48e76a62f196c51d503182de004c1128535250a48949da930f0cd240c488fcbd50dc62f1a818d0d7044a004c98784d3147619bc5ba911f21f125f69709030908b4a141d4930f27c60e640d98227050e12e43328f550cde499430c884512f94c3625c84bd035a46e2422c8450bee17fc5f552fb844a004c912918389a6193a515d1830f0e28ac5e452c18222193a95ec54d0b814aa68b28ba8a4f7011c1425225a4f60892515c67b145528ee51d8b58a30717dc8c18f9f0d29480e97d8a74a3570b741df5133a55229ca112c22521671a5c0094b578752) (ReplayFast.packedGroup 6 0x45262639148a7b7155c9a8d3db21714c0e981866726a20dbc1d5831b131236644d8535195b62b3456a89e926a20a2c2398e189ee33dc450b5405a31a1efc75393ff1d523d249a8836f275927064e083791255500e6388e1b1c721f4c6fe5401a31a3aa43df93511d4e0dbc9d68f36a7ff27041b78e28a01f051c80753f3826a0d6a9e2c2a3271f18c42ea51358c7a10da714cad30a0a2b52626cc4d1c520fc471650878d2e08ec89a85570ab201c402a9086a6973bbc010848f013e4eca96acecd2052191289ac07100aa08ec11882bd0406421e51d8f05004220fc743c4a703022efc634c55309f92efe27b84f9082a06047774a8994a62efc5d34a81a31a3aa43df91c31d4e4b541ba8cff135d27b62848a89150229ea41fcb0714f22e9440283751352268c4e089ec818b01540628697271e0f4c63485a9210e20fc0098fe700ee182c9a5483f8b521a5c0358231057a0afc74386130c220e641c9883f02f644d434191f4a10f19748fa8ba898d34e3c1e980c50d2e0154634801300ee155c0478091012a2ea484384130bb23f6c15081151d823a849e29376a10f060c251908698d30314515806b271e0f4c34b80550ade08c415e82bf27e61914634848f17523a849ff53f3a7e60e641c9883f02fe0ecc7778622a7e70cbc9f98ba8a7ff028477793fda6ee042c9e2c17f01e606cc0ab8ac2a71f031434b90e7271e4f1415e801327f7182c85c53c5a1ce1a5c80a93ff00254e3e87380c50d2e3fbc9ff80131fce42e49c783210c6243f426f93faa71f031434b93ff0026439c7ed4d8182f60ed40fc812f03c927064e089aa818b1a5c062478182123b02062cd810aaa16a402a93c528023f9ca0183d300ee023c0488095018a4ddc322801f0466182c3c0938f1ea24eec25d93fca8074f14a008fe71b0216a47f780552806486401c93e0a8074f14a008fe71b0216a402a823d0436085c1ea806d28060c24322861114761a0c1ae905b06c1500e053861307ce4f1aa00cd810aaa16a402a823b04624ffc9bb91f50cb64ff29ffc07107a94f166c085a900aa13541e984bd27fe3f9c03b808f0122025406286450c161e049dd93c5047a4efc19e53c5803e3d449e2909ca7ff135425b8d810aaa015411d93fd94763c149f8c68327bb4cac3324e878b52191424780a708b21684931825e9ceb4efc3324d818d2e15bc6c082ad1cea08cc9ee93f127fa01540628309013e4efc7438020a7fb0ab47f38fef0c8a4fee8149218a7bb3f9c02a83d3022a01dc9dd808f012a0314010864503023f3420993dca7e339d402a8d81055a137c08793f1018a0c2404f93f7a77e43f29f8c0551b020ab47f3856f1cea439c2b6823327e24054322833d064a4efc9f9ceef013e188a7b8d3f3167d39d62b78d81055a3f9c7f793f707a601dc04a80c50a3e19147e68fdb047a085c90c82ad00ee02547b8851f018a3fbc25e93bb09e62c1c62889a7135e14241f18e74a7f317bc15c53f78ade36041568fe71fde4fdc0628309014e147c89b53f79b020ab42b78fe71fde19148149136a7eb4eb44cb53f395be2c448c98b72a7e30aa49e590b8a7df463440286a709694fb68c687c10eb22014257849b27d729a49f4c375134d20164028a66a7cf1a1c3df8ea71ea61a4a9efc36127a703b433253cf812602441de4d819b023f9c9e780c500ee0c241e980a727a61a5c9ef53e1a77e3b04743c109067931de73a8c771d0d4f7e28f8fef226d4f4e31f93cf8ade36047f386451fde4f4c11993ab279d4f762ab93db8bb208649e553d39fde08f410b93cf98a226229e5c5d90c1e0a8a9e4c10900413f6e2ab8fdb0bb14efe191832500414cae19493be9e0b00dc04f8f04a3ef07e40f0816a9e633cc45094d81857a15bc15f856d1b02439c10193d10f01080e10185d49b030afc2b782bd046208ec0388fef00aa405434b8a3b07aa47dc0888d810c8a31a4010932b025a0cac75080f29b034eac6c051f789ba47dc9bb4d81a792188c0528eef025a36029e4c09f05d64cc69988020a78b146c251939ea7873a3c729868d1d154efe1958020a767188c32253ad8756267a9d5c2e904c14e7e28d84fd02fa148c234845b0c894e660d581ad02d94e5633c8b6ea43b00bc90e538f894613f40d690e0a7132c441d58ade973f11cc2984931973e24c29adc02127064d6c2355383804202a40fc817903654d6e28d9359830213f29a1d1c306324d0a9a8cadb0bfe2b629a1cb0d0bfe2c2a8e1d1c314e52c1e5838a6ca66304b41ad532b835603a40b1531781aa06d40bc80a8a5f705e408181f9036144ae24f850d1e8143d6895860b04060a6414a8a2b0aae4bec31886370ae208dc11d82bd2052098402c90f526ee00cc90c50f5897a06e40db81d126be3d4407490f4a5f7155c97d90c6974b2e945b1530d837206dc0fc8f50a5f718c4895c23722554bae038843aa5c3198c1ae50d78402151a5d2d26521ad2e86499850d125d24c65d0850d174924ae49589310a1a24b24e0c5090a0a2702968ca77136a0dcc48e52c195be26d4958c36d12394a2e58083ab159d49965588b58960b2c142868b02a257080c14c8295145608ec15e912b14764a2c3108261014a429c1ad80e124c94aa607280e70cc94a2e3419182a4cb06dc074835aa25f19c48975225812a02941075203809207fc02551eb83ae)) (q (ReplayFast.packedGroup 6 0x1ffc0098781108e4b024d8c0c5035210ac34b87ff00261e044d8484789aa27b23ffc5a90c164feca0f8037269510ae2aa85a9147608f43418e02835306a434b8b3f142e19ac215801316e62c442f18847073e428a215c1a911264d4421541a988561a5c0d489a506f20dbc4868f45159d06a621580c503521ffc4e080130f033c141198f450f0250940468097041d270621587ff1e8a137c79f8109046603142ab90990ade402c7a28a9f0a36270474547ff885603147a387ff230217262e489971f430dc44734f47802626c626a89ed0b9226c44c445c986f217224f6c10f1e8e43f48b28049064a05a401a8ec08fff137ca0b832506424f6c2079414835310ac06284d5230227b40098fa11e7e3c1411980f50212012c3ff92f5244a06a496591eb09f54bd611980131e0a50923ffd1810ffd3e86062842b09aa27b40098fa126064bd427b850128014c0e864863d0c6233d498152f5846650623ffd4030ffd27b68c0934313da3cfc11980f50212012c3ff8a9f20174f6c78292ca953f3cfc084831f030649c40da8399076a476c91291610a460d8432d90ae8fff146c87889c10ffe38e4638875704e21d8c4d78f41134d27b62ab8a9f27ce27b49ed805b218e3b0404f93c493db0c840c1927113da06d254fd3432302146c9ff8e3920164f6c1dc83fd1ca22a7c1d5911515a9402ea07813704c6364c8058dfca303043c7a28f47036e012488d81688fff12c425a849d0ffd3e860099404950349c44f6c1d5108510ae34b842a8fbf4e34532442b818a2c1c4f68b3f0fbe10ac0098b7327ca285c2f18fa088573f6c1fe840f16b2127428288c125ea10aa460c8c1263d1f7e4f693b512aa1f7c0098b7314661e8c3cc884796de285c58885ff0a9e46023efc9ed160e4ed44aa8ba5142e2cbca1688470bde1f7c1fe93da93db2c1c4f6931b15024fbe28493eaa63720145838fdb07fa103c98d934fa69e29aa4f6cb0713da201454093ed0a1250c24f6c0c5160e20fc42384d507aa4f6c208918d0f921e0c9f781b903ce3a5c296850927d227b29f7d18d0f821d6440280f527de4424a18c3cb164150960dc81b502125092a0fd049283e508a866cb7314ee2dbc5888b2f16b20a2c33685ff07fe4332a17c111236150b659f83cb165d50ae08a916527c150a630585d49cfb1b9485883a31cf92cae2f785e3165540ee9ed88a90826086481d542789fa509602b80209f432dcc59f8b6f162233fc335839f1f41500e7eb8f512805508e2ab85a90c164f6c2ea94219d6e4d2a9a8d4210aae4d4402d93e0a8430c84a0e80c5283f503c760541d80ae01641cc47df88e61f7a9ecd3d91c893f367e68644a8373d440da5419883210549f38eeea82f43f426f4f47821e3d1aa0ac10f2619504e290861b2823078c1ca540f82fe04240db540da326154c9e8d0c909ee4f4420a51938832106c5c4c483171126c64d889a5133e464c4cb540b94ce48d45355407a08213eaa01c1b5036e033c087820ea7cf04240c081b6a7b3398c3468e66a6973b942d04b5783022d5a969c0a725a54d2616c82df0ba94d0e2ab863f218d21e60488878a5c7076409a4fd781463f5a969c095061102ce01480b299eb0864154414b99ea052c0a08c22a3ef07640748132a387076c7a85135803e08f2740cc711cc60fd4740503b814e0a8a454c5570baa17643068412857f0e7481d428f8b7e0a3a062c0c511520afc7eec115098622fe331833c857f22a40628a7f117e0afc89a8a3b064e01547ee823107320e4c0d683b30986453c32d8ea1006a0d8245fc697117d45c61b0835d21ef077c09a50ab898604445e548bf915203145e581110986198c51d8f051152031402a84c3098a196c25184a51d42137410b8361117e45c2843c67127cd22fe7f781ab035a3d4426281d91167058c26e48a9818a421c34b91c306420afc87b823b067a004c0d6863d24e218c411d833d02124b8c0d680f500aa4b4c85c83fd046647dc45f88b3215622a2971c0551e2201dc0478ec0a5a70ea487e823b00aa4b4c03b808f27c14b4e788918d0f7e3a9c4e08f48a1ef0c840d781ab158649c41cc8f4503f243da15fc6970ae20afc2ab8012a3ef4f240d951c3a10e1a5c062913514760c9c03882bd0732060c41f42bf945601ac038869714fe01542b886610ab20af415f839902fe4d2a89ac6972686004a843c697210d2e460488b9092ab19b44aa5087a10e031402a91c304664f8404f91350546155c2ea86310ae144d68e18055210e1e048fb80c500aa4b4c33093bf0ae2023c9a4913500ed4b4e11993d8a3ef470c26a80c514fe0fac7f780550f024b4c119805523ee4b8c9ecc33d0212447c01052e386764b8c9df47819e7e3c143c052d38466031402a865b0cbe129c2b880210c7a027404f91f9077a216c96983ab10a5470e06291c32687155c2b88fdd271d4b46173826097974b445e588f706f226428e1ca3b1e0a421c0628a7f00aa18947ee932b23862c1c26a851b1ea62a0470d8a17280e2dca8e1c23d042e3f745838fef238613548fb92d117964f6454051f7a73213e48fb8a92a38728ec19f8b070cb60d741b084d507523cf40ef83bd05ba0baca05940323864d0c79885090cda0e8c58191591691502e7ab8e3d1c0231d413689b4a8130bac311540785162c429e2c55704664f124f6c9ed14d9) (q (ReplayFast.packedGroup 6 0x155c2b8820307a608b44238033006e00e41428643226d211e4e08ba90042040c0bf8399036e06cc0368433239a183485c420380ae016404b809920a2462207bc0c5046e1a5c07b415b8aaa109a07bc0c502b608b450d801312fa03dc8bd90a281ef03142d7815b143608b41018a7f0aaa0f24009897d107e00849bb810b277603a426e89ed03ce03dc213c68304ae31b207bc8471f7e3d4c07b86890dca14b43be874f216211cc21383ff1cfa282a07bc66701ee46724f6c1b902c60306060807692fb3c149b84203818a16bc0ad8a1b00262a7c782822d174a20fc75080210216130c1e483eb1712004c53c89ed0372079c10193b512f9080e1018689154e441429690b10efa1dfc239874f0f86109c7a58e7d1421080e9d18b2b04063cc47544b899e8e0c1c5c44a9f818a16bc0ad864f022230c40ad80c50c9e1a149b8822d0ada2a7a53cc30705fe31d250dc0c502b616bc11685570ae2286c8bd84a314f2380c9ed8f0526f24b2c208932b097a2d5c0c08523026203ca701c4a322f60eec942819f0822480253cc15b018a286c8bd822d26e2193c9bb819f004204449ed8b57030210448a585230362024403b4a1b8b5e08b481d88a900b2067c019803701420a1420986392171056e9c5869702b525f68668a168407286c595850d141103de07b8fc082b703142d78f751e5e056ca0690c91f99056e53c80c50b5e3dd479789ed0026080c11690c907aa15c4330865912fa040c7778e1b02b6188c701415ba61a028c12a8f51050a056c0da4e1b812207fca0d406399c6386c71c8dab1ca202c40314fcda73e4f427dfce6b14d93cbe06285af1eea004c17f8a7907aa3cba7d5d13916722d745228b4694f303142d78f75219208b49b88a79174a3a1ca134f75818a16bc740464f953a193a5d2c41508323a1c7774a79974a29e4735836b1c5244527a3c9ed037243d40498b889e5f15c41398fbe9e5309cc1ad4d1f8cc219641af4c758c8618e49ad4b8980ee4eec0dc81d1041d2a7e41f8f2f00423a847944847908e2d8a101c203223e024c87a49ed80ee43a47e6497d9e0a4eec8b28f39025a05e41b0835f04aa0ef2466c6712729207601381c11fd116662cc866488571274259425d82be0a12101d11f25fe43d20d4c1e30779067e5d4820282bb010c06a40c5835208ec0d480c5033e09740ae83d3046210f402d843f2132190c32f85570582130c68f937482bb0f4c21f8485087a28ac0d0909926fa186c33081b502ba3eac1ca425d833e06a4062842b0b5215541188a3b17961a0c08891f518da45940dc881d26ee4cac12e81f902ae0ef41af45538d063a849ee442b833e03142a98a3b17963c140888697085606dc0dc84c303f2128c2528f50885706a40cf883f018a15bc11885530042042c0db81b9030203a446680a705fa3a5c20982c10c8a10ac7ff48cda6be09841ad483fa2ca04448a94553833e06a4062869714762f2c1938111283a06dc0dc818302fe146c2a984c50986055c32d865f06be0d842b883b3229d154e5e5811107d606e4901856f046200844f68037147600d41ad83a9160e421c9328c7684073a849fe8020833f06a40628a3b033e16a42aa8683046247d42a9881d0406233441f82c0919b4aec97a859e907f08c42d4868323ea207417e922523064b2a101c6830aaa080c14a90492306008240ec327283a2e0c01080f101ce06da2a9d38b033f1a5c06281a91796154c0cf8a3b1e0a2e2440e82c100b2458410c8f7505c64cc240ec553018a3b5c98d9224833f154c5e5813d147606a415680c5032a1a5c515900b064e50740cf843b09063b2c32186370582458410c829318a2135454f881d232225f240ec88b0bfe20720cfc19f08c2186c0da81f90a45154e5e5813d03520ab406281950aa60b048b08219119a1a5c41f82ab1e8e024c05180a705c60b9431e856f009213542918c74907f20fc85c86311d0120fe2a981a9018a0b04466829517961a5c51d8f050432016441f919126ba06e241fc411107d23360d480c50aa60b0402c8bcb0d2e28ac14990ab119a432498148cd818a06a45e585530582016434b8a2b052642ac26a8219055a18f4318805907d64d0c4668033240627041c881b4919b2c1c5e591611476016409e8195153e4c5c01a809d11160d6c29185ff07520e4427d908711994c5e0109191262d4d0e2358eef1d0e146a855c19f08c248048554553947606a417e855322be18fc1ea85711f7f198432c8fbea637446426a86430c7e48622a9c1a90d2e28ac31f90c90aa64c0e1dd883ea5eb182c30982aaa44b190c21d518183a23d4288fc1b9036a038c08d50f5a44a3a5c9d945538aa6067a5c4c2310aae080c14a909900b244f42b7802117124bec7f6c4831fd942ae230861b232206d2851ce8700412e2697586451712173c7ff500b8c7a15bc9044f47a27a0aac04980a705ca380a740c557218d31d663a8a9e9c07123c3224c759d024f643468e4f07ea316254fce3d18ea3804673826d225127b604780a1091d2706010817f237d26c60819002885743d485c41a9835210ac08a8f3f223e50aa215c1a9018a10ac1e990ab07a6197c84c442b8d2e10ac5838847a76a29dc50b8b2f169a19b43ffc5ef0f0311cc218442b88561a5c583442b8fbe463423987c90f064fbc29541a9818a06a421586971362) (ReplayFast.packedGroup 6 0x13aaa01cac521f150062ad85d4a7ff0a6c150823e8e07169c381834d0cc91c0e1738702a7fb4aa401053fb86ba0d840ef93df02694fbe25184c127cf13f492584f6a59b436c96653e5852e0e629eec3d3097d4f46207928ea7270f2c2f59392a79b11a4230907aa78b0774a0852ef89460c9c0c492eea787141490653b389a613129cfd07520713c7e784849b1e3d0e1e1d5831b070d45fe24f917ea72b156ca14538d81c6039c27c538b890a10da9c1c60b20f54b8632d92e0a6fb09d410b835305ce097a9bdc1c1017a1b1a9bcc2e505554dd6335878480cb02bc0ce80650d6b1ad40fb5371828a05346115157a2ae0a8a9b4c1db072241929aec58904c14d6e15882c505e54d4e8ab8f16a6a302440528490a6870c6c1c44c0f83ba062a0a4c14903ce33ac60753318892114c66a53218ada090a091c1bf02453f3e0df814502473f3c0914d7b868e35ea98dc57104814c5e10f82e104bd4c360708fc502654c0e16d8310a5c703a497152ff8192083a97dc00b00221f6295ec509252f243c0f58968a5231154224852aa4af2b341b58a64a407096c11e5201a77e0084082833ca3f3126c97984b0a3eb17948edc66919f6192c9c351d7822a3cfa8d7c6730bfe1a3a8c9c65f18d213e28b1d1630d25460e23a83cd0c5646bc91d5167879e44e683a856aa26f17e492b913aa23f156c2cf5115850e0afa883c60d0ba93f2e3cb87e49e8f3d1c49341758a9e17dc3388fcb0d0e09ac0ba47278e4e13a2882c035237e03a401050f597ca439e2f58b9aa19b0a7c14980129f13074402b80d11f1142c611e8f331e2d42ae13a90a3842e097a366c0cd0066078c36642a780b20b840544227854e0a8c11385d2a06f073481b46b380ca1acc09f50998aae17525e6c4790bca2f3284ac7590e7d421e2ad9096804702b40118f90a0ff224c83f887d0a1221d283fc037006a20e41b5885306b60ea43ee50798baa0a1c844505187fa174a81dc5cf0829402e0b88fd49fdb0c641ce83889fd3126c2644de78aea3aa26bdc3451bcd354e01c8037006a35ec6a985751ae13f9639283869f9b14043ee4fc18be63d5a34fc3190d3d3eae0b1811309a93dfe8b386869eeb1d647844f718d0647e27a3c7e11e631e2489d4f2fa12e0a6c9db4f279e7e090277bc679220d3b0e16592969d470d1c7f24e7d80e210f271cc5df257938a62ef8f269c374c849484e03815e41fa69dc66d2129343607091da98eb00b47bf4ba5838241e239cc02d0e712e2637b86af008200141264b2b8cd24d4a561c52b22021a4a54fc6690f09286e1f1803f18c925f633a86868d4f1a9c27248b781a23eda423c4d3098105e60bc8bed0bce2e6a0bcc5dd0bc22e7207bc5051e6d031605180a50c3d018e0628239018a08dc34b80c501ee16bc116884700c60f4c2b8865f0986042c095897d004104ae02a805b0879018e423897d00c6031407b88470b5e08b409585710cbe198432c8179117600845ab88b70a4607843278f3d06bd22ee02b805b09f905e607b812b14fe03142d7857102f2155c03184df154a406c17fd1df18e505e688c8ecd086d04ae2b6812a82bb4d7c1af412b818a16bc11680f700c604ac26f815d094e2d5c0c084fd085e102c32784270a460fac04880472431057606285af00c6193c2138847018a08b407b806309be05e417f812b0c9e057407081311d45057626f864f00360fac28d85af079205749e78047243211b424194091d162cac49583552552052a0aec51b0c9e16bc1ad825502ba029431193c2915f0ddc53842ff8b5e508c9ed90e7085e446490c8047019206d20bcc847018a16bc11680f700c604ac07481790036137c327842707d605741ad93cf26be0bfc93d415da52a09547f692188257008408d805700aa023404b88ba80c703dc06285af00c60f4c9e64063908e25f406280f70b5e08b403185710cbe19840ae812b00423bbc154c0970a4610820aec0c50b5e018c2b886610cbe08b40ae80f7154a01540108103055203cc096851b09aa3efc176cf531d150aa60818aa501d206ac26a81668257040c5ab818101e613f4095840b0a45018e2b6806282cb04b41b0406381ee211c062822d02ba0aa40b2805500b610ec04d809700ae016ca03852101320ef402a801b032a475c98681b50c86053c69d809b012e148404c83bd00aa015c03188af10ed0596062822d0042040c54f80c5045a008408183c902ba211c0b281b303ce1354176932b025a29e40b4827506c10bb67b88d0d1f7e2b0c296877d0eb2502c91a936882cb031407b85af045a008408183c9108e057415480e909aa286c0b2816902ce09d40d5843b08da120c761938305da0ee41758427165713547d54ac38a0a38a41b58a6a953f129c0c084fd21ce06da53cc65b0cba03ca176c16902ce09d413e81ab05d9286e08185af21ce464c0db827d01d205a2176c43b0372120c31b82ed2321057607b80c50b5e155c0ae89ed87a615c20aec0c501ee211c2d7822d0aae15c49ed90e7085e10344f6897d00b64b2c97d80a923220c1c0ae49ed85fe183c322484781ee03142d780130aae15c410183d3108e137c32789ed006600dc01c82850c8648624f6c3270b5e155c2b883d3045a270401083b3076a05fc561842707d627b485c860d0c6e4dea4f6d0e7085e447c77b9218908f004c07b80c50b5e)))) (q (q (ReplayFast.packedGroup 6 0x2ec05b82218eaa31f2098d49119210006a558000824f074c0e88c791ef231ea001c51f1911000600080a3013a025c10b825f02620082000d4b118f200040014041828e303201ec14518f9000e63e81d5190a075c6488003296a5242001cc7d03aa32140e88c7b007a088410f8c8107360e144cf40018002325410b94b4800330340a180b5037651c4a5480410002000c63a82cb05a2527c641949d190101060a1803d295202d40dd81270082001c7b54127a95e00ac01e81bb016a52a47c88f5d18f60b5c0ed8c84807b09a40938c7908fe42ac01e447f84d2024409e847f29473ddc606447fa95a049e1348127181a051c01e412784d252c201ec0a31926453c6498589192a00f463c81df03c2528a01ecc930b1232542c78c8908a63034a53803d1922078c0eb94a518f900f664484c7192a15cc0dd80a501220cfc09386d30e7a0fcc3dd83e5191a322c01e83f10016003c63a8c8705ae0b2c168842f190a320c640847f082952d605182612967162464954b181220122855c0a31f8a04bc85554af829a31f40e9814718f152b663c81d3029a31f2a38c453089e51c2a55c277192552a619f94a78146428aa52c269293f324c60680a3042e527c8f18c8907e2321c2b78f26a947161464254a1814a0f9aa4fc1e7024232140b1834511fd52763d883b52279526e0ef813aa9331ec46415497806e0d4433280ed1d4212a2a4ac27b1925524e1a28c7881930324024453b8a76148aa48c68d1929523e88c8c8aa8fb029c051868d192251f4291512385c2320402882db19060ba464a802d0586029c05180bf089218a436386bf0ef21b5430485bf0d1a322c648852509c213cc63d912302530e140bb4009800e0024094548d9df231fa8f6c051042a47b4a45c26904da012460651dd84a21b3c8ee548998f20d4c64253d381d64f4aa31c4c728c5521e0f185cf09fa1492a42d00d18fd520e2dc82aaa90300cc06580a8a8c30cfc1a9946118f151fe1f98c8d28fb14cc647424b8e660024125547b870606540c55479842e4b2aa3bcc8304e2079c01d80d502da02ac049923f000a513c2b791ed18fe085c13b8f2704bd0b3e02882cf1f2d51366478441289a3234222947587ce3222a39c3f5190d5136220812f07ce3224228944d19211f3616382cd19061f346405471991251be7728c8aa47b09c4641923d19253f860ab8fe0a8db00c42218053017a0fbc6438c8f0506320c9ae946b0e661b9c3848eff28ce11e417c82f704d60ab463f856f28b151ae0dd81bf037a31e463d815901d204d2a34c05319260a0c641935d0eee31f405e84450062070c3999468a6bb0b0c16282c70596320463f8c95043e09ec9ae54698eee31f429481c3192602f43738eff28cf04f40fa5463827631e297ac21704ea0982366c4510d9a324276ec00d04951dde1f98755981a145676e8c8e88ff4c5c16c835308fe518c63c447f8da61ddc3aa86d10f4a4c5c1a98c7922c215cc10f82e1012202940dd83b503aa078c18892bb18fa324431292f50b72325422a860900fe11fc3218c8d0a52145426394659dca322223fc62509c21414209841d08fe190c6465463867e0c2414d90a703b6075463d8c7d28c305147bc521780a2485aa27c1bb0386513c64841ef829a2e24376900d03de31e40ca940706863214a308051009e320463d80e92281518639987d90d56001491f5407849e1f5c3788001280d517e1368c93181a3be480e8c8c9df309ac64983f3181a0a0416a85750096323c0ac8c79068e3b0c77c824ea8bb10bc9b946cd889611146458c8d00b61b32a2dc4f31df93a8e7518c78a0d341a4649545984ea4002a28c1df02725144606945782b2323aa2acc8d28a74074649545183be0fcc6478c8d289f116ca26c5330a45512e3468c848b0b1a34648457f8b0a15faa24c06b037131ae6358c5f07e6397a635c3ef07e231aaa23c1191e7d242e4858a6506ee2cba490c5ef124145661cf831b22b15116a1d839f14bd510e56b83ab161151064f483ab13f5352661981471a9150fe2a5857a9f5f02d47d7543d967e25dc07f8a76a8770e8c1ce89faa4b305340a38d4297c349645f0543981b231d2a1bc4550e65447e305911ea86b0e640ed8392a86719842e6924499d7148415480a8982317ac3c2414999d605246084cbda18e0f72432c11522c92036406882c90bb043c8b2480d901a223443d886f10ca2172653c3ff25652196145805b00aa016402b8061197a329c1ff817110c950c61e9812aa85b0074a16824091331fe41bb883c906322644188a04a84b04d41af4015a2f6005402a801b003a0464a12811aa85b0c0c12142a981360aa2420c669108150ae32e86610b3950a612b82849197018421648c9a096175a45cc311058122c624f84e89137015402c82c08627232c45c88c911620c4c44d541d864e5072a13c05b00b21762a11c4bd07b1437602c805721b91cd63dd873523a1303e27e8c0f09ed41d683a9292a36f10fc21d83c907fa46daa0fd41b052e3e8aa0dc021031246faa0cc40b0a2e13daa0bc55705360cbc84b90150732118c0c48412a82b016402d9014a8230e9c3c2540d8b4e3b942e947a99fde058a356c6ad0f513ad675a8568a817169c2d853e9a7d22d3252ec37514b9501e3558040a80b152c8104e778bbe39da4abc97b01fa255a275c5e107fe) (q (ReplayFast.packedGroup 6 0x22c00d801700021104054873519221c3c37b83a9003e32347cd80cd1906303413682f90c4a1c04644844b191618842b98f931902173c300473588a23224380c59120511b6e00b801b000202ac0e980a908ba323209cc0170036000464a81390156074c85580a88b3316e43008c808273325409c8585026231fc0748c7b009e071c2cc86c9191215d4920868da8be09bc0938c828b33114c227948f191104e664a813118fe00bc07480010ae61b6c34181390b3251c464a8c7b038e013c03f808b0dda1a3464893cd027a071c00b801b000202a42918527040a07d463e459981d231ec1d4813118fe03ac03f801f0c0232041a185988db732540748c7b038e0ea40988c7f005e013c07680eb00fe035c00f86650ab618046408215070a1b6c14885bf191651c404586d702ee138477185848db7013c03f80d70e023e7436b86bf02ee114c22784e119123bf46454601872a0aaa2ccc1c7075200bc0278287070a47641cd8ac91f6218047cb413181d231ec02780ed01d601fc36d833f06b204b41a98665190a071c7f08c89006204c412b85990ab6325439a92bb08a632041c288b711f71b14397901e916f4aec64080170036000405581d301523ddc6468457181a322c91e85bf134104c636d8353190a005c00d8001116e02ac0e980a9191a117422d8130916f007c1308fe1191200c40748c7b0db60d4c64281c701d603b41ac8665067e013c03f9013192a22dc64684450d8a1cbc0e3807f003e407c1d88c81070617349bc48b781d231ec36d833f06a632147f08c89003e09848098c95025a005c00d8001116e117463e80a9019a30340a688faa02709a401881c7009e01fc00b801b003e000422986c50e5e1a8481e8c8d215602a489680d318fa320c809907d055a407c1c182a3190142ae646845b0b0940f6a4a81ba9fc31b6c1a98c8501d603b41ac86650b2a40a428f8c9508ca161236dc01f2956097a161c3f319190a0e2048383290501fe1418c9500fe52cc03f82c3229e324a141c6db00fe0b0c00f85f30596320c141907b1f07098413c8c9285070b5c64282c300020efc36d82d1190217441658c8305ae32142f98f83191201fc1aa915f0b3a3f841418c0c9fc30fc49288c869f6f058c3274f83a8de01fc7c18fb7192a0b4416590aa9f0701fc79983fd1f0632547dbc59b20513e0e36d801f0be60b4485c8c810536090a36dc07f0db6325416882cb1902320c15d8f148db71b6c22e846708d2118c6468c890f9b324464583f328d2303239ac32b01d20d4c1ca46db80fe0b0c00b801b003e000405486db055632041628c832966187418382608db7006c161801700fe2ea436d86230b33164c2cc46db870601fc16180d7000203b425380f118f2106c63d8c8b0c4615cc2cd8c890e6a0a962928c9080ff0b0c00b801b003e000463f82d5058e0b3464a8c83190201fc36d82a51f06187a36dcc7f059a32041698c850f9a0e4403f82d5192a000436d8c91290e129c29246db98fe0b3464082d5192a173c64585b905a632143e6839118f60e0c04480d709c6474436d874b08120f1c5f18c888f9b31fc00082d3190a0b348538c8080ff005c63f87cd191a0b3464082d3190a0b5464a807f0586035c00f800108d232447db83c120c20aac19f832b18fa173429493df06ae3f3c63c4fb785aa32542318c8b08ce32241e384691922005c1668c81058e320c1698c850112035c00d838317520e4463d84e323a21b6c3a584090b7249723e6c2d5192a000422e87cc9ecf0ca49728f549dab0b54263857523b91f461f98c888b4b0fcc6448c930b1e0faa22ac02f042a01440e9826f06863d9c7af8c7b1f6245141678c910382072c63e8c7901d23f84647430d85be3eda147c1571f51092e168828e8197145463e946d1916118402d80010496320c0658ff90c6a31fc2ba8c94849715cc1258ed50126453c1358c7e84974d74312851518fa51ac2b9844503a600c476a8eff012605648a78c7918fe0be41a3870d0e123ec412540018002528464441d3817202f411041bb87e63032000c001191a0fcc60680911daa324a093ced7181900066498001203a3032000c00118fe049c64281df03b6527463c8c7b03763bcc81e41bb9926049c64281e31922076c0ea8c7d016a074c644845518f6013c0008c7f005e06ec186808a88ab11549218c94861b000463f80a3059a0b1ca4f41d3824e32140ed8c7b009e075463e80b503c632440ef8c79293a324c0008c7f0376028c22884c7243a452464182cd061a3202093cc93000231fc0dd80a501220b4c0938c7903b207840e98c7b192231f402780b50b4a1f446418641286e1b9c0fa8527092950de0008c7f005e06ec3998f6b88aa114464a8b89a48632223e8c5a5024e31e40e98c7d016a076463d804f03c23244649800118fe06ec052809104da2e240fa8527092a000463f82d3005e06ec31286330fa23254a1b8708971316940938c7903a631f405a81d918f6013c0f08c91000231fc169802f03761b9c3768733171211442b98f6b19111696a568127a95e000463f834b05a606ec2d2812718fa02d480645a5800231fc3688f6504de000463f834b192606ec05185a51ebe02dca4fcc8119060c3615d830c8c7718ec24a549d83aa077c63e814318f142ae641913d19013dae226948e8eab0294048849488ff) (ReplayFast.packedGroup 6 0x29e400f8c93091611fc2bf448b992600440b78a79003e122c2bfcc8304f23f24195835e8917004463c8573190a324c2c48c9501da01046448453038a01fc02780d71f5a122c64784c71922007c2718c8109fe0e0c15192bb055a4f340208c8908a6004463c81c5009e00b403f80011efa18a42918533191913fe0088c79009e071403f802d20ed138e0088c79009e071403f802d11f5122e0e2912328fa3232202ca792856167432f80f2851f00441a38c78808301040088c79051e07221f4c2dd05c6320c640847f04da485a147c28f0b1e324a1e2c26f18fd0f06642912519010e6e0088c79002e006c000839a851f0a3c28f439ba09a034c6428ff9069631fa147c041067e004463c801f014e099c0e4c34718fd01061f384651922004463c8441039a116464681d301ae01fc22f8c8b00a631d409e8095008e0102094c6cf23b103b6008949281771b643979062802302ec64a80ed0e02004405d8c9505be320c1748c7f04d60bac64282e51902415400880bb192a0ba463f802f01d231ec1758c8505ca32041c2821505be320c23f8129014e013c03f80d70de63ec47ce86d51f2e0a440bb844b0b720722076c0bb192a03b407586008177004405d8c8305ba0b6416d8c85190231fc14786f3073615cc1a191d887370a3c37980110176320c16d8c7f05ba321416c8c81073632241a187bc8737004405383e8851f03a463d80110176320c16e8c8505b232041c282db18fe085409480a700fe035c7ce86d5052205dc2dc85bf0393138420d8c8a817702ec63f94ab01d231ec00880bb18fe0b9c64282e119020e140e48c0d01d609c41cd899e839303a463d8011017631fc1738c8505c232041c280eb0736024c82b8275133d02ee0088093291602ea098cef928a902eea38802f08fe04a400880e918f6013c07680eb00fe1b147b280bb190a04a40748c7b009e004405383e7191215d492040bb814e0b8c640821523ce02ec64441298022029c04980e918f603b407581c9037a324463e8515181a02ec64483f328fe323424a863d192502ee3ea8c92802302eca3a828f192a0f1400d8017000202ec05480ab025232140988c7f005e03a463d804f00fe035c2ba845309fe31f40de808b09c61f5c39d87d90dae324419f801107ca14348168176851f0f1400d8017000202ec05480ab025232140988c7f005e03a463d804f01da03ac03f857f0b720a3c64583c10b22122c33285cd2866320419f82151ebe1bcc7d88f9d0e8a3e5c1488173080916460008129190a0d5c1df43c1800203a407580ed025232142bf828f191615cc2c883c119110a3e2e585cf051e19922bfc0bb0252321407680eb0c0250221e0c3c50036005c00080bb015202ac0948c85026231fc0748c7b00fe035c22583c11922138c0de8c7d09ff1ddc89644e3809e1f5c19f9450878300bc02781c90fae022c19f86d707820e0c8e844058b72156c45b43c5817603b40758c93078a1f5464443c58036000405d813118fe0f1464a945f190652040e343c581d603b405d813118fe324c2bf86210c6a09ac641428f86ae4912141c7cd191902ee05d8269026231fc04a8049038f09bc60640bb826231fc05d83c51902110401780e918f6013c076807f051e3224232845f08ce324427f8c8b192a072427185bf0d8a1b1c1418f650e96272c7af81c704722aa41b58bd4851f101405d83c51902110404a8129190a04c463f80e918f601fc00d84590dd2116c6448c95192215d40e49216817704c463f80e901da00040e986db191a325422c845b08ae322427f868d0176303405a8c7d051e323a05dcc7b03a6323422b8c8b08b632442718459192a02ec80e85a08177145463e80bb190631fc0e98c8d08b232242ba827d13910f160748c7b078a07240de8c9118fa119422d8c890b331ddc64643c5878a117c22b8c89080b323404a83f3181a515c02343c581d231ec027807f088204c463f802f01161b5c363874b027202540948c8501ae007c645828305560e0c8e88c9108ca116c6448c8d07e63034a28812d008d0a0e6458c950882013c03f802f0d8e1d2c36287a50b7242e40e384e31922119422d8c89191a15d41e3860908ea10120e3c4410812101c1e2841d07ae321a09cc44101ae007c233846908c632246488c8b09c647441e38282825304c463f802f01d231ec02780eb00fe035c00f83a9038e04e436d86f70dae04a4220846708d2118c3638c891922322c3a584e323a20f1c1c28599081104a609c80ed01d604a4300c57f192504a600d8017000202a437b86d702721b6c0748c7b038e0ea40988c7f01d6035c00f848b0e6a268464586fd0c023b8c64084e10251268609c87352052322436d80e918f6013c03f81c7026231fc017801b002e0004054848b0d8e1d2c1e38623000216e420484e10a491cd609c86db01d231ec027807f038e04c463f802f01d603b400d8017000202a424586c70e961bdc36b83a901ae007c64887351916138c8e88385190218042dc88b788120f1c380473598f61bf4387c4f908351bf601785b90b9e1bf4640448b891632442288701a0523222245c001205232242228c8d0c42122c29146f782721b6c0748c7b038e04c463f802f009e03b4075807f01161bdc22284431912322c2c891188def03ac076813901d231ec0e3804f00fe04c463f802f0db6))) (q (ReplayFast.packedGroup 6 0x203c17482df05d631fc6418c8528a6488c606403d85863032004c0ed18fe0024648804119120004647803d03a611fc05d8c8d1906029c299839b05be0b6428e8c95190215d48ec8ff7026100f60208c89002231e464780091922005c00d803d037e31f403f90810b3101fe053914a807b004463c80ed18fe0d1c0088c79191e0024648807f01ae04e40bb8c95024e04a401e8c7482ef04e40768c7f0012324401f8c7b008232240088c7900fe035c00b857502ee31d43eb813d28be320c8048c8d07e63c0460641778012324401f8c7b002e006c0008053191611842798b91015104e60048c91007e31ec00080a70272014c64584f30a4904e609c8c83012603b463f801118f200b403f80d71f2e31d47d8813d02ee32541728c811ebe09a413694a282ef0104644807f0aea517c127413981da31fc0208c89002231e4016807f05be0b6464a8c810aea01447b091d881db002464880ed05c232041748c9500a201fc16d8c8308fe004463c802d05ce32140e586c70e9604c405380010a4904c601f8c7b0082322427084f30f96322a076c0ed181a00fc63d80f1002e006c00f949504be09849f88583192503b60208c8907e603b2094c469229503b60048c91017600fc63d80411912004463c802d00fe035c00b801b003e0004646908108b631f405481bf019a30340a18c8f0a66147427084f31916014c1e386bf0d7a1d140128403190e107483440bb802e006c00080ab03a602a422d8c8c8013002463f80ed067e02ec23f9498817700fc63d80bb01da0cfc00f800918fe0b9c1338d3d190201442b9825f002231e40e680411912131c016807f01ae005c4eb86c7207a1cf464687bb191605147c48c7c81db002463f80bb05ce004463c81cd00823224263803f18f603c4077807f01ae007c81b86d30e7a03b47d6805100a6002c6408c8b07ca0e442b992bb04ce17441aa866481db007c23f82210252320a05dc00918fe007c64280ed017611fc64182db044204a62b98f82817732140208c8901ae004463c80ed206e3e140048c7f039a131c016807f1f5a0b3c64082e1024e5242004c28f0176320c0208c89026232542ba8129002231e40e684c700fe035c11080091f5904a60208c89002231e406b82d905ba3204642834b025240da098c0bb1906004463c81cd00823224263803f18f601fc06b800105be1b6c09389d71f5a04c409e833f069631f464280cf076e05fc1034127807e31ec00f805100a632040938c8a826302ec64182df0db6004463c81cd00823224263807f01ae05da05dc01118f207340208c89098e01fc06b847f0176303428a8c7d027232540988177828a275a098c01f00a2014c6408c8b0262173c9bc413988fe004463c81cd00823224263807f0aea517c0454131807e31ec0208c89002231e406b8383072232141a590370e5a41f205dc47f0175049e23185cf0556062420d40bb802231e403f81cd2019022e39d92fb07c900fe05d803f192a022c63f801118f2071403f801b00020b7c36d8127290240346064127807e32540208c8908c611a422e82828177004463c808b18fe0d1c64180bb011631fc0208c89002231e400b801b0002049c64281310882111436680a9225a30343d98c7c8263320c23f803f192a004463c81c5009e0104644807f01ae00047d684c71922323c23485350a45049e05d847f007e32540458c7f002231e40e2804f00823224016807f002e006c00f8001024e1afc3e284e309fe1b543a284c719020e0c6488139055602a42dc85cf19160f1c20484e11721049e0208c89002231e400b801b0002110422280a9191a03348968c0d244631f205dc47f007e32540458c7f002231e40e280411912035c00080a705d60b946428c8106960e1405d84e302ee114427082a4807f022c63f801118f207140208c8900fe15d42298127061a320c23f8131007e30341a583e919090c3609380a7008232240458c7f002231e40e280d700020b6416e8c81190a08541c2834b1daa1ef401f8c91191e1bcc0e986d5191a48cc0bb4127808232240458c7f0aea004463c8127068e0882093c01118f2022c63f8347007f01046448453002231e40e2807f009e022c63f857501ae31d43eb945f190600fc0934221808232240088c7901ae005c00d80010156074c0548c8d08b6115c6488ef51915022e00f8221011611fc64182db1f05022e0b78221061a004463c808b05c20b9c6408c85068a138a045c04f002231e40e2807f005a05bc110830d01163bcc0208c8901ae007c000826704c20cfc195903d206e03cc6468c91094e323c22d85330a390c360208c890022005c00d801f000211042298451192a3244174826701520cac07984a7172108860b780411912004400b801b003e000424582e70afe0c34641840504be0cfc19580f3094e0884220845101522e446484221802231e40e2804f00fe035c63a869b028a0882202c16f00220104a59827708090c363d8804f002231e40e2807f02de122c173857f005a0104644830d191a11140458ef301ae000419f946118ea40dc63e813d1922323c0678537041d0c360b7848b05ce0104008801700360004069830d080a09e47c7457f8ae60104644801118f2035c00b801b003e000405581d308fe1b6c0548c8d1906101422d845704f23f246488c8b067e3bd2245c01102de) (q (ReplayFast.packedGroup 6 0x1bc40418c93225a1aaca3b8c7c807b0044644800f000e303406982c28023003c04a83e6801f002400080811912003c00884651922070c0e68c7d18f2035c6474011810251d2007c08119120f9c0038c0d005600f423f804118fe0b1c0408c8908be322c13684651922451c384800f191a119c8138c94801f01fc0408c89025202246458c950102322422c80010072003c0769125190216fc0208c7f042a004401e82c7000e303413680091f261bcc37d8f9d0e8a1de4148860907061894248841d080e13840b9803e801f022464580530102322422c8011007200f40208c7f058e001c606826d08fe00040989217001e0f02098c081191204a62b98ecc801f004401e804118fe0b1c0038c0d04da11fc015800900021f643eb8005067e0d2c7ae800f18f103b664284590002073c0e08c910a7631f2044c08128c90046647808918f211040408c89007200f40038c0d000251c464a80ed1922111c2268c8d19163e2c88c80110c26404463e40ed810202d681f8c888113002400080b4810300240008089010e020405ac135289a04ea044c089191a02d464780090002513c63e80d718f20734648845b2295035e0ab8134816b010463f8089191a022c01e82c7000e3034136847f00120004040813b026a0cfc09e9406811715d403f8c94810300f40208c7f000e035a020c2170082026401b80ba808300dc01e8007181a00040458c8d1f16322c0408c8904e20102040c08b191a0fb464940418116323401b800107fa0104648845b054e02a4640807f192a16fc03f8c930bae09dc41040418116323401e80090002324c03f8c8f192a010404081c3039a31f463c81570265010616583c70896014c23f8007181a00ac00480011f2e1cdc05a87bb07ca31e40209462816b15cc8a7408b9926478c6448089800e06ea01ecc83192600f40448c7f0b1e457a044c007181a09bc0458c8d190600f401c8089000e303400080ed19023e4c3798f9d025202d4645805b01520b7c16e8c95190a112422a40b581da320464180891f261bcc7ce8129016a022c646803d0072324c0038c0d00020ff42218455190a0b74054881f0b02161c2ed8c950b7e2082094c215016a320c01e80a708be119c6458c951fc6092a076c08b191a320c6498007181a032e9289472816b03b4641408b9906324c13f8001192600f422c808b18fe00e47fd8c81042a190403f8c9501120c4418582dd055a321405a86f31f3a092c1468c8b18f6446464a940128b6161205ac00702523032045c27905b6163c8e9403d992600f4320808b18fe09e4981408b992600f432080cb1912001c606808b191602d41f88c86816b10bc248408b807a324c32080cb000e303404580b518fa12542a08c8e8117014c01e807f192a0b546448453192619040658089000e30340048001024a1254647947f0a82324463e81c30fae022c19f9462807b3224003803c825309bc7c9412785b22022092c007038d032e07680a70196324a076c27f19250226649827f0111032e31f83108113324c0658c95011231fc2ba8c890ae60faa065c63505be0c42044c57322bd003e09e813280173d3c130400799260a040448c951712145463e812718f2051480e8c8d0a2a31f4a368c8b024e31e40048007098e3244005804f18f606e4917400b9dfe3b5c641935d024e31e4016851518fa06fc80e8c8d03a6111439986e7000e131c6488089192a51b464584630002519c2938522800f145463e812718f2407464681d31dae320c9ae8445037e1ce4003922d0e2a003c19f83e5009215cc04982650391001e76b8c8326ba049c63c901d191a111428a8c7d037e074c39c8c8f01123254a368c8b08c60144003800b190204941f282e50b9e3e142b9861d0dd6032c0258c910a52519a044ced7190604a46478c89203a32340768c7f28be0222094d01d191a112476b8c8326ba074c28a8c7d024e31e40df802d028a40fc648852902521bbc37386a10e663b0c028800704d632040918c7f067e4c5a094c47f03e9049e64781591dfd03b628a8c7d28da322c019800928f10226644948d0a2a31f416584450062074ca4a8ec30d42012c0ac8c79037e20643624081839a073ca44407f8102324c03f808d011e022464082190177002401040898102320c2368c9300fe44b463e80cd181a1174319808918fe02ec63c8009000203b419f813a81db020464182c704e211fc2f9846d17de3d7c3e98fb10e1a0bcc15982af22ed02ee1a387b28113024c044407f80fe323a044c5890c4101fe319845d092a320c23f80010a6615046488c7d1ed6070c05d8c7f005e09ac044857301da01fc17582e5190a32041a187db059d01fe30e807f015103b6019803501af3a8c60640bb80020ba42c4827723a5022623f8001005e0b1c13591ed03de3204606805905ca00cc0544081992618cc22e80d3092a14fc647407fa82a16c2020c353289500fe7a88c7a802f30340408087011200fc0208001002e0b7c7cd40418012007402d8c8b1926112c644858723c900fe01b9484802f31f46068c8300221104000801718fe01042998fbb007e1882020c4410002148a01fc5891a69005e040808701124032008c2e905d631fc9118c848013000400d8017002231e40208c89007e31ec004844108a611442258445192a32446458c8d09e6104c764861b18fa) (ReplayFast.packedGroup 6 0x236c1bb89768e6f2ce42ff8b3a8e6b4c145af472fa4ae2cba300c60116bd1cb674f826705d2426238dc71b06711c264f78b6a8993127c28684c88e030eac79b46fd8cea127c2818687256a13220b9c50308e605ca37dd09d16b11be6284847316f9195e2f5865688ff19e423f46f78cf62782379c0b126b51bc6339943e89c7007c74340198ac2006215bc3a3056d034e06984e28ddf0ab4a2246e982a23bea36ec21d26410a3e0a8930c835f06bc147419383b2064a36dc5ed0db91b6633591968daf1184a0946d586564f7a367c66d169d1b363369226856f17b415b46c59132225a35fc3291ea91af696f8b588d37030c91b468d837e05140fa46419f0a3ec476e906a8c7f10cc1eb463b89e63b8a30ec65b24e5069e63581a71cb1180648c81eb12e517d61e892cc8ba3199c3898cfb0f16192c8e745cfa2de33ea200c52b0802139a2e6c48d180d172e2848ac284931a041f1854b049215ea2e0c50907563e9a2d2c6730b3717b467d41d78a0a2b0a0e1c49925da070a0e3c1d7038d09662f382588b3319ac8544591822205b22c7ce610d0d16162698f2c8aff05c454545799dca10da0e9c66b03a515de1d385e90e2515060ed818e8a7719a42a585eb150514de1f58e708a67152c2bb41a7834e39a2294c7592211147607f84b48a2b29d4283cadd06d62dd227fc4ff17d617fc5f644ff8bee17e45f444e388ba18ea245c5df1a7111fe2a785ff0af1119e1d380611d620ae2198c0eb066111662f7941088ab103c9f384a7023111462a593291f964882227c5e50bee2ba4949444d8bb2174c225c2e50c41110e3d5862a888344d408e442f86320e7419c440783064f8a005c35f06c20b9c005440583b60efa06fc3ff01be1702201c5ed0f121c5c99a856687db0f3c86c43e9807e197c86043e58b2e17621e2c2eb03c606d423483bd030614921e0c5031de10e6e237850b1e150e2e33f915d0af50e267a483638fc21c943b6850707110d564a2839f12bd0d4e1d383a114050c3633590ec8317062c0c881dd09ed0b8620f8d7e85b30b644dc83cb136d0b661e789b685ab3e7c94942cf8bee38a2166c451098e0f92161c08d012e0832159c28b01d90abe1f1896d1e950a9e7ff940907250a9618f93d48523038c0c6428f818601d2146c4a71d810a0e5c385ef147d09e62f2916684db157c01f4265803e08fa12cc4770c5509469c193951d9e47ba127c12f064e4c9a126c60b210d092e307904684430f4491d421f8c9a42a2104c5e7114907be23a917683a703ec85441c98392352c0a38c34839305340a28c24838f082429141c38cb6198c1af41bb87c615f20d8c0a304c1069e63583f518c905de5f881a682e717841ff908f22fd00f601b803c82874dc46a44139879241d2098c3fd269904a61d385ef275d04961d385ef00c24ec2076c5dd2549035e2fa862a81070c9c04140cb893e0e2a063c723222902ee0bf8399057a06c205ac103221d022e24d83d1095d022618e8162810742bc04183ba810f103c9c14083a78a4a0a040c1e30a4501fe14d85d8808300842af82a1007f103c2ec402b886e10f400bc0c71f3100463358258801f198432c835c801b23fc1d589068013186431084630bb1001e02a89c0800b103483d4003886601da000c003000a000400482d3059a3214640800718f606e48a04007802231e41a38001059a320400782c7190600340038c0d000a31f40a180ab1f2200946439251192500360038c0d01120f12002c00f225a001c60680cf19061f4400082cb192a0b1c63f800f012a166c28f4001802231e400780ab000e30340008087000a005c89640058002001c015800f01aa0014645800d28c900160088c79000e113c226800480570004043801118f2003c0558007181a034c6468017a90a003464484470892324464a859b0d9100360088c79001e001c222845308a232348968005992a005c64840018002000e0448c7e8003001c606801118f2051c0928001007e000c007801118f206fc63e912d039a32443bb80b4800700346418125002231e400780ab012a001c606802b1f2e3d7490e8fb1000a09341f18002807f004463c800f0156001c6068051009e020c6408c7b24561be2006c01118f2003c0558007181a033c63e81bf201900060088c79001e02ac04a8007181a00ac64281cb0002320c06980cf191a31f40a1803f18fe0d2c0068c92807f0004641803f0f61000601f8007181a00041368041042e31fa000c00f0156001c606802b002231e464281cb01023e5c7c287330dce02540448c7f06961f5c03f80008113085c007808f011a02ea040c00f011e002402880531902322c10c92ca8083003c0498007181a09a4136825f18fd00fe642800f011e002401f8c7f008201440298c811916087c9654041867e004463c81cb001e02ac0038c0d00561ccc7cb86e71f0a0104000c01118f2072c00780ab000e303401580090002323489680d318fa320c1b18ba518f651ec7d74041800e1694606400d80823e5c63a8fb1001a094403fc3f3000715cc0014041801e034c6468007181a01440658c80807f0044123835a8023003c047808d0012004463f803d842e0082008c0111912001c606803d01160b0a01ec03d19060b1c0038c0d04da00446448009000204ec09a944d027a0cfc00780ab07e2093ca038c8707e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c5f88085016605440af8f270ade040401885830d0604f406680ab012a03247f78453058a351c64f8cf3009a06743a48d73069a1c0c63c8ea109aa149c21f806508260b82162c0b308a609d4024809325ea00cc025808d042e097c5f8808502a2057c793856f020200c409e80ab01923fbc31482c507de32640268d43193235bc5f58cee858b00cc13a804901264bd4025808d042e097c5f8815f1e4e15bc53f80850166040401885830d06033405580951fde0d343818c7909323a8426a8527087e104c1708b9d16f22e1445086a316fe19d41f792350a1e46b20a8c10104ea012404992f50b06085c12f8683011a0324640804a820300c413a804901264bd42c1821704be1a0c025813d019a02ac04a8091011a3b5c0648fef00664df40a8815906a23c9c63c856f14fe14942a3810105a2111c1658cdd058a339a223c5471a6e0b1469742d18a8e37541628dde85970134018819d05963a3472a8e85088e1d22165c5470062114c16287491c9d0b163148b6107de450a080ce3d1b72331c7198e231a3611240268bea81673b5c13a804b016635940ac8e2e816709d4024809325ea00cc025808d042e097c5f885830d0604f47f780b3055a4a540f88333063e3d1463c82c502a205649508d2919ae38540808da8858b326c1588d5a8167021413a8049019a02ac064804b1fde02cc6c48d8b1a8a326c6c3815f0c5233c470187110d7502ce13a804b027a03247f7937d02a205646948cd71c92373c0ce881c810b09d4024809325ea00cc025808d042e097c5f88583067e3b5c0648fef010a34040f882ad058a02cc9be81591c920b2471742c5858a0b2c66c8e731ba61b2c0af8d2c858b38bc6db8cc302be3032059cd8b05963592042c2750092024c97a80330096023410b825f17e2160c04280b3058a07c6019821704ea097c024809325ea1a0c0469295063e31e40258f4501223adc0f886651d4a0e52162ced704ea012c6888d3502b20b12059c033042e09d4024809325ea012c046825f17e2160c3418085252a0c7c63c8f4528b215bc09e80cd0156024476b80c91fde048463f87031d4a07c464382d10596367465c8e0b1b62381c0cc8feb0165321e162815f1e7d0b1671e82c51c3d07c613a8049042e097ca2c809325ea1a0c8588f15197642e2042c03304ea012404992f50096023410b825f17e20cfc06680c91fde0ab404281f10c06321c6ef815f1e4e15bc1f78dca990f09d47f7804b01920124066821704be0cfc156860301264bd42c18683011a00cc9fe833f1e4e15bc64386cb07de334a643c3ef1a49180e7428dd919c2057c3658d3083e30b2c042803304ea012404992f50096023410b825f17e20ab42c18683067e3b5c0648fef03e2180c4db8c868c0709d4024808d042e00cc04992f50096097c5f885830d060d3463c80cd012a3fbc0af8f27067a15bc21f84130ba6180c96b41f185960b5c65f8db31c461b2c0af8d12810b09d402582ad010a3b5c65282d7059607c49be81591c4507c613a804901264bd4019804b011a085c12f8bf10b061a0c09e8ed701923fbc6b48d611a7e325c0af870319da3a84013819d09aa149c0f84ca584ea012c76b8ca51ada056471e4ca584ea012c156808501923fbc1648d39027a05640af8d4f194a33e401392289a73365c9be8e549a6b3b5c6888d5f058a35b2688ced705ae0b441658d5926fa3812680cd011c620b447044d01858a0b2c70b4c95992a1c0a34ec1bf03963702027c04f0d3932ee02d89b6993b39742128cd8992b015c7568c790521324e0b8927e9923025c86e83bc991f39a43148e2e991b2d342868b58991719a43358bb299133a842614c87998e36e43658d1a990b39442638e4899072b445a6836f134d32064db816698ff1a0c18f835e98fb127c5994c7b8cea432a63cc66518d7129c0104c6587422b1c7fe899e986b2b5c5b5836f1359309649f895906de25da06dc02701b5107e120855526350b8620f82e1193a10946c64c0d8d96345a5f8c21724c648041204bef86de2b725f6c15101c23f1409a4beb833a1d225d2c55717131eec2264b7d89763b7a5a7c07f08c6425a574ca65074a259206ac043040a0352564c91b06ee29d2554c5351533025404885228533157c14c85d4952b0a6c1604a8388c640ea53cc4a701e5278602c928693af143454c49cb8abe2ada4e4c1a12139097e024809304bd26e61a38d78936f00cc9fe49a1800234441588d1a92db3ccc79f83b892bf293452a8f47149d255e1dc8ba91085040601380b10562036e06d819b02012516332833d01ce0082488c31f1e7e199425d83d880a301440268cba920f0f44862822091fb13c492584c091f71974330859e916f3e6421d489980e22a92410c821172a17bc52648218bda17ac512481fa61e29342f18be4901317b42f58a048fb73c2484a83f68fb3103c83d47d7893e140c7f847d58656400a3e9c5f30ded1f4699d8a6a8f9b19a473b47a58f4a1f022e8c5eb0ba10e2628283888f97244453547c59a0220523dec28728011eee30b907a8e4f05c424e872726850e260b883888f571eac4af47b3845200823d5c3ab12b102b605691788f4b1d648be40f98f4a255c07d80f915291e9649488e301fe23f23bbca5f1f72295a3a2d3750efa19ac1e58473061a14c40ce91bc8e773a9c89f473992a6) (ReplayFast.packedGroup 6 0x360c0a38c5e8073052c11c80a10fee08d44158881284600e413a83cf10e2045440583a70396223c8fa889284eb00d40199259183a097e0a28c2c807308e40a5942301421fdc01c8235013a3ea48c3414b81421fdc01a8033029630542a192068143072c4478239110217943348235105600d401980a11e66058c9a3885b03ce0e7c12f887d08f2449a12fc1cb111e134c43a889310e219d413c40a18396223c11c88810bca044c43883cf0ad61e3c3af8f0910e900e644081cb111e02840478039006a00cc435849107ae0f3423a8c5d03f5083e0e5809f011e00dc0198817062231420f8c3450686355a0e6c9b91bd5072e449809f013a00e401a8033039a221c0e5885326de0dbc1b88839102e1fdc0f8885b076e0eac1078d79183635c46a9863307e635ca107c893039a221c0e5936f1072214c1b7881706e21fdc0f8809d013e0edc01c80371af60f8c43a41f19e663cac11c80f510e222041e7854b218a15a20e5c1cb23f9073604f809d006e00d40e6885306b64e5c1de41cd8396224c01c80370cee0dbc40b85ad0b4647cc2ad8881262a222a0e5c65d013a023c01a80330d2e41fc0e587f7041e13740a141cb813a023c01a803321fa08347d5816a81af177406b41bfa416197c85b419d990a35d20a8c2a1073104fe14d90bf072e198419381e31f02425a091c6810b8104061cf83a112a103c627f8e5681bb044c3dc86630981036613b940a81670f3489c40ab89061224675408587a630c2033c3e31cf101962f391a480a3395c72685bf1c19013695484bb1e71009e7e189d71545000613a8049012a0f9c10b827504be012404992f50d06023401980010b26009c18f8944805b399473883ef1d05009e019821704ea097c024808d01264bd400085931dae03342c4841f0aa61a0c11e8fef004e0c9c54a8c7907aa4c8c21d4027842e09d4024809325ea00042c4841f0066097c04686830b2600b4026823d055a01240558091012603247f780511a9a32d4013806500ce1adc7c2906f077a3712032c41d1979014602580c901ea059c11e82ad009604f402480ab1fde0cfc028852709a9014602880d91f9d0146651819d0d6a380a026c21704ea012404992f500021624019825f009602343418593005a0cfc05580c900a201340af84d50a4e342c67b80dd1f9d0136019821704ea097c0258049011a0132028c21704ea012404992f50002162412f808d0d06164c0288033004219944db80f119f90146024808d00664caa026c09325ea1a0c000859301923204016c35118f2525a014cb910a8d000604282750092024c97a80330096023410b825f17e2160c06680ab1dae03247f78065005a02cc091800102be335c7178dcf1ce601340df8c8f08923df415682b103e23852000c1230166019413a8fef042e097c0258ed70092024c97a8033011a2fc42c18085027a0cfc06680ab019200a46588cd9198600040df93310c52036409f8c750da2014435081f1055a0bda014c1230166019404282750092024c97a80330096023410b825f17e2160c341813d067e02ac064804d005234146e980d9089231d40e581cd1b7e0b2c6e84029824602cc032802d04ea3fbc10b825f00963b5c024809325ea1a0c019808d17e2160c0808085027a0cfc05581bf02a234b46908d170892109401486c1055a0ac40f88d0e82a306fc02680d90d6631d42248c9c824702cc03282750092024c97a80330096023410b825f17e2160c19f80cd1dae03247f78e2d19aa39a46e6815f1a4e1b2c15682b103e2384a059c2750092024c97a80330096023410b825f17e23fbc06480ab019a0cfc3418583010a040403280b3136e15cc09e8151199e32cc6708001078606fc22980d9027e013c63a81230da632ac02985270e7a336c166861b19bd054613a804901264bd4019804b011a085c12f8bf1019202ac066833f0d06160c042810100ca02cc4db813d009a05446838dd901b2114c63a81cd0d3a0b2c6eb4151809a09d4025813d042e097c19f8049019a02ac76b81bf02a238dc68c845328710546026812104ea012c0648167042e097c19f8049019a02ac0468fef006605442298603055a0ac40f88e1882a306fc01687330dce1a342938c8909a9040610b856f12220902059c3ef058a085c13a8fef04be012c0648ed7009202ac04992f5010a01940598445027a0cfc04a809119a2334c657810102be18a453f815111aa208c1ba8f3f10950b1610b827504be012c06480490156024c97a808500ca1114019808d17e2160c341813d067e0254048804d07de0b140af81511a06036463a81cb039a36f46e482cb869a31e45c84151888a00b40df87150e6631d426386e701b2054469142c5888a00b409e833f1b8e06fc38a8733098e1b9c73181518a46149c346410180ca048404282750092024c97a80330096023410b825f17e2160c341813d067e02ac06482411e4e0c7c7a28c7f02be32546e38da7037e013a059c0b302be0fbc71540b3827a0cfc05983ef198102ce222804d07de36d468a81bf28710196042803304ea012404992f50096023410b825f17e2033476b80b3020201946b38d6902be3c9c2b783ef1ac5019601982750092024c97a804b011a085c12f8bf1010a02cc08080cd02a2057c793856f00ca36441f78d8480cb00cc13a804901264bd4025808d042e)) (q (ReplayFast.packedGroup 6 0x26ce5f789b29ab303fc8844d5787422d524b8ca71074a25c26a9c45d0c3d2bce0ed8f8083b349c4845817b219a02a20d6c1d9035a058a0c3c18715e613ec33193c495e7061c27e469d8d3a3cca3e8c67315e51dde3e887769a4b34944b74d4f9a4224fa6a6cad906d629c26a5c971074e28426a4c18927c5351e0c4915a9a8b43ec19e4c5f845627d22d0c5a1263a13dc32d8c5e93eb1b9c168833c93e72b1c1cf89e88ddf50ec37789d8880b10144f985df13e910162f185ed15f5089611284051e052d9e2458a4116cd350e1b7899e95e719d433b8af29a7f0dc448b4d3982fe1fac0db8399036603cc035854323c21aea69bc3cb061934d6252868c9a6328541d18a749a5f2b741b8891a9a5b1b9c637833c9a4f3f943f04d25874e283a691c6710d212c3e50a839f161d34861d389889a374fd4348471b874a1c6a68cc87d030a13f268bc3711229344e6898d109a2b3afc5374d13846a30d2688c36b14dd167e429859e8adb085c13044b78ada12da687c0c10371342e95481189a0f1ee40dc4d058aaa31b2681c661001534062528cf099fb161494f4cf9965a17bc50a4cf7a5c213da203c327080d33ce1938f2299e308b40104cef8c66338a08dc0e7023533b62ea83b3001115662b880850cb2198432f800b01c204d405181df0ab1124e04980a7092533ae2aa8cb099cf4d845334ce390d6211a670c24b0c89008e0a1892b004523e607d88f899bf2c7c2f78a068047338c6388d93004636aa66eccd906b5336e6718dab0332376a66cd161275617522acc55904c2003a66ac26127564702669c12f076a0d6a53dca7b0bde277a668d06106b505a695481689717059c0b480432535290e52185ef17151be629890e30df112de25b8664999f21e47a14cc786f224fa5aecf5316b9330e082868c99830f4c04285710ab221aa65fc489090602a265dc095014a0832457c8af122d2c26507839f16112c2e508839f161531d61d280ff0b3112862508c7493f72a6445b435586aa0e841d389fa99734b8c1ad4227844e175a2cecd1f0b3932d64958377004d32ce2518664996318cc4154caf9eea1f82655c15706c132961d983b501510d961b283b519450d9618f836525c649c2651c361193f0c7c09a80e1067932763198c969933157464c4c9b8a46077427e4c998cbe325e43584c0992b21f427b4c8f87b210da644c2d11e7d07f60fe816a990f224c642c6bf00413206251902a8b2308042c844d187be04842684c798bda4daa233c5ef08cd31be086802098d71a0c12b81650549317e32f859e82cb0cac0b24c5d8216222a61bc3a514dd30c609680208e37126c07f871b096130b634e8f3e890b1214613c3d9241130761908f031e6630560718118981b0c8485f817f0c050d8e0c18321006a0d340f1884281ef0e841d580f70a0a05c41b14bf18f1a471a1c4c3a107112fae1d38b2a97530e7c59548a1822a22825c8c07103692e162828fa696ab05c45aa48a1914213025bfd31726952d563da87231f71064e10081b30326059a591c50d0fb92ade30a8617015105de0308176955b19a48104aa38002058a4f0c4dd21c11e463c387911c51275e0898f3e9397130c25288d493830bec18080a8937308bc3fb49b781263b624abcc6f04190bde17b81b692a30f5c262494598e6051c6ca491180e206dc0bf916511ab08bc010408985020222450c115117d224e32f8426911f197c978404d83b62ab2019c0330099222e0198c88910f00cc4f04881806631e243ec03318d521d601989ca90e300cc79c47b380661eca435c033156d216e019895687cb00cc1f2428d80660a32429c033248d212e0198e74854b00cc152424b8066092a003c033000d20e6019941e905700cc9f848238066506a40ec0332149205e0198cea901f00cc7d1480b80664fda3fbc03324011fae01989c08f7300cc8c8419f8066067a39ec03325951c4601993e08e0700cc9bb46e780664efa36cc033101d1b4e019932a8da300cc5d446cb806646fa360c03320091aee01991cc8d6f00cc89246b58066426a359c03321011a8e0198ee08d3b00cc769468d80663b02054c033015118ce0198ea08c07107c84b45f587a200dc325864d232a49d22e0c54d23fd13b60388e7d036e0ff427645a380e206da2cbd24d094613f420885938d2e0202055c0332182061c85b840f27163c4424480ab04960a7c2eb4553806643040c4840f07220f922a7c29b276e01fa020c03300810eee33183ba8a4b114c1c890c08a1f11a42914453881e00fc2eb855b2089111e85b93d10cbe103c01f936909f500860198020884b00cc1eb90c10312010220fc0330b2d0f0e08283b7806640ca1a8c74b08110d36019928d215e0a5c63542f7a30206e2170c391031d0b4601993c8859b096c5aa40658d0e44c403242cb81c204d2162d3d3026909d61f88dee841f153c59141f78c5e44c434341f3984e05346a641cb828e051461b414b89361662050c54b2735027e1d48fcc813b0e84393407d83ee01f40f9408f89361b6201cc4e1082500de2f585f4806b0c843f54033912600cc41c936f006a00dc1ad83a90396223c7829337272e221a019c1cb0066205c107803910a60dbc44940399ee216d2019c1cb013e02740478037006a00cc11c823511020c3c14280a10fee052c01c8143040e04544388fb3079e) (q (ReplayFast.packedGroup 6 0xfd41f88d86888717dc22149f7897a357a398c7310ead27ce1458a2e818b031428749eb88e62e72385c0a70e15267e76d833c8b2b16541b04983879e2bac97b49738cd61e8c3c683cf0aca19444ee49078a96241a014c07721d200a24b0cbaf16511f463c4879b25262b8471c47a9822236d22e7c98302e22f3a202c6730cea2d1a10fc21f19f5088633a8cfa827304e456d85cf027208843e884051b0a303467d44058b9e08ec56b42218b9e2b5c20282210402043c11c81b30372446c3d445cf95ae101409c8ad10cea173c5098dbf13d5173e2e7904f02722b4424d8675080a08844b98201133e25844f5c69713ee33ea4cfd10f01ea3dfa4b9c5cf02722b44827872f0cea36da4b0c96114ad173e56b8405027208845208d350b9e202c6e845cf8272088420284d315ae267c4b989eb148234d42e749739b7e2b5a2e7c6670f0a1f044be8ad0880b173c202823b027235bc4f485e3274510162e781390cce1f443438d9d0f8210143c289f31b09173e09c89731582413c55d8dbf0b9e30362f189e88b9f28ec67d85cf0ce60f246a685550b5615c2560c973209e362c45e497392e604e41108ad7181a2b4433a8cfb0bc62b044f44c0d87a634d460681111cfa482486a934495af04e48c7878924262b5a6b7cd6f047636126b7c23b13e52aee6df8c0c8fa319d46418c910fa125ce55d813912e635bc6e8c23b13d64e8a6b7d2570bc24e8a55dc973027234d455d89f29a6b361411d8a1394ae0e944ac49f3802627ca4b9c139159a2b5c8498d6e901750c40898d34827304e44058dd104724c1a405c1391baa2d9c50986770cce1a1c3e0880b282225ca405c13904423744446880a9baf015404680991171375609c8dd1046a4c1a6e8c1392265373659d8dcb8936427a6b0d17d246a03d46b04d45a0da35126e4c1ff2891371e02c8055285a0b026e0c36f134536fe11b87fa9b7b018c34c4da9a58e00dc574404d8fd60134010499fa7ba34fc52083d3094613144cf8aa49a7f50c4118863327b93446a18882d9a024f720e9d0f103a504e609c86771a220dbc4168da90d0e1f0411d82391a7d36a634387c10f1236a411a8b6719f6349481c89669b5330d481c89a4905b344409c86770442044c7958da9047620b41aa8cfa9b53344409c867704423cac33386870f8236745b383550f09367611a9315186920b611d85e321a620b469ac3d31a6a130a688c1390cee199c1b58a3b12a61a1c3e08da913b24c5411b8d10933f3dcc7bd8fb5260117761cc9435052104e611085dd0272043c19e916b0dcd04e61b5836f044217741008677147620f46de81391a2229044cf86970d0e1f043e387590f2e36742aa85ab0ae208b467883c9020648d496f818110fa2d5c90884fc82734e7c827811109a604e42624dbd86d629a433b836f24ae35bc6888a41133e36de90f84e49b6b08048878d1389a62542520c2010222134c95b45dd8cee0dbc1b585dd148233ec2f18d13047208ec4c44d13958227624cfd04f047226922eec67706de177455d899e948319dc67d85df1a2629024cfc6890026303411c899e9b672c8432b8b309abf1b9c19e4c69894631a492645dd8cee4c546898d5e8443177447f85dd04420de44cb45dd844217724cfc989133e0e7c67d4db190ca1c4269fc667127e36a44c4404d82fe013442d4a9d8e7a4baa2eec36f1f410dde2f185dd1429035e23c80d686cb23ac1bb89d884430d9456d8365044127ae2f185e113d50d9684986870f821e2454e83651a7e2b6411a8239080a442c56b4d3f8f1234fc1b8823511d608e42f1910b1a2d36ae075833c9b53178ca084d9d94d229c41078a749b230f8c37e4d65a55a2d6a606cd651c35244686e8c0c8d3f045448845918cda1a7a2aec4d30b210d36210834c899319ec26444038746100a0bac5dd02e9046e25d811a859b157416642e183b60b82645c5e520a5191e3338c8a843f191c10f40df8bc2037a05dc32f017501068bd8040904746244114d8d8bd6460a6b9cd4d16dd354e8c4910493ff179489b44298bde10a241cd1891071203e8c4880e841f19fc1074961874627a239ac6010bbe4ab439a494d929a0e9c1cf8960929b27fc1d0894c99230d9464882351aa60d546b982391e8a2c244f986772629354e11a836519220c8487e82391aa62abc6924d8ba73e193632693409b13236c1d388ea9b0b25641d389e89aff28241d389689af72b1c1d089589ae349b45814a6194c22cea1b2cc91046a0d941aa8d731ae21a0c18f82571e7e0d741b0810921ed35c66b88239161135ce509839f16190d9619090dd046a0d94781817f076d0d9611c82351922354c69283651ae3424c98a4967940e0e9c4b3436586421a0c12b83649adf0f3483a4d5394260e9c4b94c91846a3242314ce5f1c5618a47334c918472324264fd4430bda5102648cb67274531f604c8c9095db0c7c341825706ba0d840ef8c9e92bb43741e1495b867a24061158c6e917f044c45f884684430dc448c41d398fa2cc207dc6670e261e2c3c287c10d0e192c326867703a62b3c11090a9120203ec4ad41d38cee1934576890303a625724c8c99107462622249c4931aa535b68aa8a709acf4ee45334d6580261bba6b1c5f3233535861e484ec9abf004c5844d5b8bee1bda5f7c7f7003e0eda2bfc49f0a1a15fa1e1c3c31e65) (ReplayFast.packedGroup 6 0x1fcc389894d0f1640e45d68af1174e2c5407b897a8fe74c3c97e4267a2164a4c5f4425d81a61a64115801511c2315c32f8661067a1fdc9f388591186219c40a80f71169034e34c823904561b9c1aa83b9002a04e454987f511c2315c330833d07b21fdc02c80550132175c21c82670fe6468c069825d1ca51fd6338822b06aa00543fb883119f51fce3388c9f19f51fb62ec88d90ba51f161e583cf17291d561e683cf16f51bfe58d8d9914991b9e1dc801502260cf419286e727120edc16187c48dcf0054089833d0cc208ac09c8699123e315a33bd17b076d162e2f689208b0323b447990ff11dd14861d3897683f707ac5b141419c1a38941588ccc8267152c60f40fba84e092c61d4015802a0504023901b0d86024481880cd03f608d411c82810d2e0f64290813306aa35142c089a1087e4e244b180fa8b03003433b8dc5199a06646d2452186423ccc60a884282673fd409941fb8282011c046895b0282011c04686e6828305041908f3317ce08e411a80150a4207ec08c80e31e06210c1ca93c51ee607542a381431b121a5c0ea9351088e19dc66d8903174247d4697452183f6136a26bcf3304bf0434103d0dd004107ee0a081c99e66437448041418392025c0468207195a05040a187f88283072404d801b0772025c046820704be04641f384bd195a016c02a814103f610f424841c9846a357c11c8c6107b200542908545002a1a5c1dc84d718c224e40a1800d0a4200540e4848702323e64071916d0ced07264b18c6112720d5407a81c88a43135c0d38c2118c2005434b85b10b02162c68544d798c2136a0e4c3b903921bfc07d89291a6e24920e4c0fb2711051e6ba814718b1050634b80158416050404690dd18fa011c12f8015195a026c04b820b0a42135c37f81c922ea218443144d78fe6200c3fa87ed01ee200212fccad00aa015c0a4800d19521fb20a0c23504be318460e8c6104be082c1dc84d7120a0cf411c8315064a1d54023901b012204cc0a088e28eab04e44848754920b0ee409c890524a600040f98ade92130ee4105938918b205346e14905877204e410589390286003447a8909120a24ec600915889af318426b49398676267a495c1431239238e09c800d11ea242449c893b0cd236623aac1391239097e11a825e8dff1bfc0a6814518351bfe6a081471855097e63086ff09be238c373833d0232039c07190c1133e08e41ec820b0a36097c42180911ee6011c0a1892b19b6236a12fc4df0232038c1058b932036097a37fc23918c20f64373833d09ae046407186ff108602440528755168d1bfe63088e30dce0cf44cf811901ce038c86085b904161bfc5c94c1f8cd24e1a0fdc3b9183e07ec00642278a3e40a488c80a7044d238e11c822b18c20f6447181370dce008419e80e309be01ec105825f108602440528879168f011c5a3425f87722a4c12f8ec7028600348b688da952716b49ca93830c16508212fca9304be050c13b8c5495273b5c14092d50059238e105823918c201ec1ec848d026e2a4c08c80e30676137c2dc88e30ab6342c37f825f0b16069a37fc22b04d2011c14080010126024481886ff10860a8a549c4df1e6625b40a0800d1525050619e865d0cc63ccc0a480471dae000404981f322ae05044f448e3891a16c47418ddd1b2a051447141379fea04da630c22b1a59240e49c8d171205315e9e585d298ab07cc47f46ff89ba1bfa5c9c3b909ba050c0068b9297cf47dc812839487e331641f88e489727146c4958e509527123426f88e31c9d26866bc81451b89166699685988e1b0aa401046f3854600220a0c9a1028232846b482b11ab90dee3798e1d0e1a3ec438f8f5f06f637fc0008c3c949711842eb4a238c66342a50fca9309f1258e4b185e90bce179450f496392c6292c2f78b9292c717ac2f68a22925b17a42f68be6898f36546ee8e7126ce3a2c263814512591bfe6ff8e1d1b2a36b437f8e5286a737fc1358e3a84bf0f6461041fb83f6097a080c10106a6258a4a6c98517a22c6c6ab8afc8e4f2bfc4a693090e4d165618f8d0b133e165234ed0dd0d39314e175905a8b7f39fc2df8e1c989f0e9c03093f8983f313c60f83f107ea391a627ce4318a60fcc7204c4ba23240a485c4c4987ea0fcc71349f790ca27dc7ee4c239b1e3f446114c3f92563a2a61ecc73029a25146868ddc985f0f3c5224c219cca3a0c1fa8c7296ff182c9c18b7f2729307e62a83ef18ad2f8e6ee81451b2924d66f285d8923f016c696435186a21b1a471c8e3126a11d448f4abba20e104a12fcc2f04be05146108c1e924712fca18863284eb09d41358abb189631341f78c4891c711cc23c892291c3016c5f748df9dca2f8c2ed4009801217522c3cee50b0e42e246ecc612472319a46cc2e5054519de47088df11c6236446e867704f130ee2ea85d700b6107a606c2bd07312c766208df107ea37e2560cac104d609bc6274ac1988209c46f141f383e60d1c1a18d7483e744346f441cb839607ca13ac2751581261e33882788e4f261c5dc8b1d0e4e2f522bfc3a10afd0bfe7328c7305fe0fd47668e828b7f16fc74746f399ca38743798e3a968f0f9c0d34adb863e1a0c6514ad79dde0f9a560cc3f18760fbc61e4abb84de09d613a83f507e637b213ac2751be5290662483ef189507ee0a38a4103f5097e12f81fa9483)))) (q (q (ReplayFast.packedGroup 6 0x3d45b386710d0e1f041bd8b09255d0dee33882ff8d0e1f043ac87892426298213ec3e30de10856115827d1e66097c044821504fa1a5c799837b002a0c7c33884d90d0e1f041ed84c7187a000417f83b505964bfc5f144c79e66218c3ac80f50416511c60a8d891bba039c8608d65165622621edd0dd063e09dc14082ff076a0ecc65f83d907d6069a13ec37b04560054478821506f6022400a831f09b61a5c79f88010416115460a899f0a3609f4105833f04d209dc140835b00464f3c7cc43618a820d6a13ecbe3187d0856115821509ae09f217fccb9072909f610a801523ae23b41bd808906aa089c1eb8f3f021a1a5c33b84dd106a00b42f98879106630ea10ac01506f60c7c04484db06c2267c1f5821504fa1b0c76380470d2e2a64263427d87ba0bfa10ac361002a08541bd8089050209f21b0c863042909f626d8f3301ea19c418f8c15133e0e541d486970416050c6c485810b1633ea10ac08904560f6c476837b0b721894134827d09b60d84142927b0182024c10a436186f6022400a88ed04561fd41b088f38212238646283b686c30c7c4cf835b06c23c5c32c938e84fb09fc13e88e0842b0a8c10a48ed91da00541bd822b11e33cfc08688ef918a0082476c00104ee0dec1ee88e189b60bfa1bdc01501122574139c22b04e63cfc08288e10042315c63e800e85eb092c2ea427384560cfc134833304e609dc75b8f3f020a23840108c5700aa31f468f815306f508566ff8ce51c3a38ec058821505620bd2471c65902c9008e28d8022906b19c467d8ea916ba3f1c2d28834918f0f6409541a9a6be06a427c48bb9176509a462c09718fa509c09a8d1e9067429c9f9482f87a22ce23facf3f002919ce17582e30ba9022600a831f011219cc34182571922156c4eb93fa8ce719cc79990dd12020222339c85f0ce51e562b3878d0f8e10143434089802a02247a28aed002a0224115879521ba32223cac089002a19cc3ca8963045646646444727812e31f4a1246738e4e2c2467d867316c91c9e393864b0ce62c2c60f47278d0e33ec3e087890e4d1e7e3258c1e8e4f2c3c584913b1615022600a831f01121c9c12b899f25391c9e42f87270ce6352c9d147278d0e1e7c67d408992ba0222387c44d0f8a117445b445388d21132044c4530e1e231c338868701121f02387c3552745114e1aa84532745173e5108b3888a71e544b18453081e196c32c870f0fd902264b187590eda022439385e917622f3c2e787f48e4f289c51c894b246a05c41e487271aed02263b687590bca17b40448a2d147a1fd66bb87f52469114e4b18795002a20cc41785e9118a114a417c015105e114a419c5e50bda20cc22948d98c561f4623687d0811302242f285ed02e228f245dc65f1175114e207822b0fda0edc43e812d1a3e42dc9a98452918f231c2f285ed1401231e4fe85e916312266478917d11d9217e42f85e90bda2da242fca150bca283a211c31b0cfa19a43458fa708461ca4280849927824d0a42ec66911ea24cc2f68b8490b34e4487345218a42285a364d1190d9242720fdc91d03f625da1d3c91d16d625dc50b8b63169a07ec1d38c78906b3f1c51885eb143920a65b98829142d209e28085f3037d1e7e3e0879f1a4a3cc46a547ef872650d41df47bba23240a42e9470f803e303a30fc93b0bee24f225dc92d14aa179452643f18982196c7d2437190ba285a187c18501e50bde1f88e448283156c3dd8934826f2c6c1458a4c81e341044fd40898bca17b44a740779f6a3b1c02380770876024404a8a99097643ec38740779f6a3b1c21f401590b21a5c00a405180ee0bda00ac05110c60052028c0510112186409c83b9271208e40784089802a022419e8115047243f40288c5f233204dc2d8861e826f4e249459443001a19c401b83711599022600a8661284e317a03bc07701223d42028c01510c600541dc8089046a43f419e8239022a04dc62f805900aa023404c805123320c3c3f79389028220d23f7c05500b20ee442f81410fde0dc4413485f8ce245d49459443006e217a42ec39f1621187e1dc84db1ca504de00a8089067a045411a823921fa04dc1dc827709b607cc42b8c5e8113022400a8c5f2092014604d80990272187c02840898cc6005442c85ab0112317c04680990136219445d804707ce136c1ec81a70922466444c81390c3e2172044c10f04020222431d0dd18bd21860538f8680a3016c02c83b911a64e24028485d80b20ee4469883510ce235c9c48e0e90b3200400a4803977227cc58a480198be21748a9430d8f460c345f889dc8f8b024c04a86208eab3bac5b5402d834e0a0401640d395a20eac5814015802a257406946ff8a9615a2069c23501a51b9e3f0869281e316c407840dd8eaa1f145d940d381a61a5c11c801501a6037440088bf0dce1e5409c83550c8e13fc9c486fe900322fc8cc8bee8dcf0054400813901a622fc32393890dce22fc323879506aa1c4c3ad813915de2ee497b8bc6900323842ad822b0fd9037611c801501ba258c1aa8bef2746231a37fc7b51d4e44fc37f40dd802a200c06e88009007005406984d31003258c1aa93a30ff31d5477547f587921c9e1fe802a8dff04e45b746e796362bf45f2831b0dfd097643e8c0e81a708e411586e706aa0054069938904ba1c9c3f9c70d00361fda393c6470e4e) (q (ReplayFast.packedGroup 6 0x29a41d289688c132c848fc8b1e873721244d142d3921604f43ef826912ca21b44348b2516420e6c8c686750a124e8c3e387bf1e1a1f7475484971e16177c3cb876305ae4dec0f481ed1f2e1de430483e307160b4c2674995965228845964993963e256c590497b92ca2c7c532897b16411e963d2918c9227244c53648db998e236a4c7c55b10552636534836b15a10fbe5eb83ef2441226644c837506d626624c5c0a305c60bd24bdc0ff23f125862f9870c92bb2adc2ea495b879e1542157c5f9055d226644c8992929f033424848598ac221624a6c0150095248e1e98922869700743d942d386960b4a2acc3d30ab1036606c85b69297179c8d04943a2ca341a1b1d0dd06c525060468c948b2f0e442cb493d8bbe31ea0d6c1ab0359149604b8d18888f108401041c58a4a111a027c1c5009d24ee0538ba48c831f7c59745cb8cf6172a169c2d30c8124e602b86d0855f19d415742b7850e0ada49bc2f108cd24d61e4888a9267042c20f46bfa2f6128c35f8cea925b45ec251882a924b4d8c53949219e1212d491a8337152d247e2f485e7140924662f99050921326bc1ba8a7092034b24480481b907a0dd440d4901880a33ec20290e50d0e08dc3e392d70f2e2402483c3e319ad228e44e88a2920317844b08900920b43cc86a886b09b9240e6098a7491eb1a1c3e087bf0f363a9c47a8cfa92032d242f08b2091eb1a2496792c919e625c2477ce1b2745088e32c866106ba23bc096822291e70dd44ec48f18d2e16d2477c65f1a05002e839800a91db0e8c9d148e18da21c0c3198021097a34e2462c2a1033d09663e386a50f821d3c12c488f911e27942f78a8491730e941d18942914329744cd899491330dbc52c488f8bce17a44ed486388d242e2356c6ad015921760ee80a88e1f103c387920a8b17162c9d147a781fe277a12cc7a704b20ff42f990b889af405c0dc417586f2246448b817512350a8e0c8818f003e028c15184d6906b505409c4833934a0dbc567482993022c5c07b8af4900f08bc168405180a24eea1dbc3b71369200e50685e316bd163e33a858e8447088c40e809904c1200602a808d11711fd600d84a88fe7446481485d68f232dcc2f18a168eab25044de8061131d1c362ad940c8de7172496043b7876e2dd2378c40d01511b0e00a93fe8cef041401046738f22484a323cb2f16e60ffc5ac4599847616da2c5c58b16f217bc516458b8bd2179c50c458198e644a46724455a72243d21edc9f711410f0e00a89b2876f0bc450b43a7850e0ff480a4263802a098a12fc65f0ba508e61178d2c846b2b448058ac68047008c4c685ef1375081e31988468113022451285e714a9008e2f485e713150056011820721ba0c8400a8257253a3cfc07083b6840f008c00a831f0d06095c94e835d03be31f41de80a705d6081c4478c6a840f0c7c94e8683040e0d72115d00b16b1081e0ef8ada826f25dc1d08b1080ef31346248a40804701dc86e8c5f002a01dc11a8f3f064243741d3807721ba0f0c00a8207026e01dc34b823504563cfc12f80230a4208e41908119133e082c26c8c1501ce0e5486083a90a3649946c98ddb1aca0514466885d126d081e03b90dd18be01dc00a8f3f046a0c8410390dd074f3c0c07183b6840f01dc00a8023047208d41158f3f21ba04dc12f83c30a4212ec07a8119182a039c860820684e70a6c2ee410da54e177c96e407780ee008c00a82351e8a3cfc11c8109045623bc086869710010856820843a821b2dd450b8b6b16de2c445b9913b051643bc167407780ee085411a8355004604343fa80f5045608e4323881f0d2e1c4c3da82730eb63c943f985810ce616642c542738c8e0e9a086c077042a005411a813700461fd434b827308aa082c26c851b24ca07ec6ed4077842a08ac3fa810d00ee1a5c38640778fea08ac1ed8215026e1a5c08982350046082c26e80770a3649946ed8c6f18e2053440343db802a19dc3fa42158472008c1ed823504290f6e11a80230fea1b0c11c8647097603d41aa87130eb60f6a361c0150cef044c08688e08ce725ec88489808b172e8c5d3900b1759160658a9109162d05de0c28a78826f05dc4318136840f191c2cc87a3176a2ecc52d8bba83934d7c83081b4826f072400a823502ee33d479f80f50472475c7a2802307ba037457b84db1c22200c09b90c504cd07260bb80151e8a23cc79f4177839205dc11c8f33004603d410341c9839205da2a0c6590cb619cc0d44177804605dc11c823514660d542a08b6b0cd21e144668793079a2e5c5cd8baf170115065b584c78cd20dea0bbc177046a08e41aa80231042131a26bcabb18ad131e32387a30eaa1e345f0910b16d505de11a823900461fd407a807b0226131c410869702ed131e3fa801502260434462841f046a08e411585b1098e1bcc049934924f5131e12982550de504de09b8be487b72d348848b3e86f73ba41334177841614840bb421596ea2dac4148b6e82ef05dc50b420796d62dbc5978907167d05de4bb8b2f03f605da09ac4130bad02262f785e91739008e11a82390112008c2d68c91002a1a0c12b911e8047085400a831f004608ac7998f0301c6081a011c0890d2e00541bd91d7067e09a41ed820b09ba131c02b801b00aa023404b917b008e04d401144c792023cfa1edc01513ae0dee10a80151e7e) (ReplayFast.packedGroup 6 0x4bc0e4835a84ef01c43d48111107e443c0fc84d7060646cc11482770f66067c09690a706b500de0b38561006e16b450a85910f5223e68c687c10f1215ac471c3cf079a2c7a2c8c0370b5a1a621c4c1111b9100de2b085b10d2e164401b840513260f340e940378b2213542c885610b620c0c00a840502ce0a0401b8327152a4e6485f40378d0e1f0433489930bd600dc1c48a668b23059c2b085b1002a371c34b81110b2209dc46cc405262a1e568c68a250f7d1646318829903a30f5c4454167802a059c0e885ad04ae09ee56485e504f646343e087c70d4a17442c889248ba317942fb88d88b231794341855b27f60c9c96493a284f71ce448583cd0ba244e41d2867514d107462b085b10d2e074400a8167115e152c20287390416137448986870f821f1c3e487590f2e1e0c13d859119ce0f3c97b851d11f212d213dc24704f615ec1f1929718660fcc298459189ba0fac45788e30b22279407b4591996a146c7378de71bf9074600a8167115e152c48585eb0f29059e2b081d102ce16b42c888c710f517d638686170c2a1b6405489c100de03522c8c015132628c496385f512fd059e2b085b10d2e059a0e9c68720ea1f045a487591e122cea0b3c27702cd009e202802716ba152c0e985911609059e00a81d10ac216c41818a39118e238c51e865902ce334c54a829b00de0bd20b3ca3d0cb2196c00a81d10ac216c451c88e3080a1a1c3e0875909aa231c3d9812d06b60ea479e93cf216e262c1de816701ea074c3ee84b1126128f60b28a3c91c7101434388e30f7d28f60e885611472231c3d94167825e059c0ea835a9473005420281d1132628c401b92c6946317444c941d183a21a0c2d6825710f6016402d80970132026ca0e904b077a0f9c00785a6945b029c17592f0944f095c7a692e10652338a510c4a3190921ee12b868302ca1eca1acca1523b507462b085b10d2e21ea0c7c633192e05741ac802110d61f540b18cbb2296074485b818e82bb18cc010832b025a041c0ae87d491c723d42ef8a2490f7101434387bf0ec621ec2b085b104ee4c544718a2490f745ec43b8889225621ea471c28104ee288431888e2944b1d8c753840516be2d245b68fbd0a120f8c1d48213099d238e30188e3212d288611487b310d604b40b1835b136e4182169c4050d0e1f043c489710d1217ac1694971a3b6442c4b8499596c22cf46e58b4a92eb1f043c487dfa2162ce23dbc4050d0e1f046d987b70fbe26523dbd0bd167112b63ac87170f1219a42b4933d066a12b43db482f92ea2d2c6ac8b3c8ef300544178ae9258e1f7c3bc482f942a265460f8eeb0a9620ba50ec4051b52476a50cc01f0652094c8b84a158bca17ac596410ba2d2443c08587b29427090c10c902e940b10ec2e985d900da221a500c17f073127de20785170a3210ec03680a9171226be32f841f03024302229c4530ba526ae1148c5d0f6526860af8161221d0e261c48b008a1f430c32f850e93331ddc361483d96ae111a3e8c71326da307a221c5f721f2110c3e887e08eef05fc08181b28de3103422e84368d87175415080208b4b17542e990cd0de1143e207920b27a2061c2874389873a1e1211ac9f70fd503de20793ee808319a42b08041027203dc00a8c25134208d4632836f1a864eb44d48b55071217944d58697136508d602081390ac203dc4d080150b9219c46bd8cfb0bda27a442b89b881ef04e402092df0b4a3efc282823506d6254c07b918d1d521f743e085f307522fac79789d8846b01042d28fbf046a4b7c2828139231a1f743e083a9127225645f589e8846b46343e0876d0469169602092df231a1f0439285a506d620f43bb86d1019626322d2c5a514264e8a2d2c5e50d2e14521aac5ed183d01064cc856106aa04e436185a5094643040c480408d8704e43fd90dd0d86154c136823e8b4b00542d285150bca04e41aa8671133246642a98e1b19f5169600a89990272103c1aa88bb2706154c6b98e1b142a0dac2d289d8884709ac77b43c3878614521aac3550ce2108c00a8c25136631942f28cfa88470d5428a92c923e90d5609c88bb06aa108c3fd89b90b91108e4cc8139002a108c1b58a5f0756209a211c999002a108c8278139081e1a5c45d84a3213a430454c81dd02de463412587c10bae1c941438a5721122b1a211d18d0f821c5c9648a57158e256407f831906710d5609c8999081e4e0c1aa8a05002a28041b78d43275a26bc2118988940327a42f6899902720d5420793830cd21e8c3c68a00940b0d5409c8999081e4e0c6b98a1506d6297c50289d8942b16944f44a058756108e2f68422904f3d5c41387dc94032b6493c89e881ef297c53680f714d508d6569823512b124e614d909112720e5a3bbd2c90eed27f614d87ee884b152c3eb40ab884a02aa4fbc2a1101d27ce12585d693cb0aa42a949df997e42ea4eec4dd022e13024cdd3c3123246d22a9c40f00fe153c32f85529333266400a899b13b526ee14d90870c2e1fba4cdc999002a04e4612899b137631941909091217e0a6c79980e30fde0bac61d49db9b822b324ddcc251b0a0dbc69049a19e661b0c19085dc8e77442c39d87869333266492b499b8bd60f3477549998ce225962f580b2922b0ff48da486d8cea1a1c3e48783219d21a61fe82870bb121264d6837912291f7e33a80368ef3))) (q (ReplayFast.packedGroup 6 0x46445f86711e7e03d41664037801e0bfc1778f3f006e15844a684db18e6039c341880707b216548ef40e7806e0bfc007894d1e7e0bbc26d8c3d18e604641798697055a039c0ca80710b0209c448d89ff122d039e17f800f002a236c33882ef262a039c0ba921f167627148d388e881cf003c17f918d0f821d6417982ef1e7e03d418f9447182a039c85f90c102ce19348fa8b3c85e70bfc179800e85ff30b400742cd92ca182208cc00f002a046402c805500b6226c6eb9225001e0b34179c0150ce225941cd4119801e08bc4fa8119001e0b34338803705e6082c26c93150c023772179c22f18de3cfa08cc00f045e27d42dc82cd001e08bc79f801504720464073898f114d0bbe11c800e859b003c16682bb1e7e04141778c3b0c721a62177c00f1e7e044c33880f505fd0b36007889b18590b2634186d306ba0d7c12d8c3084f7133c0e4c247042502867f78049019a10fa007c00f006e15840508ce709b60f3c1ec8e648143003c01b8bcb0142095c34181c915921794362827b0ce244e41e489aa84f7003c01b8bcb0142095c34181c904f502860508697001e22bc2a58ac90bca3d2c3e087c70f121e5c35283ef191502860078bcb006e028434182570d32072688f8aaf124902860078037115e152c7a587c10f1202840e48ce68143244c45784dd0d8a2f2c1f58e7107c60284013c20b252e3772007c2c90d2e003c40d8027006e4fac33a8b070a121a1c75487dd0f821efc2f983a90f121d8c16681c305de201424292d725260f2443584c285df19d434387bf0ec61a0c24d8fe90b1e0f7c090859c8593003c9f5881b004e00dc34c85d1052b1a0c2698c9918da096c64e427d852e4dfa13cd18d0f821efc3c48ea724262d245af888d0fa6167a016c3d91cf9003e0138257006e21ec2138097013250741de800e804f009c34b8027005a15843d4827884e7095417d8284805b10140138037005a4fac34387c10eb224241f1827325ee2012139c4d30a6d00b62028027027a00dc156856104d200b420e827300aa016c463812b0876134c1e4846d19ca1a1c356874284e709cc13cd18d0f821d64202827d04f24bdc5a5427d8b9e2cf206ac48700de0c0406a4273804e074e1148cee805b009c2b082290ef2134c0e9808d01360f5c28f84910059074e677802683930f3c2b440f3887221ba013c561080a009c00e805900360154079883f1b8e074c3438a9d23661f1c4ca846d05de1a942f2862e81e703cc01385611b8d03ce01384050d0e1f043c487fd089d009e0138b0727d6101434387bf1d4e03cc96b86f70bfe2422079c6f71f7a17cc1d48299004204b468f8cdc80d305940104027880a00dc079802704e609f40388069231a4c545a48dcd16bd01a618191b300e210740ca8269055a2a5414a81c909aa38ec6728e5301620b241798f8d00d109f607980370ac213541ee88e31cc909ce01380f3080a1a1c3e087890eda074c03889950bca25d486d83c92276159c3288273262a2db2139c071238a1ecc08184ed16a5074e50a87b6804f03cc2028027231a23d40e987c10d12177c2b18a73095a2cea013c0f30ac209f426a8027081e279411483d90f66149443e8437143e41048324027a31a1efc01b851b1d16009c19390bf04e64a845c5427d943a17ac4bd40f3880a03cc08886870f821e24274827d11b24a4c129893489d303cc34c83030712044401b84e9221e46cc0fc8295197e3382274c0f303a304440e842d387ae43520e8c56104520742059c6870f821e2488580b3165103ce8c687c10f1203cc909827da31a1f1c3cb87951692091c13e8b6c81e70b4c34c8303006e03cc25190c1081e42dc4f2818b030a2a648208ce081e746343e0876d0f1208a431987b310d61b4c09680f3098605bc1e485690ca2152c5ae84e916a505760ae802104aa0592227ca1512e110be18f801b0e4d00de01b842f0ac21a5c2db442f885e00dc2c8858d0c6a3cfc227880704fd229e8c687c10eb203d418f9447133e229c3ee83a906b6347c66c8a60914f03d4280938d0c9a24c22c6c31f045e3cfc04b809921ba0b2c1de835b06be1634130463584721642217c5911e7e04140898f4501ea10bc49e805921ba226c0b3863515de30ec45391f9115524f661685908c9b45f48848b408c2f19442b44591806e16449f585d192b620122c8c0371036113c9f58b07127a142475492d70be612162ad82991961113e2b080370b6510be01b85610b6d09fe18f8683133e511c94e80e70b0619920b3d26f23f235c2085c683253a0d742d38065825e408a01bc27f00ca059c2b0810b090a00dc0858015159200544c38ce6821709fc34b8015006e059c13f8065231a1f1c35287c10d8a15842d88ac90d06095c2e889250e1a185c30a86b5021509fe01b8167002a1b14489827f19ce0f3c21785ad080a22bc343854b1d6910be00a85610b622b243418257179a472c2f987c10e1a1a1c326892484ff1374050c2290e05019601b80151216005401b83cd00ca16b405088ae80cb005401b83cd0ac216c4564868304ae11d4338844f00ca25844924037806e059c2b0827712fe12142b0803702ce09dc463897f0402443c08180f500e216c43418257231a16443e085f50f121c5c00a822904fe484c54e91b314e61b642178293161925fe13b86990c7a309a2c8c0a319a6) (q (ReplayFast.packedGroup 6 0x3c00a803716e6285c2888a76806f05f401b806501f6196c2528633049e063478340fb8d3201940be8037002a130c36e8327001e499400a85610cca19bc121821904a6175466985f304960e4c02183a906ae058c1bc81e70bda440c5234065806e1a64007817d01f6197c319825304324b8430e80650ba903ee00a86d30ac213040ae86590cde03ec129824281f7005428d83070042064410c85d50be618e43188285008605840ac80fb03ca0ea41b083799c3619a48b943618bda285a183c12d06c21f5201bc037001e05f41398307069e158440f80151c3603d406542678792099a1a7c4a310ea0b4a183c4a3006e003c0be8273002a386c334856121aa0f24155865905a6207c1bd42d3a16e482c01f90c11532077444342ab802a3202139c0150d3216b4449827309861b7421341d197022e3c589897920162e1a065c6690f461e34885809f157d00de0be800f0ac2208400a869903a209cc70d80cb026600da139c1070b5a321a0e8c561001e20840be80151c3607441398e1b0cd204cc13bc2d317b109ce86a83c9019507462b08821002a386c139926507ae0742139c683002a158464041d18cd2130c3cf834e819719a40659405149d05f60be856103a2044488781f900e209dc34c8303236608a40cf8703134209cc4a182ab197e46ea0e8c1d102f907fe2b083d682fb07fc0888561001e20842f68a37002a19a498784bb13ce291c0ba850907d6293c2a583e302fa146c51f8d2b066a1f5a0bed0d509461b740be42d397a62e5c5e28473078107fe08882d3002a15841cd851b06f200646c083070cbe12941f7869903fe01b446280fa83ff06e421f81ff0c6e16921f7c111046a284c1d9840d0866250a183c111002a130c36e8699118a284c17a8ec508660c1c1f74379801e0e6c1bc84a50cc6196c088842f098a18cc12992e11956470c0d9442fa4ca197c32d83c9007a15ac970861d0f0e0ea40978ea70d260ef451688cc8807129432f8243007a284c10c92e10c3a10342ea93cf18a50de600a86ef02220de426143ef80862e320aec15d0cc905f690590c1216e1834307817d1532205a1cdc111001e0b4c122837121aa0de61e48eea86b342dc207845282bb157c0ae40cb8cd2032ca028abe85a7003c00a86690ac24ed41699265183e3bac325854b079233f41a7803685a70444169434f8cc62a447a64037879a2e5a007c037003a003c2b0823f0ac2003c01b801d002a090a194c6691ed10bce12b929c813f19a43e84037801e027c00a803706f226242f682f31a9e4e8a01bc03705e6003c6c488eb0bda4e8a179c037013e0c7c00a800f0ac2475c79f826501ea40040079171231a1a0c3e0878905e60de44d28529134d0bce4759279122d027e01b809f001e0d942f688ee859b4a740709170819717b4371409f801e00dc1b285ed013e339c17982cd14d1027e01b800f06ca0bcc534897d0f822ea452f832701961f2c90a809f25090c063c4840314fa481217fc69715910bce2f683a323b50bbe34182570b5a167a13cc01520010946479898884270f3c8c781198f121d6430b84ae806f00dc00785610232084c128869710bd094601b81190ce23d1412842138ce23d1400786870f821efc3ac8ea70ec609442f68a07141a282488485090936084c07a84970996079c0908aa284a31a1c3e0800f23b647244b3411993ae00de08c800f006e4fac33a827904a22014166c67522cd09e61ba89910b362622128c5ed13b100de08c800f006e101434387c10f121d6412887df079e15aa01bc119006e095c007918d0f821d6412887890ad60f3c338918d0f7e3a9c3418b31262a2cec38685f31d2248346918b330a020ea42078cf684a317b450392f714110916287801884273ef428483a90426163a08cc119001e059a08cc2450d2e094400781190bda09e45058a0d142236445044279823217b412884050d0e1f043c4800f04f20f2437f8a108233094420286870f82003c08c8e1b153d09e61288405006e003c2b0827904864c5410c826d0f2909e6129890484a3091400781191c3619a434182570b5a447c8c687c109161e12019c4d3193a094c194801f0d060a545138c9914424a74516812f25421b6410c8281006605b4102895d1e060ef2019c4d30066053c21b8f950a8d091600781191c36158442f91da8233003c2b0824502321a5c088800f02ea101434387c10f1209e42f68a11141209445064279a21635b48ed42518a960f8c2b486fd0792435450541758d06095c2d6842702ca214a08cc00f0232059e2b082448233003c34c80038222134c10085850aba50bc64e84c50cbe010c0c981b90006006415085d881cf16b488f4037806e003c40488f8806f158401b84d301ce044c4a840e7806e003c06cc561048a014426983d7097e1314879866310d6085c10c92e10c3a177409786e90d2e12fc32f865b016616c47e98284816728b41de405184020444687855c806f275c007803700a2101440480b280a3003c2b08683048a32042d6825704a2059413c4037806e003c07381110d0615841228c8104ae05949dd8051002620dc9cb855b07520e441a7889311be3f0406c40e79c360d6201bc00f0ac2258c20280b2801f039c0078015006e025e04c8097003631f49f9856d0d0610ba073c03700b20464007801501ce46146eb40e7801e) (ReplayFast.packedGroup 6 0x2a0b8c3190cf605c424f8e7b201617cc3b787750ed61ca42a49078845719a43e78eeb013e1dcc1e493e901ea43541158b1085ab0c6438d400b881e0b4c86093830cc2196400542cb8bca2a7a162d35516ea179433487cf0ee62bbc04f8c1f1dda4b5c07a865107922cfc1e8864100e213b48e28b58856349a42e2427780062f2a139d20925d60f241fe88c084cf0e944b5424f8d521d5a0e4c5e50bf24a8c3d784230c59042618f8f3f021240048b841b187520722065c00302cd02ee29892bd0a55019e03392d1262245c2033c35f06ba06c41654003802a000c362824f0d2e003c00a800300ce093c5db93b504a62c441228b73064e0c0c5b180bb16de099c13940bb802a094c5888327276a0c0c5db868304ae4e5c41b80cb03be4bfc16580bb22e109ce2a685ff19fe1f843cd8e29050e0e648d9816f0306242c2758b5884cf1404282834d16b1093e0338003002a003c5db8b75276a094c5888327048a2dcc34c824f04ae4e5c41b81df076617dc2a68d8d121601c436c91b6849f094c588824f16dd09161938245217d094e1ce8a76849f17fc344873b222619ca122c17f0f6506a626e8e8a82bb1b4c4404133812a103424088b681ef146c9328e8a80cf03dc34b806681af19ec06b4067801e019c5ba40d78a1a16ea033c00f04a603dc34b80f701ae04cc0078b4d00ce003c5ba81a916dd04ce0078003169a19ec193868304ae20dc9cb93fb07520ed4165865f0ab6130c5b983c9048a045e2fb82d50d21035e007800301ee045c5a68133169a2dbc33f80d716b2143434b866916ea17942fc85ba81af005434b8b6f0cd22dd42f2815d01ae11d44854117801e2d3407b811702672dcc34b85df0cf619a45ba85f7108216ec1fe85010a1a1bea08bc00f00062d3433d82570d0603dc33480e70ab6045c5ba8b590bca1c4c286849f26261d9c2dd83a90be60d6c26885a680cf003c5b98b6f169a2dd430c8133001e00540018b7516de17fc5a680f70ac2128c127890b283216c428f8066849f17fc2a58d8c848b1a5c5ba41a9801e06a4099cb590a1a04ca0d4c003002a17e42a5815d1b1a242a0aec4a3216e1404099c3e308a1045e12b86830ab64fec3318117014614640d48cb909f1045e2ad82570d060b14059835a81ef003c07b811716de2cfc5b1815d169903de0018015001e2d8c5a68509022e2dbc07b84dd02660f8c29d801f14320d2c48583eb0cb639bc4ee82450a3504ce5a68b6f07c61374381820b07d607ec6e740f7801e0054001811716c62d342848b6f09ba14ec1f1890b02660fac2ef8e6f16e6146c25189e101ee24cc1694117822e093c073800f002a000c5b985df0cd21c4c3c5875b14ee099c1f68928849f000c08b84dd0b5a1a0c50c825707e2093c0104267967e20445a64117801e2dd408b825381b22cfa08bc015000613743418a190c6613041278703022d093e19580e105e5000e0018043801e225a001c00f0086000c59f800f041f1a244c18b4c83ff0c9c14d9091286a0ecc65286d9081a323a0fec67b088507962a58b6e8087010c34b800f00062cfc1e78eeb0bca2dd20e8c49b2681063e0c789e7073e298a0c7c3a3073a280a0aec3cf02b903662f289728173126c63a4043801e005400180b90d3205f49da83030d12158426a80d900861d745b7878d20a5046665786f6819716b4a1440b981720f3c0c740b9801e000c34c80cb167e158426a830300862dbc2a581d11786046424d867b07c61cfc3b287931e3e0fe41fb84cd0a6615ec28980b90c0e40320e8c00f00061a640658b3f0ac21354181804303232dbc0ae8b4c808704f413485730d06095c2d6942902ca010c17786110c2602a41ec812f19a637c47158d8306b60b1c821935f1b4d0566193909081971a640c78015001e064407380cb15662f645e18a47093619fc2f681588197074406585ed02ba28da0e8ca4f0bda032a073c68304ae039a0c8c561103e032a0c7c003001e2cfa0bec3cf167d035e2fc917680df01bc06b41618a96179460f415d8cf20f8c2848f1e82b3414c194878f066a1d7c25940d9967e03647848aa081b30cdc9d240cb8cd20c32037c753041d01962398a44806f126c2848f40800700dc34b8002806704bc0fe4003806e074c01b800f00de1584001803300ca03d400a93b50976032a037c037002a0362032c4d32362211c00180150ac2019464e80330b62094c30e92e1043204bc95083a912be01bc1428fb502b2186427f8ce91c420ac471f41598cbe33b4201406f908e198c32f82dd1fa6002478140658ac2344a01bc03700de019207dce9513d62f72037c1070f65019601b80fb00ca00dc43d83c902fa0054007806f0bbe2dca037cbb7098d01960ac80370d320c0c0be856101f61b4c037806504520084319830704aa00040c7406f92720a6c85f8a9503b601bc31f89f280cb128c03282d282b300dc43d817d002a003c5db866902b221643d187b50f323a9c0b090d504ee05741938f230a762e6a0b0c66910b21e8c3c6826682b300dc34c887b02fa00540078bb7060619a40ff90d502c205640aec66902ba09da0b0c32705360e6454a92a10d3649540b1415d8cd21ed4792853b03a105662f58b81171e2a1c5898b97170e0c6421240fb898612943d940658cb2057201bc03701ea003c0be8273002a386c1b080ca806f))))) (q (q (q (ReplayFast.packedGroup 6 0x16a49018d04801f003c12a829d00c609a44bb82b106e6019c19f80f716de1a0c2d4803d1a0903de3368a1727d21ffc320867b112a22445e583e301ee054c59f879109460f4c1a784c282a714243c2919d0b763e9c3b281ed03d20b5c3028f410942133a033ca7704aa0a74007806700c609a4932851b09aa50f42208d3280cf095414e80630562003c336826924ca146c50b93e90ffe19041e98a7f01422dbc1f583e302a6319c2ab806704de37da0a9c26907a602845528fd9210a005c13a400f801e29da07ccf1d2211003e00789b4810b17bc3a2400f810a003c14e817d02a616bc0ad80f883f7095c68240f9853a05f40a98063142e135407c82b10cda09740fd8327045a3524010425d8b5e0fac116806303f62d34141812d0e7a0972141c4d50a120a0c2368e8b24323cf416842838a1210c459f85e323e22fa20fdc5af0197032c74041538cda29545e481fb17760e8c98c87e70f9e1bdc0a98a5084ab05f45ba400f810a0a74141866d02fa07ec031822d056224141e482ab001e142451b8b8113c62602007c00f14662cbc068c4731de1003e25185af045a008409686d310d60c3c53c92ef17061b2400793db0a821044279835b04aa00040548c7701a2058a155ca171216278c39c41fb8cda29545e483a303f50a0e1e9822d120907ee07d80890861047e32c82aa810b021453b40f9841603e408f81fb1a11099e1e48400810b26d49da8267010a0a72073c22d004218cc435812d17161f52042c6990b5e08b416680e70506021493282c481cf141407382c58b5e0b12168c00106b5039e2d7822d00c618cc435808500421f54519812d01ce312c454851b05c20d6c000816319763a5c63b42cd96b219b43c2877d0b5e08b428292db165e0214162c51b09aa3a2a042c86b01090a760018b6a84cf05f45ba800316d6018c39c8b590a0a285c13385ef12160a5426f80f9023e146c69942678cda099c48e4299845a21ac31987d519e10a5626e882c84ef17a450b420f97fa43aa0fec3d3045a07e6435888a83cb16ac0ad41d7853a35b20e5cd1527450726341855504ae1b54678417d8c4a1a620a9c5f30213155c90540f78a124c6401b91f10fce1d943b3847b08de1bdc7de87590efe181c884852d01fe1d22059c5090165032e2ab82d3094e33c2059c52b22024ca204fc3a903ad00f689a803c80cf085c66c404386ee2a6a007c5570da632ca005c66d0afd000e021809f00ce30b406580670016027c001800f0ac203dc40f82651e8a1484341831f117e3cfc13c87f710e21fe494e8153025e343410e868306ba02cc10c8f07222241c436c854681ef1a5c2b08683063e156c3328f450a4212ec79f8113249e3b7c01f87f880cf032c341809f000615840338f3f100e0422033c0f70196002c007817d16e6003c59f809f063e1a0c4cf835f07523cfc0b3800101ea342c2c18067151a2cba033c5df0d2e2dd403381fd125d05f604f82390196027c18f80030ac23cfc800816681ef032c341809f063e156c9fd825b1912027c18f80cb0d06156c9fd825b063e19945118f3e8197002c00780030d2e2dd40be89b480cf25142a181ca8017027c07b8c2d001e027c07b8f3f045e002c63784d905a20c7c105899f04fe2f8c48e400b813e03dc616809f01ee08bc79f869903920b440078003013e3cfc07a89b509b208bc18f80670cb2196c2b0899f182a002c85f839924ba45842d983528017003c00189b509b2158409b80cb15de17ac597800b0e6a2cec5e3915117b5002e001800f19b2002c1ad851b24ca4f3c6fe8f7704de31c20e4c09f047203de007809f01ee3d14290869915de07243fb8219272a2dca0e4c09f01ee3d140078521142e17b40f28c1e81ef1a6404f8003001e15840e491d71e7e042426c80f50cb61964341924f142e17b40fc80130106175431880f683f30dc406541c9801e19a42908a170bda2d8c5a681fb26d5037630c80dc82fb07245b741678d060b3206ec4ff1c7d032e3348c1f0e2619442a5875b09622ed204fc00f112e003c53b80cb0d2e032c13b809f0006003c2b08b750bca059c3d48b3f02fa03741078eea82fb003c0018277013e158406581670f520804038910f036a03d459f816716ea1794162818316b212740be8aeb0965027e0658697001e000c4bb8bb70ac22dd42db85e503f22cfc07f809e83f3032c13b800f03f2072414a8b6e84570ff41f241f98006003c4da41c38cd23042065c00f019629da0b8c7e91f79032e0018b0702e2032c96b81c3045607e49f4422b8f0e484a0fcc327001e3a9c7928fbd07520e5490a816f1faa2d620e1c003001e4d5411540cb82e2000c065800f03860c9c85f909102de060c1d48b5924fe4fa20e1c00327d2003c9aa817101962c1c34c82770ac2070c2f5864103f22cfc14c827325d6103c5ac429988da30ba0fcc07102220e240dc81f924ee092c14c80208387003c0e18983167d070e0018b070a1209dc088867b0cd23e9c3c28eeb07521d941e481c3098505c6001869901962c1c0078bb702e208ac193800f00062edc1269091075242fc0b7866927d22334284927f1f4e17ac320855316b105c6001800f176e05c4115caef25ad05c6007800312ee05c49f48b1105aa2cfa0b8c00f00061a644bb8bb7160e08ac2f58641001e000c4bb866927d22c440b88b590946) (q (ReplayFast.packedGroup 6 0x9e33d85091e1a0a72007c007046e000c3844007801e1a5c01380070006019c030800f0086080407b93eb100a126c481800300ce02e4484868327d6201424d8251120617a433a8f7f19f603d437791fb0e5608f2021ce1b004e001c481803304a1001e0078697000e010c48f8cf8808701e40138007045a003c030807d01ee010c0f284050216101c3778cfa821708b443e8557107a114c2798cf10da626c2021d18d0f821d6433387851ace24841e58a65066e1822003c07903ca01f4003810b0236010a085c007004e003c030807900fa03dc8c687c10eb207940858201008643c425784b1079203d41169059050230c40b14007804e003c030807900fa03dc0f2810b231a1efc75387c10f361014003811b19f61b943778cf31ad9001e8c687c10eb2101467d86ef1a62075c4908d6d08da0f2499b843f045a0ea400340f781ae014203ec07900c2009c007807d045a33bc8c687c10eb223bc447891f105d01f603c8061004e003c0f280fd021646343df87630f821d64477807d169620bc0218abd01ee44ac555407da31a1f043b685e90086155c09980f7089a282c1fe849d0f4a139c03e850d0f4d042e59e8b3916620abc32880b881fb134c41640b98cea1a1c3df87630f8e1e5c1f193370bf213340d8857c80f3000c0138a0f16d217a40e5406180c2009c00189ef00c6009c1b28ac90bd2000c4f7918d0f7e3a9c5e581e5115e01e499488ed108901e60138ac9000627bc8c687bf1d4e01845e588af265214045ab8cf080c3009c00782ff004e386c1b280338ce24e82013c033053a009c007806100c64ed450b8b4d16ea17a403c80510c82255459f87cf0ebe139203cc027001e018414e803300c601e49da83b716ea285c2f480d712aa02e203cc00f00c2009c5a6829d0066035c59f806300f215543418955142e2dd42f4867b076e4ed407e8b590da620ac440825b18da18741ae812f145a047c1de8b710aaa04242c393d10b121b4c085411f8a0227dc96b85f70c5a3c3c34740fd893614344f88ae11d79035e08883d3276501e650b8b750bd20edc9da85b507d633044aa8b3f00f202e623690ea80f316d450b8b750bd20edc18593b501fa0f244f88b5901ba01de2078fda80c3009c5e5403381ae0a7401e802712ee285c18583b716ea00cc320806108ea01dc03c811e80ef01ec6624033804e003c14e8bcb142e2dd42f483b706162d3406b85551c36054c050807708da1204243862f0f5a1c149ba82b9056a2cfc02e828709a61afc21e8033017101de2bc807682a70f241e987f1167d03f6050807681af009c007829d17961a5c06b846d01f9047e5f9846681af285c5ba85e9076e0c2c5a689770b6a035c6608b3f093631d453b40fd942e2dd42f483b70616386c2da820e81af19045ba85b508ea38d205cc95d083501f64a4850d128d009e0a9829d039229dc07e8027001e0a745ba8b6f169a25549da8a170bd2047c50b85e912aa4ed429380b904020fac0ca813d04d20cfc1c083e30e3e17e437580d700fa2d646e9811b0c3102e62f48b3f017225da08dc557081e00fc229893b251e379207eca77053a009c4aa93b5169a285c5ba85e9167e2dbc2fc80d716b2126c26d83e301fa229448540fd87d6046c07e891c823739cc69486190aae103c1ac844d02361bc2013c00f0d2e29dc14e81e5004d02262d58d04804f003c9da829d004e134c41680890cda047e5b78b75023e2cba013d3b5053a09a419f8b4d16ea285c5b7867b0bd217e4336917722e616ec3d1846d08ea073c28687970f32242c0138b5907a63c445b941538d2e003a08fc5f903dd03de2ab870e81db349c34840e7850e3aca013c47f01da009c37a8f5e804f0acc07682890761003e0138b07001e009c55380e710064e8a073c00f004e2d0c8c687c10eb2000c5ad817d16c200f42d783eb20b20f2407384d51ce20f8c7848baa81cf000c013800f16b605f45b085af20b2155c8c687c70f2e00f41f5840500c608b448981fd0532039c01084bd0da604b425b811f25de146c454911706b63ca4123800102c6333c3228c770be603dc5ae411fa31a1f1c3cb8aa705464e8c2a0835b048e3adc2ea85f3148603de0dd8b428197155c00440bb881e303a013c00f0d32009c05d803d0ce21a1c3e387bf0f2e3a9c3b193eb12123ef41f18509075209ec1c540bb804e003c0018067935a0dd453740278d32003c033803d0b5e018c33886870f7e1f247538e1b004e135467d80bb019603dc5a485e3141103de37b93190e6d02ee28d82ec804f1a64033803d001e19c434387c90f061f1c3cb85af045a018c01086d301ee009c48286dd196602ec435812d25de24042a0835b048e000475b81632132079c2f98b9f165206ec59040bb921611cc05d402780ce003c34c85af01ee08b40108063007a386c33886870f921e0c3e086670f0a4394454802710d60a6409682e106b600040b181e70df2125a013c6710d0e1efc3b187cb115e1374895802681ef330414a40678d32019c007800302ea27ba033c00f000619c434387c900ce2cdc98c8b4480cf003c33886870f921e0c0018067164e4b6c0e585090bde28d2033c003001e19c40338d1501ee2d9c67d40f78946047c1694067801e19c434387bf0ec6000c5b28b4522562d4201ec6830b5207ec01e400f96c6003c53b403d8d06) (ReplayFast.packedGroup 6 0x18ca0e89010015001e000800701320164400800e80c3206c44b400780c21a0c12b8089000d01860338001000e505404d808d00b6015424a806110ee21cc2a883c9079603ca033c0010006019c341825701122212033c001000e5054a18806680c301844674067800200dc8bd831300c2101441f88f480c3234c45688d700de230a005c867109e22b440a800b1169010e0008043002a025a021c6c5000100de44e88a30bc22342007c01d0479001e00080031109000601b868300c21554000831f000e29fc119888117062df419e40078002003c0338cc3000d003e01b8683000e1554000831f00ce059c12d800f11022e0c5be8570801f000418f803700ce059c003825b18de1c4413f4007800e00046168003000200540038067022603d4007830b006e0c7c2db827900864a72003c007000100de00080371e8a1c44003404397da314201bc00100c208ec021806701ea01a401b867100f601f434387c10eb2442434b8609141225a45a18d7f010901f64b38cdf274501ee00a86710b6a1a1c03e87c107921d6482c86e100f64e8c8848d7e80fb1a1c3e08759096a01ee4b3858a806f0004030823b002a00dc03d86970b6a0c2c1db905901b901ee030800100ce005411d804300d201ec082881d0ade32f201bc06700d203d401b407b80f6136c02583eb016a0282034c00100c2019c1198c6e80870184000823300ce08ec05d80690cee03d418f8015133e136c025918d0f821d6403e8697061616d4021894511cd01f61058143121a44244874069800201840338233017608ec6618068806f2cfc5b18b6f169a03e401b4069863e00544cf84db009601f434b80688177005408989230ab223c426e40b5923a2dbc50d8b4c814327544e38755120d027e59f819116c501f6105892a80d316d418583b71c75019e79f800080c3000400380031e7e03d4089829d00c22d12021ce3b04e231ca007c9c3139e47e44df4007802a000c4248b6a8003000406a800f000e01a4001806700c6054c100809f0cf6042c0b2849b0086190427285e708ea0f2c452875d0ebe1d443e48ae5085a1a1c02e8027036a28ac0c186468087010c05c406980021a5c007809f00d2042c0b2807d0006035400780670aaa001c2b883c9046219ec34186d301722204096815b06be143491a83a9049d01f6007809f02a6042c0b2849b00fa19041e5820927da2eda03ec0070002035400780690216000c03380bb023e000c000800f00ce01a42aa800700fa0c9c04f8683023608c444080a1016a056a05dc2050a8a150c02480bb0ade08c456b81a680fb0354007809f00d2054c08581650936000c03392c90412190403e8119023f02ec08e816d1fde0124066856f087d0466007800102a601a404f810b02ca126c96482090c82000c0338555000e1a0c08d82310142046405ac50d0a7e14d421b8ee50169046e001800f0ade019a08cc15d02b501f606a8001040a003c00180670092150c2a2856f0af2069a034c0690d2e0002034c00f01aa042c0b28157013e000c033800702a616d403483c900f9042e001800101aa003c0338007046233ba03ec5f909360f8c33f8f091e3e1f6c3ae87570a2611f43a087971d4e1d8c1fc81bb124e4c2c266400180fa36f40004069846201a42b892d1044501961e580648003003c03e8699013e2c1c000816502161a0c53f85a90aaa0f24284867b0232358c78f410b801e027c000815702ca126c583803726321d943e487591e9650f4258400180fa001c0008555046232c2000c07d000e08c4007807d160e027c28481570cfe0f8c00380011a7e190423992db15861dfc3bd83a90ece3a9c2678cff02424b5c66a835a813f4fac5a6400180fa003c5e58b07119a0004660886b0c8211cc01086d3025a042c097809e8217046c085400180fa003c4668007160e05a432084730002047c010809f979604b4977835b013e056a000c07d001e15bc3198bcb02360084083812d120a058c000830682d32f2c1e981f882cb201459f415ba69e2d620abc90916dd054e4818b74825f45849688392823f4584130809305b64e9a08dc9b702ae098466840b5816a0692085c163257e00049e7835a81ab003c5e540bb8aaa1a0c0968165000205a2034c5710cb201a205cc231004102d646e83f307ea396a033c06716d501f6007800300ce0a7203cc2211782189c785400f801e1a5c003823700f2000c5a28b5b00fa21b4593407d80f2000c0078b4516b6001c18182ad083a19d434387c90f061efc75389ef027a18945e092f90a123ef42f9929105ae3c2c441887f26f611b405e86450e9216b461b8b65044246bc2f84079800e08dc14e400f800e08dc0074043840202d2013c25326aa298a007c00f0086000c5a28b3716d646343538b26801f009c007800700861ea40018b691a760a748c68b2712de1f042f38c370f09009e0018b69168a009c5ad40438086003c00386990402443c07a8003168a1ea414e8061a3f22cda021c003001e1a645a2804300c201f403c896f166e30dc8fc93a301fe2ad203ccab9130a2edc5d9810d00f101f60018007168a19ec341825702ca03540ff85f50e1a04bc2f98eaf06b602ec1d486910fc21f8c3ac87c30d0e2ae44c28bb3151203fc258407981fe052a030c00316d22d945a2800316d62cdc24d80b88087001c00781d30d31))) (q (ReplayFast.packedGroup 6 0xbe006804503fa0a3c0f980b511ca043c012c045023a00349fa8025017e3162012c04503fa047400693f51bd200bc0568e23058e02dc0828dc3132e206447381f30692044c8398da1037a009435586af0d621ccc37686a103ea0be428584711585009691f80251c8a3ecc72940ad801a01140fe80ad1ede02ea056c03b008a047400693f500e602b42e48c2502d641cc8b640ad801a04749fa8045066607f40398ccb015a1abc390814f03e60dfa0a7d073029d041605b82c71ede419c6ba900f1b4102fe02281fd051e02ee0f98996801b01140fe80bf158200341048f6f03e6051405d810510ae2b7c09c8041083e30d49a4823b1e4100360fe8045017e07c408e800d028b043c05d400d83ce2b043d5814518820534006807302d632dc83981991b3505161a1826f158e44f46228385185241cc0a1816b11fd02fe803804503fa0a3c0f9885510a204745638f6d01ea0ccc1a98ecb04160eb41d782171bc637e46d78d55017e051447f8113159e083c222844903fe37d210bc35310aa214407a833304d636e46b48e33028a02f447f8113159e083c22284491c5e07fe92181fe841f051438a873323f21c741be420b9bd209ac71142099b5e09bc61941f19bd209bc62c414f808a30949c4916c823b01148458f3324e2437410c80e3004101160fe9031077203cc093804500922b02022c3b901e63ccc05d9031023a01140a781df203104761dc80f3064202ec87e8f33020a3cac63e811d01760ee4079869d01e60ee405d8f2b0642082c79987ef21fa40c4024820f05d61774093886103fa08fc1ec821d042e482c4cb820903e216dc962421789220b646118b1d0c520d1c4ce420f877203cc19080bb21fa082c3f79031009205ac34b89b6841702ec81888610d7613ba0f8c1f113a5082670083471b2d049e0938006840b40c402441ff9c0209ac71e41fd947602ec851821701321fda0fdc041186907e66fd8e890aea39b20f8c5f90bee27420f7cc9b0a35079619790bf1f310476346811c83b30cec08e413f83060a6c09f41d78002413c00a883283a75074038940f03a608bc54e41d38906122465281d8839f21f49ac8020839b143c009410390c2020205cc103221e2e4407180570171040e0e6820100c61ff403880b90206135a0e6c23b012104fe09f928c822b04544e541cba4ee18e430141c9864205fc606940e8377000443041b185260b02065c29b0195069e0c48020834b127c36641918cd224da0bac1890d1905b6282931f123216ea0b4c9fd21220bac488408981124e520b3c0011869059633d85f71779057600a80ba82b70c843f740078642001a0abc001209d054e00088bc825f142497486f6825b00044c68b4c824307c40e6411f89c2146a08dc45309ed04660f186b681df37841378c4681bb00041dc40cd80b621ac86a4095819a1a5c06e84190826029c04a80a508c622a43228219227a0aec76b808906121b2c6a98cbb002a0a447948fb681d3000439640dd819a037432291d508c61054305805b000203bc25180e90d0a212a074c0cd01ba19140778a8301d2000440785f30d2e493428081190d2a1f9c3c185011f7e4b6c39741199d524e22077c0cd01ba19148ea90c681d3000406680dd0c8a475427a80d508c61054305868481bb1a5c02d80dd0c3613d4074855510561ec4077860b269503be20a84630b4103a607480dd0d2e186c02d80ef16ae33c405c92d31d021052077c0ef060603e2077c0e901ba016c08c811b21f641cc34b8e81082a32ec07792d2823706146788fd6823303a406e86970c36016c9c2868d1d020682074c0dd09ea1a5c30d805b01d21b449c2881d012e1992085c0010ff503a689e863921321054074822d04624b4a074d13d01ba18e484c8415014a025427a86970c36016c3608021177e255c9c680e901de4b4c07cc23b01e7000451d40ef9dae00540b1809081bb03742ab919281bb18e4365913d213231a486340cd8d2e0332067c21b066103369b9905908ae104c0678557197a3a5c24784a3249a033406e82170e7a1b0407180e911650376000937320b2115c2ab8413197a128c067924d01aa0f9c918868481ab199477380ef0e79033e06786972081033e22b84130a3221e205dc0010de502d609e804a814304540888090812f000434240918002193a046c0010271022603180858432090c00a924e80ff01bc287407d8b522dfa03dd0bf0cc201fa037c40f21864f440c3865f0a722812034c49b0411019e33683a50f45018608882010371010e08893b2807b1f043df876d1d4e266a01bc38f2241003e05180910621002e00a93170fde0b9c84540078fde0b748454003819e0c42000c001000e31f40018885112e21dc18f805b00ae002c0078c7f1706048424c87f5233e163a007c00f0017001c00080030086221411d94151e8a43748bd880b1019001e003869700020184001888503ca010c003800b001f000444b805b00aa101443b88730d0e1f043e387590e82139443791a9087a11b41e48e931111002e0008003110a45eca18916b0002000c4429415006e5074005840511e9001e000800700c200040018885046e00f4000800f00062214a0a85af01360264311941500b6015402c805709aa018c2df8dad19ca0b0c40981991bb9003e0008003110a45eca1880010006221411b8831282a) (q (ReplayFast.packedGroup 6 0x3ccc79a8f2b01ea07ec1048697047607f44f48d850bd2087a0fbc269020a000403c8667016207dc56e816701e62b54031823b03e227a48c687c10f921164107880b04124c640fa41f7847a09a400080f3020a08ec3388ad513d211e42f482f103ed08f6134816700f2041211cc269037d05c60b882be82eb00040ba8af884630004569836f16b1032e30c903505d6032c3854225879e055a111c45b10b9088653f8ec5278d072e05c91b30606072a012c02504e61df48504215912a000410a885510760dbc00a8818842b2254000836b10a9084ea1780b08107437c14b887d010507b600091aa82e31ca40b841eb8eb6442200dc015003608e413241d38d2e074a0f4c73d03cf0a6c2a7807b15e6175a0b4c32102d101e603c81e702ae256c09641e780f20054109820880f3000402083db0002010409c85b902ba04b42848bc1231a17cc3e4878325b6079c0f481bd055201e20f4d18d0f921e0c28492db0f7e1d8c5e087dd05ae19c4264821522563c341f086b881371cf421b409980b2016c04c809b119107660a981d91571077611b80f2838f008436893e482f340c49d3413d897a4862097c27d002503162a58354816b04340bc80b914a1012e025938081670bc4627405f9a7e035c02f40ab802a07d202fc3d321e602d2029c56100860804030858502221ea421a81b3003213c486b404f867a058c1929298806300c4135826f183100c660b82711aa100be1d08509005e252c1d0802f083a179c23b812f0bfa17ec293867b0a1202ac31280b30a364534270805f03d607b40f480310102148c5ff81dd03c20eac5fb804f17e900c62308465180a300c0298031078e0d4202fc5270166146c270802f083a18948a686490742179c23b812f0bfa17ec33d8509015606542978bf90efa1dfc3bd91eb038e1b7c3a787671d4e1184232813d21061a4c3808c0518060ebc01883c708121d1c3a58f850d8e017c7bc84ca816700bc20e84770a4e142431285cc815718942dc85f70b7602ac8a680c5181102ae6058493180d00be0558221044a0e840178625021a08c43f08d5b17ca2f54334857e815702cc11083a1005e1894284867b0a4e0aa405586690bca0b2c7d385bb02461df41d485f71492187c1648afe8157088411284790156172c1d5800115f502ce05983a10442089431285090cf6088c33485e50b7617dc992422397be11e40554221844602cc11283a1005e149c5b7855b0442103c3ec82d30be6128c647846d025d088628482310efa0882118c3a1005e1db4165900b17a1089611183a1005e142423c80ab025e14ac3be876d201617cc5ac810916e5088e1d0802f0c4a149c07d85cb07560004573422188f214aa08ec183023904564328114834705fc20f880f15e6175202fc05f03da068a10ec01504122cfa059c4790165086e894842c842f000463240bba82a02ea05bc07f016d07ee00081fa842b19d474e40fda86203f2107c00113b5082ea1382f48413000441941ff800235320fec0011365071600581c483eb000464141f1800230920f3c00124ad076600092c281cb03940ec41dba86233020e6c0010b91070600f8524837f0004924403783b600da002c615000906f600086bc836317bc46541a798b609bc6f54199994a0562012c7590eda00920c3c5e10ec105d600088a082d70494434812882bb00047df414f85fa06c20a3c66d074617a43e741458bd22fea03bc077081e0504146817509f903c610080b0815717dc09740a789464322015c0010e5d002e00580a70d2e0734207815d030e03c2005c00b0156029c34b8144801702ac0538697039a0004015840f001618f40a3843e8017002c0a3c3211f32024c112400b82720c840058015087e12243218049002a31444da4145839a066401540ab814e1a5c0e682a90792051c25183d30156069c0df814f054a04e42908144829f06fc0de86970552051c05384a307a602ac36885b3029e4274205945d054e1914000924f000d053e34b82a9014e1b440e6816b029d06fe07981bd814e1a5c154814709460f4c05586d1039a00544e48199029f4f140784147814e1a5c0e6814f081e05740a38fe713f5053e34b82a9029e029c0d38cf107b1051e34b82a9081e051c0c3843b053e32fa0d3c01f1a8d066634b81a102d70aa40cc414f8d2e029c0a781cd05522a647cc816b0333103c205863b01021b441ca416b830e08520a7c14f02bb1a5c154840f028e06fc0c382a11282092a0a7c14f0d2e0f2405381cd000207ec0b38521103e3baa0a7d3850d2e0aa40a6c68d01e5051e45d83e904da069a0a2cb730f9a2daa053c697029a0aa40a28147014e01c40a7907103dd029e0a680a7030e00041df8838829f13f433193e510f905360a6814709e6016c7838020829b051c205801f0b26208a0a3c421270a1ecc46a80f2828b061c21d9225036232fa08ec3bb073104160008ade817f04f405840bd8cf6142424d866b26d6052c21887cf0b763e9c0e080bd0ed2112416b9439099502c60ae8090815f02bc0588dba817708c4a0b8020816f02e409c8327216a485201ec49d007902d65528f99257200aa056c0010a2901e64d7920a808b19a42f68ebc805f142403c4025893a3582006c11d008a00349fa802f015a3dbc0a38145004902b608e800d27ea01140178c591b860534012810f11cd) (ReplayFast.packedGroup 6 0x804021916b0f52197c31f8fe7036617641038547054213c2023c153002a059a01fc15100ee00fc119822d01e500fe01f80a7008e155c39e8447023602a434b81ee808f00fc0538557008e13dc27c809701a9011e00f80e9282a416401f83d50096065c054801f014e02ec0408ed10f8a18841428047014633bc29140818152007c01f86970102025441181088177012c82c803f07aa007c0538557282a17542e981630d3202542cb8f168097012c054c41110c5012e2ab803f014e41641ea80bb021208dc00f8cd5282a1eec0b580a90cba053409e853519c6012a054c03f20b20f542ab8237003e335405380bb021205ac27994151a5a1eec36a88812552033c26085350152032c06486210146287a065d059079204848c681751132096448140a9a82a032c0f18f5b238202a20b5c0bb0aae02542a086d50771042600f94152172405427e81cf089623f40c28aa9049500fe2ab9415081e042401f82e5043221f401090c1216e07040c48469110e1fb44ef844c80ef01dc0a8413d8a462a640f08177009204f203bc0af00ed0536246816b0a7e4e3426040bba82a154c05d407780ee3a040c99415029a065e00f8d2d2269064e2ab80771d0224b4116941519e2050454980a70d32058e67180b08283505436893850312058a03bd415081e01dc0a0822d104621f40e2416b8a7245320b1c823278a216a09ac29b07261fbc43082eb0269057e088819282770c8409d40fb81f6074c0b4402f8be617e4017415182a206f20aac5ef2745054600a800f1351049e00a908d053640c409393a68293157c00f82a1065a036c01f92d8828b0f4499c413ba1fa02c2089c0151369043e1a285c6804b141401241018f3a03fe24e86ce80d701ac0ac8327194a42fc5a7817f083d03ae2fb80ea81f70a6c0e540f9893a1414133923481df04444a140bd8476005405e40eb8f3a1f8c54782ce81cf256407f8a5681b70cb40a840c996de03ec24685b503f102f6000813920b20f242ab866700c6003c49f898902d6268c4f680870aa2269a05bc1d5235502be11d81dc813f16bc07c409d80161b5c0d04087843a055a032ce1b016e1bba027c215017900ee0a48163123900c668886970b5e076c26e400f809e0dbc01d867d04d200040079317035a3d6403282e904c65004845938916ea00c45b9823b28062daa01dc00f04d20004851403196ea4e245888a171c1e2dca017d40116dd003e027836f06da24740d6802f00020ee47998f351e5603d4007804f06de2cfc4bb866b009e0dbc0328b7504d216dc11d8a170aee07ac0fa402f809e0dbc11c8a7704d2003c03285b704d200bc064806504d200c2017c00f00ca09a401d80f30b6e00bc04e8031810e00c204ec04f06de25dc13480f300ca2dd404e8b3f0cd616dc1b6891d00023fbc0af8f3327122c4410b819726861ca411d82770d1500be027802f03e5021e11d830a807700bc032804f06de0db4134891d01e6043c0b18fef09ad00c6017804f00620d1c1a28c3904e23782017c00f005e019404f402f809e0dbc0328b7500ca1a64027836f001e09a40d6809d167e19ac0328897005e0db448e8087000202bc147810f10a60cec06d8a1700760edc29085e901ce422a06dc04f06de25dc44b823b045e2dac44085e504624a846ab9271162102be027836f06da247400080af04020c72057c1ad001e09a40328599009e0dbc4bb81ad1e6641cc1348001271200ec0aa8fb519510276027836f06da247445f804f06de0db448e8f2b00ca09a45b185b708f208ec4058db102020c2c50b83b7091a0512017c04f06de0db448e81ad010e09a403280010cb6197487e911b24e22dd404e8113108e25dc58881f5005e2d8a04ec04f06de0db448e8001223649c409d81e121fa4e244bb8b11167e13e41188c8d0139027e13485b4810f0384075833d035900ee13480650616013c1b7800127120edc077400f809e003c13583430076069c76b8e248077003c027803b068e09ac1348001010e31446b5828f013e36ac89a409f810e003c135804f068e35ac000949a810f019401d8269061500ee156804f001e0d1c1a1826b06da08e4134800100760aec15e8c511c4a35ac6648155051e02bc68e80db1a7a367a01dc26901e6013c007834704d609a4000803b024e25b4628828f1ad500ee027800f068609ac032836f04d2000409081a71c4a0a3c92f833d05be198472b85d511f613fa007c0870076314403282690002003c8d5808700763144134806506160aec027836f047200040d38a77000e4e22043c26901e6310c027836f04d20004043828f1e660ee49c48dea810f310c027826900020814090406583ee013c1b78b6b035a019434b804f06de2d8c1b6891d1e562c440009389112e09a40fa8fbd0fc226e45d48a1680cb07dc027836f16d609a459f81f503a21a5c59f849b079e2d8c0329341013e2cbc0438b7283a309a40fa81f7009e0dbc5b583cf0462323491a81fb03a21d5c5b78b731e4a4e0c1fe905c824f0ee4818812683f7092439892f683ef013c1b7823903ee29da006c4d5001907de119804f06de225c3fb804f06de4ac2027c04f035b09a4079404f83ee09a400080b1020a19c410481fb021e43f41008325064606e40d98fef035a4484027844683f700040fd8d7b0d2e08ec0fe93a113d1082608280b10002)))) (q (q (ReplayFast.packedGroup 6 0xa1c14d80a702ea026c0ee803f01860e44026805c818700ac0748ca680bb077401f80a7036a0174061802a813705d434b829b07220b8c00a8001077e21840f18879030a05440c0809a830b105427d4181814e13842828417113e003c03e41758d2e0a6c1c8804d07522e4406e80150002026c057803f0536029c00581510a0a44bc56286928137003c04d40dd8016054405381dd02d603a401f8d3b0bbe1c4c3ad803f18c6055a02cc29b0722016427181c6818715342ef83ff030e0f343a6404d83aa07b406e869703aa013410680c305822a541c8838d02ea00045404175814e077401f854d0bbe03a460f404d913605d417183b3029e46cc0d781ab1e0e01320bac0b1113605d20bbc0fb013a4baa0bac1bb0f7105ce28089c9021905660198151093e05620b5c1dd1a76029c01f85df02ce03a400587a30f1a043428d81a127ae10dc2368ef102b9059e0ee8dc702ce01c40b5800b0a36068473e92251fbe23820b5c16700e207746e380a7007e177c69d8027000244bc09080b101e605740888229170a06dc010818102a1059e05381dd007e177c69d800102ce009c05080cd019e048c019416783ba00fc05e80cd0066029c1e6817302a2060c63440198a1a4c4c57188b0801b003400c4113801a044a0b1c00d105100ee006803a82bf003448e4159801a3c4a05ac00d01690416006810482ab00345b74027801a009a0a9c00d26a905360068454828300343234137801a04da09ec00d0a4104e60068858825700341b84121801a4e2208dc00d2879045e0068a52821b0034932410b801a4ed2084c00d156103f6006933281d300345db40e7801a043206cc00d112d03560068ba281a700345e140cf801a2c42066c00d16c5032e0068b748193003457340c7801a2e0205ec00d165d02ee0068b9c815700345c740a9801a29da053c00d16e502860068ade813700344e64097801a209204ac00d145d02460068a46811b003450b408b801a2b2a041c00d13f10206006897680fb00344de407b801a28da03bc00d136901be1c8936480d32d5c0a8406589460542006c00100190186095888a80475074126829b0332008c3f98053881a1834241846a808713dc0a84041a49a0542014c1110ac20804a1784d300c2010c0298028807b05bc0bf8391045635da017c5eb0055006600c8333012200bc3d48156805f0ccc00c8697015a2dac02082ad017e003c0ca84ab005e04b41e7803d0056022c23a86570eba1cfc3a8821b07f500f629f8c26805f006401781bf066602448b5820100ca2e4401e807102f6060c03484810db2270410840698682435a032c3330d2e02b45b5802b07a2019401584ab07ba11d472f40658d2e4d441998b6b00560f4434b8001012212ac032894f07ba218422d845d27b101961009300805f2dac199804101220194017815680cb134c03b40418bca01fa017c00115be00049c4935516220ccc33e8b6b0cd20f3c34b80ad022e2dcc8b987b5018e00ba00cc06500820ccc0488b6b00f6134c00c932f0d2e055c09680ad079e01a44f8802b00de054203dc333265e000403e807b00ff1a5c056407d84024ada03dc11102ae01ec0a8812d00d2006403f802a80f704440ab80f50cd21c4c3ad8079879e10aa032c333000202445b5818f0d2e02b4025807702ae0ee49c4806480ef50bc0af406589562dac1e783d91c89012e19984d301b2055a024cebd1fe616ea023c49f0dee39ec3f0816f0eda245403d40418d2e12ea01ac18321be00d41b1834d0526020c28b86b51afa329201fc167002a076201ec071152a091417d86d113f900ce055812c804750740ac829b03321a8c525400d8046010401985af016208dc01e81db00c604e4006836b008d003602080330d2e00340118237007a29b42d780b103b6018c82c83c9009219c48c687c70e82386c0ff807719f63a6453d403d810e01040068033004601940258a730b5e1a5c8c6855714da00f401f4065808200cc0318023046e0dac45c800d231a1f0438b8759010e039c99e404b8b7204e2019c139004600340209415009600cc032807703ae0f2c2a8812c80cb08b467780b08067012c0118041006603f405840338082012c011800d046e02b403c846d00fa02fc47b86710d0e1f043ac81d713b200cc0328a6b0dde386c91a820107921ddc116809a80fb02b4338823700f901e6338823700f201f61b589e907464e8203cc0bf11ee08dc4ec86710d0e1f1c35287c30aae505433385e9274215dc315839f0be6254c52f82011331012e1e1800d02ba11e478585090259012611682372706182c549873d1dca0504110402382160036020801504760234007867100461a1c3df8ea7009601f434b80bd0ade00341dc93f51a36089c2f990991bca024c02484d505ed00360258697004600540068f32809700540fe800f0ce21a1c3e18041106a08ec333871103e215dc4c44023802a07340078041047636c4795880b1a9e4fd402580232745012e00a81cd1e5608cc046823b017a4f6c2b780cd02a22c8c0fa4047959a27a46c281548083011c03c80410096084c02380790096010409c8087079e02c41009393231a1f043c4875900ee01fc41380d3240a126ca209357096501de0158015041d012e02381510096021c9798c628097011c02080a1008e01e402081390162010e269858500c2) (q (ReplayFast.packedGroup 6 0xdc029808700a2000c101801300b600fc06d8235007a1dbc3c5927880a700dc34c80510006004c08f808b07d6014c01b80510212047c34c80030406004c04e801f0abe036c150805902f6068c888820b0c6201b407781a8813b00dc101819e811700dc34c80030406004c46293948073157c01c4037827600da014c029016101f62fc8154807300841508c3b0bb2118c01c406f800602ac5b340698002020a02dc0030119015600a815d000600544aa8157011a000c34c810b00c600fc02885ed0f9e1dcc3af8b2b0efa03e2028c06b0406014402a80db00b60184010405b81b6000c061809f0a6a14f404d81b50366030401080e10eee050c0af4055800601549de809e80ab014402a800300b6030c514853d036a01a4368839880d34a2478c86b70d95016e00193bc80ab1a5c00180a500fa030c04e866307fa022c22f8463072a210c05380b527c60ea47b3934d02a90146001801300a2022c04e809f08d2097a028c0030026036c3f586d100420e640348a99023100b605e83ff093e028406683170d02140c82f40098a9a177c334871325660ffc06481a5018d000e0168697040603c40bd806b02fe014403780d3014e037c1d9805500b62a5400183110372107c3018009078a263c93384b901a9037e1018f810c05034e078805100de0ea4035817b015e00fc00091ab2366034c89780bd07fe17dc87c8f631c71034e01680bb8d2e032a028c02d01a602ec24c8050817700b406980f102fe01ac0b78203015e00fc05d839326fe198c18a8327225e037c08081e9014d0406334854d0ed61dbc08940df80e223848dc40bb805a03c4035817b02de080c34b80af007e0a1c14d80a701ce153406f81010f421e643b987e51d56031c0b280ba81bf0a5c14980710db2238421f40d381e201ac0168697015e034c8488393014e039c149811701bd044e75580bc81bf02bc01f854d01e201ac0bd816f005a080c34b8087023a037c5bb80bd07fa1b6497540d3805a02bc06940ff8d9e0282078c02d01e203fa080c5c3030e044a07fc1b5005a02bc60680d3864200de00680a8805b049c057803f006e029c016806b02721a64003812f072e47a41ca82870526198c32e8661013e030c1fe931d0a024e746d181550f32028475d87e50cfa434201bc02d00d60a6c1cb80070d3100b6016817d006e0a6c1cb8007019500de093802d015e00fc05380d3000e49c401b80ff07fe02f207fd27101520e5c14391e90a9a368c0508101010d034e0be80ca805b1a640b7802d017a001c057803f019a04c4053854d01a61dbc3b88799030e0a1c8458393015200dc193808701fe0282098c505000e09342a78f2f02aa0ff42f98679267e42b2069c3ff215a2e640694127805a1a6208ec5f7019502e611b81be815702d405790b2813b01ac055402d80e2001c0a78203127204bc01681c924e22a740bd8cbe805b001c49c812f04060474038814f005a02740d0832f0c362a743598b90805b02e4016411d800e24e434f816a822b0f3c01f41138bee02ea086c16301a5010e0f780428207183404590b881f70ff49c1815481bb019402140d589c212a2061c4f902a102ae27d8150813f13f40a8409b881e0542045c41102a101f628b815080eb06240a8406b83060542030c4a702a1015602a806a80bf134c02f405ba83a091202bc05704450166a1386c280a31614058404780c600fa01bc69702cd00d602880b0805f005403e4023a0f6055200dc00f00ed002e18c83170115001e011802f015e016434b8007001605ac190869f286a0e6400d818c800f0004011802f015e00fc33486970206001c0b9816701d227240ac4007805e008c057803f014e016434b90dd0642001c08a803507320f240a8810d02de4a4c99c878701562cd4063402380021a5c02c802f006e008c43090310206011c03a813f0826079a023c02f10c2016401b8023029e1fbc330838f0bb249342094023a72a0554023802303ce016c057803f0a9603ec0268c1f029e056c0744037805e016401b80470046079c02d80af01f60524026814f152a056c973404d8292016c219802100c2038c0f24047860a447201bc00100b21a5c818803701e605a40934037860608dc9d3803f022604fc2f580c71876054405585f3008d00be04d804d00b21a5c1d48037005e027c740402f807e00bc9ca8155007e152c33c80bd010e0f44556856501d21e1c09f8ea7021a1a4a01bc09b009a01641d480a703ba053406e803702aa029c06181412699030e098811c806f013404d80a703ba037402c80370306047494683991e0e4c740f18327048216b490d403781aa00dc06140d580b203541cc4113865e280206ec03f005603a4426815681ab029c04d81dd007e153434b895507520c541938151021a045c897916281870544053809b03ba00fc026869700b20ea41cc816f0185026e026869700b20ea486e8321073208ec0b7803f013600d40a88001026a029c061d27f02a20434063814501a9026e02c804d0002001e0038178809b013402ec00f0225013600580590d2e013402e80af172246cc6e380370c8605da02ec05d03ba00fa02ec00b02a2016402e80a7272a05542a5822502ae15a43c7875f18c5017634b85b901b9016614d80a702ea026c0ee803f029a153402c802b01d20f34556405980ba05440ba805880bb) (ReplayFast.packedGroup 6 0x440328005007e0234019850922ba483c36d4025807a0ccc0068137000e00fc00080cf225e0484012401d8d32001e0068009003a000c01c803d006e03747728006806f1a5c006801d000600fc01b85e5006900e6006801d000640fc003c007019d00d601f8669006602042bf80ce803b017401a801d048500d601f808d001202c4006813d19de0004096912f015200d4099855f07ce001c06782a10bb20ff404d849f0a1a011201ac5ed001204f4334803b014e0024096813d00ca143401a400d801a00241ed80a880530024014803e80571c4c3b384c8801b0034009803302a60334015808d005a00fc2f6867b001219a47de8b850fc20194180402b819a004c0678009006601c4000812102e202c40df82870222135c18191b2804f048c0504005807a002400280b10222004c0008121225e00fc19981530016003409680cf02ba3ef40b887e10e4a070c7f6802b02de0f8c0aa80270b460232013c6690bda0a2c5c28027014d0016004805d007e0f7c00380cf002202342f680a90072019409680e9016219a401d815d0a12010436d854b0a9a0554053800501a200aa020c03f0cd20174074800907be001c0678011011a17b400080a90e26194c32a80fe807719a4389871909a6211c25f80f50792014c19c403980120174096850d093e0f7c00380cf002202340748001225e00fc04080a1062e17b433487a30e2601142dd8a8b00923ae4383871907fa17cc05385490672176c0cd82b6800f01740968001070604840038c930101001e000838307720484004805d025a03a489780b1007e009426980070a020104839819c800f0004090912f0dce002403280b1108e041c003805d01d20004897803f0cd200e4608802a807319a404d80a70bbe00d62de807e804b04b40ae8fbd0fc21c940e180a900563fb40b7800900ca19a4020809f0a02026c7d385df014d0016002802480370ff400d80a6804b019404d81ef0047026c06e401f81463cea00dc5f30bf2008a004c01b001200f407e80870666009200dc0010032002400d803d066600d406781210cda032c050867d003e01f48b9401f8cfa1ed48b987230be617dc00f8386804f026c2ad907b0bb217cc14380ec803f1ef4053401b8d2e002402e8955010e006c01380cf019a02fc00f803280370174043801b0012000c08587f10065006e02e8087003602340ee8114805b0004090401b80ba02a41d180870012006c012c11b029600ca00dc01b010d007e091804e80370f3c023400f818a04a407d803880130024007801b015e00fc2f5801e8037003c04685ef003d002602180a9001200ec1c18001024200b400d803f0bbe029c0ae8157004a020492d812c8087002400a800f0162025c4dc4009805a00ec004801b007e177c05385ed012a02441e78043270605542a58679009a023c03d404d863601a2021c3fd1182026a01dc0090d2e006c01f85ed0076025404883cf00f6126c78485090eae000475387630106043c7de4025804a01c404d918a8077000c067401b8036029c2f1803b03ba023201dc23b0119002600480ca805b002405d401b8012006c0654017813642e42ab85d905ca014421e8de50032005a00dd4150d2e135400d85af19e200b434b809b02060184021402d8212047c74540098bd202342f2803f00aa179405c803e800f062c04f400380760024001800724e201d4845829723120082001c0af009a00440018081000600fc05385df015219a407487130eb6021c1e7851c802300ec34b80af007e013405385df0cd2000c00880e902d6033401587810065004601d80072312422c14b800924e201d4010400980020174004816f015e00fc02680a70bbe00ec00180a901d200b434b8e6b0a0a00440ab402d815202bc01f804d014e153401d86690d2e05ac016803280130134053803b000e02bc01f800324e247a41cb80a901d20a1c02c869702d6002202cc03b000602bc01f804d014e177c003927101d219a4389875b023601e40ab404d8076001c49c403b8002016c8188003015e016414d8099007e00ec9d381490da2008485f89bb01c6055479980a901d20584283403b8076000c039403b80b6000c02c804d05362a5405b91ab05ba50d40ef926101ca00ea02dc93900b1013604c86d1053627f48489435012646ac17593a7152a01342eb40598002029c06580af01ce44bc057803f0a9a19a402c87a30f1a49aa02cc54d000603a4190927d01d5015611d80a880a7194c5564051813610da01ec05d015100e695580a6806f0ccc0564035804e000c085402f8f461d4421483a70249007e017802a803300dc00980390aae00d40008051003e021c335820300b6032c05085e90cfa1ed4792816d019a006403b801501520da40af82010eee33c200cc051003e021c335805b006a032c2f487b51e4a0004050836701520064019403980a2007c043866b00de00dc3da8ea7014e00d40658165006500de001813b021500d60318012803f004c00180630d3200d400980630d32035c058401380b600fc2f680030276042c334803700a21f3c3b98013003e042434c938307fa3a6c019401f806e00f40018013010a00e400a832121ba08fc1cc801f00d500e601f81550a96000c02d85ed0216307a00fc01f007100f6001803700a6015402c8155007a08fa02cc0370d32000c0448012807b))) (q (ReplayFast.packedGroup 4 0x2a433680090066036400180670e0e1d4405980770016033423a80b10362134c1e48d01097d002e2f787b51d4e000c6ad802f014d001e0018009006203ca002c003001202c407b815c8007001401f8669001200cc05e85eb000e000c00581370f02033400780cb006a02c402e80a9009601949d4400f800e00fc3348033000a02f42f5800b000604dc006c7810d2e0332005c009000e002c3d480b08017001c0018005017a00cc0668473005a172a003c03f000a02f42f580330cd2001c00980cf0256002c06681230209002e0148007811a00fc00280bd0bd619a4040813d000e005403b819101960f340074007807e001405e8007011a04f4054803f0012020400280bd0bd619a40928287001600ec058400b807e001405e85eb0cd21ed479280090066198c03293130a1a00d494088b0800f04f42f580330cd21e040664005800a00fc334800d002201740748007006602342f6802a800f0004001800d00ba03a405480070022042408f8005007e19a4897810d02420ee4005849f1c9600741f58ee5270617040534011801a002401f8025002204f400f8037002a4374132802102922bbc053401f801200940088065000e00345b3809b0046027c54c801f00ae22da01bc00d00120094008813d007e19a43c28765000e02a40ae8009004a) (q (ReplayFast.packedGroup 2 0x2bc001400180ba000405e8005019602342f4800300120f4c054866d0066042c00381470f6a1dcc753800b002e017c058400b82ca3c6c00d8b98800f00cc066847908610016000800701790006054866d011a00cc08585ef001a042c046800b010217bc054866d006600640678001004e0012005c0cb0bde) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38296 : (runProg 6 (evenMask 217) (s38296,get4 s38296 0) p38296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h63 h64 h66 h82 h94 h96 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38296 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4020,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z797,Z5232,Z797,Z797⟩,⟨Z1885,(R Z6585 u44 44),Z1885,Z1885⟩,⟨(R u63 Z2839 63),(R Z7629 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4446 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1012 82),Z5368,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2058,Z6889,Z2058,Z2058⟩,⟨(R u57 Z3034 57),(R Z7843 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z461,Z4802,Z461,Z461⟩,⟨Z1220,(R (R Z5511 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2401,Z7073,Z2401,Z2401⟩,Z3522⟩,⟨⟨Z632,(R (R Z5027 u107 107) u124 124),Z632,Z632⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5723 u107 107) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2642,Z7267,Z2642,Z2642⟩,Z3761⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4176,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z851 65),Z5264,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z6759,Z1928,Z1928⟩,⟨(R Z2876 u127 127),(R Z7687 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4543,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,(R (R Z5388 u107 107) u124 124),Z1067,Z1067⟩,⟨(R u57 Z2099 57),(R Z6913 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326⟩,⟨⟨Z493,Z4853,Z493,Z493⟩,⟨(R u121 Z1268 121),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2451 u127 127),Z7145,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3585⟩,⟨⟨(R Z675 u46 46),Z5111,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1510 62),(R Z5754 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2662,(R Z7366 u44 44),Z2662,Z2662⟩,Z3808⟩⟩,⟨⟨⟨Z162,Z4274,Z162,Z162⟩,⟨(R u82 (R Z914 u66 66) 82),Z5292,(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,⟨Z1977,(R Z6814 u44 44),Z1977,Z1977⟩,⟨Z2923,Z7769,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z361 71),(R Z4667 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5412,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6984,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3385⟩,⟨⟨(R u28 Z549 28),(R Z4919 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1344 28),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2498,Z7193,Z2498,Z2498⟩,Z3656⟩,⟨⟨(R u7 Z713 7),(R Z5157 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u127 127),(R Z5798 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2740 u61 61),Z7456,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3859⟩⟩,⟨⟨⟨Z267,Z4392,Z267,Z267⟩,⟨Z966,Z5330,Z966,Z966⟩,⟨(R u71 Z2018 71),Z6860,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4748,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5454,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z7030,Z2295,Z2295⟩,Z3454⟩,⟨⟨Z590,Z4975,Z590,Z590⟩,⟨(R Z1391 u92 92),(R (R Z5635 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2560,Z7239,Z2560,Z2560⟩,Z3715⟩,⟨⟨(R u71 Z749 71),Z5202,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1767 36),(R Z5855 u124 124),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u62 Z2780 62),Z7579,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4058,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z806,(R (R (R Z5238 u32 32) u96 96) u107 107),Z806,Z806⟩,⟨Z1897,Z6685,Z1897,Z1897⟩,⟨Z2848,Z7636,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4452 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1027,(R Z5373 u107 107),Z1027,Z1027⟩,⟨Z2072,Z6894,Z2072,Z2072⟩,⟨(R u62 Z3192 62),(R Z7848 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z472,(R Z4824 u124 124),Z472,Z472⟩,⟨(R Z1229 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u63 Z2407 63),(R Z7078 u44 44),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3545⟩,⟨⟨Z644,(R (R Z5060 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1470 u61 61),Z5732,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2646,(R Z7274 u44 44),Z2646,Z2646⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4201 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z891 82),Z5272,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R Z1948 u46 46),(R Z6775 u44 44),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2888,Z7707,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),(R Z4582 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1074,Z5393,Z1074,Z1074⟩,⟨(R (R Z2131 u97 97) u107 107),Z6923,(R (R Z2131 u97 97) u107 107),(R (R Z2131 u97 97) u107 107)⟩,Z3341⟩,⟨⟨Z519,(R Z4866 u124 124),Z519,Z519⟩,⟨(R u121 Z1276 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2463,(R Z7154 u44 44),Z2463,Z2463⟩,Z3596⟩,⟨⟨Z679,(R (R Z5119 u32 32) u96 96),Z679,Z679⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨Z2693,(R Z7379 u44 44),Z2693,Z2693⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4302,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z926,Z5299,Z926,Z926⟩,⟨(R u7 Z1987 7),Z6831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2936 57),(R Z7778 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4696,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z5427,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2210 u44 44),(R Z6990 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3415⟩,⟨⟨(R u28 Z558 28),Z4929,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1350 28),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2507,(R Z7198 u44 44),Z2507,Z2507⟩,Z3668⟩,⟨⟨(R u7 Z720 7),Z5167,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5814 u107 107) u124 124),Z1712,Z1712⟩,⟨(R Z2745 u61 61),Z7465,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3863⟩⟩,⟨⟨⟨Z271,(R (R Z4425 u32 32) u96 96),Z271,Z271⟩,⟨Z970,(R (R (R Z5343 u32 32) u96 96) u107 107),Z970,Z970⟩,⟨(R u71 Z2023 71),(R Z6867 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7823 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4764,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5465,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7036 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4982 u32 32) u96 96) u107 107),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1397 28),(R (R Z5640 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z7244 u44 44),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3722⟩,⟨⟨Z762,(R (R Z5209 u32 32) u96 96),Z762,Z762⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5864 u124 124),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u62 Z2787 62),(R Z7601 u44 44),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4094,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z810 u96 96),(R (R Z5242 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1911,Z6733,Z1911,Z1911⟩,⟨Z2857,(R Z7663 u44 44),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,Z5377,Z1049,Z1049⟩,⟨(R Z2079 u100 100),Z6898,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7852 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z479,(R (R Z4830 u32 32) u96 96),Z479,Z479⟩,⟨(R Z1233 u96 96),(R (R (R Z5519 u32 32) u96 96) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u63 Z2415 63),(R Z7114 u44 44),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3550⟩,⟨⟨Z650,(R (R Z5075 u32 32) u96 96),Z650,Z650⟩,⟨Z1487,Z5739,Z1487,Z1487⟩,⟨Z2651,Z7286,Z2651,Z2651⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4240,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z897 82),(R Z5277 u107 107),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1954,Z6788,Z1954,Z1954⟩,⟨(R u128 Z2909 128),Z7717,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4632,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5398,Z1079,Z1079⟩,⟨(R (R Z2159 u44 44) u46 46),Z6939,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3357⟩,⟨⟨Z531,Z4876,Z531,Z531⟩,⟨Z1282,(R (R (R Z5608 u32 32) u96 96) u107 107),Z1282,Z1282⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7166,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R Z699 u94 94),(R (R Z5123 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1574 u32 32),Z5776,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2713 u100 100) u124 124),Z7423,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4317 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5307,Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z6837 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z7791 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4712,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5434 u32 32) u96 96) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2215,(R Z7012 u44 44),Z2215,Z2215⟩,Z3428⟩,⟨⟨Z574,(R Z4935 u124 124),Z574,Z574⟩,⟨Z1381,(R (R Z5626 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u57 Z2524 57),Z7216,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3675⟩,⟨⟨(R u71 Z733 71),Z5183,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5826 u124 124),Z1729,Z1729⟩,⟨Z2764,Z7471,Z2764,Z2764⟩,Z3874⟩⟩,⟨⟨⟨Z293,(R (R Z4430 u32 32) u96 96),Z293,Z293⟩,⟨(R u28 Z987 28),(R (R Z5347 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2038,(R Z6878 u44 44),Z2038,Z2038⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7828 u44 44) u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4776,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,(R Z5471 u124 124),Z1195,Z1195⟩,⟨Z2334,Z7046,Z2334,Z2334⟩,Z3498⟩,⟨⟨Z609,(R (R Z4986 u32 32) u96 96),Z609,Z609⟩,⟨(R u28 Z1404 28),(R (R Z5647 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7258,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3738⟩,⟨⟨Z780,Z5215,Z780,Z780⟩,⟨(R u36 Z1822 36),Z6041,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2795,(R Z7608 u44 44),Z2795,Z2795⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4139 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5258,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1922 u97 97),Z6753,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2872 u127 127),Z7681,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4532,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1056,(R Z5383 u107 107),Z1056,Z1056⟩,⟨Z2083,Z6909,Z2083,Z2083⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R Z488 u66 66),(R (R Z4834 u32 32) u96 96),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u57 Z1242 57),Z5574,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2431,Z7123,Z2431,Z2431⟩,Z3566⟩,⟨⟨Z654,Z5091,Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),Z5747,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2657,Z7298,Z2657,Z2657⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4262 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z905 82),Z5286,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z1973 u118 118),Z6809,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u128 Z2913 128),(R Z7727 u44 44),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4656,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1102 u18 18),(R Z5406 u124 124),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2166,Z6971,Z2166,Z2166⟩,Z3376⟩,⟨⟨(R Z544 u107 107),(R Z4892 u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1313 u18 18),(R (R Z5612 u32 32) u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u128 Z2488 128),Z7171,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3647⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5142,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5784 u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2719,(R Z7440 u44 44),Z2719,Z2719⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4364 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z954,Z5316,Z954,Z954⟩,⟨(R u71 Z2010 71),(R Z6852 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),(R Z7799 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4736,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R (R Z5438 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2291 u107 107) u124 124),Z7021,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3447⟩,⟨⟨Z581,(R (R Z4953 u32 32) u96 96),Z581,Z581⟩,⟨Z1387,(R (R (R Z5630 u32 32) u96 96) u124 124),Z1387,Z1387⟩,⟨(R u121 Z2542 121),Z7227,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u71 Z742 71),(R (R Z5195 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R Z5845 u124 124),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7482,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3878⟩⟩,⟨⟨⟨Z297,(R (R Z4438 u32 32) u96 96),Z297,Z297⟩,⟨Z1003,Z5363,Z1003,Z1003⟩,⟨(R u36 Z2047 36),Z6884,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7832 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z452,(R Z4790 u107 107),Z452,Z452⟩,⟨(R Z1207 u32 32),(R Z5492 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7052,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3505⟩,⟨⟨Z626,(R Z5010 u124 124),Z626,Z626⟩,⟨(R u28 Z1414 28),Z5714,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2635 u52 52),(R Z7263 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3757⟩,⟨⟨Z785,(R Z5220 u124 124),Z785,Z785⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6329,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u63 Z2830 63),(R Z7623 u44 44),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4000 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R Z5233 u124 124),Z799,Z799⟩,⟨Z1893,Z6633,Z1893,Z1893⟩,⟨(R u63 Z2840 63),(R Z7630 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4447 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1015,Z5369,Z1015,Z1015⟩,⟨Z2059,Z6890,Z2059,Z2059⟩,⟨(R u121 Z3059 121),(R (R Z7844 u44 44) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z467,Z4807,Z467,Z467⟩,⟨Z1221,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1221,Z1221⟩,⟨Z2402,Z7074,Z2402,Z2402⟩,Z3524⟩,⟨⟨Z635,Z5044,Z635,Z635⟩,⟨Z1447,Z5728,Z1447,Z1447⟩,⟨Z2643,(R Z7268 u44 44),Z2643,Z2643⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4179,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z5265,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z6760 u44 44),Z1931,Z1931⟩,⟨(R Z2877 u127 127),(R Z7701 u44 44),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4544,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1070,Z5390,Z1070,Z1070⟩,⟨(R u121 Z2115 121),(R Z6915 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3328⟩,⟨⟨Z514,Z4856,Z514,Z514⟩,⟨(R u121 Z1270 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7149,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3589⟩,⟨⟨(R Z676 u46 46),(R (R Z5116 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1518 62),(R (R Z5759 u107 107) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2663,Z7367,Z2663,Z2663⟩,Z3817⟩⟩,⟨⟨⟨Z184,Z4282,Z184,Z184⟩,⟨(R u82 (R Z915 u66 66) 82),Z5293,(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨(R u7 Z1981 7),(R Z6816 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2924 128),Z7771,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4668 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5413 u124 124),Z1129,Z1129⟩,⟨(R (R Z2187 u110 110) u122 122),Z6985,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3386⟩,⟨⟨Z551,Z4922,Z551,Z551⟩,⟨(R u28 Z1346 28),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u128 Z2499 128),Z7194,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3658⟩,⟨⟨(R u7 Z714 7),(R Z5159 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R Z5800 u107 107) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2741 u61 61),(R Z7457 u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3860⟩⟩,⟨⟨⟨Z268,Z4396,Z268,Z268⟩,⟨Z967,(R Z5338 u124 124),Z967,Z967⟩,⟨(R u71 Z2019 71),(R Z6861 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7812 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4749 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5457,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,(R Z7031 u44 44),Z2310,Z2310⟩,Z3456⟩,⟨⟨(R Z593 u92 92),(R Z4977 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1392 u92 92),(R (R (R Z5636 u32 32) u96 96) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2566,Z7240,Z2566,Z2566⟩,Z3716⟩,⟨⟨(R u71 Z751 71),Z5204,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1773 36),Z5857,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u62 Z2781 62),(R Z7584 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4070 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z807 u96 96),(R (R Z5239 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1899,Z6705,Z1899,Z1899⟩,⟨Z2852,Z7638,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4454 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,Z5374,Z1032,Z1032⟩,⟨Z2076,Z6895,Z2076,Z2076⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z7849 u44 44) u52 52),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4827 u32 32) u96 96),Z473,Z473⟩,⟨(R Z1230 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u63 Z2409 63),(R Z7080 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3546⟩,⟨⟨Z646,Z5062,Z646,Z646⟩,⟨(R Z1472 u61 61),Z5733,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2647,Z7277,Z2647,Z2647⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4202 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z892 82),Z5273,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R Z1949 u46 46),Z6784,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7708 u44 44),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z334,(R Z4608 u107 107),Z334,Z334⟩,⟨Z1075,Z5394,Z1075,Z1075⟩,⟨Z2136,Z6927,Z2136,Z2136⟩,Z3351⟩,⟨⟨Z520,(R Z4868 u107 107),Z520,Z520⟩,⟨(R u121 Z1277 121),(R (R Z5604 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7155,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3606⟩,⟨⟨Z680,(R (R Z5120 u32 32) u96 96),Z680,Z680⟩,⟨(R u63 Z1566 63),Z5769,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2696,(R Z7392 u44 44),Z2696,Z2696⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4303,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z938,Z5300,Z938,Z938⟩,⟨(R u7 Z1990 7),Z6832,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7779,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4700,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5429 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2212 u44 44),(R Z7005 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3422⟩,⟨⟨(R u28 Z560 28),Z4931,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1358,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z7199,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨(R u7 Z722 7),Z5168,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1723 36),Z5819,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2757,Z7467,Z2757,Z2757⟩,Z3866⟩⟩,⟨⟨⟨Z287,(R (R Z4426 u32 32) u96 96),Z287,Z287⟩,⟨(R u28 Z975 28),(R (R Z5344 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2024,(R Z6874 u44 44),Z2024,Z2024⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7824,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4771 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z5466,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7038,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R Z597 u92 92),(R (R Z4983 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1398 28),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7246 u52 52),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3733⟩,⟨⟨Z771,Z5211,Z771,Z771⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),(R Z5866 u124 124),(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,⟨(R u62 Z2789 62),(R Z7603 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4108,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5243 u32 32) u96 96),Z811,Z811⟩,⟨(R Z1919 u97 97),(R Z6744 u44 44),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2858,Z7668,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,Z5378,Z1051,Z1051⟩,⟨Z2080,(R Z6899 u52 52),Z2080,Z2080⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z482,(R (R Z4831 u32 32) u96 96),Z482,Z482⟩,⟨(R Z1234 u96 96),(R Z5540 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u63 Z2420 63),Z7119,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3560⟩,⟨⟨Z651,Z5077,Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),Z5740,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2652,(R Z7287 u44 44),Z2652,Z2652⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4244,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z899 82),(R Z5278 u107 107),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1957,(R Z6789 u44 44),Z1957,Z1957⟩,⟨Z2910,(R Z7723 u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z338 7),(R Z4642 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1080,(R Z5401 u124 124),Z1080,Z1080⟩,⟨(R Z2161 u46 46),Z6941,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3372⟩,⟨⟨Z540,(R Z4881 u124 124),Z540,Z540⟩,⟨Z1288,(R (R Z5609 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2485,(R Z7167 u44 44),Z2485,Z2485⟩,Z3620⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5124 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1590,(R Z5777 u124 124),Z1590,Z1590⟩,⟨(R (R Z2716 u100 100) u124 124),Z7435,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4318 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z945,(R Z5308 u124 124),Z945,Z945⟩,⟨(R u7 Z1996 7),Z6848,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R (R Z7792 u44 44) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4716 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2281,Z7015,Z2281,Z2281⟩,Z3430⟩,⟨⟨Z576,(R (R Z4939 u32 32) u96 96),Z576,Z576⟩,⟨Z1384,(R (R Z5627 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u57 Z2525 57),Z7218,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3677⟩,⟨⟨(R u71 Z736 71),Z5184,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R Z5830 u124 124),Z1755,Z1755⟩,⟨(R (R Z2766 u118 118) u125 125),Z7473,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4432 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u82 Z997 82),(R (R Z5348 u32 32) u96 96),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u36 Z2041 36),(R (R Z6879 u44 44) u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3020 57),(R Z7829 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,Z4777,Z436,Z436⟩,⟨(R Z1203 u32 32),(R Z5476 u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2336,Z7048,Z2336,Z2336⟩,Z3500⟩,⟨⟨Z615,(R (R Z4987 u32 32) u96 96),Z615,Z615⟩,⟨(R u28 Z1408 28),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2613,Z7260,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R Z781 u32 32),Z5216,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u36 Z1825 36),Z6057,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2825,Z7613,Z2825,Z2825⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4140 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5260,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1923 u97 97),Z6755,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2873 u127 127),(R Z7682 u44 44),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4536,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1058,(R Z5385 u107 107),Z1058,Z1058⟩,⟨(R u57 Z2086 57),Z6910,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨(R Z490 u66 66),(R (R Z4835 u32 32) u96 96),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u57 Z1248 57),(R Z5575 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7124 u44 44),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3570⟩,⟨⟨Z657,Z5095,Z657,Z657⟩,⟨(R Z1499 u125 125),(R Z5748 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2658,(R Z7328 u44 44),Z2658,Z2658⟩,Z3803⟩⟩,⟨⟨⟨Z141,(R (R Z4263 u32 32) u96 96),Z141,Z141⟩,⟨(R u82 Z908 82),Z5288,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6810,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2914,(R (R Z7728 u44 44) u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),Z4658,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u82 Z1103 82),Z5408,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2171,Z6975,Z2171,Z2171⟩,Z3378⟩,⟨⟨(R Z545 u107 107),(R Z4899 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u82 Z1322 82),(R (R Z5613 u32 32) u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2489,Z7179,Z2489,Z2489⟩,Z3649⟩,⟨⟨Z705,Z5145,Z705,Z705⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5786 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2720,(R Z7442 u52 52),Z2720,Z2720⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4370 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z5318 u107 107),Z958,Z958⟩,⟨(R u71 Z2012 71),(R Z6854 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z7800,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4738 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R (R Z5439 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z7022,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,Z3449⟩,⟨⟨Z583,Z4955,Z583,Z583⟩,⟨(R Z1388 u92 92),(R (R Z5632 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2544 121),Z7231,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3710⟩,⟨⟨(R u71 Z745 71),Z5197,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z5848 u124 124),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2771 u125 125),(R Z7483 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4440 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1006,(R Z5364 u107 107),Z1006,Z1006⟩,⟨(R u36 Z2048 36),Z6885,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7834,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z453,Z4794,Z453,Z453⟩,⟨Z1209,Z5495,Z1209,Z1209⟩,⟨(R (R Z2345 u110 110) u125 125),Z7059,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3506⟩,⟨⟨Z628,(R Z5019 u124 124),Z628,Z628⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5715 u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2637 u52 52),Z7264,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3758⟩,⟨⟨Z788,(R (R Z5222 u32 32) u96 96),Z788,Z788⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6513,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u63 Z2833 63),(R Z7625 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z802,(R (R Z5236 u32 32) u96 96),Z802,Z802⟩,⟨Z1894,Z6653,Z1894,Z1894⟩,⟨(R u63 Z2842 63),Z7634,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4448 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1021 u92 92),Z5370,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2070,Z6892,Z2070,Z2070⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7845 u44 44),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z469,(R Z4811 u124 124),Z469,Z469⟩,⟨Z1224,(R (R Z5513 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u63 Z2404 63),Z7075,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3528⟩,⟨⟨Z638,(R Z5045 u124 124),Z638,Z638⟩,⟨Z1461,Z5729,Z1461,Z1461⟩,⟨Z2644,Z7271,Z2644,Z2644⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4184 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z5266 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z6761,Z1937,Z1937⟩,⟨Z2878,(R Z7703 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,Z5391,Z1072,Z1072⟩,⟨(R u121 Z2119 121),Z6916,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3335⟩,⟨⟨Z515,(R Z4857 u124 124),Z515,Z515⟩,⟨(R u121 Z1271 121),(R (R Z5601 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7151,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3591⟩,⟨⟨(R Z677 u46 46),(R (R Z5117 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1519 62),Z5761,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2664,(R Z7368 u52 52),Z2664,Z2664⟩,Z3823⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4286,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),Z5294,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u7 Z1984 7),(R Z6825 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2927 u118 118),(R Z7772 u44 44),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z363 71),Z4684,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5415 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6987,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u28 Z552 28),(R (R Z4924 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1347 28),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u128 Z2500 128),Z7195,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R Z5161 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R (R Z5809 u107 107) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2743 u61 61),(R Z7459 u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3861⟩⟩,⟨⟨⟨Z269,Z4408,Z269,Z269⟩,⟨Z968,(R (R Z5341 u32 32) u96 96),Z968,Z968⟩,⟨(R u71 Z2021 71),(R Z6865 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7813 u44 44) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4753,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5460,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2313,(R (R Z7032 u44 44) u52 52),Z2313,Z2313⟩,Z3458⟩,⟨⟨Z594,(R (R Z4980 u32 32) u96 96),Z594,Z594⟩,⟨Z1393,(R (R Z5638 u32 32) u96 96),Z1393,Z1393⟩,⟨(R Z2581 u52 52),Z7241,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3718⟩,⟨⟨Z754,Z5205,Z754,Z754⟩,⟨Z1791,(R Z5858 u124 124),Z1791,Z1791⟩,⟨(R u62 Z2783 62),(R Z7586 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4072 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z808 u96 96),(R (R Z5240 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1900,Z6713,Z1900,Z1900⟩,⟨Z2854,(R Z7658 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4456 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,Z5375,Z1044,Z1044⟩,⟨(R Z2077 u100 100),Z6896,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 Z3231 63),(R Z7850 u44 44),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z476,(R (R Z4828 u32 32) u96 96),Z476,Z476⟩,⟨Z1231,(R (R Z5517 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u63 Z2413 63),Z7081,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3547⟩,⟨⟨Z647,Z5070,Z647,Z647⟩,⟨Z1484,Z5734,Z1484,Z1484⟩,⟨Z2648,Z7278,Z2648,Z2648⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4204 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z894 82),Z5274,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1950 u46 46),Z6785,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7713,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4616 u107 107) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z5395 u124 124),Z1076,Z1076⟩,⟨Z2145,Z6937,Z2145,Z2145⟩,Z3353⟩,⟨⟨Z522,(R Z4869 u107 107),Z522,Z522⟩,⟨(R u121 Z1279 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7157,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3609⟩,⟨⟨Z683,(R (R Z5121 u32 32) u96 96),Z683,Z683⟩,⟨(R u63 Z1568 63),(R Z5772 u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2699,(R (R Z7393 u44 44) u52 52),Z2699,Z2699⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R Z5301 u124 124),Z940,Z940⟩,⟨(R u7 Z1992 7),Z6834,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z7785 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4702 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2213 u44 44),(R Z7007 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3425⟩,⟨⟨(R u28 Z563 28),Z4933,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1378,(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),Z1378,Z1378⟩,⟨(R u57 Z2512 57),(R Z7200 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3671⟩,⟨⟨(R u7 Z723 7),(R Z5176 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1724 36),(R Z5821 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2758,Z7469,Z2758,Z2758⟩,Z3868⟩⟩,⟨⟨⟨Z288,(R (R Z4427 u32 32) u96 96),Z288,Z288⟩,⟨Z976,(R (R Z5345 u32 32) u96 96),Z976,Z976⟩,⟨Z2030,Z6875,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7825 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4774,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,Z5467,Z1177,Z1177⟩,⟨(R (R Z2320 u46 46) u61 61),Z7042,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R Z598 u92 92),(R (R Z4984 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1402 28),(R (R Z5643 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u82 Z2596 82),Z7247,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3735⟩,⟨⟨Z773,Z5212,Z773,Z773⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5869 u124 124),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 Z2790 62),Z7605,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4116 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R (R Z5244 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u97 97),Z6749,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2863,(R Z7669 u44 44),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1053,(R Z5380 u124 124),Z1053,Z1053⟩,⟨(R Z2081 u100 100),Z6900,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z485,(R (R Z4832 u32 32) u96 96),Z485,Z485⟩,⟨Z1235,(R Z5549 u124 124),Z1235,Z1235⟩,⟨Z2423,Z7120,Z2423,Z2423⟩,Z3563⟩,⟨⟨Z652,Z5081,Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5741 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2655,(R (R Z7288 u44 44) u52 52),Z2655,Z2655⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4248 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z901 82),(R Z5279 u107 107),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1963,Z6790,Z1963,Z1963⟩,⟨Z2911,(R Z7725 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z339 7),(R Z4644 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1098 u18 18),Z5404,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6944 u52 52),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3373⟩,⟨⟨(R Z541 u107 107),Z4886,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u28 Z1291 28),(R (R Z5610 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u128 Z2486 128),(R (R Z7168 u44 44) u52 52),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3644⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5125 u32 32) u96 96) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1591,(R Z5781 u124 124),Z1591,Z1591⟩,⟨(R (R Z2717 u100 100) u124 124),Z7436,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4319 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z948,(R Z5310 u124 124),Z948,Z948⟩,⟨(R u7 Z1997 7),Z6849,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7793 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,(R Z4723 u124 124),Z386,Z386⟩,⟨(R u7 Z1148 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7017,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3443⟩,⟨⟨Z577,Z4942,Z577,Z577⟩,⟨Z1385,(R (R Z5628 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u121 Z2535 121),(R Z7223 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨(R u71 Z739 71),(R Z5185 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z5833 u124 124),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7479 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3876⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R (R Z4434 u32 32) u96 96) u107 107),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z999 82),(R (R Z5349 u32 32) u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u36 Z2042 36),(R Z6880 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3021 57),(R Z7830 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R Z4782 u124 124),Z440,Z440⟩,⟨Z1205,(R (R Z5479 u107 107) u124 124),Z1205,Z1205⟩,⟨Z2339,(R Z7049 u44 44),Z2339,Z2339⟩,Z3501⟩,⟨⟨Z620,(R (R Z4988 u32 32) u96 96),Z620,Z620⟩,⟨(R u28 Z1409 28),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2632,(R Z7261 u44 44),Z2632,Z2632⟩,Z3741⟩,⟨⟨(R Z783 u32 32),Z5218,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u36 Z1831 36),Z6213,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2826,(R Z7614 u44 44),Z2826,Z2826⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5261,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1924,Z6756,Z1924,Z1924⟩,⟨Z2874,(R (R Z7683 u44 44) u52 52),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z327 71),Z4540,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1060,(R Z5386 u107 107),Z1060,Z1060⟩,⟨(R u57 Z2089 57),Z6911,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322⟩,⟨⟨(R Z491 u66 66),(R (R (R Z4836 u32 32) u96 96) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1256,(R Z5582 u124 124),Z1256,Z1256⟩,⟨(R Z2449 u107 107),(R Z7126 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3581⟩,⟨⟨Z663,Z5099,Z663,Z663⟩,⟨(R u62 Z1507 62),(R Z5750 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2660,Z7332,Z2660,Z2660⟩,Z3805⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4264 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 (R Z911 u66 66) 82),Z5289,(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6811,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u128 Z2921 128),(R Z7729 u44 44),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4665 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u82 Z1108 82),Z5409,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2177,Z6976,Z2177,Z2177⟩,Z3382⟩,⟨⟨Z546,(R Z4901 u124 124),Z546,Z546⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5614 u32 32) u96 96),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u128 Z2490 128),Z7185,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3651⟩,⟨⟨(R u7 Z707 7),(R Z5146 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5792 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2731,Z7453,Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨Z247,(R (R Z4372 u32 32) u96 96),Z247,Z247⟩,⟨Z961,Z5320,Z961,Z961⟩,⟨(R u71 Z2013 71),Z6858,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z7802,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4741,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R (R Z5440 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),(R Z7027 u44 44),(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,Z3451⟩,⟨⟨Z585,Z4960,Z585,Z585⟩,⟨(R Z1389 u92 92),(R (R Z5633 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2548 121),(R Z7234 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u71 Z746 71),Z5198,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5850 u124 124),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u62 Z2774 62),(R (R Z7484 u44 44) u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4442 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u82 Z1008 82),Z5365,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u36 Z2049 36),Z6886,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7837 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z456,(R Z4797 u124 124),Z456,Z456⟩,⟨Z1212,(R Z5497 u124 124),Z1212,Z1212⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7066 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z629,(R Z5025 u107 107),Z629,Z629⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5717 u107 107),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R Z2638 u52 52),Z7265,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3759⟩,⟨⟨Z791,Z5229,Z791,Z791⟩,⟨Z1871,(R Z6525 u52 52),Z1871,Z1871⟩,⟨(R u63 Z2834 63),(R Z7627 u44 44),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4044 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z805 u96 96),(R (R Z5237 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1895,Z6677,Z1895,Z1895⟩,⟨(R u63 Z2843 63),Z7635,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4450 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,(R Z5371 u124 124),Z1023,Z1023⟩,⟨Z2071,Z6893,Z2071,Z2071⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7846 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z470,(R (R Z4813 u32 32) u96 96),Z470,Z470⟩,⟨Z1227,(R (R Z5514 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2406,Z7077,Z2406,Z2406⟩,Z3531⟩,⟨⟨Z641,(R Z5052 u124 124),Z641,Z641⟩,⟨(R Z1469 u61 61),(R Z5730 u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2645,Z7273,Z2645,Z2645⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5271,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1945 u46 46),(R Z6762 u52 52),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2881,Z7705,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z332 71),Z4576,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1073,Z5392,Z1073,Z1073⟩,⟨(R u121 Z2128 121),Z6920,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩,⟨⟨Z518,Z4863,Z518,Z518⟩,⟨(R u121 Z1274 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2454,Z7153,Z2454,Z2454⟩,Z3595⟩,⟨⟨(R Z678 u46 46),(R (R (R Z5118 u32 32) u96 96) u107 107),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1520 62),(R Z5766 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2665,(R Z7373 u44 44),Z2665,Z2665⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4298,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z917,(R Z5296 u124 124),Z917,Z917⟩,⟨(R u7 Z1986 7),Z6830,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2933 57),Z7777,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4688 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R (R Z5418 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z6988 u44 44),Z2207,Z2207⟩,Z3390⟩,⟨⟨(R u28 Z554 28),(R Z4928 u107 107),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1349 28),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2502 u110 110),Z7197,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3665⟩,⟨⟨(R u7 Z719 7),(R (R Z5163 u107 107) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R Z5812 u107 107) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2744 u61 61),(R Z7464 u44 44),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3862⟩⟩,⟨⟨⟨Z270,(R Z4416 u124 124),Z270,Z270⟩,⟨Z969,(R (R Z5342 u32 32) u96 96),Z969,Z969⟩,⟨(R u71 Z2022 71),Z6866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7814 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4755 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5462 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7033 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R Z595 u92 92),(R (R Z4981 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1396 28),(R (R Z5639 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2582 u18 18) u52 52),Z7243,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3719⟩,⟨⟨Z758,(R Z5206 u124 124),Z758,Z758⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),(R Z5860 u124 124),(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,⟨(R u62 Z2786 62),Z7598,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u96 96),(R (R Z5241 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1905,Z6731,Z1905,Z1905⟩,⟨Z2855,Z7659,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4458 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,Z5376,Z1046,Z1046⟩,⟨(R Z2078 u100 100),(R Z6897 u44 44),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7851 u44 44) u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z478,(R (R (R Z4829 u32 32) u96 96) u107 107),Z478,Z478⟩,⟨(R Z1232 u96 96),(R (R Z5518 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2414,Z7111,Z2414,Z2414⟩,Z3548⟩,⟨⟨Z649,(R Z5071 u124 124),Z649,Z649⟩,⟨Z1485,(R Z5736 u124 124),Z1485,Z1485⟩,⟨Z2649,(R Z7283 u44 44),Z2649,Z2649⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4232,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z895 82),(R Z5275 u124 124),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1951,Z6786,Z1951,Z1951⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7714 u44 44),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4624,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1078,Z5397,Z1078,Z1078⟩,⟨(R (R Z2157 u44 44) u46 46),Z6938,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3355⟩,⟨⟨Z525,(R (R Z4874 u107 107) u124 124),Z525,Z525⟩,⟨(R u121 Z1280 121),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7163 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3611⟩,⟨⟨Z689,(R (R Z5122 u32 32) u96 96),Z689,Z689⟩,⟨(R u63 Z1569 63),Z5775,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2705,(R Z7419 u44 44),Z2705,Z2705⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4308 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R Z5305 u124 124),Z942,Z942⟩,⟨(R u7 Z1993 7),(R Z6835 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7787 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4704 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2214 u44 44),Z7011,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3427⟩,⟨⟨Z573,Z4934,Z573,Z573⟩,⟨Z1379,(R (R Z5625 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u57 Z2518 57),Z7201,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3672⟩,⟨⟨(R u7 Z725 7),(R Z5181 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1726 36),Z5825,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2761,(R Z7470 u44 44),Z2761,Z2761⟩,Z3873⟩⟩,⟨⟨⟨Z289,(R (R Z4428 u32 32) u96 96),Z289,Z289⟩,⟨(R u28 Z978 28),(R (R Z5346 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z2035 36),(R Z6876 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3018,(R Z7827 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4775 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5469,Z1182,Z1182⟩,⟨(R Z2321 u61 61),Z7045,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3473⟩,⟨⟨Z599,(R (R Z4985 u32 32) u96 96),Z599,Z599⟩,⟨(R u28 Z1403 28),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u82 Z2602 82),Z7257,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3737⟩,⟨⟨(R Z779 u32 32),Z5214,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1819 36),Z6029,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u62 Z2792 62),Z7607,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4138 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1921,Z6751,Z1921,Z1921⟩,⟨Z2864,Z7672,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1054,(R Z5382 u107 107),Z1054,Z1054⟩,⟨(R Z2082 u100 100),Z6906,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R Z487 u66 66),(R (R Z4833 u32 32) u96 96),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u57 Z1239 57),(R (R Z5557 u107 107) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2429,Z7121,Z2429,Z2429⟩,Z3564⟩,⟨⟨Z653,(R (R Z5089 u32 32) u96 96),Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5745 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2656,(R Z7289 u44 44),Z2656,Z2656⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4261 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z903 82),(R (R Z5283 u107 107) u124 124),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6791 u52 52),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u128 Z2912 128),Z7726,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4650,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1101 u18 18),Z5405,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2164,(R Z6967 u44 44),Z2164,Z2164⟩,Z3375⟩,⟨⟨(R Z543 u107 107),(R Z4887 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u28 Z1300 28),(R (R Z5611 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2487,(R Z7169 u44 44),Z2487,Z2487⟩,Z3645⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5138,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),Z5783,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2718 u100 100) u124 124),Z7437,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4320 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z952,(R (R Z5314 u32 32) u96 96),Z952,Z952⟩,⟨(R u71 Z2007 71),Z6851,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7796 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,(R Z4724 u124 124),Z387,Z387⟩,⟨(R u7 Z1149 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z7018 u44 44),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3446⟩,⟨⟨Z579,(R Z4950 u124 124),Z579,Z579⟩,⟨Z1386,(R (R Z5629 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u121 Z2538 121),(R Z7225 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩,⟨⟨(R u71 Z740 71),Z5187,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R Z5841 u124 124),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7480,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3877⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R (R Z4436 u32 32) u96 96) u107 107),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1000 82),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2044,(R Z6881 u52 52),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7831,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z450,(R (R Z4786 u32 32) u96 96),Z450,Z450⟩,⟨(R Z1206 u32 32),Z5481,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7051 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3503⟩,⟨⟨Z625,(R (R (R Z4989 u32 32) u96 96) u124 124),Z625,Z625⟩,⟨(R u28 Z1410 28),Z5713,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2634 u52 52),Z7262,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3756⟩,⟨⟨(R Z784 u32 32),Z5219,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6273,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u63 Z2827 63),Z7615,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z3998 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z5262,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6757,Z1925,Z1925⟩,⟨(R Z2875 u127 127),(R Z7684 u44 44),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4541,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1064,(R Z5387 u107 107),Z1064,Z1064⟩,⟨(R u57 Z2095 57),Z6912,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3323⟩,⟨⟨(R Z492 u66 66),Z4852,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u121 Z1265 121),(R (R Z5598 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7137,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3583⟩,⟨⟨Z664,(R (R Z5102 u32 32) u96 96),Z664,Z664⟩,⟨(R u62 Z1509 62),(R Z5753 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2661,(R Z7351 u52 52),Z2661,Z2661⟩,Z3806⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4270,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u82 (R Z913 u66 66) 82),(R Z5290 u124 124),(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6813,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u128 Z2922 128),(R Z7732 u52 52),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4666 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u82 Z1114 82),(R Z5410 u124 124),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6983,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3384⟩,⟨⟨Z547,(R (R Z4908 u32 32) u96 96),Z547,Z547⟩,⟨Z1341,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1341,Z1341⟩,⟨(R u128 Z2497 128),Z7191,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3653⟩,⟨⟨(R u7 Z710 7),Z5151,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5794 u107 107) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2735,Z7454,Z2735,Z2735⟩,Z3858⟩⟩,⟨⟨⟨Z262,Z4380,Z262,Z262⟩,⟨Z964,(R (R Z5327 u32 32) u96 96),Z964,Z964⟩,⟨(R u71 Z2016 71),(R Z6859 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7808 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4745,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7028,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3452⟩,⟨⟨Z587,(R (R Z4966 u32 32) u96 96),Z587,Z587⟩,⟨(R Z1390 u92 92),(R (R Z5634 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2551 121),Z7237,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨(R u71 Z748 71),(R Z5199 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R u62 Z2777 62),(R Z7485 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4445 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u82 Z1009 82),Z5367,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z2054,Z6888,Z2054,Z2054⟩,⟨(R u57 Z3032 57),(R (R Z7838 u44 44) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,(R (R Z4800 u32 32) u96 96),Z459,Z459⟩,⟨Z1215,(R Z5504 u124 124),Z1215,Z1215⟩,⟨(R Z2347 u125 125),Z7067,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3521⟩,⟨⟨Z631,(R Z5026 u107 107),Z631,Z631⟩,⟨(R u28 Z1418 28),(R Z5722 u107 107),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2640,Z7266,Z2640,Z2640⟩,Z3760⟩,⟨⟨Z795,Z5231,Z795,Z795⟩,⟨Z1879,Z6581,Z1879,Z1879⟩,⟨(R u63 Z2836 63),(R (R Z7628 u44 44) u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38296 ok38296)
