import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s18360 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 69825498701911) (lf 3457353)) (node (node (lf 1187979) (lf 116554273030196) (lf 1187979) (lf 1187979)) (node (lf 140200686117023) (lf 792714901499150356) (lf 140200686117023) (lf 140200686117023)) (lf 1908841) (lf 9060139048)) (node (node (lf 270357) (lf 8265006138411358617658) (lf 270357) (lf 270357)) (node (lf 5973286983) (lf 8560226081394077073430) (lf 5973286983) (lf 5973286983)) (lf 958549) (lf 10469408796)) (node (node (lf 1351717) (lf 15033172040) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 7969885243834116915238) (lf 6107619411) (lf 6107619411)) (lf 3195139) (lf 4832280616))) (node (node (node (lf 1597579) (lf 1008900880974135340) (lf 1597579) (lf 1597579)) (node (lf 105564995960976) (lf 1103509465208782916) (lf 105564995960976) (lf 105564995960976)) (lf 12986944728738600517664) (lf 3162463)) (node (node (lf 2214731789) (lf 1117015860944044084) (lf 2214731789) (lf 2214731789)) (node (lf 141300197744817) (lf 7674737328758622568468) (lf 141300197744817) (lf 141300197744817)) (lf 130857723248810) (lf 9328836660)) (node (node (lf 18143888236565) (lf 8412670162993851039802) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388921925) (lf 999890383049900064) (lf 44535388921925) (lf 44535388921925)) (lf 16712130791) (lf 85767678918684)) (node (node (lf 30239321546787) (lf 13690912844) (lf 30239321546787) (lf 30239321546787)) (node (lf 1098995421161226388) (lf 972881985465417790) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211535) (lf 12885426216))) (node (node (node (lf 13221798021) (lf 112155286749236) (lf 13221798021) (lf 13221798021)) (node (lf 11437512780695877238806) (lf 855760899175350284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1859779) (lf 3359091)) (node (node (lf 10403094675) (lf 12885426230) (lf 10403094675) (lf 10403094675)) (node (lf 15235342531) (lf 891795194289324054) (lf 15235342531) (lf 15235342531)) (lf 13503584176538181550126) (lf 136348502523990)) (node (node (lf 6375612447) (lf 1144019866924679232) (lf 6375612447) (lf 6375612447)) (node (lf 1695823) (lf 972886377069330464) (lf 1695823) (lf 1695823)) (lf 1007707) (lf 116558702215196)) (node (node (lf 10994466657705893576714) (lf 1144030862041071700) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53332287332425) (lf 8560172060188781084734) (lf 53332287332425) (lf 53332287332425)) (lf 3162407) (lf 14227767336))) (node (node (node (lf 42334217805837) (lf 112155286896692) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015911276699) (lf 7969669061156398088212) (lf 105015911276699) (lf 105015911276699)) (lf 1892455) (lf 3473789)) (node (node (lf 116558232961156) (lf 125351037157430) (lf 116558232961156) (lf 116558232961156)) (node (lf 954875284410613892) (lf 882806692101259286) (lf 954875284410613892) (lf 954875284410613892)) (lf 811059) (lf 1144000075715117084)) (node (node (lf 6510092321) (lf 1035940071326974024) (lf 6510092321) (lf 6510092321)) (node (lf 16040845519) (lf 855785095276511268) (lf 16040845519) (lf 16040845519)) (lf 141304358887615) (lf 1035922479140667432)) (node (node (lf 792728653582860428) (lf 15301640278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 104576584825608357357895706) (lf 8191327260602071187536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424567) (lf 17046683688)))) (node (node (node (node (lf 9518817198302440800260) (lf 1008900880974020652) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 16040452267) (lf 675621316220600340) (lf 16040452267) (lf 16040452267)) (lf 140202833862815) (lf 3391829)) (node (node (lf 1695889) (lf 1144030862041055284) (lf 1695889) (lf 1695889)) (node (lf 1144019871287689390) (lf 891794094777696276) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 66527500738633) (lf 116557292929064)) (node (node (lf 1269787) (lf 102260353335354) (lf 1269787) (lf 1269787)) (node (lf 7047028805) (lf 101165404782618) (lf 7047028805) (lf 7047028805)) (lf 2007253) (lf 1008892084880850972)) (node (node (lf 55528894308389) (lf 1144039658134208584) (lf 55528894308389) (lf 55528894308389)) (node (lf 1744981) (lf 999900283755282474) (lf 1744981) (lf 1744981)) (lf 3449251) (lf 442408))) (node (node (node (lf 7158066364012550996100) (lf 11543461932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 972891876976427088) (lf 3959857203) (lf 3959857203)) (lf 141302345490641) (lf 3490145)) (node (node (lf 663569) (lf 1144039658134208564) (lf 663569) (lf 663569)) (node (lf 140750441922744) (lf 8191264177221939052564) (lf 140750441922744) (lf 140750441922744)) (lf 1941613) (lf 1105974)) (node (node (lf 51129505521677) (lf 1026922976333447226) (lf 51129505521677) (lf 51129505521677)) (node (lf 100344827939109294114897932) (lf 107764488110112) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13872496543863466164312) (lf 10469572636)) (node (node (lf 10847144907794660253730) (lf 1117004865827717196) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 103367511432038939215151126) (lf 891820490707484740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227927) (lf 5771952168))) (node (node (node (lf 598021) (lf 136347495350324) (lf 598021) (lf 598021)) (node (lf 2031801) (lf 1044936278015803404) (lf 2031801) (lf 2031801)) (lf 57731139018789) (lf 3408249)) (node (node (lf 12013756563) (lf 5771952182) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 1044917583901622294) (lf 46734412161093) (lf 46734412161093)) (lf 17114718415) (lf 774704900767809564)) (node (node (lf 6375858207) (lf 12885639232) (lf 6375858207) (lf 6375858207)) (node (lf 6375989323) (lf 1044949469739221024) (lf 6375989323) (lf 6375989323)) (lf 893021) (lf 1116978477548650524)) (node (node (lf 12550774955) (lf 1117009263874228308) (lf 12550774955) (lf 12550774955)) (node (lf 66526963769417) (lf 8560181070686570725444) (lf 66526963769417) (lf 66526963769417)) (lf 3195179) (lf 704552))) (node (node (node (lf 95118293082253) (lf 125351037042740) (lf 95118293082253) (lf 95118293082253)) (node (lf 104466155389082) (lf 6125012668180596998164) (lf 104466155389082) (lf 104466155389082)) (lf 61029808136231) (lf 3383707)) (node (node (lf 5838725143) (lf 737334) (lf 5838725143) (lf 5838725143)) (node (lf 1630279) (lf 999900282413105174) (lf 1630279) (lf 1630279)) (lf 2007267) (lf 7527046286976412385308)) (node (node (lf 6644080675) (lf 1008922871206674504) (lf 6644080675) (lf 6644080675)) (node (lf 53331750395977) (lf 7969930278730879074340) (lf 53331750395977) (lf 53331750395977)) (lf 1153061708850118878) (lf 3624304680)) (node (node (lf 1062946280693858444) (lf 17046683734) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6241869909) (lf 3350935) (lf 1116987273641361452)))) (node (node (node (node (lf 1335429) (lf 8265060173910305767468) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 1103490770289606676) (lf 1450033) (lf 1450033)) (lf 1144037465621381278) (lf 3539285)) (node (node (lf 1302663) (lf 136347495612468) (lf 1302663) (lf 1302663)) (node (lf 1581121) (lf 7674584206371291693076) (lf 1581121) (lf 1581121)) (lf 136904835916005) (lf 327691)) (node (node (lf 87421711769747) (lf 1035930175722291258) (lf 87421711769747) (lf 87421711769747)) (node (lf 99135754527527676485877828) (lf 999900282681540634) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8121147479) (lf 7084387479601361141788)) (node (node (lf 125905692565637) (lf 954875277229064268) (lf 125905692565637) (lf 125905692565637)) (node (lf 102762974726248130400518164) (lf 1044936280431722544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178761) (lf 918836583665713192))) (node (node (node (lf 2483134469) (lf 9371954890327439704108) (lf 2483134469) (lf 2483134469)) (node (lf 102266595197074) (lf 666609712812425228) (lf 102266595197074) (lf 102266595197074)) (lf 140752589668560) (lf 3424613)) (node (node (lf 11879456909) (lf 102259413696566) (lf 11879456909) (lf 11879456909)) (node (lf 5033746499) (lf 8191327227616722354196) (lf 5033746499) (lf 5033746499)) (lf 1941733) (lf 123154362794056)) (node (node (lf 86322065875085) (lf 1144016568389943354) (lf 86322065875085) (lf 86322065875085)) (node (lf 130306155323589) (lf 122058139484192) (lf 130306155323589) (lf 130306155323589)) (lf 136905775456441) (lf 918820091930968092)) (node (node (lf 2751782949) (lf 9150593979034708475980) (lf 2751782949) (lf 2751782949)) (node (lf 66526426882133) (lf 999907981276201030) (lf 66526426882133) (lf 66526426882133)) (lf 3375389) (lf 112156226453544))) (node (node (node (lf 221195) (lf 102260621656116) (lf 221195) (lf 221195)) (node (lf 34638576115739) (lf 5682272796012252938260) (lf 34638576115739) (lf 34638576115739)) (lf 107598678076773038304034852) (lf 3506553)) (node (node (lf 3557007381) (lf 139646433034294) (lf 3557007381) (lf 3557007381)) (node (lf 97926090784102505085681668) (lf 8560027923010472411158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1007735) (lf 864776894657396764)) (node (node (lf 12819095703) (lf 136352327729216) (lf 12819095703) (lf 12819095703)) (node (lf 14027448519) (lf 6494001601647080685604) (lf 14027448519) (lf 14027448519)) (lf 2007277) (lf 139648446742556)) (node (node (lf 6862972516324592599178) (lf 125358553464916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 136904298930389) (lf 8560262135479863541828) (lf 136904298930389) (lf 136904298930389)) (lf 3375413) (lf 139646433181736))) (node (node (node (lf 112710479093893) (lf 139646433034292) (lf 112710479093893) (lf 112710479093893)) (node (lf 69823350956091) (lf 7010456383720266088468) (lf 69823350956091) (lf 69823350956091)) (lf 131407277777095) (lf 9060286475)) (node (node (lf 86871553228934) (lf 15301640246) (lf 86871553228934) (lf 86871553228934)) (node (lf 12027736550504854519879) (lf 7969876227838769135638) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 2023635) (lf 8412490002516081475612)) (node (node (lf 12013838499) (lf 1117009263874179144) (lf 12013838499) (lf 12013838499)) (node (lf 123159329751244) (lf 7969786164642314584102) (lf 123159329751244) (lf 123159329751244)) (lf 17249067257) (lf 112155286732840)) (node (node (lf 4228259887) (lf 15435874394) (lf 4228259887) (lf 4228259887)) (lf 6510321741) (lf 3522881) (lf 954857684640120876)))) (node (node (node (node (lf 1335431) (lf 954857684774584364) (lf 1335431) (lf 1335431)) (node (lf 106114751783085) (lf 134705745166440) (lf 106114751783085) (lf 106114751783085)) (lf 53332690018385) (lf 3359067)) (node (node (lf 1695903) (lf 136347495645236) (lf 1695903) (lf 1695903)) (node (lf 1441187619047604256) (lf 936849887495585812) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16644907238) (lf 94567060389932)) (node (node (lf 837756402579759242) (lf 7822338323837052616762) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13893214411) (lf 972867685371379744) (lf 13893214411) (lf 13893214411)) (lf 8523800631) (lf 105563585773596)) (node (node (lf 125355399856260) (lf 9150539935839179931724) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307415701) (lf 7969930285327948841008) (lf 119311307415701) (lf 119311307415701)) (lf 3244301) (lf 1026922976333217832))) (node (node (node (lf 11074117765) (lf 136350985551916) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461588500) (lf 7969669056758351577100) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15504023779) (lf 3285391)) (node (node (lf 1204243) (lf 105557948629046) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 747680004065984534) (lf 14161584323) (lf 14161584323)) (lf 15906676909) (lf 589835)) (node (node (lf 86321998758028) (lf 136351925076026) (lf 86321998758028) (lf 86321998758028)) (node (lf 1062963875027697860) (lf 936856480001851424) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9445854497302812360920) (lf 9150503880653881835548)) (node (node (lf 7046766629) (lf 1008922871206690900) (lf 7046766629) (lf 7046766629)) (node (lf 6510288983) (lf 999917876880851032) (lf 6510288983) (lf 6510288983)) (lf 3178785) (lf 1144026463994478632))) (node (node (node (lf 1269899) (lf 105559156588596) (lf 1269899) (lf 1269899)) (node (lf 11585104751532957909018) (lf 7231799298206673846292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9003074085041039229124) (lf 3375485)) (node (node (lf 117108525670547) (lf 116554004594742) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111747289221) (lf 8191102048734865047574) (lf 117111747289221) (lf 117111747289221)) (lf 1007715) (lf 85767947091996)) (node (node (lf 4362346525) (lf 112155958018120) (lf 4362346525) (lf 4362346525)) (node (lf 14966972619) (lf 8560036937906308562980) (lf 14966972619) (lf 14966972619)) (lf 14093884496544902529118) (lf 864785690750451752)) (node (node (lf 97318390292621) (lf 737366) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354476007636) (lf 8560226107782356140102) (lf 136354476007636) (lf 136354476007636)) (lf 3506485) (lf 1117018059967332392))) (node (node (node (lf 7527046280383705464964) (lf 1026932871938015284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115691405487) (lf 8191048004439824875540) (lf 106115691405487) (lf 106115691405487)) (lf 9076870068535266394310) (lf 837755301926486044)) (node (node (lf 2214780949) (lf 17046683702) (lf 2214780949) (lf 2214780949)) (node (lf 1035941177349128326) (lf 7969885235038023893014) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1728691) (lf 954848888547082268)) (node (node (lf 15235080355) (lf 136347495612488) (lf 15235080355) (lf 15235080355)) (node (lf 123159329734800) (lf 936849888703545382) (lf 123159329734800) (lf 123159329734800)) (lf 17249018049) (lf 136347495333928)) (node (node (lf 4228243495) (lf 136354475212896) (lf 4228243495) (lf 4228243495)) (lf 6241755165) (lf 3211591) (lf 1144008871808253996))))) (node (node (node (node (node (lf 548869) (lf 918828887084433452) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 69825364451415) (lf 3195211)) (node (node (lf 1187975) (lf 1008922871206674484) (lf 1187975) (lf 1187975)) (node (lf 140200551866543) (lf 101165002129428) (lf 140200551866543) (lf 140200551866543)) (lf 66527500755045) (lf 9328574504)) (node (node (lf 729109) (lf 105565599039546) (lf 729109) (lf 729109)) (node (lf 7047028807) (lf 8191327228716233981974) (lf 7047028807) (lf 7047028807)) (lf 958517) (lf 837755296490635292)) (node (node (lf 55528894275619) (lf 1117015860944044104) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295916739) (lf 7969930279830390702118) (lf 14295916739) (lf 14295916739)) (lf 3260675) (lf 5771804712))) (node (node (node (lf 1335443) (lf 11543429164) (lf 1335443) (lf 1335443)) (node (lf 105564995944592) (lf 1103496271203270726) (lf 105564995944592) (lf 105564995944592)) (lf 12986944728738332016672) (lf 3318163)) (node (node (lf 3288473613) (lf 1144037459110920244) (lf 3288473613) (lf 3288473613)) (node (lf 141300197695665) (lf 7969885233938512265236) (lf 141300197695665) (lf 141300197695665)) (lf 130857723052202) (lf 9328869428)) (node (node (lf 18143888236557) (lf 116560715481146) (lf 18143888236557) (lf 18143888236557)) (node (lf 51132458688525) (lf 1044926379994693664) (lf 51132458688525) (lf 51132458688525)) (lf 17114783975) (lf 85767947354140)) (node (node (lf 56628540153895) (lf 1008918473160212556) (lf 56628540153895) (lf 56628540153895)) (node (lf 1098997070629994644) (lf 999903583229689918) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3244303) (lf 1144019866924613672))) (node (node (node (lf 1237127) (lf 5771804724) (lf 1237127) (lf 1237127)) (node (lf 1573049) (lf 8560027917512914272268) (lf 1573049) (lf 1573049)) (lf 1859747) (lf 3391859)) (node (node (lf 12013707411) (lf 1116998268757737526) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 936831191234117654) (lf 14161633475) (lf 14161633475)) (lf 17114718439) (lf 15033491552)) (node (node (lf 4228112411) (lf 9371900858127027437632) (lf 4228112411) (lf 4228112411)) (node (lf 5436465223) (lf 999907975236206624) (lf 5436465223) (lf 5436465223)) (lf 1007675) (lf 10469687324)) (node (node (lf 10994520702000933650442) (lf 1008922871206723668) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 66526963769429) (lf 8560262132181328658494) (lf 66526963769429) (lf 66526963769429)) (lf 3227943) (lf 1144030862041055272))) (node (node (node (lf 80999653353768227677749252) (lf 116553870278708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015911211163) (lf 8191029990041315360788) (lf 105015911211163) (lf 105015911211163)) (lf 61029942616103) (lf 3506557)) (node (node (lf 116558702747780) (lf 704566) (lf 116558702747780) (lf 116558702747780)) (node (lf 1026932878448541828) (lf 891813891356016662) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 679987) (lf 774704901304713244)) (node (node (lf 87046201075363972919820304) (lf 13690830920) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8781650092566125297862) (lf 936849888569327652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204310388927) (lf 11543085096)) (node (node (lf 1062946280693907620) (lf 1117019159478976598) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 104576584816600607743361050) (lf 8560262142076933308496) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522871) (lf 918828887084269612)))) (node (node (node (node (lf 1106053) (lf 11543314476) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 693635714730115092) (lf 12819226791) (lf 12819226791)) (lf 139653010940110) (lf 3424597)) (node (node (lf 1302667) (lf 6040502324) (lf 1302667) (lf 1302667)) (node (lf 1144019871287689374) (lf 936830091722489876) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 66527500738601) (lf 9060401192)) (node (node (lf 50031738724379) (lf 102260621770810) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973352521) (lf 855768595756744730) (lf 5973352521) (lf 5973352521)) (lf 2023543) (lf 1026906483658768412)) (node (node (lf 55528894341157) (lf 15435874376) (lf 55528894341157) (lf 55528894341157)) (node (lf 102762974726248130400632900) (lf 8560172049193664806954) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3514795) (lf 139646432886824))) (node (node (node (lf 1089541) (lf 8412724198492798189612) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 1044949471014486096) (lf 3959873587) (lf 3959873587)) (lf 141302345441489) (lf 3514795)) (node (node (lf 3288604689) (lf 16643981364) (lf 3288604689) (lf 3288604689)) (node (lf 140750441922736) (lf 8560199058696801173524) (lf 140750441922736) (lf 140750441922736)) (lf 7315693645) (lf 102263910219834)) (node (node (lf 10478164982626875818004) (lf 12482953274) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 114912724082885) (lf 108863999754272) (lf 114912724082885) (lf 114912724082885)) (lf 1693419988264583272) (lf 1116978477548503068)) (node (node (lf 95668720124038) (lf 1144026463994593356) (lf 95668720124038) (lf 95668720124038)) (node (lf 1777753) (lf 936856486981271620) (lf 1777753) (lf 1777753)) (lf 3408153) (lf 123151745351720))) (node (node (node (lf 598057) (lf 139646432886836) (lf 598057) (lf 598057)) (node (lf 16644571321) (lf 7969930265536739541004) (lf 16644571321) (lf 16644571321)) (lf 59930162274341) (lf 3424633)) (node (node (lf 14161240211) (lf 123151745351734) (lf 14161240211) (lf 14161240211)) (node (lf 55530505183301) (lf 1071939182068498454) (lf 55530505183301) (lf 55530505183301)) (lf 17114718383) (lf 85765396955164)) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (node (lf 6375989319) (lf 999917870841004064) (lf 6375989319) (lf 6375989319)) (lf 1711434936395595868) (lf 8412724189696705167388)) (node (node (lf 11745452195) (lf 1144030862041104468) (lf 11745452195) (lf 11745452195)) (node (lf 6510288969) (lf 8560199085085080240196) (lf 6510288969) (lf 6510288969)) (lf 3326251) (lf 136347495612456))) (node (node (node (lf 112710479126669) (lf 126450682888244) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816283967642) (lf 6272586620770541846548) (lf 102816283967642) (lf 102816283967642)) (lf 131407277777123) (lf 3408255)) (node (node (lf 5838921751) (lf 1026943867054456886) (lf 5838921751) (lf 5838921751)) (node (lf 56630151028807) (lf 1044936278686892054) (lf 56630151028807) (lf 56630151028807)) (lf 2007251) (lf 7822194192156302082076)) (node (node (lf 2886000675) (lf 1026937269984591944) (lf 2886000675) (lf 2886000675)) (node (lf 53331750395921) (lf 8560226089090658467876) (lf 53331750395921) (lf 53331750395921)) (lf 1153061708850118846) (lf 102258474123304)) (node (node (lf 1433647) (lf 15033172058) (lf 1433647) (lf 1433647)) (lf 6241869901) (lf 3375425) (lf 1144008871808237612)))) (node (node (node (node (lf 1597573) (lf 8412634126500250615852) (lf 1597573) (lf 1597573)) (node (lf 35737416605737) (lf 1103489670912180246) (lf 35737416605737) (lf 35737416605737)) (lf 1144037465621381278) (lf 3359063)) (node (node (lf 1433735) (lf 139646433148980) (lf 1433735) (lf 1433735)) (node (lf 35738356162593) (lf 7674593213570546450452) (lf 35738356162593) (lf 35738356162593)) (lf 136355080093924) (lf 1138728)) (node (node (lf 102815008792731) (lf 12482838586) (lf 102815008792731) (lf 102815008792731)) (node (lf 1663051) (lf 8560172040397571784730) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 8412553052910864777244)) (node (node (lf 94569074278532) (lf 8265096220299510841420) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311307530437) (lf 7674737344151785357360) (lf 119311307530437) (lf 119311307530437)) (lf 3293449) (lf 954865381221548072))) (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (node (lf 1387172460461703204) (lf 828743704692031500) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 140752589619408) (lf 3457381)) (node (node (lf 14026940557) (lf 1008908577555300406) (lf 14026940557) (lf 14026940557)) (node (lf 6644392003) (lf 8560262109091584475156) (lf 6644392003) (lf 6644392003)) (lf 1941709) (lf 125353386082376)) (node (node (lf 86321998758028) (lf 123157785346106) (lf 86321998758028) (lf 86321998758028)) (node (lf 114912724033677) (lf 127555697704992) (lf 114912724033677) (lf 114912724033677)) (lf 141303956185305) (lf 8265060165114212745244)) (node (node (lf 3288670247) (lf 125358016593996) (lf 3288670247) (lf 3288670247)) (node (lf 5973401685) (lf 1044943977549987910) (lf 5973401685) (lf 5973401685)) (lf 3440925) (lf 1008918473160097832))) (node (node (node (lf 352267) (lf 12482723892) (lf 352267) (lf 352267)) (node (lf 34638576050203) (lf 675621310113693716) (lf 34638576050203) (lf 34638576050203)) (lf 130307766132933) (lf 3539321)) (node (node (lf 5704491029) (lf 1008918473160097846) (lf 5704491029) (lf 5704491029)) (node (lf 117111747289283) (lf 6494001593950499291158) (lf 117111747289283) (lf 117111747289283)) (lf 974947) (lf 918820090991149084)) (node (node (lf 14966579351) (lf 139650862661696) (lf 14966579351) (lf 14966579351)) (node (lf 14966989007) (lf 828753601907441700) (lf 14966989007) (lf 14966989007)) (lf 17181868268) (lf 94561490010152)) (node (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (node (lf 15034163412) (lf 8560289157077627813956) (lf 15034163412) (lf 15034163412)) (lf 3391797) (lf 1026943867054456872))) (node (node (node (lf 112711552835717) (lf 954875276826345524) (lf 112711552835717) (lf 112711552835717)) (node (lf 35738356211743) (lf 7305604288900155785236) (lf 35738356211743) (lf 35738356211743)) (lf 131407277777063) (lf 85771235426332)) (node (node (lf 86871553228934) (lf 1144039658134208566) (lf 86871553228934) (lf 86871553228934)) (node (lf 12027736550504854511682) (lf 8191237156723686408214) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2023603) (lf 94568469331996)) (node (node (lf 15235063971) (lf 123151745466440) (lf 15235063971) (lf 15235063971)) (node (lf 114912791199888) (lf 8560081975002093977638) (lf 114912791199888) (lf 114912791199888)) (lf 17249067233) (lf 6040223784)) (node (node (lf 7449485359) (lf 16643981402) (lf 7449485359) (lf 7449485359)) (lf 6510321693) (lf 3547567) (lf 94564040228908)))) (node (node (node (node (lf 1597575) (lf 954857685043019820) (lf 1597575) (lf 1597575)) (node (lf 106114751766673) (lf 127555697860712) (lf 106114751766673) (lf 106114751766673)) (lf 53332689952801) (lf 3391835)) (node (node (lf 1695919) (lf 139646433181748) (lf 1695919) (lf 1695919)) (node (lf 175926222913568) (lf 7674728321559367811092) (lf 175926222913568) (lf 175926222913568)) (lf 16644907236) (lf 11543085067)) (node (node (lf 837755303000948874) (lf 918836584605384762) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13758980291) (lf 101166210138144) (lf 13758980291) (lf 13758980291)) (lf 7986798647) (lf 9371810766343270563868)) (node (node (lf 1026915284114751620) (lf 9371900864724097204300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1098997070630109380) (lf 8191327243009885143088) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260685) (lf 12482723880))) (node (node (node (lf 13221601413) (lf 139649520484396) (lf 13221601413) (lf 13221601413)) (node (lf 34638307581975) (lf 828747003226963980) (lf 34638307581975) (lf 34638307581975)) (lf 1876195) (lf 3309935)) (node (node (lf 1812111379) (lf 918839882200645686) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 101165136347158) (lf 15235326147) (lf 15235326147)) (lf 15906480301) (lf 9328869462)) (node (node (lf 10537304204) (lf 139650460008506) (lf 10537304204) (lf 10537304204)) (node (lf 1062963875027697804) (lf 972885277557686304) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9445854497302812360888) (lf 954848888949997596)) (node (node (lf 7046832169) (lf 1026937269984608340) (lf 7046832169) (lf 7046832169)) (node (lf 66526426882121) (lf 1044953873154637912) (lf 66526426882121) (lf 66526426882121)) (lf 3211553) (lf 116554004594728))) (node (node (node (lf 1400971) (lf 12885426228) (lf 1400971) (lf 1400971)) (node (lf 11585104751532957843482) (lf 7305586274501646270484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9003074085041039229092) (lf 3391869)) (node (node (lf 117108525670533) (lf 14227767350) (lf 117108525670533) (lf 117108525670533)) (node (lf 125907840311429) (lf 8560036930209727168534) (lf 125907840311429) (lf 125907840311429)) (lf 1007699) (lf 1008892084880736284)) (node (node (lf 6509830173) (lf 112156226453576) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 828759099465662500) (lf 16040714443) (lf 16040714443)) (lf 14093884496544902529086) (lf 918828887084204072)) (node (node (lf 130304007577771) (lf 15033172054) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232909840411) (lf 8191327255104513048646) (lf 52232909840411) (lf 52232909840411)) (lf 3522869) (lf 1144039658134208552))) (node (node (node (lf 7527046286980976582794) (lf 13690830900) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106115691405471) (lf 8559982885914686996500) (lf 106115691405471) (lf 106115691405471)) (lf 9076870068535266394278) (lf 85771235688476)) (node (node (lf 188437) (lf 1144050653250650166) (lf 188437) (lf 188437)) (node (lf 57729259987013) (lf 8191246163922941165590) (lf 57729259987013) (lf 57729259987013)) (lf 1108019663920054450) (lf 85767947190300)) (node (node (lf 12013887651) (lf 125351037190216) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 999900283486847014) (lf 1728595) (lf 1728595)) (lf 17248821441) (lf 139646432870440)) (node (node (lf 7449468967) (lf 139653010145376) (lf 7449468967) (lf 7449468967)) (lf 1826911) (lf 3227975) (lf 837764094731173932))))) (node (node (node (node (node (lf 286739) (lf 954857684640268332) (lf 286739) (lf 286739)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (lf 105785658228184424664121374) (lf 3391821)) (node (node (lf 1302673) (lf 14227767348) (lf 1302673) (lf 1302673)) (node (lf 140200551866527) (lf 855765297221861396) (lf 140200551866527) (lf 140200551866527)) (lf 57731273498665) (lf 9060286504)) (node (node (lf 729121) (lf 9150449853951027707962) (lf 729121) (lf 729121)) (node (lf 5436416069) (lf 8560262110191096102934) (lf 5436416069) (lf 5436416069)) (lf 2040053) (lf 864776894657511452)) (node (node (lf 29140078370853) (lf 15301640264) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295916691) (lf 8560226090190170095654) (lf 14295916691) (lf 14295916691)) (lf 3318163) (lf 6040240168))) (node (node (node (lf 1597587) (lf 1144008871808516140) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 1103509465611436106) (lf 1466419) (lf 1466419)) (lf 12986944727638820388896) (lf 3408225)) (node (node (lf 5435957261) (lf 15301640244) (lf 5435957261) (lf 5435957261)) (node (lf 106115624272048) (lf 8191246162823429537812) (lf 106115624272048) (lf 106115624272048)) (lf 129757540335786) (lf 9060286518)) (node (node (lf 15944730714125) (lf 9371900854828492554298) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928820162573) (lf 1044931877552914464) (lf 59928820162573) (lf 59928820162573)) (lf 139654621749478) (lf 1008892084880998428)) (node (node (lf 56628540137507) (lf 1026932871938129996) (lf 56628540137507) (lf 56628540137507)) (node (lf 52232775720983) (lf 1044939579503476798) (lf 52232775720983) (lf 52232775720983)) (lf 3293455) (lf 112155286896680))) (node (node (node (lf 1368199) (lf 123151745204276) (lf 1368199) (lf 1368199)) (node (lf 16644571321) (lf 855785093665898508) (lf 16644571321) (lf 16644571321)) (lf 1876069) (lf 3252619)) (node (node (lf 10403111059) (lf 112155286896694) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 972859988789952534) (lf 15235375299) (lf 15235375299)) (lf 16040911055) (lf 15436144742)) (node (node (lf 6375596059) (lf 12885606464) (lf 6375596059) (lf 6375596059)) (node (lf 7449747535) (lf 1044943972181000224) (lf 7449747535) (lf 7449747535)) (lf 1007725) (lf 1026906483659063324)) (node (node (lf 11745468587) (lf 1026937269984641108) (lf 11745468587) (lf 11745468587)) (node (lf 66526426865737) (lf 7674737355146901635140) (lf 66526426865737) (lf 66526426865737)) (lf 3309863) (lf 123151745466408))) (node (node (node (lf 81000833945388945089052676) (lf 5771952180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104466155454634) (lf 8559964871516177481748) (lf 104466155454634) (lf 104466155454634)) (lf 57731273252903) (lf 3539325)) (node (node (lf 3691175955) (lf 136347495612470) (lf 3691175955) (lf 3691175955)) (node (lf 1026937276495052932) (lf 936849887629803542) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 111830139851395718072385586) (lf 774704901438930972)) (node (node (lf 2617548835) (lf 1117004865827602504) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 999900283352629284) (lf 1712209) (lf 1712209)) (lf 140204310257855) (lf 1116987273641295912)) (node (node (lf 1062946280693907596) (lf 1144040757645852758) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 104576584825607806998102042) (lf 8560289168072744091736) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3359035) (lf 1008900880973856812)))) (node (node (node (node (lf 1138821) (lf 1116987273641525292) (lf 1138821) (lf 1138821)) (node (lf 16040452263) (lf 134702523645972) (lf 16040452263) (lf 16040452263)) (lf 123160269275294) (lf 3473749)) (node (node (lf 1433739) (lf 123151745466420) (lf 1433739) (lf 1433739)) (node (lf 1144019871287591070) (lf 972858889278324756) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 57731139051561) (lf 123154362794024)) (node (node (lf 85231410240267290920763402) (lf 1008908577555415098) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7047094345) (lf 828752501724708890) (lf 7047094345) (lf 7047094345)) (lf 8523817079) (lf 10469425180)) (node (node (lf 88255274378863047984037892) (lf 16643981384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102762974726248130400632852) (lf 891813893100847152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3547567) (lf 864793387331960872))) (node (node (node (lf 106501) (lf 8486511174787770613804) (lf 106501) (lf 106501)) (node (lf 12550824099) (lf 1103509466953613406) (lf 12550824099) (lf 12550824099)) (lf 123709958062288) (lf 3375461)) (node (node (lf 5436088337) (lf 17046683700) (lf 5436088337) (lf 5436088337)) (node (lf 140750441873584) (lf 8191291198819703324692) (lf 140750441873584) (lf 140750441873584)) (lf 7315693613) (lf 105562176553024)) (node (node (lf 10478164982626875817996) (lf 1026922976333479994) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 114912724082829) (lf 114361557975072) (lf 114912724082829) (lf 114912724082829)) (lf 1693419988264583256) (lf 7822338307344378200092)) (node (node (lf 126455515504774) (lf 8412724216084984234060) (lf 126455515504774) (lf 126455515504774)) (node (lf 53332287348821) (lf 936857586492899398) (lf 53332287348821) (lf 53332287348821)) (lf 3195163) (lf 589864))) (node (node (node (lf 1188989886728896516) (lf 864793387331960884) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 16644571321) (lf 8191327223218675843084) (lf 16644571321) (lf 16644571321)) (lf 107598678076773038304280644) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 125351037042742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042054213) (lf 6125057705276382412822) (lf 55531042054213) (lf 55531042054213)) (lf 140203773452495) (lf 85765531172892)) (node (node (lf 12819095707) (lf 9371954901322555981888) (lf 12819095707) (lf 12819095707)) (node (lf 7449862223) (lf 1044953867785797664) (lf 7449862223) (lf 7449862223)) (lf 2105589) (lf 123155772080156)) (node (node (lf 12550791339) (lf 123159530176596) (lf 12550791339) (lf 12550791339)) (node (lf 8120967257) (lf 7969930296323065118788) (lf 8120967257) (lf 8120967257)) (lf 3178801) (lf 123151745499176))) (node (node (node (lf 112711552868493) (lf 589876) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564735) (lf 6493947549655459119124) (lf 1564735) (lf 1564735)) (lf 128108608643271) (lf 3441023)) (node (node (lf 47832447049751) (lf 15033172022) (lf 47832447049751) (lf 47832447049751)) (node (lf 56630687899719) (lf 7305793441184017317910) (lf 56630687899719) (lf 56630687899719)) (lf 2007219) (lf 774704903854850076)) (node (node (lf 11208532131) (lf 1035944469373550664) (lf 11208532131) (lf 11208532131)) (node (lf 123709085573325) (lf 8191327236412815376420) (lf 123709085573325) (lf 123709085573325)) (lf 1153061708849987774) (lf 105557411659816)) (node (node (lf 3288719403) (lf 1117015860944044122) (lf 3288719403) (lf 3288719403)) (lf 6241869853) (lf 3408193) (lf 94562832269356)))) (node (node (node (node (lf 1138823) (lf 112161729380396) (lf 1138823) (lf 1138823)) (node (lf 91880723694654925561987088) (lf 1103509462390210586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 139652943691934) (lf 3424599)) (node (node (lf 1695879) (lf 123151745499188) (lf 1695879) (lf 1695879)) (node (lf 175926223028272) (lf 7674638249566820237332) (lf 175926223028272) (lf 175926223028272)) (lf 136355080093924) (lf 136348502523944)) (node (node (lf 102814874558611) (lf 1116994970222919738) (lf 102814874558611) (lf 102814874558611)) (node (lf 50033081294923) (lf 8560262112390119358490) (lf 50033081294923) (lf 50033081294923)) (lf 8523800679) (lf 102265050841116)) (node (node (lf 125355869642914) (lf 8412670172889455689804) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311307530389) (lf 7969885249331675054128) (lf 119311307530389) (lf 119311307530389)) (lf 3178765) (lf 102260353220648))) (node (node (node (lf 2483200005) (lf 9150611975841031946284) (lf 2483200005) (lf 2483200005)) (node (lf 1387172460461703188) (lf 7010429357724455305228) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1859683) (lf 3506533)) (node (node (lf 14027202705) (lf 12482723894) (lf 14027202705) (lf 14027202705)) (node (lf 13356277955) (lf 8560289130689348747284) (lf 13356277955) (lf 13356277955)) (lf 1941677) (lf 126452897726536)) (node (node (lf 10537353364) (lf 9371954898024021098554) (lf 10537353364) (lf 10537353364)) (node (lf 130306155323533) (lf 130854232637472) (lf 130306155323533) (lf 130306155323533)) (lf 141303956185273) (lf 8412634117704157593628)) (node (node (lf 7046766631) (lf 9371972922318135263308) (lf 7046766631) (lf 7046766631)) (node (lf 53332287348809) (lf 999913478834339920) (lf 53332287348809) (lf 53332287348809)) (lf 3490077) (lf 1026932871938015272))) (node (node (node (lf 614411) (lf 918839882200645684) (lf 614411) (lf 614411)) (node (lf 32439015923739) (lf 6272568606372032331796) (lf 32439015923739) (lf 32439015923739)) (lf 128108474179749) (lf 3187075)) (node (node (lf 5704687637) (lf 1026932871938015286) (lf 5704687637) (lf 5704687637)) (node (lf 125908377182403) (lf 7674593214670058078230) (lf 125908377182403) (lf 125908377182403)) (lf 974931) (lf 954848888546983964)) (node (node (lf 14966841503) (lf 9372062987713613070400) (lf 14966841503) (lf 14966841503)) (node (lf 16040730831) (lf 7674593222366639472676) (lf 16040730831) (lf 16040730831)) (lf 2089087) (lf 94561624227880)) (node (node (lf 26941055131685) (lf 139652204838996) (lf 26941055131685) (lf 26941055131685)) (node (lf 16644776148) (lf 8781695121958818873412) (lf 16644776148) (lf 16644776148)) (lf 3424565) (lf 15033172008))) (node (node (node (lf 112711552966797) (lf 112156226453556) (lf 112711552966797) (lf 112711552966797)) (node (lf 69823350956087) (lf 7674539170375017906196) (lf 69823350956087) (lf 69823350956087)) (lf 135805324288199) (lf 85771235524636)) (node (node (lf 10134634630) (lf 15435874358) (lf 10134634630) (lf 10134634630)) (node (lf 113263053914246) (lf 8560172038198548529174) (lf 113263053914246) (lf 113263053914246)) (lf 1859795) (lf 864776894657495068)) (node (node (lf 11476983971) (lf 125351037157448) (lf 11476983971) (lf 11476983971)) (node (lf 1008921229322190992) (lf 855785095410728998) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249067201) (lf 123151745187880)) (node (node (lf 4228243499) (lf 17046683738) (lf 4228243499) (lf 4228243499)) (lf 6241820749) (lf 3342661) (lf 1008900880973873196)))) (node (node (node (node (lf 1204363) (lf 116559775957036) (lf 1204363) (lf 1204363)) (node (lf 105564995961004) (lf 1103490773510832196) (lf 105564995961004) (lf 105564995961004)) (lf 53332287299617) (lf 3440987)) (node (node (lf 7600842271574581133446) (lf 1026943867054456884) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691389105) (lf 8191237155624174780436) (lf 106115691389105) (lf 106115691389105)) (lf 16040960171) (lf 9060286516)) (node (node (lf 837756402512576650) (lf 112162668904506) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 927853687049044106) (lf 936839987327189024) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986667575) (lf 918820090991411228)) (node (node (lf 125355869642884) (lf 112156226535500) (lf 125355869642884) (lf 125355869642884)) (node (lf 1098997070630109332) (lf 882809992917844030) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326221) (lf 1144016568389681192))) (node (node (node (lf 11074183301) (lf 105557411676212) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503578662) (lf 7010456379322219577356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892579) (lf 3342703)) (node (node (lf 1812127763) (lf 954868679756480566) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 855766396733489174) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 123154362794070)) (node (node (lf 2214846491) (lf 9372062984415078187066) (lf 2214846491) (lf 2214846491)) (node (lf 1062962225558880396) (lf 999906875724562464) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9445854497302812229816) (lf 8265096193911231774748)) (node (node (lf 10920940892388331929636) (lf 14227783764) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5973401673) (lf 1044957171689521246) (lf 5973401673) (lf 5973401673)) (lf 3277089) (lf 116554273030184))) (node (node (node (lf 1663115) (lf 1116998268757737524) (lf 1663115) (lf 1663115)) (node (lf 11585104749883086422042) (lf 7453160227091591118868) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9003074083391570215076) (lf 3416479)) (node (node (lf 85771907383428) (lf 1144030862041055286) (lf 85771907383428) (lf 85771907383428)) (node (lf 125908377182341) (lf 7969786155846221561878) (lf 125908377182341) (lf 125908377182341)) (lf 1007667) (lf 1026906483658653724)) (node (node (lf 35736342732817) (lf 1008918473160097864) (lf 35736342732817) (lf 35736342732817)) (node (lf 14966972615) (lf 7969786163542802956324) (lf 14966972615) (lf 14966972615)) (lf 14093884496544902398014) (lf 1008900880973791272)) (node (node (lf 97318390243469) (lf 1117015860944044118) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825608357357961290) (lf 8560262136579375169606) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359031) (lf 15435874344))) (node (node (node (lf 385055) (lf 1144026463994478644) (lf 385055) (lf 385055)) (node (lf 140200686117051) (lf 738671705165398036) (lf 140200686117051) (lf 140200686117051)) (lf 9076843046387410583718) (lf 85771235803164)) (node (node (lf 270359) (lf 864793387868880954) (lf 270359) (lf 270359)) (node (lf 4899528773) (lf 8560181045397803286550) (lf 4899528773) (lf 4899528773)) (lf 991349) (lf 1008892084880834588)) (node (node (lf 15235113123) (lf 737352) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 1044936279760633894) (lf 5839167571) (lf 5839167571)) (lf 1157564758855778496) (lf 102258474139688)) (node (node (lf 11879702699) (lf 126459138850916) (lf 11879702699) (lf 11879702699)) (lf 53332690034775) (lf 3293511) (lf 8264979109117012951084))))) (node (node (node (node (node (lf 548899) (lf 94563771940908) (lf 548899) (lf 548899)) (node (lf 12819226795) (lf 936825696562053132) (lf 12819226795) (lf 12819226795)) (lf 140202833862863) (lf 3375445)) (node (node (lf 1433745) (lf 1117009263874179124) (lf 1433745) (lf 1433745)) (node (lf 864796144299262110) (lf 882786895388737556) (lf 864796144299262110) (lf 864796144299262110)) (lf 66527500754985) (lf 112159246352424)) (node (node (lf 1261056276323024916) (lf 954865381221662778) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 5973286981) (lf 8560289131788860375062) (lf 5973286981) (lf 5973286981)) (lf 2007269) (lf 918820090991263772)) (node (node (lf 55528357437477) (lf 1117018059967332424) (lf 55528357437477) (lf 55528357437477)) (node (lf 116562394103954) (lf 8191327237512327004198) (lf 116562394103954) (lf 116562394103954)) (lf 3350935) (lf 126450682740776))) (node (node (node (lf 1597603) (lf 1008900880974168108) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 1103500669920936016) (lf 3691421747) (lf 3691421747)) (lf 123710025179345) (lf 3440993)) (node (node (lf 401425) (lf 1117018059967332404) (lf 401425) (lf 401425)) (node (lf 1153027620231119024) (lf 7674755343157132083220) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 130857051963562) (lf 9328721974)) (node (node (lf 18143888187405) (lf 1008908577555529786) (lf 18143888187405) (lf 18143888187405)) (node (lf 100344827939109294114947140) (lf 104465953177632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2039929) (lf 1026906483658915868)) (node (node (lf 10846928735012546469922) (lf 13690945612) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 52232641372183) (lf 1071961177267748926) (lf 52232641372183) (lf 52232641372183)) (lf 3326223) (lf 116553870278696))) (node (node (node (lf 1630343) (lf 442420) (lf 1630343) (lf 1630343)) (node (lf 16644571321) (lf 936849886958714892) (lf 16644571321) (lf 16644571321)) (lf 59930162520101) (lf 3375481)) (node (node (lf 14161207443) (lf 116553870278710) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 999881586956828694) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 15435874315)) (node (node (lf 6375596055) (lf 1116998268757917760) (lf 6375596055) (lf 6375596055)) (node (lf 5302214727) (lf 972891874627551264) (lf 5302214727) (lf 5302214727)) (lf 1007709) (lf 10469720092)) (node (node (lf 11611234467) (lf 14227816532) (lf 11611234467) (lf 11611234467)) (node (lf 8120901717) (lf 7969885260326791331908) (lf 8120901717) (lf 8120901717)) (lf 3457321) (lf 125351037157416))) (node (node (node (lf 81000834017446539126980612) (lf 123151745351732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104466155454618) (lf 6051225691885624573972) (lf 104466155454618) (lf 104466155454618)) (lf 65428391780423) (lf 3359103)) (node (node (lf 3691241495) (lf 139646433148982) (lf 3691241495) (lf 3691241495)) (node (lf 1026937276964839556) (lf 972878684648833046) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2023669) (lf 774704902646890524)) (node (node (lf 2885984291) (lf 116554273030216) (lf 2885984291) (lf 2885984291)) (node (lf 53331750412365) (lf 1044936279626416164) (lf 53331750412365) (lf 53331750412365)) (lf 140203773386943) (lf 1144008871808172072)) (node (node (lf 1062944631225090188) (lf 16643981398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510321755) (lf 8781695132953935151192) (lf 6510321755) (lf 6510321755)) (lf 3391803) (lf 11543150636)))) (node (node (node (node (lf 1204357) (lf 918828888023990316) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 1103489670777962516) (lf 16040583343) (lf 16040583343)) (lf 139653010940062) (lf 3490133)) (node (node (lf 1695883) (lf 704564) (lf 1695883) (lf 1695883)) (node (lf 1144019321196232862) (lf 1044916484389994516) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 66527500509225) (lf 1105960)) (node (node (lf 85232590831888008332066826) (lf 1026922976333332538) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7047159881) (lf 855785094605422618) (lf 7047159881) (lf 7047159881)) (lf 8121147495) (lf 1144000075715231772)) (node (node (lf 125905692565667) (lf 17046683720) (lf 125905692565667) (lf 125905692565667)) (node (lf 102762974726246480931749908) (lf 999900284157935664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3383707) (lf 102259413696552))) (node (node (node (lf 303109) (lf 123156845821996) (lf 303109) (lf 303109)) (node (lf 12550824083) (lf 5534689831825006821388) (lf 12550824083) (lf 12550824083)) (lf 140752589668568) (lf 3391845)) (node (node (lf 5436219409) (lf 1144050653250650164) (lf 5436219409) (lf 5436219409)) (node (lf 4765294659) (lf 8560226080294565445652) (lf 4765294659) (lf 4765294659)) (lf 7315497005) (lf 9060401224)) (node (node (lf 10478164980977407000588) (lf 12482986042) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112713566560397) (lf 118759604551712) (lf 112713566560397) (lf 112713566560397)) (lf 1693419988130267224) (lf 918820091662532636)) (node (node (lf 26940786663461) (lf 123158993305676) (lf 26940786663461) (lf 26940786663461)) (node (lf 48934106603593) (lf 972886383511928902) (lf 48934106603593) (lf 48934106603593)) (lf 3277083) (lf 954875276826345512))) (node (node (node (lf 106507) (lf 918836583665713204) (lf 106507) (lf 106507)) (node (lf 1531963) (lf 8560262104693537964044) (lf 1531963) (lf 1531963)) (lf 107598678076773038304280612) (lf 3473785)) (node (node (lf 1220629) (lf 589878) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 7969732112650693017622) (lf 55531042086981) (lf 55531042086981)) (lf 1144045712428351662) (lf 837755296490520604)) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (node (lf 14027448523) (lf 1044957166320730144) (lf 14027448523) (lf 14027448523)) (lf 2105581) (lf 125354795368476)) (node (node (lf 12550758563) (lf 9150593983432754987092) (lf 12550758563) (lf 12550758563)) (node (lf 8120901705) (lf 8191327254005001420868) (lf 8120901705) (lf 8120901705)) (lf 3211569) (lf 737320))) (node (node (node (lf 95118293049477) (lf 136347495497780) (lf 95118293049477) (lf 95118293049477)) (node (lf 35738356244535) (lf 828747003763834900) (lf 35738356244535) (lf 35738356244535)) (lf 135805726957799) (lf 3506559)) (node (node (lf 10256777044239291965458) (lf 1144037459110920246) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12027736546106405347394) (lf 7674728322658879438870) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 2023651) (lf 8264916049926136627228)) (node (node (lf 11476967587) (lf 14227767368) (lf 11476967587) (lf 11476967587)) (node (lf 123709085556881) (lf 828759099599880230) (lf 123709085556881) (lf 123709085556881)) (lf 1153061708313116862) (lf 4832264232)) (node (node (lf 3288719399) (lf 15301640282) (lf 3288719399) (lf 3288719399)) (lf 6510321749) (lf 3440961) (lf 918828887084285996)))) (node (node (node (node (lf 1204359) (lf 9371864818334892130348) (lf 1204359) (lf 1204359)) (node (lf 11215841098488869093392) (lf 114361558327376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1843297) (lf 3490135)) (node (node (lf 1433759) (lf 737332) (lf 1433759) (lf 1433759)) (node (lf 175926223028256) (lf 891813891221798932) (lf 175926223028256) (lf 175926223028256)) (lf 15638249700) (lf 94567060275244)) (node (node (lf 711654513434574986) (lf 1144016568389795898) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12175256455500754599946) (lf 101166075904032) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8523800663) (lf 9371783744745506291740)) (node (node (lf 1026915284114751620) (lf 116561923440716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117112149942421) (lf 8191246178216592326704) (lf 117112149942421) (lf 117112149942421)) (lf 3195149) (lf 102260621656104))) (node (node (node (lf 10000375941) (lf 9371972904725949218860) (lf 10000375941) (lf 10000375941)) (node (lf 11363716796102272647188) (lf 7674512144379207122956) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6913040483) (lf 3211631)) (node (node (lf 114361021636748) (lf 1116994970222805046) (lf 114361021636748) (lf 114361021636748)) (node (lf 13624713411) (lf 7969687076654419230742) (lf 13624713411) (lf 13624713411)) (lf 15906676941) (lf 1105992)) (node (node (lf 10537353356) (lf 125356808634426) (lf 10537353356) (lf 10537353356)) (node (lf 130305886822541) (lf 891820483057057824) (lf 130305886822541) (lf 130305886822541)) (lf 136904835801273) (lf 112160655638556)) (node (node (lf 3288670245) (lf 139651667968076) (lf 3288670245) (lf 3288670245)) (node (lf 66526963769431) (lf 1044949475108126800) (lf 66526963769431) (lf 66526963769431)) (lf 3522845) (lf 13690830888))) (node (node (node (lf 1155211) (lf 105558888153140) (lf 1155211) (lf 1155211)) (node (lf 11585104751532957909034) (lf 828744804740546580) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 130307497435301) (lf 3219847)) (node (node (lf 46732801187861) (lf 13690830902) (lf 46732801187861) (lf 46732801187861)) (node (lf 125908377247941) (lf 7969741119849947774998) (lf 125908377247941) (lf 125908377247941)) (lf 974899) (lf 85767678656540)) (node (node (lf 999903581552459926) (lf 954875276826345544) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13893198023) (lf 7969741127546529169444) (lf 13893198023) (lf 13893198023)) (lf 69826438225983) (lf 837764092583575592)) (node (node (lf 26941055082509) (lf 125351037190230) (lf 26941055082509) (lf 26941055082509)) (node (lf 16644833497) (lf 7969930297422576746566) (lf 16644833497) (lf 16644833497)) (lf 3473717) (lf 15301640232))) (node (node (node (lf 7526974222789667537028) (lf 1008918473160097844) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 69823216705591) (lf 7969687075554907602964) (lf 69823216705591) (lf 69823216705591)) (lf 135805324288167) (lf 85771235541020)) (node (node (lf 10604437638) (lf 16643981366) (lf 10604437638) (lf 10604437638)) (node (lf 126457193447558) (lf 7674737329858134196246) (lf 126457193447558) (lf 126457193447558)) (lf 1859763) (lf 918820090991247388)) (node (node (lf 12013854883) (lf 704584) (lf 12013854883) (lf 12013854883)) (node (lf 123159329751184) (lf 891813892429758502) (lf 123159329751184) (lf 123159329751184)) (lf 17249018081) (lf 426024)) (node (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (lf 6241820701) (lf 3162439) (lf 11543167020)))) (node (node (node (node (lf 1335435) (lf 94564040491052) (lf 1335435) (lf 1335435)) (node (lf 97318457409680) (lf 1103500669115629636) (lf 97318457409680) (lf 97318457409680)) (lf 12986944728738600517712) (lf 3490139)) (node (node (lf 139277) (lf 15033172020) (lf 139277) (lf 139277)) (node (lf 141300197744825) (lf 7453376399873705295892) (lf 141300197744825) (lf 141300197744825)) (lf 130857723248842) (lf 9328721972)) (node (node (lf 1286173) (lf 954865381624414266) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 972868784883023904) (lf 1679437) (lf 1679437)) (lf 17114800375) (lf 954848888547246108)) (node (node (lf 1368103) (lf 1008918473160179788) (lf 1368103) (lf 1368103)) (node (lf 9002984002601856041108) (lf 936853188446388286) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162383) (lf 1026926274868150312))) (node (node (node (lf 13221666949) (lf 4832280628) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578646) (lf 101164465258508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007331) (lf 3482023)) (node (node (lf 10134659219) (lf 1008911876090232886) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 882787994900365334) (lf 14161600707) (lf 14161600707)) (lf 1648378493358686254) (lf 1106006)) (node (node (lf 2214846487) (lf 12885491776) (lf 2214846487) (lf 2214846487)) (node (lf 1062963875027648652) (lf 936857579513495584) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1040507) (lf 8412670146501176623132)) (node (node (lf 1400875) (lf 1117009263874195540) (lf 1400875) (lf 1400875)) (node (lf 8120901719) (lf 1071984267011932264) (lf 8120901719) (lf 8120901719)) (lf 3309861) (lf 1008922871206674472))) (node (node (node (lf 1155085) (lf 1144019866924613684) (lf 1155085) (lf 1155085)) (node (lf 105015911276715) (lf 7674521155976508391444) (lf 105015911276715) (lf 105015911276715)) (lf 9003074085041038983332) (lf 3441021)) (node (node (lf 116558702747794) (lf 123151745466422) (lf 116558702747794) (lf 116558702747794)) (node (lf 1026937276964839618) (lf 855785094336987158) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 811091) (lf 10469310492)) (node (node (lf 53330676293661) (lf 1026932871938015304) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040714439) (lf 8560081973902582349860) (lf 16040714439) (lf 16040714439)) (lf 141304358887647) (lf 1026915279751708712)) (node (node (lf 130304007577741) (lf 1144037459110920278) (lf 130304007577741) (lf 130304007577741)) (node (lf 104576584825608357357961242) (lf 8560262138778398425162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408183) (lf 16643981352))) (node (node (node (lf 9961593105864873607178) (lf 116554004594740) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 140200686117039) (lf 747678904554356756) (lf 140200686117039) (lf 140200686117039)) (lf 9076870067985174806694) (lf 9328558120)) (node (node (lf 729111) (lf 7822284280641524072506) (lf 729111) (lf 729111)) (node (lf 5436416071) (lf 7969930271034297679894) (lf 5436416071) (lf 5436416071)) (lf 958565) (lf 1026906483658752028)) (node (node (lf 8338730055520019054755) (lf 139646433181768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 7674737338654227218470) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 105557411676200)) (node (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (lf 69825498701915) (lf 3342663) (lf 102266124582956))))))
set_option maxRecDepth 524288 in
private def p18360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b232ac4b30aa508562b3820f051907b60f682148c9b1154172463f896a079215dc54b0be20a5a15cc2bb057213ea2b0c20f0ac20a3231ec5711825085e2ee85d082cf07b40ea8167042b085c0e040a3814600c40eb804f042918ee027899c8b0b013c2c2458f8a7e163a2e6c5130b990a2e29f828a8bcb150c2f246398a7e19621f2c53f188d0f862a083e487bb15041f0410d8a820f72028c0510219019e02780668383014c0e0410f80a2043a031c04f00c501960278064846f140c11b42358a0608d211cc50304710e462808390871f14041c7438d8a020e32119c50304650c5e02a83168a5713f429545598a7e156212bc54304ad0f8e2a083e287bf15041ef462b8a822ffa12ec54304b9096e2a1825a84b3150c12c452f89fa14ba1c5c5010715156e29f855a88a313fc228444d89fe1132227c4ff089d185632686148c0b197432d45f38cba181203fc65500fd17c62f985f08bb717cc2ed45b78be616da314c62b0c51187e315861e8c1f18ac30745b58c5616d2300c63f0c0118ce31f863289cb19a427245e98bd218f22fac5e90be9188e311863a8b7f188c2df45bd8c7216f22a5c6650a95197e331854a8cb7196c2a546418cc2152a2c1c65f0a95139632084e48013160c00441ab808a06aa2ffc5030bfd30b62a08c628abb14fc2ae4c1780b630b218ec05d063901e602b807888b7141c22d41ad808a06b20e8c05b03a1301602d8c048a73141429c439d8a120e7203bc05700ed01ee02b807a81e7010c07944598a0e116222fc50708bd1176283845c874714241d1439f8a120e7a1cdc50907350e8628483a08a77141429d453d8a0a14f25fbc05917ed045e02c81168237016408d42f7808e0bda15ec2bd182d31e62b9855298ef12dc2a94c75888200a2639c57d0aa50be602382f898e314dc1eb481f8802207a629c04f0146075c01880628b9305b41068c56838717240e1499d83ae028c6294711816a0d4c04e4703874e26722c2c58500cd195e38182750e21180e10182208bef02cc09d45918bee16422fcc5f90cae180a637c0890136087a636c353082931ae1cc83d88b3f021404b821e80ff167c03f46438cba190c27245a184e21df22c0c00900fe16842c04c69817e010c0a980f281eb010c07a45858b0a01fa633c1ff0535319612482a881e302fc0784c6387ce0e041fe83de97fb01145fe466789fa199a630c2130535179e138829486a319742f342f5808e0d4415a82f483ff19142f741ab83fe06aa62fc52b18bb152c324865d0cb5316e2eb85c78c7e171a62ac043017e03d2296c4fd06fe0f1c1f4852c8b17162c3074bfd83fe2ff2603c3790841199e286852a8c9719ac30dc65d0c351916326864a8b4b169403f46178c2e18ac33746098cba182207cc50301f208d2316c503045208d22aec517080215722ffc22904651796115827704b1173e33486671899173627e822904b2179433486470a5505460a6828e81e3010c0a880f08b9301fc2d085c88b8719142e145a982a203de02180f681df01fc2d480ee8b8b19a42f245c181320a3a10bc5c90b9e085a2cbc6570b2d169e2e682168b2b13942a58c070c81163e2c7855c8b0f139462a862c8b0b167c32a85948aff17fc03f85870b4d000e2e085c50afe16142c885fd0005168e2d1807e8007000c02645fb8c8a17ea10ac063042a165c2e7c6570b9d16a62d486450b45000e00182ee98b306243f34c57808a06aa2d7c6390b5d16b632b85ac8bef19542fb45a18cae168208cc059023131563348640833b16142e24195832a00440ce4c53842a173603f85cd0caa167a5fec16d03552fee1cc80e08cb314342ad85e397f614a20c9c013004e064a2c7c6670b1e163632c854a823b016408e428b8a1a2ff2144c28b012e0a220bcc58d0bc505de0bb817909f514b61c6860f0a5a162e2c5865098a314242a94c4f821604aa626c50d188130e661c85e4989719242e9c65d0ba5162632585890bde0a52624c2110529311e28c855c988b058414b4c438bd6177633485dc988314fc2ae4c1b8cce19a42e845d5846a152c60d85d4987f13f42964c3d81d608fa305c64d0c1530ee28f856a8c3319a430c4c398cd2191a2f0c5890bc208fa303c6070c2719a43094c378b6630d632685d480d701ac09b4c338a3a0ee4618c0eb075130be2748552985b081c0e84c2b896e0b5c19c4c298a52309e20f83798c961934313437186e202241bc4c258a3209d411e4c238a020ebc1be838a9843003c01282e0981b0af46064c1f8aea154a23ac04705e911b6236847509f5307627f84510c63152c3188c1b8c9a197a60cc17102e613ea60bc04706ae0bd260ac3610139188632a86209827141428f853c9823147c2918492981f080c2674c0d80ba0d5c18e440f8af6154a195c05d056e0caa205c40f0132102a195c32b069e0c72605c513079a14b2604c3dd0a961864603c6690cb130160ba81d0980713f4295844f0c9218be32e862e980312ec2a94bff87ce0f7a5fec52b0ab62fee3238bf98cd2199a5fbc0cb022d2fce5f989cd17eb0ec44ed4bf3876e0f0c4de4bf189fa123c1e4852e97df13f4289852c97db0e0c1c2802897d7150c115826f04ad237e1f3854107fa0e041ee42ed876a0da417648cb919623241e488de91970edc1dd88ca97d3068c0de452989fa14a2176c2ed0621) (ReplayFast.packedGroup 6 0x1a3c358800b0032066454181b1163114f635882430a792e6e3588b6b0d792e5e02382ff17b52dae023804305fe2d0657c8b1f81fa2d0229ec53d17711b161be838a8d53124435481a30d8919fe33f82329633010c56780fd16312a0e022804315ae03f458f46bd95061ac635886bd07961aba358c3b9077a1ac256ac09501222b52541ca831886010c5a3caff01fa2d1a5a7cc8317352c866418b968a7b0254048853d0ae2104a29ec095012214f256ccae701fa2cba29ec53d15ab147c2094a83812a024456a841315b1295e54180fd0202295a541ca8301f62aea547c04715122a3c5b58d04960f005c00580e095b3330c29b804500862c845838ad89643011c07e8b21169e2d0c682c3030d092c1e0238043160e2bec18181b50d09181e1f7860696ab174c11a4b018d6205843564ae581fa040452f4ad595ca14dc023804315aa1a14621868115ee0c0c5804ad595ca14dc28f809501060ddc56a4b1d81d61aba56ac00b00322d540cc8cff008a010c02586a50d6a068c56a80fd1639340e049808304412c860228b21036a2d3a5c2c27d05552dae0228a8f036a29fa5a4c6110c592c760228b1d036a2d225aac04516d606e40da8b5496d701145c281b116d52b9604a808306ee2b92340c68b01d61a02596c1b303622d6a572c04315ca03f45964d018972117a67fc047008a33f621c847c971b011c0d98b8c99f7002c00c819899872ed4621c09501060dda303c37d1886181c6194c4381aa330a592cc43052d030e06480c302690e7e009801b0042009c5f6839e96472c940d98b2299f3131421e847883b708140ed821e8bd30cbc2e5c2b7063905de0bb8c56897f020c04082b7007e00a20e0c1c10b9617a425f4cf7826e04ec060811c99eb144428988e299e7148c2b44cf189c208da673c4d509ae339a677c54f055533b6286852899bf04dc09a803700f1304e06c813a821b0f9c1ff810c950b12ec03a81e494df09d414b4a5580ba016c6094a338ba608da517c61307511aee1fb80d319d1007e00f8c56867b3344210400d80ba016c4ce805700420034259833c8d57183c1c546a7899e129a351ca8314de048c51946a18c92174c316433d85ca0cf234fc2350d07176c3298c3e83c3015c02d81e503c212e4542467f8c66175a33ec22701a208d233dc227046919e631185a48cef13f413b828a8ceb19242e985fe803b338c00e467386fe0e3200ec01d0ce6034433f804b0d3d19ce33d8672803b007400680dd19be016c02c86830cee19e433a822b046a17442ee867d04561a8a33dc04b0cf51a0e341801d001a037466f805700b21aac35086838d06012c35346a38a3a03ac351823e8d571aec07586aa8d43007400680dd0d411aee5288a2f0246294a350ccdf011a007c62b822b00b6016435082350ba233b435180eb04761aec0858a688d4729541298a508d43016435186a1021603ac5284ced845617742e2825902161aec675c51d187933a61be83b30719339e1c68ce5846a18462ed861099c7015c02c813699bf022c00e80f288d711ac27d4b0b8c8218cc2264a85801a007c0cc4179847e05e429545f98a8618122a6c54d0bf129062898cde8a9b15345428125148117862f0866c8bf317e45854ce182f208fa51ac5db1469337e11f8c3f02f305e43294cdd842e08fa66dc58b07192cee612838a947b15043024a358ca614aa2fcca71024e28f22a6c121024628d220ec03b00f105f62a6817b82f605f427d4317868e0ac417985f9062d0bc623482f088332cec20c841d16792cee5e7841b167533660fe821e8b9f173c3234ccf999e027402c826a8c97192c1ef4cd7894e12cc18e4cd5848614f2669c03d01c13346314865e999f016c103809c999b12cc2504627819204720a5c21b097601b40f240c58296031407942fb87de107c31286270c1219141c8838d05f61354294422383be02c403c421d8446021c10e45ef986a17ba665c075027533264558cc78eee122c4524c15855a30542194cc5886e113a661c37d075a0e32071c5790aa5037e071800f01bd3306103828c85cf02cc1ba42df85be004c1734cbf816601e265ec03b065e0adc1704cbb844e176c1194c258c1e197a0d7c22704ea0a5461281af0465137e304862f089a137c1c543e188060f8265cc22704ea08fa65bc2d708b932d60e4826a99670ec4655838c996310ec24f4caf84da099a656c3ff07b932ae3078651187d32a62868c3e98ef141c63b4ca781b60e82652c3c3071a033c09d4c8f87d2323a0ffc1ff052d328e1d88c94994307242504c9f8a96134461f4c9d8b1a08a42e2825c993731742944c998392099264bc22904b9325662e8c3e825b057c0964c93985a1874648c645187d323e1bf83e282a3081c1318150991b01ac04e8057026d322e01d8076991300f40cc459185de16440264c87887a127a642c4bb06792676258899c98eb087c04d8372858302d410f42bf888631d20e1c2c1057e13ea029c05303ea094c0e14c83816a0882640c4b3094931fe264856898fb10ec22c4c7b816a0dca631c155050d311e13d809c982b08040aa871097ff05545ff4c13887a129217cc35d05f12ffe1078c14933b10ec2524669856a19961ae84748cc708a412b466188aa14dc24d429f853e154a32ec2b508e9066e0cd802705c5196e10784ce8cb3109c1bb41ed8156)) (q (ReplayFast.packedGroup 6 0x69407740198d4a310c29b831f00322a54048c0910d13340c0cbc2a30aa5006604f802d008a2a4c0058019036607bc03385851522074c22a81968d0f025404186868b330bfc2bfc57f0d1a03a2185c6a501d20254041830b060e0ddc187c42b0aa50c2e074830b0d1a2a62185c2ff01d2011c3468a9685d7144461f40e9800203a4344804700860bac187868b06162bdc5c983a50b311a2e023804316811a260748001012a020c02180190d160bf418183010d2e1a645308add15e22c1405381b30d122b3c1b98ac5005e0c7c199814100ce28e234cc00107a61a2a34bc04500860f4c56b468b808e010c3458af9020a2b02345c04701fe2c7a2e1c52b189608d22ccc1b30d1514f61d3868a81d303a402380430a7a2ebc07f8ae28a7b010c1808ad888530c2c5d640e9800203a41518d0287a70e9c35f42fb94460c1450e40e987f610bc07440938602024a074cc4301d20bae02182ff06022d1a074cc43008e1ac45b58bd681270bfc1818be280030f4c000853d05d60bec074843305fa0c041758429012a024c041859906e503a617d83d3000214f417e830108520bac34b80e888531a9450f41d789660dca074c30106060bf417f80450086006c005801917c62e0c5138bcd15fe2e642a98689014e06cc2298b6905c600bc18f84bb066e292c0eb80e900cd0bee1e980010a7a0bac219853d0086011c17d8b40860f0254041869c85f70c1c00083d30a7a0bac17d84288b33300410f4429808e287434b42fb810602541b9800107a614f417586a505f50bae04980470af60bac2cc85c308522c822e1c0471a062e4c1858b948b3315ec04982ff060216642148d03173116665a78be085d7025404180450086006405382eb05fe0bf418183010b3206cc2e18bcf17c22c0c5f2868906e62db45a5831f066600bc09f80671499170e0218429168d16665c3842917050bae02382eb175e2ec4185842917590bae2bb857b048903a607486988353173c333406783de05940eb858500ce0bac2cc85c303511ab628f85388d5328d433d46a58036002c284850705c91a7619883728d2f0254041865506e51a5600b800b18a20382339c3e90ce514f60008047008614f418282fd0d2a2bdc07e8b3e8d2b011c021842715f603f45a1453d87a614f400046838d0618b2346c399160d1a061b98659896e126a29ec01700162fec02380430cb20bfc29e8aec8cb3196457780fd167119662138af301fa2cf2000c0010d85169626b82348b0319242e9867a861f011c0228b8106162dfa186c30f06160c345ee430f97ae0c3c5ec43d387a615fe023804314b603f454443d3812a020c17f830306020f4c5598aaf0cb22ad21e9c00107a6310c17e82ff153616042bf8a908b03011454981b10d190f4e17e830105fe010c1e9858115ca2a2a2c0c043084e108e53080fd15190f4e3408ab1155a2a740d3c42b034e0bee1988552834f025404183728003105c000419d8872116a072c49b093210e422e40918126020c24d84b9043d000e0f785a5033a03940d3400180061604240809107a60c04000852f0ca218a417d84228d1f10dc22642fb812a020c021837701fa2bfa000c3d306020bf42c082fb0122000404a8083008a00641bb8b83179a1a245b481b10d291a2622a8c8887a700041e98091012a020c02386968b030bec04880950106011c2c08689061e0c24347869786ee2f5a347c001012a020c0238c6b06ee2f12344c00107a6011c00083d717b9160600082fd06060c042c083d717a11606180830305f602440008095010631ac1bb8be285f7024404a808305f61604181868786ee2aba342c5d30471160604880950106011c2c042fb81220254041804705f616061bb8aa085f7024417e830118862a6c17d85810002126a2c0c0451526120400082d708aa2a440d886950d0e14bc1f88c2685f70c0417e8c431536011454980010b022a440d882fa8d03006c00585090a0e0b94507467198861642326cae101fa2ca22c8cbad05fa2eaa2c0c01b0016193217dc69505f61a222bfc45519f502461858001012a02441eb840d172d14f607e8b3688cb011c0218ac101f62a22228c50d0ab10f4e1e483b50d810bc632482158ba608ca073c18b095a1142003c45305c5000e1eb80018d7a14f42c080010a6e000c0498083008e011417f8b770d1e08845c640038122160429e80010a6e1af40238045008619c458086a516562c6c55d8b31068608ec05480e701d62c9c10a8b3503f615fc17840018b0214f40228681000203f407d83d30d5a1a7454783990d0a1a5c11c85d30bda0a6c10881bb1645000634085810d7a2c0405480950122011c0228043158e2b245608ab9082606d41a184650006000435481a88003001c00085908d5307ec0fc8acb0ace2af2340c6810d791a5e0c08189030a1acc68086968b0314f435485370d7a0f4c35b82ff060a011c0218ae3175203ec1cc8a9687a70f4c29e40e581ce03942c046a98d7a1aa4340c2ff008e010c186804b0d022bf2354c6a500862c742bc85050126020c022800b00321a143548adb037606e45698acd043e0664357c4b90aa51aa634e80430016006434281a30d6a148467f86b3033206240da8ad08a7b010c3588b9b0a7a15e435485390d4a2b5435780eb16051aa63478b9b0d62011402186a515061aa458e8ad69507) (ReplayFast.packedGroup 6 0x2a562568a9493af0ffc4eb4aed84ea15724f6c18b03121d724d8c9ed07d60f9c4d849ed93da0fc44d44a9583162a52571c18b03121d92570c40307fe277237ecae10dfa0fb444a4ae187ce0fcc37d469589fa1a5256dc4fd1929107e1b4841e95b30f9c36c49e58a1e14444f24ad789fa326a56ac4f704c92b4e01f82e28d2b2a342c184d70d292b460c287d28e971d2c1f883f30e6926b61fc86da8e9726b41fc874a959b2b3443b83f90df92b361f883f30ded1bfe43c83f90dfd2b2e6268109195d2a562818a949337272c1f5899a9593140c30245898b1214aa563cc2719d92b161c089be8d5712b430246358d5618d2561c18b03121d6246fc8df0a51188e1f483f5134917f631185fc95830b3c55049ab87d20fd44d54abf86fe2a8255ec2cf09bd268e1f483f507de268a55cc0d5053120963fc80eb10492ac611380e904652abe0c4876689cb089c28d84e4955b09b46244aa78be23182550c50116752a760c58a87950e2fba178c22705e230fa18fcce5063d2a6e28f8568951f143c5474a9983162a5e1138232952b32ec2a5473d8786035c14c47338e662a5439683f10e792a561f983f913251cce1fa83ef07ee1cca549c15f05751cc610881e28b6f0f0c14ccce70e6104b62db85f102be09ac132810904da04b414c805f04220792548cc4b0a512a3e241852a871f19c41c74a8d8a0632521a2c3450ad92a2e132814d022d2a26318844e950f089c17848df8c92186c46f4a838a4211fa540c05d17da0e6c1ce82b701b200a22c7c5170806163a146c0990519275e20089d685b30b646534a7f8a1a324253ec0c101b91a662b8868888bf09d434c40e581ca117a0a1c5110285297e012801301c1008e011811c94b3035411a4a4d8a0a15dc2a94a4b98ce30fa51cc51904ea156a51bc6490c123292518c5750ad125fe1e2897e944f148c21c847e944709c43338c390cc5287e3078634943b18b462586669427148c23f46978d2e19b2508c3b1078a25da507c67b1836156a4e7c3b1111d1cc661f86818c92174c30486808de30bc4297468d8a7e1a32371c6490a5d169630285830c9230d42d2852a8d87124421c86c28017124400546c38a4211e2360c6850c911a761be869c8a5b034c29646bf89ce154a35ec3c307211ad610d81e881c7141407145cf8b9e30fa359c27112551ab61668c228d4b11d423f469d81ae144465945818b022fba34cc1ff17dd0b6e16d81918322117234bc6450ccd1a5661a82348d1b181432486668d17192429446898a3e15b2343c3c107860eb44bc4681871a19c627182348cb3150c64e464d8a7e143464a45fb98ba14ba2f1c50d0b9b144c42545a387820f0c4374143876e3252029c14300a516662a185cc814f12d405343e187020f822cac3e719590a2e27e828a828f053c0a34591829e045a2c2c27507c915fe27e8c0a8a7b12c465840cb829e032a232c5710d5910ae0a78bf687a715c461d4387840a30121a2c4f304c905b60b68c56863f0354674430d890a061c2568cc4861713dc23e4309887612c422d430799ae1282182c0b300f50bf62b9856c85f70fa41fb83f50e610bce05a842c8127024c186428f814a0d142c241ef87da313a0ebc4fb057210fc01441a78a1a178c2ac41a584d60a3a065c0cb0239051e1ac841081df12cc220831b093d03a607480ef0dc6062437840ef830a061c37f40e98d921b740c586ca814f07240f1409187660ee4021c3bf139d0066255844c802f089c2ca4001802e024400c800100860c0404ac1011589005e0488019014e005c04a808306ee0bfc0218ac2814f024400c8001014e0bf4074842b0086154c1838101157d03a602186a51425029e00c80910086000406782ff15ca2b0a04fc3e906fe0e2a048c0fb0001019e229849a80ab12c4171404999a21092023c507081d01161c384fa8033000400b80cf08c9005e0808000800b165c031400389ea0e82000c00501d2000400180170856011c34a8a110aa5005e62180038002005c1848305000a000c0748047175a0bec5ec8537049a103c1eb40018002005c1828003012a020c02381d70b21000600b8309000a011c021800115fa03f45a2400181d2000429b8019012a020c34040198a9e0fec21883d6802f00140018047166e011c02180fd15d9002e21c8458800b000c02182fd0c9a012c17f82fd0002000c02180050a7a2bba002c2fd0006010c0028a5901fa2a1a002c0e9001610ac002830305fa000c00083d300862bd429b86590d29002e18182ff05fa000c07480430016005c07e8c7115e9005e6218b388017011c338400580060bf417f80950106010c002837315dd0016025853d0001000e074801b0016000c1708399000215fc04a808300860bfc1b983d314bd000e074801700162fec2bf86a501d2166400280030606069c557400381d20c2c29b80010afe16640028019074e051c1a586a5008a0244024806706660cbc5498a95154e0154158800280cf03f451840498d4a0c7c00c85370122027c0168147008a126c22a8049009603f453f806714f9012607e8a8080331a9402181a714bd00162cc857f0002010c00283a71886297a002c599000215fc1a5830b0d4a03a4022804306061a1c6218a5f1526051c00c8a37065e0cdc55382b10d122a5402a800383de06cc05385a3009217ec00182f3000a))) (q (q (ReplayFast.packedGroup 6 0x794034842d075615841d080cf02620ea411b82690ba209b45fc8a051392156a2b0c9f31332281425e88f7115614642b0809d022609a409a826d019e268c2ad4561897a083c13481090ac110b625e839b085a2664134810913e628142b0c64b13cd0b6e0d3843b096a0724252805d094201d416d8a850636079c101818f0442020c0148115026d03860d3843b096a072425084a506b60c4c25e8507063a0adc161845d08b2060424089ab0aa615cc178822501c207741018221027604dc06781090ac20eac29786490c8e174c30d8bf9046e27042e683e10c72215c13a88428b9b224c42e838107c515861cd82f307f61a5c4cd856107ba187461a8645046e173429545618ac21ac234bc69708a115864bf89ca81c3072421d84b50942069c28384a506b60c7416182b708b226ac2a982f1044a15cc22e8527048a12040c080250036017418984bd03ca01a44dc83ab0a5e192432385d30bba03841d080cf026208dc1348b4104da0a2c4498c3d109503860708ac485e309ac13281130ac103860708481075614bc324861b0212044c647809d098e279437883e110fe0bc446c46f18de22222562c4bd09020eac35849c193ea23a451c8948937310b41348113026203cc52b442d97fe0dcc21649ab896a10ec0e484a509420d6c18e82b7034e149c22c89ab098612622b1c2650ac613ea4d5c5270a0e31ca358c8e9129227d413a8638873f132c04e82851729069e1cf850713a6072421d84b5094a12841ad86b1135613e402e8313097a069c18e801b056e2e5c5cc82690212044c04e821903ca04c407183a1136227cc56283e30c3e19bc50289c915c215621cfc50713a6072421d84b5094a12841ad86b1135613cc02e807505b62a1418d81e7183e08bc6078cff08aa0ddc19f41a7873e072421d84b5094a12841ad86b1135613e402e83130a0e0c7400d82b708b22e641348113013a08640f281310742072425a86b1172e2e641348113013a131c4f284810a52192430d810913a612f42d781a707c6323c1c089b90b2a27020d3c9e50a52192430d89eb16d627640d34b9984f2311a1cfc39f0a0e274c5f94b97899609f404e8b95822609a24e9c4b5081d26ae02e826b04ca044c13c809d00360c7463b82a115091ac6034821b03c90e7e1d5843b096a072425084a506b6141c2a9840f073e13e4116839d01b61ac4540439f84d609941508a8503ca0c7409885e9073d266e4d5899a8767274c1d989e694230efc1e78806937b28441df89bc903320641e283b1100d206640c83bb10092bbe1c08822915f143444cc51311f122460c58aee90fb1224405485d90fa0fac44d43a990ba22444248899115e100c1c083a89727122424587ac966315ec5984af588062bd25a3c9c707d6265a590c27505292bd61c08c309393145c28c88e493530e0457a464b8a2e100c1c0864b0ab126664d483e907d626624d4c9c907ea26a2565c2850226099a166c2cf059a256a562c37f15890dbe1418b2104c90db61b7836d0139050e27e814290130f3c404467f8cfe113a30bc40315950ea628b80eb0b0a185c1d44acb8c92191c30d8bf915960f7a53fcb2b1859173e28685ce8cdb157453f866c945f28bc3234abf876e2d1a371c48b0fc111261e183ef09fe135c3028abf08921b8a57ec10915f92bd628e80eb15e92e3616782cd12c52bd657a83de970f145c1c084030c9631025c1c9eb07d227325c0c7b307d61f32344c5710d122d3c206407180e204ea52cc22714b12abe0c58aae96ff12a42a94b6d87fa27a2557caaf0fd5039e24080e696d727d461689e8903f0ffc40f49bf87de26fa5b4c1890ec52a9e55387ac8bdf31142f782348b57174c2d54b4f8ae20f4c1b0868895eb2bd41d44b238a3e2c8a30ac38107fa185461640e1826a04dc01b80e0969708340bb4b478a22324a5a2c36108192ca6291856a957313f43264aa782c22a9c2a54a3387f609b434c49c3845e09ac6608266937f0f9c4e3431f81aa0c7a4d1ca330cd5264e1f883ef10e5104e044841292d30b2461148a1844e1752443c3c715711af62888ca281770fec2b64009817600222d7c9a30d7901462898cab013d002602885af0011219e6138c3e8023004401382e08d7b1af41f883e713211af64c983eb13851a1e4ab83f112d1135e59485db0466137426b8c94847b089c289823c8b47168c43788a10782221a2d1c6870b460f24431468790ce0f1444143af87de1af2048c22f04c9010e0218687079a02444df404380862fd41d746078802181a021c04313710ebe4c183af13b9279628689e493b310041ff89d896870d641ad8a9a9683144c2888842967f222c44d83fd1125222e20083ff11152cf61e6889e8bf713f42fd4b3b84ce09a402d822e9673016402d82688d6f0efc1e789728003000435b422f845a08bc0144b3787e2175628185d4966b09f41544b3184fa3192595c10902692ca63298c9e964715c466a4b21841215aa58fc54f0ad52c762ba827d0ad92c6e1eb839a96330f5c1d146718ce20f7a583c36910152c0e1d583a2960306141194aff88fa11ec1afc35f08e92bf6067813495f7061454b4af98a262a3255fc541157d2bde30285ed0535185630e861518652bd630a861c953715c454d4af38a222a3234ac69509a2137434f4aef8cce0856601864909c2085233fc4d70cfd) (ReplayFast.packedGroup 6 0xa9206ec2f50142013c2bd8291082e29cc1808a77084e29e40a0834b02c616e403f89310b5229c40ed82a880ab193409480dd00aa048c093857b0a1203c42d48930822f050409f8a6281e3047c0938007829a031417a80fd14b60c0c53281170aa6003c0128331000d037602a811f02460e6407880c1007e0372078c0f105dd10ae0bd8c168727149c24d40558af6015415441f5885e10ac1ce4055823e04a4326857b0a12255421783d107320bd40fa81f9032e0e4c04c805483f315ec15541f58246049c02f829114f21534539814106960c0c53d804b03b6019c536863b0cc2299a033c067032d076e0f881f903ea29b45348a6b016a076c0cb49558af61424326894786a60aac1c9c553066231ea094c129073200fc1c948c9885e0d4c63d4393823e29f4091811f01ba02fc177c10507250ac6158834705dd0e4e07e8ab6825314242078393073a0eac4a384a9024e04a4091895515b6144c28888c89297021404c83728727049c091811f0af60e4c217842b020a29da4a3c1270246047c2bd898d07a210bc1ce8939085624c2326c57b08660f44326898d0af610cc21886690732048c0938947018a226607e8ae505fe296a326c509081e19342bd8433073210c409381290246047c4aa8899129624e44984899913212a42bd843307562b6a4aaca0b01fa0314504494b8812015608b8025001e12cc02a494794e60bfc53a493d84560962326c4fd0af610cc1d581290a121934254840e9273054c07b493181fa29422fac02505c5063e0138025031d16762fa859c840b12d4526417582ea081462b48ff896223fa482c20d035919fe06a8b54842b0854269867e842b0854295429981ae0fdc14c458b8b160baa336c3f3067911a61db866c865b0d6418e42e78966038a11bc32d05cd020e041823688c711a42318bb28bc314642f083e491ff10ec25048fb81fa2b3a05dc26d017523de21e884291cb145c2f0855c91b30fc430248c38626127a45ec3d7073922de0858c2c9163035c33d48ab84520962444ca2f05d521761fb839090af336c29448499086072456a4843896a32823e5c57516691f0e03a8c848de315ec21846b7896e32da29ac53f0a69005e28180168d5713fc35546b58436086404e46b187d6160a34fc0d70c591a1e1fa896885c300fc170466f83de196661b862c83ff07fc295464b845218e6068869e8c3b0a0413f809c8b9b15cc13f856b040633ba2d0c3ff07c9163e03486b48ac71a1c1f783f512b915861c2811c8ab304ec09b80c119a50d8e2058362884b10944aa455783622dd229dc029022a2cea22cc22908b107560ea82948a6b15042a189308a670754331451580b2016c13540238046074222dc11d026d108e02e842282ab0554133445984e209620fec1fd0406128222ac14d0239108e15b8028812b025421140fb81fa298204ac0fb01290b0e161831c808310ec0204111822204d2216c5191971109649e826f11f510461388296874f0e9c4b942f18a1a338465440e181c20bc21f1c27111610f8617985a10efd069e0d38b2d16a50f761e686b6837b06140de43c1830a17fa1bac7c3013e1f420d3c1b7034d010602084a086872f9c5e1855717c90bce13a82770f190b6e1f882da85e3241413b88c285b70da42124237972206cc5be420f97da00a406c839c83bb140c32c41a7965a2dba0c7c231057105ae47f82771179038613a8271116d02be121853a810706ec0da8b6e80a719d43334041896a10ec029845b031e116402084a5056e0d6c02e831d0bd22a141018221010600a466580c1026d014e25a81dd034e12d4283845500a6002c6394053887612d4252835b099e069c21d84b5094a0d6c25e8087012e080c106820f096a2a141ba843b094a006c18e8411004a0b0c08e843b096a12945428c0d08aa120400d850701c2154c2998535073608dc16d89d917462ec45da8b7b16222e245c78343015e05ac02942db9302252c4d789cd12660b241388b9c846f27ec4c789d5136e0da417840e183020b6c1798a0513f227cc49c8a0307fe17fc28a80e0834f12d400d81dd046e069a1d4c3eb0b1d0e7e04e806919ed0bce457852b0c92174c2ff892f12560bcc49d42db85b622aa179c4030d2d0b6e42988ad10b609c4145423780ea2a141018221010a33da0eec1e703c601a430141a7803612d4526843b094a0d6c0c781a70b9611620d3c35b0876141c18e8025058608c427d846f0a4903862e885db17f2194c2ac852b1409006e0ee8507087612d40e484a1094a0d6c16d831d05860adc22c845d0036038402e8313034e130c1cf856300d208940f28211046d0bc616483c1179908de24081810aa604dc09d85710212033c4d889f3115608dc2eb85d10b8e18641f1838111ca1f2c5f489e2834f07740d38507087612d40e484a1094a0d6c16d831d056e11642a9857d001614d4607865b03ca09a409880c514ad0776283843b096a072425084a506b60b6c18e82c3056e11740c080e1034e0c4c25e8a4d0aa60bc42b9822513e610b40ee8203044204ec09b80cf02120bcc1d583a9046e17445fc8619140a0f844728a39128d0bce4f9839b05e626641fd8a0507ba187430f8c350cde08dc2ac8519109110b60d382db01c212d421d81c9094a12841ad831d056e117428382c3149a154c17882250ae6060400d805d097a)) (q (ReplayFast.packedGroup 6 0x1a32480c5070d5d23ee50f844c90bb035c42e48dd93ea042c3a848bf8986321c25384b5070d22ce27f850112d511462578450914f129424f8209099d00fe1cc803e820f03ac083417f839e05fa44cc27d1127130c1e9489188a6125a2cec5130b3713f462f42d18962166a032c189069500ce01982d10b3a01921a5c5030c82152c31985db0695113e256818b0c5e174c1a5c34b089d19d633a8ca8875b0eb42de44cd971a25bc1658996883f0fc420f447388e62412172c523080e13342b4403f807e297c1724889838611d23eec20b18c51e7e4348861059e218a3bcc5230ad91d961378277128100de09b803702691d262c184d9089916ae25a80e2820f034408385ab0cf5185642588a31126185444d45e9894a079c1ad85e881df009c0e8820901dd1cc62a18ada8e5712d40e481e68e4318bc2e98cf1089d1c0e13e8b4e8d8309bc0ac81fe8d670b3c00c46a789b2300a0f4c4bb03d11a8e1fb872281a71a8c06980d50e011a8e3a080d1110919a64d384ab13dd19864f589d913e919360a7811c8c7715ec1544373887a10ec24941b989760dca05cc0b9037118e611386388c430fdc06b8b490721185e25e88fe8b7723b44ed85bb0a160f7465486470c262bd44f543e58702185a1d2c23f074a0f922dfc3b10b7b0df416783f5071516ee29189fa8b7312d40e484a48b5b0f6c3814593899e0d6c252418d8162076466c41658966321a026c17517fa079a017c1b102ca00bc026818d0b7e164a2cdc43b08b9165e25a8c1e815315a4277849e809b02a402641c183ee0702235c46f08d51096034813a84d712b42558816817b02f435141b9965e03fc55d40e181c21092082c8bf04ee2402081c0ff0206041452941b5836a2d9c0d88b7c836b06d40dc8b5284cb09ac0a68264837709c413a88b2825306ec09443e384ea0f8a23cc8dd124a09bc4a143298eda2b0c3cf430d8956200a185c30d0f4d07be0af81ee83eb035c0fa41a597de30e45f5408f81a21a52046c4fd15ed008602b805b0a9e079a00ac08f004211d400a408b896a2952041c4f309ee11e2040c061065101661f98a92803f14740758cdc802b005402c8242802b0054045808f0102023400f805909020234040822101061a4a02cc01d002a022c0478081011a120400f805b00b22ce413e81a509ee0c2c2c841bb836a06ec0dc8b50861713cc1854591811e023402e805b0d4d066e291843d0335153624581890d82199a012c027004a08c2001c2d700061ada100c1d9040209ac0a6809c89c315240b1c48b02c5137e1ad831c891b016c02e899c832312e416e819088f70724053845783ce01de058807688a30fcc302442786320ce220bc513146a2a5a202c775113a061c3f2436193da2b44415434b89c208ca1a4cc5d151d07ae25681ea868f161c2264323886e2c2a0ffc51303fd0c0e24589e085eb12d421e84a080a7062402941bd98b606f2177c26f17d60a540df873083eb0fdc2ea41eb831608520edc4df0d15066e261847882f7082c0bb4163831208520aac4c31535054e1b08359190d04fe0a78154827b148c261847a825304a40d981b116bd04a65ac81b716e5049628684ad1121048e1ff8450822f14441fe8c2880a30f0c028410f84ee08ac12b40dd839209a413280c90b2102f608780bd01b9043e09380dc820315d430e856c81f715dc1e8853881e3251435989e881bb28fc0908a3a817b0494584405f80fa017c3ef40a38fb21de40c58764814306140c388a680fb01f43eb84830fb901f6243848b13f9017e4ff84851405015624689fe803f007c04e40078af60a4420b850900aa001c1cc805f0172154c05e80a101ba0a7405181b700f9037600383990a1215ec2178947086502f62bd8433007e12d422b8331033502e608280fd15cd028e08280fd15b9028608288fa80fb028462980a30b3601f42de816280ff021c1b9406798323222031c4c70396128202fc57b000e0e64634842e809f05ec0e8402d829a098c08c4007820201542bd800708660f44016857b086219a449c8898805b15ec218843307560fec02f813b0e421cac07e85110e460e04444400780aa017c09d872900be04ec02a857b082e142405c80c503ea0f442138117017a0c0c01680c50142013c14881630b7616e42cb806303a603f4531834b000e01fc0338a64817b031417a80fd14b502e617a80a100be04ec02a857b0522105c28480dd027a058c2dd85b90b2e188405c802d00ca018c25780bd085e2a941d583d106562a7c1a480f0817b109c0828aa2817302e414880a100aa105c28480dd027a058c2dc86210b76165c02f813b0af600b4180806500c602f421783d1065603f42d484af027a298c52e834b01e102f618084270252025205cc2910142015420b850901ba04f40b185bb0b5a02e405e8123084e0c0407d40bd82a602f4087832b027e109c18083031565054e1818a6481730a440508055082e142406e813d02c616ec2d6812902460cac09f810f017203d209fc303156a0f6c5554129884e054c1ce838501e5048e14880a100aa105c09e81630b76165c2dc804f0af6142421783d1065604a4554802d068e018c091807e82530a44050813d02c616e4027834b00fe0a44050813d02c616ec2cb802d00c6048e0e9806681e30f6c191874915721012033c1eb01e2019c15540f18582) (ReplayFast.packedGroup 6 0x25f443680d50699070e0fb81c304a225f41f48985101621b4256818b13960d2a128c5710a0a30020fbc96f131a244c4be886d078e1c3a0f3c00119ee021404c84090201077625d807503cd070e4b1896f12fa0dfc4c282cf13ca244c0e181f703ba22cc12841dd8a3e14140aa843d0196053c31384fa8387077427584f109ea13e40fb857104aa094c0aa84c308421cf44dc81c306ba1092129c96312de26140fb88b304a625f20fbc1f70563126c0cdc19b027a303439e41f792c6017c4f281f712ce25c44b6850f07d60b3212ac4f105861cbc63f41f787ea017c4f288b3130a0b3c4e58323131507760ee8c0d03ee2d0c18e82c5056209544b142b18a0a147c2618a8302f60f4a12ac96f12fa2794459837f122626141678251931609541d5809f0c1a18cc34784850f5907de4b181dd181a07dc24d819a83ef25f41f5805f13ca272c2d783eb13ca26344c58985099a120c4bb41dd83ba07dc4b1857104a225f44f2820711660fac4c28253100a25b44e586410c660c2a129c3eb13ca0b3c1294255931610dc4e584650902233c359822b0a36161a129c9cb092e0eac612809e84a314144e141f783ba258c10382df03ee25f2103c43d0986129a0fbc3eb13ca22cc4e5805f092626142d783eb0aaa272c1bf82cf17160f6c5898bcb062a081c12982551782159c2538bd5086a11040fb834705f22f24233855f0561081e16789151222120c48441dd83ba081c282857107a612742a9420783ba17f44e5820704a2256c4b289571006257c4b0850f07d217241d8895884a307744be82510bfb148c2618b1f084109461f589e505be22cc4e5805f0926261412885af92e225b4287859a84a30dfc1678bc104a22c4a2afc5fd098109464e58913131a262c128850f086e0d1a103c96312fa12d421089e50926017c16f88b3130a0fac25a84211396081c4b8896d0a1e0b364e5859a840f0fac25a82cf14420f6c2a9855f093e10d431886b283bb06fc103896312fa27941fc891303ba21b2103c20705be0b342548551096a013c28585230a3e30442b2805f0b5e1c8c38f87270e3a0b3c1ed45af939604d406785af12b6255c401895f10c223141f48a948b5f25f402f82df13960fac22483db0b5e25ac4028a95118d16be1f5837f059e16ba1edcbd317960f6c58945af92ea261c1d88856889321bc431886b0f3e21a42418864859b0b3428285710aa50b3616f844909d2127c2b384c300be124c5128a15145a28841ed897b059a259a224c26d037e154c2b985af12c622cc4e5886d13ca16342e28663121e241c485890d089224524f2c4ab130918460e48ad50b7116f64bb880b130a258c4678a990c2216f24f1c4fb057f000415f471b898623da32cc71b0cb1185e0df8616939715044be49c9898633ca4e1c4b50aa5153e21e84c30942153c6794497892e11924e0c541181126e621e84b5094e0e1c54149b183022a1a4d6c57b05591a0e06a868288372c5c5b2841b16c50a9612482a48f9709243e549ab87f2166a4d1c50918f103ee07d83d109e20e724cdc4b918a12666113831e83ab09bc0ea8bea8d6315043584705844e1c120f4c07503d119962b98b2883b712ac0ed458b8762162c1fb86649307130c509466587621b121b9c52306e6130c679866508fd1e1e28785130f0d020e27b84f309f211f45a5808292ff126c23e4851893e1294104804e842f085c1204405966603f4575436186c210120eec10b03b920e659f88511129015602a848f9726261424787d680ab263402a87de8e7313ec397c359058516b619085ac8e5b084c41c40cd82320332280c72d0e721cbc17d85008f8b0ec41e187c4885f15cc21749798b720d6c42149698072066248bc3f113591a7e34f89d090b324fc394815f13011c5e25a8443038e128231fc1c90c7d195e4b4873707e626ba1bbc08501320dda2d9c6570b661c5a428c8a308062232426c18703121faa41ec9c305111c6e1ee83b913051bd62ba8b848cb30f744bc83cb13b914e625684ab102907be06881ee869b14e41d5834c8c5715042a1885089c7216437a810b109909661a8861b04b2138c31541ef8cb207ba2f7c26f0bdd1c3e06a834c8d431a845f847058a26170a312ca910c59169627e85a48bdb0f8c48b44218986321a05dc6250bda058462280bb084119ce4ce84df11fd19c648e84ab126d195e32b85b38e1e1c6c13b87048b630fb409585b30b6230d430c8670869b2d2433941f3909a179441e415d869a07cc0a0815d0b4d25ce2a185fa92d30fc41fc874c92ab09bc49e470f84e209bc38749478bca048416d490592461c5406b885283830d340e044118242104247dc277141d0326064811a917f09dc2ae473d887a22fa35ec4ab1209014e2458052887f15ec217413d887a04f2031c43f00c508de1a7823685cb15cc17246a5896231f2280c5010d79135e28184d68893150422444258a421a921d9c51715e90cbe4de83b284c70fdc39e408780760adc19782e28047098c042808708aa008c060842484170a842a941ad841606b2241c43709060ec447d41db87e20b3c1e181da8b93120c2568ad685d7301c175419d8a421b0c67e85c9033923ee47d86c4928708ac67540c787a20e7205fc0bf018e0e724a0c57b182a18ea498c4bb18a1249621c86b6812711d424d8092920b0fd455e468d89fa)))) (q (q (q (ReplayFast.packedGroup 6 0x25da033c0590aea03cc073405980b22c8c05d8059004a019c4c28729131a21644c083cd01960b7c38d805f09262d32033c0e70ae6019c079898d10da25dc4be80d1077e0fb434a40bb927e009405d891313021ca443681ef12f902ee02c802512261ca4436897d085e0564068810b07f616c202cc93f01ce261405d857101e60f4401284ff0756272c033885900b22602079c4a918a102ee05d83d6819726041f9898d00aa094a05dc0670756039c28489cb0ae6263467a8b7f15b602de1f6897c80cf0094394404980920fe41f9895c80931c941f8871c8067279418a895e804b0124012803300ce226424b40338092009413e80e70a1215d42a980670e060f4c1e886f50066080c10f80850d1100ce37a827d167200cc09b807f82260eb2033c0250f960122019c1df0de90096024803305ce00cc28f80e701760364033849d004a032c09b402581ce0124019851f00ce009405d849d0aea125c06d85090aa6088c155828102aa159c397840d06ba26e2012c07f0049019e0738049017603642ba8067026e02dc22a82a8816f039c024803300ce04dc1e883710176338c06c864d0d3203cc14e80b680cf039c05d839500660f4406d80cf0092147c28485750aa612a44e5822305560ab413f853702ee019c094876f0f1e1e943d58229166d02ee01980e701760e1409a80cb8196115434c40bb8a3e14241d080bb027503ce28f8a9b0992040205dc03b090900ce07380490066029628485750ca9013e124863a8067039c024804f017615d40a48371023e0e241eb865903e213c427c838304aa0e5c079819b00be124c17b8be317ba2f445ef8a4f06420abc05280328337066c39e837281e7039c32c83d701b6036402485090aea0dc40988079010a02240798889081a2724167805f09262f8c5828bdd17be2c542d68be483e3013c07381490cb20f5c62a849d0a4630440f8414987ae0e741d1838305c600ec09d40bb809e02ec0a48523182231541eb865903e3017c58280fd1699052607380bb01b201242ba814903e204dc22a80cb0ad907c607380490a1215d42a981df04920ab20a4c0e7009e0f5c24e40bb809e039c05d84f1117902ee02780e7163204ec073850900de1212027c04901ce14242ba855301760094278804f01b2036c0a486f10812159408e8cef026e02c466f4149929632fc22d404f8aea04ec1d0841d010a0cda012c5090aea052406c80db03e21024012811d072a04dc65f8432804b338c15f85750aa6173402784fb004a338c15f81f1080e102418386270ace04dc1118cee83e31bc417e8cbf08aa04da0a4cce30a1215d42a985cd029215a416284c90845052620483368177039c02485750a12154c03f83ab0292142c2918913131a21b402f80bb019e189203fcce30aea01fc21f82ab03cf101c204827f069902ee05d813a829314242ba855319c6079c05dc1df011b09244d64049927e02344c080e70a1201242b8865501762612046c0e7090601260738049130a24fc4c6880b05be02344c0814907ce25f20a4c4ff0615023628489cb0ae633d432a84cd12ed012649f81d301ce26144c6886d09aa26041e681610092233c5438513030210c4525404989fe1ae44e5831512c6058c1f8808d0576012419e81f106d60d9c0a485a689ab14244e5857318f233d46008977095213364be8963077e0fac56d44a7819e332a05dc4ff0a3e15c44e5831512c625dc1f883b90c0a02ea24ec509073a0e6c06d8485831e0b8a241c3d11645119e1378161164a250a224c2290bdd045e1f38116886308440f44425804a222219bc5090aa60cdc2b08134884710c42fb809c8833053409a4337874204ec09a8337007617d408e406589c201921edc27d0aea2c745a2856a80ff15d421f830d0866101c03f430d887e0c34204820480b319b4519805880f702c403d4001800220f21eac001128108060008200820300040804091800202421d6c0010d690e9e000861c873f000429d436f8002108a1b6c0011731083e000820e869b00041cf422f800208ba1a3c0011501075e00081d685d7000466742cd80023232102c0010e210276000809c8053000401441c380022fb2073c96f038615c428288b31396039c32a8563130a0c54166896281cf070c2b88505130a1954266886d040a202c2de88cf15320eac2eb84650c66039a0fbc3fd05d5070e0e181f7131a1ca44c0826310d907de4bb81c303ee2614021837d06da0d3416f898d068e26021b6c3ef13010d360e18043131a14444e58a8d10d90d1e03a8a3717de233a0fbc98500860c540fb8976862b12ac4b141f78ac60c520e1c1c303ed0b7e256880a83ef07dc4bb898d10da1a7439441c3800215cc0e182df0caa13b4273851515960dbc1b683d5061b15cc21942df92ee0d1c4c281c305be130c47b830d07622632186c30d062b0df44e5831512ca2bcc430431593962b0216fc2df130a22cc4e5805f092613345108c79095212d4224865f183a183c0c58314868f0fa41fa895a86470af423f430d895a0c3218ac80d100616fc403430b93962a9a17cc0eb12ed0b3e5788bcd179e2f1c20c83a6859b26042c1860b075a25da162c94b08610b0e25d8c1e84a7272c2fd41db9542135456d401987ea0b3c0ed84d309aa18d400c42518d7a1a2a0fbc3e90d45070e4b781f70a3e15c40e184811226) (ReplayFast.packedGroup 6 0x10ec1de42078a9e1cbc1034305860a10ca236c72d12a104f621e84c3027a11b4509407d890204f403e451786320272265c43b0962148c26180b68993132c264809c89df145c5c04223880e13bc2b281f9031a088c00983068acf265c257881c8ab710f425a847f8a46130c17a8421181a11fa29dc55b0fad05e6289822b02f10bd6261817505ea14ea2b1c7f7095e235a104c4c3041210a451342fd879a0bf2167c511059d0826104849a8abf12ac46b455b89561eda143c24b050d154e3b184af0f6d151e1e688088a2f0f9c1f887b089b314ac2cd86490a8213642a184e50c5e247c359891a8a171204352414d8ae6130c17a89c90cca07140a644098a4612d421e89c90e7210821dec04508b90a1e1eb83bc829f0f4431e414d88120a1a08cc119029a053c2b642b993ee12ac4d7404585720112135c26b0a2d13ae26984ea87ef142c1fb83ed103514ee21e84c30a460e1c2a784a10fba2c7a29bc4ad0fed14ce49b84ad0ffd142e37583e90dd906ee4df8b82820b142c0dd81048a2f26d4257883682d714ac32486ab107503862d9816b01e2162c0704515820e127a07bc0f70132172a280c50107410a3604d828c8a1f2dac4fd40ef888203bc26a450b926a253413788ee88af115c0f141d1896632040e8849e81ff03fc5d040bd817a16ca280c4f50b22070a275c4ff151113962a085431259138e2a08543125d135618d8c80899b102c2018bb888b714e441984af13650f6615f83ca80ab12cc1e54043893601541ec804286670ccc1bb845a898f2324219449d8faa0da43db447387f21aaa1dec3bd177510a60ba847311fd0ef632c83dd07790bfe5bb82ff16f10f2e2c984a084130af4238853c83a308240e8405d8942128c02e82be83670f2c0d881b316b90f2e5b881b716ad08ee5d18ae904762dea05ac0b518e90ef61e583bd13b90c061808428880712744ed89fb0806198224ec9d916da1982181c09b0b810abe1578b4685d70c0c1fc82ea87d712741fc83eb0dd9127637483ed101d125e24b86fb07d21be224bc3f707da2202249c74f021627ba242c6db07da1f3222cc02510e1104622c84110c59120e255868c86f30f2416d837917e10a661e2829888f722bc29543d38a561924322862f07a511e62a1859c88bf0fc42cd41f78a9207da000c39f000200a2218c43107920eec4cf443192b20edc4ae442f8a4e1262181c6f707d61bea139c381060508fe38083ed112d03b613980ed047d108e1378955024207fa0e0c3f90b3906860d081c0883b062454b42c9892a2eea000c1150832000207cc45f01f210b20edc4af07ea0b240ed441387e21672019c527006500661e18018877313441dc4117876e045a1f1c57b08650e9628b83a48693140c1a4436394260d8a1eac5e909410f4e27f8748825b0fcc09640af8aee02ba100c05704010676248819c8773151435343858a2618e21b9c4b508f50c0e28184e4808312d4020409196720242175c3ed10e9010e0218bba85c313ec15c839705c10a1637283f30fe90a0e142828305d50abe1f482ae8337066c46b40f586061f2205fc0bf01e90b3e2898782858b0b3c1fc82c485f715d413e877883ef0bec0fb83f907da26421b5c36b0df20fd437b436b87ee0fe443941f78a8e0bec0fb850086cf1b741fc87b486af23541fc870a869b23c42458788867b1f541db87c884e3144428988e082d7248c23c827102d50cde11388b481ff03fc56f408389da020a185c623132a0fac4e242038616080c39f41f389c607ca191c81707e220c2190c99311060fd443b42ad855a0fcc1fc88d2862b245c3d983f30da50c2e1fb83f50e690bf61df8926855b1c1c1f8870884b30ab41fb825885ef045409a41f5844e07d2094c52702510b8e171873707d61d1a171c3f907da269a16fc8dd12750b3e3a283eb0e690b161f689a48577141c25b8c7883b7076c26d838a807b0f842ad4039807200f409d42af87ea269a156c7af07f21b5212cc3f50da507be0f783c50f8107c63e281f084ab1b9c257871c84a732a432985f10c920d4413886750a66179a10fc3bf078e26ea101c3f9132901e6007807883ef0fac39d4085810a104a0f2c21103c907c63dd83b70f7d07960f1896903c907be3d483b10f4d077e28683e707fe219a0cdc3f5110d05de4e783bf10fd059e1df83cd13bd01661f38058825301540944159816226b2094c8cf004a04a432485d3130a21b4113823303121eb2097c2770b420ffc08582590cd504ae0b38bea800f04ac003812e82ab0f1c34140338066263209cc0eb11c9032e07584030bc100ce02a8033004a244c467898f04ee04a43248351019624f2019c05509fa0094489815902aa263c13b81290c8a21b42cc8a1d024a0424067880b027201d44be80330d62258a0aac15511a105660128989119a21a413b859915fa2872065c0cb0e51055641f80530f01052667183d5087d04a629586670a262342083c4c5098e0272073c0e71172039c3b288fc8203131467c8357190d039e2f6826f07c6234205bc323190d01661db81f6804b233c012872900b22604436897700cf056c1dc810680b3039c02c8067004a1ca446783d1092e04044494067804a019c05b8728820325dc136827d1226250c2ef8351127a032e085897c811f0b1c0678b0280cf019c012898d0e5221b404780bb877e)) (q (ReplayFast.packedGroup 6 0xd44293830909320b440248c21002212c421d802b0a0e15ec03d8081007608c41ea8409037e032405e8904810301ec2b685130a5619242e9804901022bec40e88b10de502063e088b10dbd01ee289804900f605dc168803b00920dac2b685130a56192430482c70722221203dc0490ada14ac32481770c1221b443d87e703b6221202dc249034d0126070805b119615b4289852b0c92016c02484b90a4e039416e845701c20f3407b405b80f6235c03d856d0a5e192402484b90056149c07280e100b613f432b85f90076247202dc56d0a5e19242a483510972149c07282dd08ae016c0df82d5010226dc087891d045e26841f289a6810312e42838c1e80f715b4297864906a2012425c852701ca0b7422b808100f6038407f88ed037e1c3446781c906f222d411480bb0d4103de1a880f681ff15b429786510c52191c5fc864906a2012425c802b0a4e039416e845701c2141c07b8c1f01fe25dc4c781c9117e244a07fc403083d03de0df830903921264499810f041227ea040c84701c22cf443d8527009202042b685130a56193c300864906a212e4436843b05a20c24214836903220b1c01d849908ae0c4442981bf05d2043c4c188ac8103038444f407b80f61eb41e4878900921ddc03d84b901c200ac040821b0ada144c29586510c5219242e9867b0f6e0dc428386df0f5a127416d82d1024e322c0cb8a46810315b4289852b0eee012403d84b903c606fc32485d30cf602043db40bb82420972040c6510c5219241a886df0f5a0b6c053812104561e6a03dc0e10fa90126070807b0ada02041e488cf079201244e584fd0a26167429582550c92202c22884308103038407b807b0ada2cf447685130a5619242e98afb0236096a03dc0ff0fee15b407081450b16144c29486490ba603fc07b8081017601ec1b881f70cae20543798af90cf60da41bc8127140d05162b685130a5212a432886290c92174c07b80810176038401585070a4e051463782d1061212642e58421032e133207fc56d010203dc0f780e10ac603fa0f7c51315222bea040c0e1010106ce29586490ba62bec58082ad09ba166a07fc52f189607ba05dc0f701c215b407f80bb048e06cc12d85671195096e12d83c9139601242ce87ec84b71bbc3fa881107f216742a0882683670dc429786490ba607bc32b882f101620542fd8369145102ee07080bb01ee0c2421480ff0365091e59e808081ff03841b880f70ada0eac29786490ca2174c31480ff028a07bc0fb8657101620541b483ab0a4e17ec1248a1683ef038441741ef830a2bec15684d6828b0eac07085270612126408d856315f6202c40a841f0412208c200883a8237158c57d882e81ff0eac040c4fd0ada14bc32480ff159a17cc2c582d1058e227c38087e710f60da404040ff8a8a227c38087e708a221ea07bc0e1062a15b41b8855301ee1f543d6878907921274514859c81ef15b4070855306e20c540158527075614bc16786510c521f543d687b7083e127434685fb0e620fec3f08a2b0f360bec24c40e1805615ec480856d19ea038451a83e101ee061457d823901a21c3207bc04b10d903863bb86df01a233d43c486a90eed03363d687890eee1b7c1e783848193170c3548229116902f608782df045502ee21884af0a8d02de1e780ba80ef042c44b402b8a4e0b4401582d7065e149c2b682d1061207bc01580b7115e14a43238bf90c9218241a88429048a0b5c16384b1087601dc14480e10aae096c1ba40b78852132c24c407783920f52015c02b137a10bc01582d103de00ec29382450a9e0eac14480bf01fd01160e38717133a131418e402b885e0b440f7803b0a6a149c14481d3058e0c2421d856d0a0e22bc03b8011184208c408d83bd008a11dc23782450a7a03840fb82b706560cb465e836f174629145ba8b9f161e2e9c56b802b028a0c940fd828e80ef0b4416a8673087607bc0c881c700ee12340e18527073a315412380b880ef10bc457856d0a52191c5fc852703de071c21d819105a20b542468247073200a40e1842f115e00ec14484b1061215b42148499019a13cc06480b7097a0b8c0d3855700ee02f2066c39905aa141c235853d063a03dc04c80cc885f0b440f7842f00770dcc01d872a885f10bc17ac2f50995162e4e580490bf5159624c847f896210ec23f42e3807a15920f7c42f061208742148527048a0b44163856d05c624940d381ef0a5e1924304858b0b221f02171c309085e10a42938245043a15b421d83011306069c2a987e105c61a320bfc22d02fd164e3dc86b10fa1164604f885d0ee5162e36c809f0da9159e0c2841687230e4404f89050e8e188444b447189fa11c42b389970d62271a238c09f134e25f40ed8828885f10bc18443e18fce1bcc33e87f68457325c12e822b108d0f1e0e38040860311c4606853c805f2dd45cf8b61060200ba177c6530be219241a8878b0f3a0bbc3d1417f861210a40bf40458a4a011212dc50d07c200f425e8ccd037e162c087825b078e1b322c5c7930f1e1e5c1e2809e878f042c3c24251878e09422b4c4ab095a1fba162c50d0a7e0b1422d859a8a7314e42b445878a1a14fc333859b0c9215a435584ab0eb515b624083088ad31d7c25787b48aaf155c5b045658dc21e8c3c586c10f39153e07883bb01cd11b60e383d4886711b43ef43bd8962) (ReplayFast.packedGroup 6 0x19242e98041024a191c309853f08be211459e80bb911a0ecc44a40658002016c04286670c92174c020853f017601943f140bb8002016c04286670c92174c020850d0a7e117c1b082150fc9021604280bb0179021607b86670c92174c07380851025039e33386490ba6143429f80e7095e117c1b0889d152e23aa073c82b07e2039a05ac0d50e41016e0788001017a149c12480b500b503c607880010a4e03e4426824909362d9a07cc0f1000203de45488f30ace20da078c52701e2092405ac1490c7626b41d580b481e303c40008527058a061c124839316cd03c62938a11049218ec4d680b584da173c1fd80b50de1039e22d868c818713841b54011824a00443ba40bd8ece1f6c0f5877a81771f4c3da83f10b0d027e34681631599021643c8afb11a9016e29c86670c92174c29f805b010a113c3b884730d95021636487530cfa1d5203cc1ad0369016e33386490ba61a341ab86ff0cfa2ac2022c249054d01062568569095610743f1402b99be0db4015403b830a2d6a017c4bd118500ae22a807919ed004646c8770800300ac01780110ada141c258848d05a210ec16382d505ba000401d8041008a307c23f846d041e0eac297864f0c02235c47688cf11ea0bb447140458ada004400088d711da23e446788cb07e20da4563840111c501062b188d711da232c45a83f112e500f61f8868c80770b4424680e700790006258850718f212c40158507081e149c017805b002215b4000804500760102022c02b005e12c4283840f0002004442387f7116a23e446788c1079e094a01dc1bf0efe1df43b48a230f1500be00888db0336211a008c0110056011425c8c510a4e006c184802f010a15942be40118ada144c293802b008a006c04f852b0612004401d855b0931027e0158045087612e416883d5005e00442b681f10eee006c04f4085805601142b685130a56006c25c80110a0e307c01d40458ada144c2958645002213f42a98084807b0b7416a820f00520e6417b403b8c920d4405d402f808a12e4283802b18f200ec00885130ada149c00d840f0a56191c5fc828908760b4418484b903a61114122842905de0bcc01e84bd093e3034195802e810b1f3c35887b6808b141c2588c790a0e12c4207803b002215b40428777044e144c29586470bba2fe432483510c8a13f42a9859305e601141d28794810b15b401585070962103c00880010a2614ac32284fd0aa6164c157868c807700ec25c8507005631e42b685130a520044168843b00360f5420781bf010a089c1448527048a0bbc17982f101fa2c9a05dc7e1008a1e6a042c76d034a1daa01dc52709620c24168808500761262042c4b10056141c207856d0186000428985290ca617c432385dd0c920d442e9864509fa02ec05e8085152d000616882dd05aa123407380010732083a073c43b02fd02ee05d88970d6221ea061c2d1058e15b428985290c9218243228470817b089c48180f912750216022895303aa20ea022c6770c2e043a008c5270056021402d8309093210ec21480110a2615b418089830a5619242e983510c362bec022854701790116184852705a2126421d830113060dc416e82d5091a12c4283801b133601141ea857d0386083c01481bf038a163c1cc80c30222027409a84fb08d60d8c08485bb0626143c64b8595125d02f6417881510522c1c0ef883a80b712c4283840f00b5021605e802b0a4e03c45f98527005602f407884b908760b441ea81c500360c2421480f7048a0dc424c847f0602069c14482210aae0214073810505fe06c420d40f78ada00ac05e84b908760b441ea801b0022027e28985290c9218241a881bf058e03dc115810f0cc60424136809f0c4a15d4067813303b20aaa04fc9f5013e275207bc92f013e248a078c4b90a0e103c08d40bd8a4e02f416882c7002215b45f985130a5207bc3248609103a027c41440bd8962141c20780f68023144c015856d0a4e12c418480bd0022126402d852b01e2006c62882f50af903c6293802b00b60c2424c84290176132c59e80fe80b70c24168849905ba0b5421d8429091a12c401d805b043a07f411083c700d2304c01440118a4e02f4289856d0242221429586490c12168c09083210a4e091416882c7061210a4015850707161b141bd84db024e006c24c8c21002208c409e828901e2155a093c121064215b405d85fa8243149c015811b848a10ec184842905a212c428380f7003631e424c8c21002208c40d3804103fa0634110813b05c212fc2378c8681ef0c24214821d00b502f62588507081e2cf42b68513005612c4283840f017a2214628852b0aea03dc07fc89f0ca218a432786010c9217cc18485270932118416882c70ada21ec456886d07e20da420f831103be0c9c200831681ef15b428984b118a214ac3238bf90aea141c207889f0176006c456885301cb22fc44740e184ee168205ec3890962141c207832105a20b1c289856d113e14ac1e186490c121b1444740bb8fce12bc43d408181ae339c340852880f7035c2d2404981a60322015c02b009201ec467870d0532236a03dc02b108d00ee17285cb084100ae28982d100920b1c015856d0a0e14ac32486510ba60d44304862901761ccc040803b00f62fcc06489050b2e02f436288b10e8502f64cb896f0e8227544a389cc817715b4289852b0c92))) (q (q (ReplayFast.packedGroup 6 0x19f4478402d911e30c4423402b83d60fda011c819043e07ac0bb401d8a12195200ac44109a9004e671830c8023008c016400f81620802002c011001e014c13e8013000a086c140801d0991004e0008011002a004c00781e100a6001413e8281008a1322002c011001e014c0158575000a0a0467984b50116054c1d64005802215d400080150026003c029827d00560a7413f8281023e149c24a81ad003a2d9c5be8b33075a0d045df81fb03a6155425a805b06b208141ae84a3176e118c0ec80ad0982292431b80310009016e1a08bbf03f615545de80a9028230341a78463176e1b1c26080ad0cf100ae0008011002a004c007802b00a5011603481370276030422a402b83c215d425a858f074e00ac1ac8c2f093d00ae25a85750d7e28c2007c0450002004400a80130a4e130c029800f049200aa029c0110a4e15d463240458002004400a80130a4e011413e800f04920ac4015c00108b6149c24a8053143613bc3c3859a801f09f400e828119ee003c378840704920564015400f816632fc66f800f08a901162ba80450ad615bc2cf8c6f09ce10345988cf7044631e2029c49500f100562ba852700be01f429184c3087a05d42b58207094215440bd4013802a0044000801300b60c5429d805300ca150c3cd4065859e166a02dc011002a004c032805b03120ee4270807f0abe0d2a03fc011002a004c032805b0312105a02dc05b00220054009806516820184566862b0b35019600080530e96139403282710b3501960008053057219c43348493157e2782009c01500220004009853b00a603dc12c82cf09b1004e000801300b6019467a852b0c9206242e985ff0ce2058a037c5f9109d0196009806100b6005400080f701862d0426c4061895621ea02dc01500a60042009c00100220054452805304e214ac32480f70ba613f410180e70bf2004a029c575009f09f40e480dd068900f60f587628033061c04240158032000400a845b007a013c0f583eb0eae11e43aa403d8002116c00a803d0ed61da43b886cb0a86070201ec011007a148c00a8527003215d43f38187112e0464429870102160924586403d8002116c00a8019007a014c0f587570ec21d6c364854307f20d22029c03d009f000422d8163003100f6000845b002a00f43c3876b0ee21b2c2a189aa807b149c000849500321f9c0c3824916cd008611382290ef90066000801904e21f5c452845b036620ca00cc00108b6005400c879906ce150c2cd85110f8d00660008011114a00542938575056200042938495000220cc4d988f10e9e061403081ef14860eac18240158022149c3e540138e26248449483b10101004600080110032008400a80650a7e00f4245801300de04cc02984ef009d004e010803d0916000400880650a7e005400c852700260c540998053009f050c3e4403d800200440108065002a013c037803c809f149c00080110042004c00a803d93ee24dc1a6827708d203d2009c3730026017c21e8120802b008400c80110002149c07b803d00ca14fc00a848b069a1f0436f853b03e900f625a848113a6023427384e900be013c08084a5181a0c7423e802703550056008802101ee00640008203002a016c29d850d01ee074c243893701ce0d344e8874f0452174413b80d717f217742e28c4d04ae08f40d088fa802b004401080150902000429380a70432086c02f843d0b7203fc15e8082804300f4010801900fe058c3f0407f895626da01ec02100022802010c07f0032000404f8133004200f407887b68043006403f809f0042014e49980530fa9027e00089b3013e0fc403f80210cce191c00080e10d19027e010800113ed01fe04f801100df12d4053872b0b1e015c037807f06da25e427b82bf022a32d2010c01101ee000400c8021020a04cc28680bd01ca02d40aa8790816b199c32481890169041600c800106160412010c09f0042004205ec6670c8a192429f80bd09fa058c35887bc8043338c4e984ed09d2008205ec3f50221027e00c8001017a043c093809f026712ac078853a824f1d2c34682b9079a1434338864b0e9d046e0e48373001e004c09084f7151632d2087c0bd0cce19242e9801900220004087811b013d04862dc89790639027e346809f0629046e29d841d0abd043e286853f00021d2c2cd80010572275c0d480f90d2d02f600880f70032000408780bd01a61532088c4ab1591043e0008203020b221c4e840f180a62472073c6710d3e1d3a05ec53b0179039648c80530f5d02f60b182590d19008625a858f014e1cac4bc820100fd006645680010a4e332443d8011096a039c05e80f1003214246288021020a082c072807f83921844134884906b601fa082c0a701cb199c3238bf9113e214c072884681cf004405e887b01ee1434073404f83b204dc0a8804e81ff12d40e4884304ca041c1e540f181e221ec566848281f309b425e88488033227c00c888481e303c407bc50913a503c61b5848310f5039e128888481c32fe415c867111e203844f740bd80022292042c3b909d6166a008c001091e0042032c6e31401016e10f8ab8808321f4419401180b6000427e8085008214e405e853f0cce1924008853f0eba1d6c20987548083000402d8085008209ac426806503d622b2032c3b906460d2c3f540418002016c0428065024a21ec28680850cce) (ReplayFast.packedGroup 6 0x20e42278045103e1ff2018c535005600c40b5870507ce226a02fc1350832158445e405580860034671805b0032149c292805f096609e402a8071026a054408a83d880ab142406c80db057e01540e7825f0386278a02fc52700b61494021800d0a1200642228303096603bc14f865b00be05442158135072a0f74164405f8966128c18384f508860b641eb834680af015c09a405b8086029400c40578ac20e82007c6670a5e14ac289800e8087149c01684450492010a024c1070091014e64b87fe809f14fc40f8068809312cc666849f039a145a01cc4b3046e32040e8849f03960d5408384ce805b006429384450af6195424d82491431004e02482190025009e01388ad111600b2013c8a30176211200cc005088a003401c819902de05cc0138019096a1c5c26f84a48093338c21f81f90dea079a022c62d15fa22aa018c0651145008e011839e805701844254019832a0012007c8ef076e239a006cb930032003c00680310056105c0c0804f0a2614ac0298648801b00ac289852b0c920d4402280310e0a105c0f58227001e003427f84e30092190c22384370b360fb403c8829029a27c2024c0490846020c497404992920e044a24045806200ac289800d0a5607ac20b86490312060c1a885130e321c545f5826f03fe07b42c440318056144c006852b0ca61924007801909fe01143808031047e28f444b40318be212cc22284ad10b61f9c0e480490062227a024c8970966268c2968884808b003401587010a2614ac324835110b6214c03b89548057211c0f5800f003200ac3868049042a060402787f30a820fb403d8044809f12cc0e4872b00e601b400a8057045e0244132828309920c64251404583d61fc43f985410089012600681eb0e1a0064259854911821fdc38d88e911ea2a3c32485d30c12017c46d89a311da057c02c88e28057211c67a870d00b603442e1400f801a00640158049009e01bc20b8181001e01fa037c00d005601240278513001a14ac32381eb0ca617c45fc86490ba6006420b841d0302003c03788010d3616145908a3902ba29ba007c1c9014e1cac00a805700e608bc048828d001d01be0f586f2809f22b4289852b0ca617c43238bf9088a013c42d8b211472084425e80a70c7e1c5c4b4404f8a2614ac324853f0fce08fc355404991f20034015884703d61c3446086670c92194c2e985f10fee034411a8239044a0604037402b8056012402785130a5619242e9867c809f0034289852b0ca617c43248351082e06242d98719052e0a54055812b0e290126015847b00921c3445a807d11f1012600688c0805700342f1852b0c920d44423802b10a6255403b87008063057c096829b045a0792015c1f310bd008e0e78090801b2e4c0158023001a142400c84bb183e22b447c841703121f82006c023010200342ba804f19ea0122006c02b0032021400689fb13aa098c3a8400d8976003420784ed09d200c2042c02b13aa22bc3a880d701910206442870119ea14b444b4023804607ac3fb8b69082d008e00c80230a1200ac2598c1f115901a641687f5104201a4413407f80c22abc20b4023888a01fc0f5802307ee207404086f280ff111401184970a5e221444b864906fe1824069838c80c307ac3fc402f824600bc0864031839232644bc814b06d900ae01586670c92174c01880610dfa107424283f315b101e603c83e707da1d3203cc9eb07e61d1a030c0310056199c3238bf90c92174c286853f09fe1a340308079082e089c20e844700fe190a041c381125501fe3e783810f9101e63808897113e04bc09185a101f2214a030c68d0cce192429f86ab0a1a13fc3f38829082e089c2238aef0c8500c601580310cce191c5fc86490c361434474870d11da048c1ff84bd188209b442488e3116e22d2018c031050a049437e40318cce192429f86ab0fed00ae00c802b0966103c07b85270492037c0698a0c805714fc333864909fe00c430280190af612cc628802b092d00c625686670c92014c3f34019888a006424580310f6d006603080190302105c00c81810abe0852030c87b006300640c080310956020c10a4031998e12ac018405b84520cda018c01903020bac0424019800200644d9805b0032000403c83f9006215044f7403189fa160c61a803080b7000400c807900c223c402d89e080fb192432985d306a217c42084079803200043a7406f99322ab4053405f81ae08e4225838e808b01e4022808f0bf5006603e801909c2022c43d4019811a022c03e848b000a027c289852b0c92194c2e985f1083a01bc00c872b014e02c4108860300fe0a5200cc48b0fc6017c00c406f800213f4030806e813f21042af8162811b022c03e80051176144c2458855146a1072045c08b095601f40b182ea811712ac03e848b00f20b2c34681630002116203ec7b7000201f4041c489025101f625580010106022c10a807d07f21b34074811b0d9e09bc36b80eb02f101f6255868d00f20b2c03e89cb0b3901f6000807c81170014041877f000a1b441fc84ab03d616743ac854302361e32041c00101060fe43654083895601e4165868d08b101fe136884880fb0094468407989fa0f4c26984d1161501a621b827280cb07ac418406180c2229202fc4ad09561f8a02dc3bf0709014e2e9844f07c101162d284d109ba170a018c74f114a)) (q (ReplayFast.packedGroup 6 0x20cc452824d0051002e019800b002200643f384170fed00660058033006a00440ca821d0076216c00c802c8077002c01981ea806b00f43bb4033801606540208cc9048a0d340148a9d077e03d2014c21d005200ec3eb400b843a10cc0ca800b005b09345ad4021804208d2013c335037232fa00bc5050ae21952004c2270a82140c00b854b0b1a17544e082b30bb6186411983df02d200d400440258a0e009a011c3e70cbe187c53f400b8146002c0508ae30fd1002e3ec80a110690006005898d000204a424083090302233c2898023187e19242e98a9710d9008e00580b713190006016898f004a002c4c6802300020aec4c088cf08760b4435b82c712fa01444b74023801621b44c68181004500b6005898d025221b4005898d0cce19242e9802d03022a5c467402d80162634016893f0cce1924304843b0a0e002c4c68001096e103c4c0886d0d6e11744b782c701aa0eba016c00b131a199c32486530be2191c2ee85d30f5a21b40d788ce8047105c467400b807e2604005893f02c2008a005c2e70015008e011898f007e2604019802d052d00fe28285770caa002e011800b130a258c255803309fe263c4bb83a912f900ce011898f119e09d449f87ad00162614436841d186a15e427f85050caa258c25586b112f9002e005886c805b17ac5fc855d12ed002e00589810046263c467802d006609d449f8579007d00ce1138023131e04e44bb402d919e008c4c7800b130225bc3038976801715dc016896f001625dc011898f119e089c075867f0bbe33ac216826d055224fa016c00b07a202fc05c400b92ee002c4c58023131e233c28c886d01d600b440587ad044e068c10b8afa805b16ac121400b89220c2400584b9032610e4248852115fe05b404d820d08ea1b0a005c521092210e4005819d056a00cc57f402390da009446782270f5a010c4058afb0ba2177401180491315008e011893f005a226448940438ae214143574023919e0094027880b00461204248898b0f5a068c02640238f5a11941d5804f101601144b788cf004a010c57d89810bb225dc1f7860f06fa008c1c5404f8a0a15c43578024809b2bec10981bc808b15c4012803f89623142016c8cf004a00b4248898b0f5a21b42b8851b034608a4012803f0ba21774022402d8f5a21b4114824f0a3e15c40128505119e00fc2e885dd12ee147467580eb04da09045a7819f034600b467e898a8093068c28d804585f2090201fca59007e25ba021c291119e21b428f802515f6061410980af0bae120424885c717d2262a01fc3c11336202a01cc0d102b619ba019c16d01361972014c029129d00c62bc82aa805f0edc46f402d884a11d2015c103012900a63eb82131065009e258840e80470b1c352401984261f9a008c01118b21d8a008c18703161dda006c00d088a0f3c094400d801e149c006824b00510036006800f0022009c00c84b3088a01d42ac8509061e008a008c00f088a004429381950496087424d8b67172206dc1948b3301fa0a4c57585a9174900a6293844509362e4c5dd4023867e00fc09d4019801a149c2228023005233241a683dd003100a601183dd0021009e03a84b303ba07a46658137038a071c64180c104420cec25f833e8047003c293844509360a1a00cc4a70b01003e5c9800e8023122c293844519920d3454e8762801f00640218509002212ec2078019001a010c2848011058601d46718ccb004e04dc06c80c5001e0b4c1cb802912620afc0e38717150a0774640835b181e0a8c0b8846b0809003e00680430032004403a8137018a332c06c80cf004e338c28482c3001e192425d87c3028e195418d8029038e2a140ee804d05420a8c0c08685080608ec42340158662103a008c02d001a0064021802719c6149c008801500460e0c1698b1a804f036c03840158086003400c8527088a12cc07780150276009c21e802b010e0594252835f070e00bc278897e805f149c45e402b802a010c2938b18804f003400c8015026a04ec02d80430a12003c324861b06a218bc2598527088a149401382c7010e00ac42888a701321582015c109088a10d422685330a6e17942874027801a006400a8135021201c402d8043001e191c3098bf90c92186c1a884b30a02015c1d083a30886025c1bd83ab0a6a0f2c0df802b004e113c0348c97005e1fea013c8af004d00ae1a88615089e014a00ac01901de010c0068ce30a4e111406c80db002a00ac1cc8033057e0ccc0188099012500c6259811d026e01ac0438514805700640778043001a338c06d80d9005212cc00a8063057e315402d80110056102c018815702620ddc19f40318966338c2b0813700d60b3401c84268057010c2938b1a802b00640778043001a338c06d80d90052033c28486550022016c4578527088a00541ca840b006201241cb802b012e0264267804480930bf450e8b3c808b12541a1402b80b600640218509001a195406780d901b6338c15f80ef0052005425980110a4e158409b806b00720ce418c809d03fa0a9200ac5270a4a003c3238649096622bc0be805d006212f434b8839089e013a008c00d19c6016c00c826d00aa011413d843d0092003c044806b002219240848015060e12f4145802b02ce18541138a41089e2092022c26d00b622bc021800d0a4e017c067800f0c92174c1a880310352) (q (ReplayFast.packedGroup 5 0xc003879b000a14ec00d855280071e243bb8003019e19ec61a80050f6e140c35887ce800f1e240038003019e1ddc00487d508921e82004c789000e1f5412787770006033c01085db0ca615fc3ef85790a860014277801301e62282002c003019e1ddc00387d50966001432a8c510a0a1f040dd85b70fbd001600180cf0eee001c3ea80050f4200243ef80170fc21e2433d85d117f22bb43e440098eee000c06780070faa0f342c087888007004c284800900061954002c5790fbe003c00887d6800700240018015000e00143ef800b0a3e0f6c089813480171f240048013002a00143ef80070faa15e407987770a061f8429f80230f9d001600487890eee00344d8800480131f2400387d5000600543d087cf07ce15043bb8789044e047c12785030d2214741c083fd003a002430285df001500760098015095231442a487a10f1200743ef85710fc209d45958b86803b1e8400387d502c20162008c0070f9e004c3ea80110f9100663bb800700661f5200ac777000e00d43ea40038f9e001c3ea879b00321b7c3e483fd002a000c2778789165626a200cc777000e00e43ea40158002001c3ea83b50f910036003833c80071e6c00387d50f12000c3ef87c9001a119c3d0400d802615e400e40038f12004c3bb800d0fae000c16b81810a16105a005c51d01d9001e00587e1000e00543d0400b8f9e15cc00080190fbe33d400587c107d20f1461f86490f92182435686870fae31dc3db400b800e00643ef8cf509fa00043e785730f920eec61f864518a212a435887b7097612dc00540198f9e00640a787c107d21f243bb89990f1100660038242802b00b43c44007800e1f7c00780250fad001e00383d100271f0401e8776800f1f2400386930eee00f43e0801301f6119406787e100521ddc3c482270f36008413b801e802710fc1f1835312720524298802b01b2293400a84f90026193400c4013887e0f8c1a9857b027e105400985cd05822e1200aca4d01b603640a48531087e0f8c1a985050af60e6c00a84531122131c00c802703ae098401840078eee1b7c3e783ed005e001c3c480cf006e00ec450403d807a0fa43e7403d8f12089c18f87c8807700f401d87d6807b12a4023403b8952003c07187de806f15043e740358dbe1e24019c0670f9100be06687de800f1e2436f87770f92089c33e80d10ba217642ee85b50c1e33ac35d826d0f820f4406383a309f21f3c1f680070212042c133879a805b1f2413a87cf0196089c3bb402987a210fc1f183530a0a103c00c811318d9009e0c78ad2803304dc01b80b3004d004628882d70a16045c0178365062630aa005c1950016) (ReplayFast.packedGroup 0 0x804b0f12000c00c86de8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18360 : (runProg 6 (evenMask 217) (s18360,get4 s18360 0) p18360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18360 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5244 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1163 71),(R (R Z5861 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2407,Z3656⟩,⟨⟨(R u71 Z318 71),(R (R Z5374 u90 90) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1589,(R Z7071 u80 80),Z1589,Z1589⟩,Z2666,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z5514,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u4 Z1827 4),Z7285,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨Z864,(R (R (R Z5690 u56 56) u100 100) u120 120),Z864,Z864⟩,⟨(R u57 Z2095 57),Z7614,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319,(R (R (R Z5090 u84 84) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5278 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6622,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2477 u64 64),Z3750⟩,⟨⟨(R u7 Z336 7),(R Z5401 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1641,Z7153,Z1641,Z1641⟩,(R (R u117 Z2767 117) u125 125),(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z653,Z5545,Z653,Z653⟩,⟨Z1925,(R Z7420 u80 80),Z1925,Z1925⟩,(R u121 Z3046 121),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨Z919,(R (R (R Z5722 u56 56) u107 107) u120 120),Z919,Z919⟩,⟨(R Z2187 u110 110),(R Z7737 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3384,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5316 u90 90) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1365 u28 28),(R Z6937 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 (R u117 Z2550 117) 121),Z3833⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1701 65),(R Z7195 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2851 u53 53),(R Z4614 u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z5597 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1977,(R Z7470 u80 80),Z1977,Z1977⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R Z1046 u53 53),(R Z5760 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2253,Z7774,Z2253,Z2253⟩,Z3498,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5352 u90 90) u100 100),Z267,Z267⟩,⟨Z1485,Z7049,Z1485,Z1485⟩,Z2613,Z3877⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5475 u91 91) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1760 u100 100),(R Z7249 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2946 57),(R Z4920 u84 84)⟩,⟨⟨(R u12 Z777 12),(R Z5658 u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u71 Z2023 71),(R Z7522 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3246,(R Z5068 u84 84)⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5804 u56 56) u107 107) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2319,Z7843,Z2319,Z2319⟩,Z3575,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5251 u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u71 Z1171 71),Z6103,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2437,Z3708⟩,⟨⟨(R u71 Z322 71),(R Z5381 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1601 u91 91),(R Z7075 u80 80),(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2680,(R Z4150 u84 84)⟩,⟨⟨Z599,(R (R Z5523 u100 100) u107 107),Z599,Z599⟩,⟨(R u4 Z1834 4),(R (R Z7297 u28 28) u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4959 u91 91)⟩,⟨⟨Z879,(R Z5697 u100 100),Z879,Z879⟩,⟨Z2136,(R Z7649 u28 28),Z2136,Z2136⟩,Z3333,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),Z6675,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2488,Z3762⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z5407 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1655 u80 80) u94 94),Z7160,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2772,(R (R (R Z4358 u56 56) u91 91) u120 120)⟩,⟨⟨Z667,(R Z5553 u107 107),Z667,Z667⟩,⟨Z1950,(R (R Z7445 u28 28) u80 80),Z1950,Z1950⟩,(R Z3092 u64 64),(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨(R Z940 u3 3),(R Z5730 u109 109),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2212,(R Z7741 u28 28),Z2212,Z2212⟩,Z3425,(R (R (R Z5129 u84 84) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R (R Z5325 u90 90) u91 91),(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6999 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2576,Z3859⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1723,(R Z7200 u80 80),Z1723,Z1723⟩,(R u117 Z2865 117),(R Z4904 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1992 7),(R Z7481 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3191 62),(R Z5034 u109 109)⟩,⟨⟨(R u117 Z1058 117),(R Z5766 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2259,Z7801,Z2259,Z2259⟩,Z3519,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩⟩,⟨⟨⟨Z287,(R (R Z5357 u90 90) u100 100),Z287,Z287⟩,⟨(R (R Z1497 u94 94) u125 125),Z7055,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2632,Z3881⟩,⟨⟨(R u12 Z500 12),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1765,(R Z7254 u28 28),Z1765,Z1765⟩,(R u121 Z2951 121),Z4926⟩,⟨⟨(R u1 Z821 1),(R Z5665 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2041,Z7557,Z2041,Z2041⟩,(R Z3258 u125 125),(R (R (R Z5073 u84 84) u90 90) u91 91)⟩,⟨⟨(R Z1128 u94 94),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u62 Z2354 62),Z3613,(R Z5206 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5261,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,Z6142,Z1182,Z1182⟩,(R Z2451 u109 109),Z3715⟩,⟨⟨(R u71 Z327 71),(R (R Z5388 u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1606,Z7090,Z1606,Z1606⟩,Z2694,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨Z626,(R Z5527 u100 100),Z626,Z626⟩,⟨Z1839,(R Z7359 u28 28),Z1839,Z1839⟩,(R u57 Z3021 57),Z4966⟩,⟨⟨Z909,(R Z5709 u109 109),Z909,Z909⟩,⟨Z2162,(R Z7695 u28 28),Z2162,Z2162⟩,Z3351,(R Z5104 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5297,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6886 u80 80),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R (R Z2504 u80 80) u110 110),Z3778⟩,⟨⟨(R u71 Z363 71),(R (R Z5419 u91 91) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1672 1),Z7167,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u117 Z2803 117) 126),(R Z4486 u100 100)⟩,⟨⟨Z683,(R Z5565 u109 109),Z683,Z683⟩,⟨Z1962,(R (R Z7450 u28 28) u80 80),Z1962,Z1962⟩,Z3106,(R Z5004 u109 109)⟩,⟨⟨(R u4 Z973 4),Z5736,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2245,(R Z7751 u28 28),Z2245,Z2245⟩,Z3451,(R (R Z5140 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5332 u90 90) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1459,Z7037,Z1459,Z1459⟩,Z2586,Z3863⟩,⟨⟨(R u12 Z452 12),(R (R Z5453 u91 91) u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1734,Z7213,Z1734,Z1734⟩,(R u57 Z2938 57),(R Z4908 u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z5650 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2010 71),Z7490,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3204 126),(R (R Z5055 u56 56) u120 120)⟩,⟨⟨Z1070,(R (R Z5776 u56 56) u120 120),Z1070,Z1070⟩,⟨Z2280,Z7813,Z2280,Z2280⟩,Z3563,(R (R Z5171 u84 84) u109 109)⟩⟩,⟨⟨⟨Z291,(R (R Z5362 u90 90) u100 100),Z291,Z291⟩,⟨Z1557,Z7059,Z1557,Z1557⟩,Z2645,(R Z3927 u100 100)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1790 u3 3),Z7268,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u121 Z2956 121),Z4931⟩,⟨⟨(R u65 Z845 65),(R Z5670 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7584,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u126 Z3291 126),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2362 62),Z3619,(R Z5212 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5268 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1210,(R Z6562 u28 28),Z1210,Z1210⟩,Z2459,Z3733⟩,⟨⟨(R u71 Z331 71),(R (R Z5395 u90 90) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7132 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4218 u107 107)⟩,⟨⟨(R Z649 u109 109),Z5532,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u117 Z1900 117),(R Z7407 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3031 57),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5715,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2177,Z7723,Z2177,Z2177⟩,Z3375,(R Z5109 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5310 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6913,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨Z387,(R (R Z5431 u91 91) u100 100),Z387,Z387⟩,⟨(R u65 Z1694 65),(R Z7189 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2816 126),(R (R (R Z4503 u56 56) u100 100) u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5584 u56 56) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1971 u110 110),(R Z7463 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3118,Z5010⟩,⟨⟨(R u4 Z986 4),(R Z5754 u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u12 Z2249 12),(R Z7763 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3469,(R Z5147 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5344 u90 90) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1470 u30 30),Z7045,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2607,Z3873⟩,⟨⟨Z473,(R (R Z5464 u91 91) u107 107),Z473,Z473⟩,⟨Z1756,Z7224,Z1756,Z1756⟩,(R u57 Z2942 57),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R u12 Z770 12),(R (R Z5654 u100 100) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u71 Z2018 71),Z7499,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3232 u64 64),(R Z5060 u84 84)⟩,⟨⟨Z1105,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1105,Z1105⟩,⟨(R (R Z2294 u76 76) u100 100),Z7825,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3569,(R Z5181 u84 84)⟩⟩,⟨⟨⟨Z296,(R Z5367 u90 90),Z296,Z296⟩,⟨Z1581,Z7065,Z1581,Z1581⟩,Z2660,Z4068⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5507 u56 56) u91 91) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1817 u107 107),Z7274,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2963 121),(R Z4942 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5678 u100 100) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7592 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u126 Z3303 126),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2368 62),Z3644,(R Z5221 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5247 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),(R (R Z5866 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2413,Z3663⟩,⟨⟨(R u71 Z319 71),(R Z5375 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1594,(R (R Z7072 u28 28) u80 80),Z1594,Z1594⟩,Z2668,(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z5518 u56 56) u120 120),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u4 Z1828 4),Z7287,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4952 u91 91)⟩,⟨⟨Z873,(R Z5691 u100 100),Z873,Z873⟩,⟨(R u121 Z2117 121),Z7623,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323,(R (R (R Z5093 u84 84) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6634,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2479 u64 64),Z3756⟩,⟨⟨(R u7 Z337 7),(R Z5402 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1650,Z7154,Z1650,Z1650⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4284 u90 90) u109 109)⟩,⟨⟨Z654,(R (R Z5548 u56 56) u120 120),Z654,Z654⟩,⟨Z1933,(R Z7421 u80 80),Z1933,Z1933⟩,(R u121 Z3055 121),(R (R Z4994 u100 100) u109 109)⟩,⟨⟨Z926,(R Z5725 u109 109),Z926,Z926⟩,⟨(R Z2188 u110 110),(R Z7738 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3385,(R Z5126 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6957,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3835⟩,⟨⟨(R u65 Z421 65),(R Z5441 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),(R Z7197 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2862 117),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),Z5616,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1984 7),(R Z7471 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨(R Z1049 u53 53),(R Z5761 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2254,Z7792,Z2254,Z2254⟩,Z3501,(R Z5156 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5353 u90 90) u100 100),Z268,Z268⟩,⟨Z1487,Z7050,Z1487,Z1487⟩,Z2620,Z3878⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1761 u100 100),(R Z7250 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2947 57),(R Z4921 u90 90)⟩,⟨⟨Z782,(R (R (R Z5660 u56 56) u100 100) u120 120),Z782,Z782⟩,⟨Z2024,(R Z7526 u28 28),Z2024,Z2024⟩,Z3255,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z1124 u94 94),(R Z5809 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2320,Z7844,Z2320,Z2320⟩,Z3579,(R Z5197 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1172 71),Z6107,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2448 u107 107) u109 109),Z3710⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1602 u91 91),(R Z7077 u80 80),(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2681,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z609,(R (R Z5524 u100 100) u109 109),Z609,Z609⟩,⟨(R u4 Z1836 4),(R Z7298 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3018,(R Z4960 u91 91)⟩,⟨⟨Z882,(R (R (R Z5699 u56 56) u100 100) u120 120),Z882,Z882⟩,⟨Z2157,Z7665,Z2157,Z2157⟩,Z3337,(R (R Z5101 u84 84) u91 91)⟩⟩,⟨⟨⟨Z35,Z5292,Z35,Z35⟩,⟨(R u57 Z1248 57),Z6683,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2497,Z3763⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z7161,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u62 Z2789 62),(R Z4388 u107 107)⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1951,(R (R Z7446 u28 28) u80 80),Z1951,Z1951⟩,(R (R Z3093 u28 28) u64 64),(R Z5000 u100 100)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5731 u109 109),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2242,(R Z7743 u28 28),Z2242,Z2242⟩,Z3433,(R (R Z5131 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R (R Z5326 u90 90) u91 91),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z7027,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,Z2579,Z3860⟩,⟨⟨(R u65 Z431 65),(R (R Z5447 u91 91) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1724,(R Z7201 u80 80),Z1724,Z1724⟩,(R u117 Z2866 117),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u71 Z742 71),(R (R Z5635 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1995 7),(R Z7483 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z5036⟩,⟨⟨(R u117 Z1062 117),(R Z5767 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u12 Z2260 12),Z7806,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3525,(R (R Z5163 u84 84) u107 107)⟩⟩,⟨⟨⟨Z288,(R (R Z5358 u90 90) u100 100),Z288,Z288⟩,⟨(R (R Z1498 u94 94) u125 125),Z7056,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2640,Z3882⟩,⟨⟨(R u12 Z503 12),(R Z5488 u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1771,(R Z7255 u28 28),Z1771,Z1771⟩,(R u121 Z2952 121),Z4927⟩,⟨⟨(R u1 Z823 1),(R Z5666 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2045,Z7559,Z2045,Z2045⟩,(R Z3259 u125 125),(R (R Z5074 u84 84) u90 90)⟩,⟨⟨Z1129,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1129,Z1129⟩,(R u62 Z2356 62),Z3614,(R Z5207 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5262,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,Z6202,Z1193,Z1193⟩,(R Z2452 u107 107),Z3716⟩,⟨⟨(R u71 Z328 71),(R (R Z5389 u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1614,Z7102,Z1614,Z1614⟩,(R (R Z2713 u100 100) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z628,(R (R (R Z5529 u56 56) u100 100) u120 120),Z628,Z628⟩,⟨Z1871,Z7375,Z1871,Z1871⟩,(R u57 Z3022 57),Z4973⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5710,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2164,Z7713,Z2164,Z2164⟩,Z3357,(R Z5105 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5300 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6891 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2506 u80 80) u110 110),Z3780⟩,⟨⟨(R u71 Z364 71),(R Z5424 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1678 1),Z7168,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u126 (R u117 Z2806 117) 126),(R Z4490 u100 100)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5569 u56 56) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1963,(R (R Z7451 u28 28) u80 80),Z1963,Z1963⟩,Z3114,Z5005⟩,⟨⟨(R u4 Z976 4),(R (R Z5740 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u12 Z2246 12),(R Z7752 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3454,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1461,(R Z7038 u80 80),Z1461,Z1461⟩,Z2598,Z3864⟩,⟨⟨(R u12 Z453 12),(R Z5457 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1743,Z7216,Z1743,Z1743⟩,(R u57 Z2939 57),(R Z4910 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5651 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2012 71),(R Z7491 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z1076,(R (R Z5786 u56 56) u120 120),Z1076,Z1076⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7815,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3564,(R Z5172 u84 84)⟩⟩,⟨⟨⟨Z292,(R Z5363 u90 90),Z292,Z292⟩,⟨Z1559,Z7061,Z1559,Z1559⟩,Z2646,(R Z4052 u84 84)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5498 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1791 u3 3),Z7269,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u121 Z2957 121),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R (R Z5673 u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7586,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u126 Z3293 126),(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2364 62),Z3620,(R (R Z5214 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5269 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1222,(R Z6563 u28 28),Z1222,Z1222⟩,Z2463,Z3735⟩,⟨⟨(R u71 Z332 71),(R (R Z5396 u90 90) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7147,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R Z650 u109 109),(R Z5534 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u117 Z1903 117),(R (R Z7413 u28 28) u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3033 57),Z4990⟩,⟨⟨(R Z915 u90 90),Z5716,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2183 u110 110),Z7727,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3376,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5311 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R Z6922 u28 28),Z1358,Z1358⟩,(R u121 (R u117 Z2538 117) 121),Z3824⟩,⟨⟨(R u1 Z392 1),(R Z5432 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R (R Z7192 u28 28) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2818 126),(R (R Z4592 u107 107) u109 109)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5585 u56 56) u120 120),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1974 u110 110),(R Z7464 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3119,(R Z5013 u109 109)⟩,⟨⟨(R u4 Z989 4),(R Z5755 u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2250,(R Z7764 u28 28),Z2250,Z2250⟩,Z3470,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1471 u30 30),Z7046,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2608,Z3874⟩,⟨⟨Z484,(R (R (R Z5470 u56 56) u91 91) u120 120),Z484,Z484⟩,⟨Z1757,Z7225,Z1757,Z1757⟩,(R u57 Z2943 57),(R Z4914 u84 84)⟩,⟨⟨(R u12 Z771 12),(R (R Z5655 u100 100) u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u71 Z2019 71),(R Z7512 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3233 u64 64),(R Z5062 u84 84)⟩,⟨⟨Z1106,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1106,Z1106⟩,⟨Z2310,Z7827,Z2310,Z2310⟩,Z3570,(R Z5182 u84 84)⟩⟩,⟨⟨⟨Z297,(R (R (R Z5370 u56 56) u90 90) u120 120),Z297,Z297⟩,⟨Z1582,Z7066,Z1582,Z1582⟩,Z2661,(R Z4076 u100 100)⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z5508 u91 91),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1821,Z7275,Z1821,Z1821⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4944 u90 90) u109 109)⟩,⟨⟨(R u65 Z854 65),(R (R Z5681 u100 100) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,(R Z7594 u28 28),Z2083,Z2083⟩,(R u126 Z3306 126),(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5851 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2401,Z3645,(R Z5227 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5248 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1167 71),(R (R Z5872 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2425,Z3672⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1595,(R Z7073 u80 80),Z1595,Z1595⟩,Z2670,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z5519,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u4 Z1831 4),Z7288,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4953 u91 91)⟩,⟨⟨Z875,(R (R (R Z5695 u56 56) u100 100) u120 120),Z875,Z875⟩,⟨(R u121 Z2119 121),Z7625,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326,(R (R (R Z5094 u84 84) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5284 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z6666,Z1235,Z1235⟩,(R Z2480 u64 64),Z3759⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z7155,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z657,Z5550,Z657,Z657⟩,⟨Z1940,(R Z7442 u80 80),Z1940,Z1940⟩,(R (R Z3069 u91 91) u107 107),(R Z4995 u100 100)⟩,⟨⟨Z932,(R Z5726 u109 109),Z932,Z932⟩,⟨Z2196,(R Z7739 u28 28),Z2196,Z2196⟩,Z3388,(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5320 u90 90) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6992 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2560,Z3854⟩,⟨⟨(R u65 Z424 65),(R (R Z5443 u91 91) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),(R Z7198 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u117 Z2863 117),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1987 7),(R Z7472 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z3181 62),(R Z5030 u109 109)⟩,⟨⟨(R u117 Z1053 117),(R Z5762 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2256,Z7798,Z2256,Z2256⟩,Z3505,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5354 u90 90) u100 100) u107 107),Z269,Z269⟩,⟨(R (R Z1495 u94 94) u125 125),Z7051,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2623,Z3879⟩,⟨⟨(R u12 Z496 12),(R (R Z5479 u91 91) u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1762 u100 100),(R Z7252 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2948 57),(R Z4922 u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z5661 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,(R Z7528 u28 28),Z2030,Z2030⟩,Z3256,(R Z5071 u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z5810 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2321,Z7849,Z2321,Z2321⟩,Z3589,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5256 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1174 71),(R Z6130 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2449 u107 107) u109 109),Z3712⟩,⟨⟨(R u71 Z325 71),(R (R Z5383 u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1604 u91 91),(R Z7078 u80 80),(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2682,(R Z4162 u84 84)⟩,⟨⟨Z620,(R Z5525 u100 100),Z620,Z620⟩,⟨(R u4 Z1837 4),(R Z7310 u28 28),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3019 57),(R (R (R Z4963 u56 56) u91 91) u120 120)⟩,⟨⟨Z887,(R (R (R Z5705 u56 56) u100 100) u120 120),Z887,Z887⟩,⟨Z2159,(R Z7690 u28 28),Z2159,Z2159⟩,Z3339,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5293,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1279 121),Z6702,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2502 u80 80) u110 110),Z3775⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z7164,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u62 Z2790 62),(R Z4422 u100 100)⟩,⟨⟨(R Z676 u30 30),(R Z5560 u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1954,(R (R Z7448 u28 28) u80 80),Z1954,Z1954⟩,(R (R Z3094 u28 28) u64 64),Z5002⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5732,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2243,(R Z7749 u28 28),Z2243,Z2243⟩,Z3443,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z5327 u90 90),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7031,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2581,Z3861⟩,⟨⟨Z436,(R (R Z5448 u91 91) u100 100),Z436,Z436⟩,⟨Z1726,Z7202,Z1726,Z1726⟩,Z2868,(R (R Z4906 u84 84) u91 91)⟩,⟨⟨(R u71 Z745 71),Z5637,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1997 7),(R Z7484 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3200 126),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5771 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u12 Z2261 12),Z7808,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3545,(R (R Z5165 u84 84) u109 109)⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z289,Z289⟩,⟨Z1553,Z7057,Z1553,Z1553⟩,Z2642,Z3883⟩,⟨⟨Z512,(R (R (R Z5491 u56 56) u91 91) u120 120),Z512,Z512⟩,⟨Z1773,Z7265,Z1773,Z1773⟩,(R u121 Z2953 121),(R Z4929 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z5667 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2058,Z7561,Z2058,Z2058⟩,(R Z3260 u125 125),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u7 Z1132 7),(R Z5821 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2358 62),Z3615,(R (R Z5210 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5265 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1203,Z6286,Z1203,Z1203⟩,(R (R Z2453 u107 107) u109 109),Z3719⟩,⟨⟨(R u71 Z329 71),(R (R Z5390 u90 90) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7123,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2714 u84 84) u120 120),(R Z4182 u84 84)⟩,⟨⟨Z631,(R Z5530 u100 100),Z631,Z631⟩,⟨Z1873,Z7393,Z1873,Z1873⟩,(R u57 Z3029 57),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5711,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2166,Z7714,Z2166,Z2166⟩,Z3372,(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5301,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6892,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2507,Z3782⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1689 65),Z7170,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4494 u100 100)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5571,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1966,(R (R Z7452 u28 28) u80 80),Z1966,Z1966⟩,Z3115,Z5006⟩,⟨⟨(R u4 Z980 4),Z5742,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2247,(R Z7760 u28 28),Z2247,Z2247⟩,Z3456,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5341 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1464,Z7041,Z1464,Z1464⟩,Z2602,Z3866⟩,⟨⟨(R u12 Z456 12),(R Z5458 u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1746,Z7222,Z1746,Z1746⟩,(R u57 Z2940 57),(R Z4911 u84 84)⟩,⟨⟨(R u71 Z751 71),Z5652,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2013 71),Z7496,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3211,(R (R Z5058 u84 84) u91 91)⟩,⟨⟨Z1077,(R (R Z5787 u56 56) u120 120),Z1077,Z1077⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7817,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3566,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z293,(R (R Z5365 u90 90) u109 109),Z293,Z293⟩,⟨Z1560,Z7063,Z1560,Z1560⟩,Z2647,(R Z4060 u90 90)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7270,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 Z2961 121),(R Z4939 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5674 u100 100) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2080 u120 120),(R Z7588 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3294 126),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z5836 u56 56) u109 109) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 Z2365 62),Z3641,(R Z5215 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5274 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6602,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2472,Z3737⟩,⟨⟨(R u71 Z333 71),(R Z5397 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1637,Z7149,Z1637,Z1637⟩,(R u117 Z2749 117),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R Z651 u109 109),(R (R Z5539 u56 56) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1919 u109 109),(R Z7418 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3034 57),(R Z4991 u100 100)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5717 u107 107) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2185 u110 110),(R Z7733 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3380,(R Z5114 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5314 u90 90) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1363 u28 28),Z6923,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 (R u117 Z2544 117) 121),Z3825⟩,⟨⟨(R u1 Z398 1),(R Z5433 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),(R Z7193 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2825,(R Z4594 u107 107)⟩,⟨⟨(R u7 Z707 7),Z5586,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1975 u110 110),(R Z7465 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3120,Z5014⟩,⟨⟨(R Z992 u28 28),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u12 Z2251 12),(R Z7766 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3472,(R (R Z5149 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5350 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1472 u30 30),Z7047,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2611,Z3875⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5472 u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1758,Z7244,Z1758,Z1758⟩,(R u57 Z2944 57),(R Z4915 u84 84)⟩,⟨⟨Z772,(R Z5656 u100 100),Z772,Z772⟩,⟨(R u71 Z2021 71),Z7518,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3234 u64 64),(R Z5066 u84 84)⟩,⟨⟨Z1114,(R Z5800 u107 107),Z1114,Z1114⟩,⟨Z2316,Z7828,Z2316,Z2316⟩,Z3572,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5372 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1583,(R Z7068 u80 80),Z1583,Z1583⟩,Z2663,(R Z4088 u107 107)⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z5509 u100 100),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R u4 Z1822 4),Z7276,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4945 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),(R Z7595 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3315 u120 120),(R (R Z5088 u84 84) u91 91)⟩,⟨⟨(R u71 Z1158 71),(R (R Z5854 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2402,Z3649,Z5228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5249 u100 100) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),Z6083,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2435,Z3707⟩,⟨⟨(R u71 Z321 71),(R Z5380 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1600 u91 91),(R Z7074 u80 80),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2675,(R Z4146 u84 84)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5522 u100 100),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u4 Z1833 4),Z7290,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4955 u91 91)⟩,⟨⟨Z877,(R Z5696 u100 100),Z877,Z877⟩,⟨(R (R Z2131 u107 107) u109 109),Z7627,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3328,(R (R Z5097 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5285 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z6674,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2485,Z3760⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z5406 u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1654 u94 94),Z7158,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4324 u91 91) u100 100)⟩,⟨⟨Z663,(R Z5552 u107 107),Z663,Z663⟩,⟨Z1945,(R (R Z7444 u28 28) u80 80),Z1945,Z1945⟩,Z3071,(R Z4996 u100 100)⟩,⟨⟨(R Z938 u3 3),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2207,(R Z7740 u28 28),Z2207,Z2207⟩,Z3390,(R (R Z5128 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6996 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2567,Z3858⟩,⟨⟨(R u65 Z428 65),(R (R Z5444 u91 91) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,(R Z7199 u80 80),Z1712,Z1712⟩,(R u117 Z2864 117),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z5623 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1990 7),(R Z7479 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3182 62),(R (R (R Z5033 u56 56) u109 109) u120 120)⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u12 Z2258 12),Z7799,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3512,(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨Z270,(R (R Z5356 u90 90) u100 100),Z270,Z270⟩,⟨(R (R Z1496 u94 94) u125 125),Z7054,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2630,Z3880⟩,⟨⟨(R u12 Z499 12),(R (R Z5480 u91 91) u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1764 u100 100),(R Z7253 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2949 121),(R Z4925 u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z5664 u100 100) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2032,(R Z7529 u28 28),Z2032,Z2032⟩,Z3257,(R Z5072 u84 84)⟩,⟨⟨(R Z1127 u94 94),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u62 Z2351 62),Z7851,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3591,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5260 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),Z6138,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2450 u107 107) u109 109),Z3713⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1605 u91 91),(R Z7080 u80 80),(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2686,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨Z621,(R Z5526 u100 100),Z621,Z621⟩,⟨(R u4 Z1838 4),(R Z7353 u28 28),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3020 57),(R Z4965 u91 91)⟩,⟨⟨Z897,(R (R (R Z5706 u56 56) u100 100) u120 120),Z897,Z897⟩,⟨Z2161,(R Z7694 u28 28),Z2161,Z2161⟩,Z3341,(R (R Z5103 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5295 u56 56) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1280 121),Z6884,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2503 u80 80) u110 110),Z3776⟩,⟨⟨(R u7 Z344 7),(R Z5417 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1663 1),Z7165,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2792 62),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5563 u56 56) u109 109) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1957,(R (R Z7449 u28 28) u80 80),Z1957,Z1957⟩,(R (R Z3097 u28 28) u64 64),(R Z5003 u107 107)⟩,⟨⟨Z971,(R (R Z5735 u56 56) u120 120),Z971,Z971⟩,⟨Z2244,(R Z7750 u28 28),Z2244,Z2244⟩,Z3446,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5329 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1447,Z7032,Z1447,Z1447⟩,Z2582,Z3862⟩,⟨⟨Z440,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z440,Z440⟩,⟨Z1729,Z7211,Z1729,Z1729⟩,(R Z2876 u120 120),(R Z4907 u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z5640 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2007 71),(R Z7486 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3201 126),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u117 Z1067 117),Z5772,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u12 Z2262 12),Z7812,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3546,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120)⟩⟩,⟨⟨⟨Z290,(R (R Z5361 u90 90) u100 100),Z290,Z290⟩,⟨Z1554,(R Z7058 u28 28),Z1554,Z1554⟩,Z2644,Z3885⟩,⟨⟨(R Z519 u3 3),(R Z5493 u91 91),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1788 u3 3),Z7267,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u121 Z2955 121),Z4930⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2071,(R Z7578 u28 28),Z2071,Z2071⟩,(R Z3261 u125 125),(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2360 62),Z3616,(R Z5211 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5267,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1205 u56 56),(R Z6551 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2454,Z3722⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7130 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4206 u100 100)⟩,⟨⟨(R Z647 u109 109),(R Z5531 u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1897 u53 53),(R (R Z7401 u28 28) u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3030 57),Z4978⟩,⟨⟨(R Z913 u84 84),(R (R Z5714 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2171,Z7715,Z2171,Z2171⟩,Z3373,(R (R Z5107 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5302,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1312 u28 28),Z6896,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u57 Z2509 57),Z3820⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z5429 u91 91),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R u65 Z1692 65),Z7184,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2815 126),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5574 u56 56) u120 120),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1969,(R Z7461 u80 80),Z1969,Z1969⟩,Z3117,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u4 Z982 4),(R (R Z5751 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2248,(R Z7761 u28 28),Z2248,Z2248⟩,Z3458,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5343 u90 90) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1469 u30 30),(R Z7043 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2605,Z3868⟩,⟨⟨Z459,(R (R (R Z5461 u56 56) u91 91) u120 120),Z459,Z459⟩,⟨Z1755,Z7223,Z1755,Z1755⟩,(R u57 Z2941 57),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R Z754 u80 80),(R Z5653 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u71 Z2016 71),Z7497,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3231,(R Z5059 u84 84)⟩,⟨⟨Z1088,(R (R Z5790 u107 107) u109 109),Z1088,Z1088⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7823,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3568,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z295,(R Z5366 u90 90),Z295,Z295⟩,⟨Z1566,Z7064,Z1566,Z1566⟩,Z2648,(R Z4064 u91 91)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7273,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2962 121),(R Z4941 u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7590 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u126 Z3302 126),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2367 62),Z3642,(R (R (R Z5219 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5277 u107 107) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6614,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2475 u64 64),Z3739⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1639,Z7152,Z1639,Z1639⟩,(R (R u117 Z2766 117) u125 125),(R (R Z4268 u90 90) u100 100)⟩,⟨⟨Z652,(R Z5543 u109 109),Z652,Z652⟩,⟨Z1924,(R Z7419 u80 80),Z1924,Z1924⟩,(R u121 Z3045 121),(R Z4992 u100 100)⟩,⟨⟨Z917,(R Z5718 u107 107),Z917,Z917⟩,⟨Z2186,(R Z7736 u28 28),Z2186,Z2186⟩,Z3382,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1364 u28 28),(R (R Z6936 u28 28) u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2548 121),Z3830⟩,⟨⟨(R u65 Z415 65),(R Z5436 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),(R Z7194 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2848 u53 53) u56 56),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1976 u110 110),(R Z7469 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u62 (R u57 Z3125 57) 62),Z5015⟩,⟨⟨Z1023,(R Z5759 u107 107),Z1023,Z1023⟩,⟨(R u12 Z2252 12),(R Z7768 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3495,(R Z5150 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5351 u90 90),Z247,Z247⟩,⟨Z1484,Z7048,Z1484,Z1484⟩,Z2612,Z3876⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5474 u91 91) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1759 u100 100),(R Z7248 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2945 57),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨Z774,(R Z5657 u100 100),Z774,Z774⟩,⟨(R u71 Z2022 71),Z7520,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3245,(R Z5067 u84 84)⟩,⟨⟨Z1118,(R Z5801 u107 107),Z1118,Z1118⟩,⟨Z2318,Z7838,Z2318,Z2318⟩,Z3574,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z5373 u90 90) u107 107),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1588,(R Z7069 u80 80),Z1588,Z1588⟩,Z2665,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z5511,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u4 Z1825 4),Z7283,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4946 u90 90)⟩,⟨⟨Z859,(R (R Z5686 u100 100) u109 109),Z859,Z859⟩,⟨(R u57 Z2089 57),Z7613,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,(R (R Z5089 u84 84) u91 91)⟩,⟨⟨(R u71 Z1161 71),(R (R Z5860 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2404,Z3651,(R (R Z5232 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18360 ok18360)
