import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s33330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981894675969933323) (lf 1044957173300133982) (lf 90117)) (node (lf 10920940888539839889416) (lf 136350985551916) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5302214727) (lf 138002266234954) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 7305577262904345001996) (lf 7986798647) (lf 7986798647))) (node (node (lf 112161729912964) (lf 8265006121918684200988) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953460909) (lf 102266795671606) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 138001058578458) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 936838892513165334) (lf 3211535) (lf 3211535))) (node (node (lf 14564139145) (lf 1008906378532012072) (lf 14564139145) (lf 14564139145)) (node (lf 1564735) (lf 8412724206189379584058) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 138001461477438) (lf 15906676963) (lf 15906676963)) (node (lf 3473723) (lf 7969786163542802956324) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293649) (lf 1008900880973856812) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630151028807) (lf 136352864600136) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076801099) (lf 936833394015420424) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 1044936280431722544) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 16643981323) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1008911876090232884) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 138002669043720) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315186392) (lf 8559982881516640485388) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812111379) (lf 112160655638556) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 112162400469046) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690001999) (lf 1130525562998865952) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 7305766419586253045782) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 1008911876090232872) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 918839882871832640) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 114362497851462) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 1071971071530221604) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 7527109346167288709164) (lf 11208532131) (lf 11208532131)) (node (lf 1477237858288345158) (lf 123158993305676) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 7315693645) (lf 8191102041038283653128) (lf 7315693645) (lf 7315693645)) (node (lf 3408249) (lf 1071971072335527984) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155205) (lf 8043555121041219354652) (lf 1155205) (lf 1155205)) (node (lf 130303739125925) (lf 1117004865827602484) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511405016791359471638) (lf 1130525561656688652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056429) (lf 855785093665898508) (lf 2056429) (lf 2056429))) (node (node (lf 1243008891726479364) (lf 1035913683316555804) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 1026920777712959542) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345490649) (lf 114360350318630) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 936845489851465754) (lf 3227943) (lf 3227943))) (node (node (lf 51129237020685) (lf 1026932871938015272) (lf 51129237020685) (lf 51129237020685)) (node (lf 9445602264933595545776) (lf 8412724209487914467392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 999917872384557144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 909828290939273254) (lf 3490125) (lf 3490125))) (node (node (lf 55528088969221) (lf 8486403088396713525292) (lf 55528088969221) (lf 55528088969221)) (node (lf 15638012041) (lf 126450951569494) (lf 15638012041) (lf 15638012041)) (node (lf 1657385143260479536) (lf 891813890416492552) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 918820090991050763) (lf 1071984267011932264) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 13422895236) (lf 819740899860201500) (lf 13422895236) (lf 13422895236)) (node (lf 1450151) (lf 15033172020) (lf 1450151) (lf 1450151)) (node (lf 2040025) (lf 1130493676490096662) (lf 2040025) (lf 2040025)) (node (lf 3416479) (lf 7453250299084138692628) (lf 3416479) (lf 3416479))) (node (node (lf 10805764245) (lf 1116987273641295912) (lf 10805764245) (lf 10805764245)) (node (lf 34638576050203) (lf 918836584336949306) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 1130531061228175402) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 8560145022098342395936) (lf 3178801) (lf 3178801))) (node (node (lf 846763051944411276) (lf 15033172008) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1646787) (lf 112163608428616) (lf 1646787) (lf 1646787)) (node (lf 8121032777) (lf 8191020976244990836744) (lf 8121032777) (lf 8121032777)) (node (lf 3318163) (lf 999913477626380326) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912192706764806) (lf 8265123224305089069100) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14631403723) (lf 1026943867457142880) (lf 14631403723) (lf 14631403723)) (node (lf 2023603) (lf 972891877848842248) (lf 2023603) (lf 2023603)) (node (lf 981879282806915083) (lf 8781560015069509140550) (lf 981879282806915083) (lf 981879282806915083))))) (node (node (node (node (lf 548871) (lf 126450683002891) (lf 8781695136252470034526) (lf 548871)) (node (lf 58827831877675) (lf 100061329932340) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1130485978969063432) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 8191020978444014092300) (lf 16577781943) (lf 16577781943))) (node (node (lf 647185) (lf 7527172387765978988572) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 105565330604086) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868826) (lf 138002669191194) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326223) (lf 936839992024809494) (lf 3326223) (lf 3326223))) (node (node (lf 972878684649324680) (lf 1116992771199516712) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576148511) (lf 9150611983537613340730) (lf 34638576148511) (lf 34638576148511)) (node (lf 1062977070778040484) (lf 118759604838488) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3244351) (lf 891813892295540772) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207516225552) (lf 1116987273641361452) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 112157300277324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609034) (lf 6493992579054663139336) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309935) (lf 7969849220534656024624) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 837755296490520604) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 918844280247222324) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 1153058409375531192) (lf 828752500785184780) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12013707411) (lf 10469687324) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1035927976699150390) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034212570) (lf 792723702222815268) (lf 15034212570) (lf 15034212570)) (node (lf 3375389) (lf 8560181045397803286550) (lf 3375389) (lf 3375389))) (node (node (lf 119859250954395) (lf 12885426216) (lf 119859250954395) (lf 119859250954395)) (node (lf 106115691421873) (lf 918839884214009920) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805324288199) (lf 1130534361642156102) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 936842192121839654) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 9150422824656682041388) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 126457528238156) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 7969759126551875895304) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 114362498351174) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 125351037157428) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882121) (lf 1130491477332590612) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941693) (lf 8560181039900245147660) (lf 1941693) (lf 1941693))) (node (node (lf 1286293) (lf 136349911810076) (lf 1286293) (lf 1286293)) (node (lf 9076653869361651925158) (lf 136351656640566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490593) (lf 1130525563401519142) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408169) (lf 8191210137324945391642) (lf 3408169) (lf 3408169))) (node (node (lf 10478164982626875768844) (lf 123151745466408) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445602263833815416992) (lf 9150611986836148224064) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498665) (lf 1130534363923857512) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211609) (lf 1044936279760633894) (lf 3211609) (lf 3211609))) (node (node (lf 88255274378863047984037892) (lf 8043699245025388494892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769480) (lf 8412724223781565628506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 974947) (lf 999900281473581064) (lf 974947) (lf 974947)) (node (lf 3489988615) (lf 8560181067388035842110) (lf 3489988615) (lf 3489988615)))) (node (node (node (lf 614411) (lf 100066027552796) (lf 614411) (lf 614411)) (node (lf 1564843) (lf 15301640244) (lf 1564843) (lf 1564843)) (node (lf 16711885001) (lf 138001058545686) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 7305766418486741418004) (lf 3383707) (lf 3383707))) (node (node (lf 12416458903) (lf 109955995041832) (lf 12416458903) (lf 12416458903)) (node (lf 105015911211163) (lf 918836585679126586) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 1130507971886301232) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 1071971071261786144) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 15301640232) (lf 4228128799) (lf 4228128799)) (node (lf 1876163) (lf 8265123239698251857992) (lf 1876163) (lf 1876163)) (node (lf 136904835916005) (lf 6272568599774962565128) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 8560289140584953397286) (lf 3514795) (lf 3514795))) (node (node (lf 126456052375714) (lf 119858310889516) (lf 126456052375714) (lf 126456052375714)) (node (lf 1495254456089550922) (lf 15033253984) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1859795) (lf 8560262102494514708488) (lf 1859795) (lf 1859795)) (node (lf 112155286732811) (lf 8191327255104513048646) (lf 112155286732811) (lf 112155286732811))))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 286739) (lf 286739)) (node (lf 10994736881380184383498) (lf 1116992771199516724) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123159329734856) (lf 1130494775062216712) (lf 123159329734856) (lf 123159329734856)) (node (lf 1693419988264583256) (lf 6051225687487578062860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 900805694495195164) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8486403093894271664182) (lf 12282388643) (lf 12282388643)) (node (lf 6241869901) (lf 1130534358689366042) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 7453277321781414592534) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 918836583665713192) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432179320012849182) (lf 12483117114) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 57731273252903) (lf 138004682702958) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 1044936279626416164) (lf 3375425) (lf 3375425))) (node (node (lf 15101075617) (lf 819749695953223724) (lf 15101075617) (lf 15101075617)) (node (lf 126457260597442) (lf 8486484170782192386124) (lf 126457260597442) (lf 126457260597442)) (node (lf 1941613) (lf 7969732104954111623176) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 7969885249331675054128) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483134469) (lf 1008892084880736284) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 1035937872303685684) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1777813) (lf 1130491476795719692) (lf 1777813) (lf 1777813)) (node (lf 1007675) (lf 828753600296828940) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 119857237147676) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8265123229802647207990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 1044925281758674980) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 8781623039076013375510) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236565) (lf 1026930672914726952) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 1026926274868330560) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 1130531063375659082) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 7305703377987562766374) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 8043645201829859950636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 1026940568519524438) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960551) (lf 7010555456314998652936) (lf 7449960551) (lf 7449960551)) (node (lf 3375485) (lf 972888582535184458) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 900805692213329948) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1008926169741606964) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956297302) (lf 1130507970007253012) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17248821441) (lf 8560199054298754662412) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 864785690750451752) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 8265006138411358617658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564909264) (lf 138001058709546) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244331) (lf 6493992592248802672672) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 704552) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 1116998268758081600) (lf 1663171) (lf 1663171)) (node (lf 66527500754985) (lf 7305541231908302716936) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359067) (lf 7969849215037097885734) (lf 3359067) (lf 3359067))) (node (node (lf 125355869642914) (lf 9150503889449974857772) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 123159932829786) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007667) (lf 7969849198544423469064) (lf 1007667) (lf 1007667)) (node (lf 105557411561483) (lf 999913479236993086) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 42334217805837) (lf 8264979100320919928860) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958079) (lf 16643981364) (lf 1958079) (lf 1958079)) (node (lf 52232909905947) (lf 1130525562327777302) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 1044949472692207636) (lf 3260681) (lf 3260681))) (node (node (lf 14564139159) (lf 125351036878888) (lf 14564139159) (lf 14564139159)) (node (lf 9224218816401005428890) (lf 1008908577555529786) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 138002669371440) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 7305658340891777351716) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 868392) (lf 6375596059) (lf 6375596059)) (node (lf 1646725) (lf 1008916274808094792) (lf 1646725) (lf 1646725)) (node (lf 1117020816129425608) (lf 7305586267904576503816) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424613) (lf 114361558712362) (lf 3424613) (lf 3424613))) (node (node (lf 26940786663433) (lf 123156845821996) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432139) (lf 126459138850916) (lf 14027432139) (lf 14027432139)) (node (lf 991349) (lf 5682263784414951669772) (lf 991349) (lf 991349)) (node (lf 900822184887795723) (lf 8781650087062056714310) (lf 900822184887795723) (lf 900822184887795723))))) (node (node (node (node (lf 1204357) (lf 15301640203) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 900825483422728244) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 138001058430984) (lf 1728595) (lf 1728595)) (node (lf 141303956185305) (lf 828747003226963980) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3288473609) (lf 8265060165114212745244) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 8043699250522946633782) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241755165) (lf 1130507970812559392) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 8560081966206000955414) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 1116994970222805032) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583414) (lf 8265042170506912530496) (lf 105565935583414) (lf 105565935583414)) (node (lf 108203214782563847118798918) (lf 1130525565012131902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506497) (lf 936857585150640164) (lf 3506497) (lf 3506497))) (node (node (lf 2885984291) (lf 819749697295401004) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 8412724216084984234060) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742765) (lf 7010510420318724866056) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 936859784979234864) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074084997) (lf 10469310492) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511147) (lf 981896874993221684) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232775720983) (lf 1130500272888872972) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007709) (lf 8560054939110678544396) (lf 1007709) (lf 1007709))) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 8412724203990356328502) (lf 101717107957911) (lf 101717107957911)) (node (lf 12986944728738600517664) (lf 138001058676774) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195173) (lf 936839992293244954) (lf 3195173) (lf 3195173))) (node (node (lf 51129237069845) (lf 13422362664) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115288670369) (lf 8412697187890150195264) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 122059750285406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 8560081975002093977638) (lf 3375437) (lf 3375437))) (node (node (lf 24741763391493) (lf 9150449846254446313516) (lf 24741763391493) (lf 24741763391493)) (node (lf 15638077641) (lf 123152416637014) (lf 15638077641) (lf 15638077641)) (node (lf 1958118) (lf 8191147077034557440008) (lf 1958118) (lf 1958118)) (node (lf 3473789) (lf 127557308973160) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205138888510980100) (lf 1026906483658752028) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 14630469684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711950553) (lf 972858891627593748) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 936831195797438484) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044239291965446) (lf 1008900880973791272) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711688377) (lf 8043681238323460374586) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214162190496) (lf 114360618803242) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391789) (lf 828759099197227040) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 14630469672) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 8043699260418551283784) (lf 14161600707) (lf 14161600707)) (node (lf 7047258153) (lf 5534689829625983565832) (lf 7047258153) (lf 7047258153)) (node (lf 3490139) (lf 7969885243834116915238) (lf 3490139) (lf 3490139))) (node (node (lf 56628540153895) (lf 1035922479141011500) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 126458467762266) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111830139851395718072385586) (lf 7969885227341442498568) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 327691) (lf 8560289153779092930622) (lf 327691) (lf 327691)))) (node (node (node (lf 95118293049477) (lf 7379562406379015110684) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 8412553067204515938358) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608357357961242) (lf 1130493676758532122) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 6125057705276382412822) (lf 3195149) (lf 3195149))) (node (node (lf 14564139157) (lf 864791188308672552) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 8265123232001670463546) (lf 12953559213) (lf 12953559213)) (node (lf 13134604255219359170596) (lf 1044931878828441648) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522871) (lf 8560054952304818077732) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 900814488306352172) (lf 1318945) (lf 1318945)) (node (lf 15369609349) (lf 125357748158536) (lf 15369609349) (lf 15369609349)) (node (lf 136355080093896) (lf 8559964864919107715080) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408231) (lf 909828291610361904) (lf 3408231) (lf 3408231))) (node (node (lf 57727649128485) (lf 125355869110316) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906513101) (lf 15435907174) (lf 15906513101) (lf 15906513101)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495)) (node (lf 1026926274868150283) (lf 8560289160376162697290) (lf 1026926274868150283) (lf 1026926274868150283)))))) (node (node (node (node (node (lf 155653) (lf 112157300195339) (lf 1071984268622545000) (lf 155653)) (node (lf 10920940892388331929608) (lf 837769590141796404) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6375989323) (lf 138003608412254) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 112161730035853) (lf 8412580074508629049372) (lf 112161730035853) (lf 112161730035853)) (node (lf 12886352044) (lf 7379562420672666271798) (lf 12886352044) (lf 12886352044)) (node (lf 122610245001371) (lf 1130507970409906202) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 6494001593950499291158) (lf 3244303) (lf 3244303))) (node (node (lf 828750302433935496) (lf 1026920777309929512) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738356244535) (lf 1008908578226700346) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906709733) (lf 138002266783818) (lf 15906709733) (lf 15906709733)) (node (lf 3506491) (lf 8191147092427720228900) (lf 3506491) (lf 3506491))) (node (node (lf 10625612834976808796176) (lf 1026915279751774252) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 981896874993303628) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076801067) (lf 7969687068957837836296) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 1071957878195994672) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 774704900767809564) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1026926274868150324) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 1130522262853320712) (lf 1794259) (lf 1794259)) (node (lf 1153058410315186360) (lf 8781343810401557757964) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812127763) (lf 981870486714236956) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 981884780365398070) (lf 1499191) (lf 1499191)) (node (lf 12913153249393756454942) (lf 1130534359092019232) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 7969849206241004863510) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 1026926274868150312) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047604256) (lf 8043699256020504772672) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726957799) (lf 138002669551686) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 8191327236412815376420) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 8043618180232095678508) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098123534344) (lf 1026932872340865100) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315693613) (lf 8560036922513145774088) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 8191327243009885143088) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 8264916049926136627228) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 13690830900) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 114361558466572) (lf 2056381) (lf 2056381))) (node (node (lf 1220755) (lf 126454307012636) (lf 1220755) (lf 1220755)) (node (lf 135802102669463) (lf 125356540198966) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025179297) (lf 114360350367782) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 855785094605422618) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875818004) (lf 112157300195368) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9445602264933595545760) (lf 1008911876761583680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 1130525566756962392) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 114361558679590) (lf 3359063) (lf 3359063))) (node (node (lf 29140078338053) (lf 900814490588217388) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668971721) (lf 15435874390) (lf 128107668971721) (lf 128107668971721)) (node (lf 202317522337840) (lf 909828288926007304) (lf 202317522337840) (lf 202317522337840)) (node (lf 1026906483658555403) (lf 936857586895470654) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 106507) (lf 8264961085922410414108) (lf 106507) (lf 106507)) (node (lf 1564849) (lf 1035953265466703924) (lf 1564849) (lf 1564849)) (node (lf 136904298930377) (lf 1130494776001740822) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 936845489448812564) (lf 3449251) (lf 3449251))) (node (node (lf 10134659209) (lf 11543085096) (lf 10134659209) (lf 10134659209)) (node (lf 11585104751532957909034) (lf 8043699252721969889338) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 936857584882204704) (lf 3244337) (lf 3244337))) (node (node (lf 846764701413179532) (lf 1035953265466703912) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15369576643) (lf 1026930672914841672) (lf 15369576643) (lf 15369576643)) (node (lf 8121032745) (lf 5682272789415183171592) (lf 8121032745) (lf 8121032745)) (node (lf 3408225) (lf 1044949473900167206) (lf 3408225) (lf 3408225))) (node (node (lf 10847144912192639614982) (lf 8486484153190006341676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119860459299010) (lf 125359358771296) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056419) (lf 999913475613114376) (lf 2056419) (lf 2056419)) (node (lf 1026915279751708683) (lf 972891882009591878) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 155659) (lf 704523) (lf 155659) (lf 155659)) (node (lf 58827831861283) (lf 981884780365135924) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 1130488177992351752) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 8559955859918876213260) (lf 2039929) (lf 2039929))) (node (node (lf 253963) (lf 8043681221830785957916) (lf 253963) (lf 253963)) (node (lf 3557187603) (lf 7527172402059630149686) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331803290) (lf 1130522264061280282) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178773) (lf 8560036930209727168534) (lf 3178773) (lf 3178773))) (node (node (lf 972878685320429704) (lf 12214255656) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11732417495893935570974) (lf 125356808634426) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892455) (lf 138003206307928) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 114361558663204) (lf 3277119) (lf 3277119))) (node (node (lf 12953329821) (lf 11543150636) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 13690912844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261609002) (lf 828752500516749320) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375473) (lf 8191210149419573297200) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409359877) (lf 918820090991149084) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 109956934729780) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 1130484879725854732) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 7453223273088327909388) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 8265123215508996046876) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 100062672371766) (lf 65425170161703) (lf 65425170161703)) (node (lf 15034212570) (lf 792723702625468452) (lf 15034212570) (lf 15034212570)) (node (lf 3391773) (lf 8781541974282720559126) (lf 3391773) (lf 3391773))) (node (node (lf 981886983818403986) (lf 918844280247222312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691389105) (lf 9150503900445091135552) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288167) (lf 138002669584458) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408201) (lf 8560054953404329705510) (lf 3408201) (lf 3408201))) (node (node (lf 15235080355) (lf 102266124582956) (lf 15235080355) (lf 15235080355)) (node (lf 15638012103) (lf 1117004865827848268) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 8191120055436793167880) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 972886383511928902) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 819740897712701468) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 7114244148) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769417) (lf 1130494775867523092) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754267504828) (lf 936859782563315724) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1220741) (lf 94561490010152) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925142) (lf 7379562422871689527354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622460577) (lf 1130531060959739942) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457321) (lf 8560181047596826542106) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397525) (lf 125351037157416) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 125357211287616) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 5460866824533992112136) (lf 8121032807) (lf 8121032807)) (node (lf 3277145) (lf 1071957877524906022) (lf 3277145) (lf 3277145))) (node (node (lf 125905692565667) (lf 8265060173910305767468) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 8486511200076538052698) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1044936277747367944) (lf 974899) (lf 974899)) (node (lf 3489988619) (lf 8781541996272953114686) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 1155085) (lf 7379535384781250838556) (lf 1155085) (lf 1155085)) (node (lf 1958059) (lf 15435874356) (lf 1958059) (lf 1958059)) (node (lf 1794139) (lf 1130507970141470742) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 936857584076898324) (lf 3178761) (lf 3178761))) (node (node (lf 14563942551) (lf 112155286732840) (lf 14563942551) (lf 14563942551)) (node (lf 9224227824150620029098) (lf 9150503897146556252218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 1130512369932877872) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 8560262115688654241824) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 126450951569448) (lf 6375612447) (lf 6375612447)) (node (lf 1679561) (lf 981894677043822664) (lf 1679561) (lf 1679561)) (node (lf 128108608659657) (lf 6493929528659879837704) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539297) (lf 8781650069469870669862) (lf 3539297) (lf 3539297))) (node (node (lf 26940786663461) (lf 8412724198492798189612) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285601153036) (lf 136354475212896) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1859763) (lf 8781623031379431981064) (lf 1859763) (lf 1859763)) (node (lf 425995) (lf 8560262136579375169606) (lf 425995) (lf 425995))))) (node (node (node (node (lf 548883) (lf 15033171979) (lf 548883) (lf 548883)) (node (lf 10994736881380117200906) (lf 12214255668) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027423944) (lf 1130496974085505032) (lf 14027423944) (lf 14027423944)) (node (lf 1693419988130267224) (lf 6125012663782550487052) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214731789) (lf 109961632350236) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 900819988146356278) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 1130494776672829472) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 936845489583030294) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 981886979388424232) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405495) (lf 136351925076026) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808365607) (lf 1130512370872401982) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408193) (lf 1071957877390688292) (lf 3408193) (lf 3408193))) (node (node (lf 123158188531868) (lf 8264961094718503436332) (lf 123158188531868) (lf 123158188531868)) (node (lf 15436677319) (lf 981896876067078220) (lf 15436677319) (lf 15436677319)) (node (lf 893035) (lf 8560027915313891016712) (lf 893035) (lf 893035)) (node (lf 3482023) (lf 8191246178216592326704) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 1026906483658653724) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 1117002666804314164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14497235092) (lf 1130493675819008012) (lf 14497235092) (lf 14497235092)) (node (lf 2056411) (lf 7453232280287582666764) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 8412724189696705167388) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8412697182392592056374) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690051105) (lf 1130534359360454692) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178785) (lf 7010501423015074758682) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 1035937872303685672) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 105560230510656) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941383) (lf 1130534361910591562) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244363) (lf 936845490656772134) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 119853881704534) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960527) (lf 7305703361494888349704) (lf 7449960527) (lf 7449960527)) (node (lf 3391869) (lf 999910180299456586) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40134925950981) (lf 918820090991247388) (lf 40134925950981) (lf 40134925950981)) (node (lf 6936768500368374268044) (lf 1026940568519524404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1549304248486510664) (lf 1130514567077117972) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141303889002688) (lf 8781559983183671934988) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256632915856606773254) (lf 900814488306286632) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 864793390150582330) (lf 12953526455) (lf 12953526455)) (node (lf 1013431976446263456) (lf 1130507971483648042) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260715) (lf 828753601639006240) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186389) (lf 1008926169741606952) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 12885770304) (lf 1728707) (lf 1728707)) (node (lf 57731273269289) (lf 7453115184498247565320) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391835) (lf 8560145025396877279270) (lf 3391835) (lf 3391835))) (node (node (lf 125355399856260) (lf 112161729380396) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 1026940568922259546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 8191210127429340741640) (lf 811091) (lf 811091)) (node (lf 112155286634507) (lf 1044949475510779966) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 80999653353768227677749252) (lf 8412553052910864777244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 7527109351664846848054) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1130531059885998102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 7010456384819777716246) (lf 3293449) (lf 3293449))) (node (node (lf 10805747849) (lf 126450682724392) (lf 10805747849) (lf 10805747849)) (node (lf 12953559227) (lf 1026922976333447226) (lf 12953559227) (lf 12953559227)) (node (lf 59930162520101) (lf 1130522265537675312) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 936839992964333604) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 16643981352) (lf 4228112407) (lf 4228112407)) (node (lf 15369576581) (lf 123158724870216) (lf 15369576581) (lf 15369576581)) (node (lf 136355080093924) (lf 7453160220494521352200) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 8560289142783976652842) (lf 3457381) (lf 3457381))) (node (node (lf 57727649128487) (lf 8486529189186280128556) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 1117018059967381604) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 5903624713299868942348) (lf 958565) (lf 958565)) (node (lf 1026922976333217803) (lf 8781695123058330501190) (lf 1026922976333217803) (lf 1026922976333217803))))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 1335429) (lf 1335429)) (node (lf 102266125508770) (lf 918839882200645684) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107619411) (lf 1130507969201946632) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185273) (lf 7305604284502109274124) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288604689) (lf 8412634117704157593628) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 8265060179407863906358) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12839366271999406604316) (lf 1130514567882424352) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3293463) (lf 8781442895090918227990) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 12482723880) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 8412616123096857378880) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 1130531062570352702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 7969885242734605287460) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 8486511192379956658252) (lf 48933166964745) (lf 48933166964745)) (node (lf 893029) (lf 7305658325498614562824) (lf 893029) (lf 893029)) (node (lf 3424627) (lf 972891880533196848) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122437) (lf 774704901304713244) (lf 1122437) (lf 1122437)) (node (lf 97318390292621) (lf 1008918473160097844) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 138001058463756) (lf 48934106488855) (lf 48934106488855)) (node (lf 893021) (lf 7453277316283856453644) (lf 893021) (lf 893021))) (node (node (lf 29139004465171) (lf 1026906484061798428) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091751) (lf 8486511180285328752694) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457348640) (lf 1130507971215212582) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260709) (lf 7453250302382673575962) (lf 3260709) (lf 3260709))) (node (node (lf 18143888187405) (lf 112155958018088) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695665) (lf 981890278997311552) (lf 141300197695665) (lf 141300197695665)) (node (lf 8781695141208057757862) (lf 138003609157726) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391821) (lf 8781442903887011250214) (lf 3391821) (lf 3391821))) (node (node (lf 55528357437477) (lf 105564659515436) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399305) (lf 15033172054) (lf 14027399305) (lf 14027399305)) (node (lf 7449976881) (lf 8560081958509419560968) (lf 7449976881) (lf 7449976881)) (node (lf 3506557) (lf 130855843856494) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605864921497911300) (lf 1116978477548339228) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 1026943867054456884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843417) (lf 1130534358286712852) (lf 1843417) (lf 1843417)) (node (lf 3252619) (lf 6493992585651732906004) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 1026915279751708712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 8265042167208377647162) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 138002669322282) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 936845490254118944) (lf 3440941) (lf 3440941))) (node (node (lf 720662262378037388) (lf 1026943867054456872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 8265060189303468556360) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 7010429355525432049672) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539291) (lf 8191246172719034187814) (lf 3539291) (lf 3539291))) (node (node (lf 10846928731713944436742) (lf 94565114232876) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 120410282221763) (lf 1117012562409242714) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056439) (lf 8560181037701221892104) (lf 2056439) (lf 2056439)) (node (lf 94561490010123) (lf 8781695118660283990078) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 112711552966797) (lf 7527136358968959959068) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 8486340043499488362550) (lf 3288702993) (lf 3288702993)) (node (lf 104576584825608357357895706) (lf 1130494776270176282) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 6493992586751244533782) (lf 3244301) (lf 3244301))) (node (node (lf 12416458889) (lf 900819985864507432) (lf 12416458889) (lf 12416458889)) (node (lf 12953559197) (lf 8486484160886587736122) (lf 12953559197) (lf 12953559197)) (node (lf 13134604257418382426148) (lf 1130531061630828592) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359035) (lf 828759099465662500) (lf 3359035) (lf 3359035))) (node (node (lf 53328528793629) (lf 918828887084269612) (lf 53328528793629) (lf 53328528793629)) (node (lf 1876101) (lf 126457259802696) (lf 1876101) (lf 1876101)) (node (lf 136355080077512) (lf 8781325793804024987656) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457383) (lf 114361558761520) (lf 3457383) (lf 3457383))) (node (node (lf 57727112224777) (lf 126455380754476) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432077) (lf 136354877866086) (lf 14027432077) (lf 14027432077)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479)) (node (lf 105560230330375) (lf 999917878491463768) (lf 105560230330375) (lf 105560230330375)))))) (node (node (node (node (node (lf 286725) (lf 13690830859) (lf 8560289168072744091736) (lf 286725)) (node (lf 10920940892388331913224) (lf 900819985864507444) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731147) (lf 1130480481410842632) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 936830095748923404) (lf 16712130791) (lf 16712130791))) (node (node (lf 918828892453707908) (lf 864776897476165660) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 8412580088802280210486) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 1130512368456482842) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687))) (node (node (lf 972865490509791368) (lf 1035927976698888232) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356244511) (lf 123157785346106) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241445) (lf 13960151163) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 8560081973902582349860) (lf 3522875) (lf 3522875))) (node (node (lf 10625756950164884652048) (lf 1035922479140732972) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 1008918473160179788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 936836692550352904) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506539) (lf 7453340386469849055280) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106663500726404) (lf 85765396955164) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055082509) (lf 1116998268757737524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 1130525561388253192) (lf 1728707) (lf 1728707)) (node (lf 1153058410315055288) (lf 7453205258689818394636) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10134659219) (lf 1026906483659030556) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 1008906378532274230) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913148743045081579550) (lf 1130494776941264932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083))) (node (node (lf 102265051635858) (lf 105560230330408) (lf 102265051635858) (lf 102265051635858)) (node (lf 175926222913568) (lf 8265060184905422045248) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 1130525565549002822) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 8781695104366632828964) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 8412553061706957799468) (lf 12013838499) (lf 12013838499)) (node (lf 1477237858288345096) (lf 9150611993433217990732) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 7315497005) (lf 828755799051681800) (lf 7315497005) (lf 7315497005)) (node (lf 3449251) (lf 8560262124484747264048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1220741) (lf 8412490002516081475612) (lf 1220741) (lf 1220741)) (node (lf 130303739125901) (lf 119852807929908) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287348809) (lf 1130485979774369812) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105581) (lf 7453340366678639755276) (lf 2105581) (lf 2105581))) (node (node (lf 10537312403) (lf 1116978477548781596) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 126456051843126) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345490641) (lf 138002669289510) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 114361558581274) (lf 3309863) (lf 3309863))) (node (node (lf 10478164982626875817996) (lf 1117004865827602472) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595480224) (lf 123158187999296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274597) (lf 1130534362850115672) (lf 7047274597) (lf 7047274597)) (node (lf 3490135) (lf 972878685722574886) (lf 3490135) (lf 3490135))) (node (node (lf 55528894341157) (lf 109962706092076) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013001) (lf 868438) (lf 119311039013001) (lf 119311039013001)) (node (lf 202317388120112) (lf 114361558433800) (lf 202317388120112) (lf 202317388120112)) (node (lf 10469212171) (lf 7969885257028256448574) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 221195) (lf 8412535038512355262492) (lf 221195) (lf 221195)) (node (lf 1958065) (lf 125351439925300) (lf 1958065) (lf 1958065)) (node (lf 15101272265) (lf 1130496975025029142) (lf 15101272265) (lf 15101272265)) (node (lf 3482023) (lf 8560081965106489327636) (lf 3482023) (lf 3482023))) (node (node (lf 12416376981) (lf 100059182432296) (lf 12416376981) (lf 12416376981)) (node (lf 11585104751532957909018) (lf 8265060181606887161914) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181459523) (lf 101166881923120) (lf 7181459523) (lf 7181459523)) (node (lf 3260721) (lf 8560181050895361425440) (lf 3260721) (lf 3260721))) (node (node (lf 2214846491) (lf 125351439925288) (lf 2214846491) (lf 2214846491)) (node (lf 1679555) (lf 109958277021768) (lf 1679555) (lf 1679555)) (node (lf 7047028777) (lf 6051207670890045292552) (lf 7047028777) (lf 7047028777)) (node (lf 3440993) (lf 8191327237512327004198) (lf 3440993) (lf 3440993))) (node (node (lf 15503515811) (lf 981879283881033772) (lf 15503515811) (lf 15503515811)) (node (lf 14631395522) (lf 126458870415456) (lf 14631395522) (lf 14631395522)) (node (lf 2056403) (lf 1044949471886901256) (lf 2056403) (lf 2056403)) (node (lf 94565113888779) (lf 999913479773864006) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 286731) (lf 119853881704459) (lf 286731) (lf 286731)) (node (lf 10994520700901422022666) (lf 1008906378532012084) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085556937) (lf 1130491476527284232) (lf 123709085556937) (lf 123709085556937)) (node (lf 13872496543863466164312) (lf 8781316788803793485836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 647199) (lf 8265042150715703230492) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 900819986804178998) (lf 3959873587) (lf 3959873587)) (node (lf 1126020317460381850) (lf 1130525562596212762) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195157) (lf 828759098526138390) (lf 3195157) (lf 3195157))) (node (node (lf 972878685320413320) (lf 864793387331960872) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1432179870104240158) (lf 1035930175990972474) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 61029942616135) (lf 138003608961118) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 972878685588357156) (lf 3309887) (lf 3309887))) (node (node (lf 15100813469) (lf 7379517379178834346028) (lf 15100813469) (lf 15100813469)) (node (lf 13423403202) (lf 8265123241897275113548) (lf 13423403202) (lf 13423403202)) (node (lf 109412288176133265261412394) (lf 7305649318299359805448) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408241) (lf 8560145030894435418160) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 85767678656540) (lf 2483101701) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 1008916274136809524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1777875) (lf 1130485979237498892) (lf 1777875) (lf 1777875)) (node (lf 1007723) (lf 936838891842076684) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 8412697168098940895260) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161687) (lf 1116992771199778870) (lf 65425170161687) (lf 65425170161687)) (node (lf 1835231) (lf 1130500274499485732) (lf 1835231) (lf 1835231)) (node (lf 3440925) (lf 1044949472826425366) (lf 3440925) (lf 3440925))) (node (node (lf 119859250946194) (lf 109956934729768) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691389089) (lf 112163071557696) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608413863) (lf 1130522267282505802) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424585) (lf 828759099599880230) (lf 3424585) (lf 3424585))) (node (node (lf 12013887651) (lf 7527136367765052981292) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 13691076684) (lf 13490512009) (lf 13490512009)) (node (lf 130307430383788) (lf 8560054936911655288840) (lf 130307430383788) (lf 130307430383788)) (node (lf 3187075) (lf 1044943977549987910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 837755296490618908) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 136347495612468) (lf 130304007577741) (lf 130304007577741)) (node (lf 12691900407449987498056) (lf 1130496974890811412) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249018081) (lf 7969903243938975268876) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312389) (lf 819749693805658152) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 7527136375461634375738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441441) (lf 1130534359494672422) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162411) (lf 1044949473094860826) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 126450683002920) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1035933474525855808) (lf 5033746499) (lf 5033746499)) (node (lf 7047274569) (lf 5534653800828964536328) (lf 7047274569) (lf 7047274569)) (node (lf 3293529) (lf 7305766428382346068006) (lf 3293529) (lf 3293529))) (node (node (lf 125905692565637) (lf 8412634126500250615852) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1008926170412744794) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 1071957875511640072) (lf 1007715) (lf 1007715)) (node (lf 100059182333959) (lf 7969903271426765963326) (lf 100059182333959) (lf 100059182333959)))) (node (node (node (lf 42333143965709) (lf 7527109337371195686940) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564839) (lf 136347495776308) (lf 1564839) (lf 1564839)) (node (lf 52233044189211) (lf 1130512368188047382) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211529) (lf 972891878654148628) (lf 3211529) (lf 3211529))) (node (node (lf 12416376969) (lf 119852807651368) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029082) (lf 112162668904506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007363) (lf 1130514568956166192) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 6494001601647080685604) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 1117019159478976552) (lf 2080595991) (lf 2080595991)) (node (lf 15369609417) (lf 119860189937736) (lf 15369609417) (lf 15369609417)) (node (lf 136904835915977) (lf 828744803935240200) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375461) (lf 828759099868315690) (lf 3375461) (lf 3375461))) (node (node (lf 22542605918217) (lf 8486511174787770613804) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 1035953265735155812) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1728691) (lf 8781695088973470040072) (lf 1728691) (lf 1728691)) (node (lf 864793387331960839) (lf 8781623065464292442182) (lf 864793387331960839) (lf 864793387331960839))))) (node (node (node (node (lf 548899) (lf 125351439925259) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 1026922976333217844) (lf 11611234467) (lf 11611234467)) (node (lf 15034097868) (lf 792708309060026376) (lf 15034097868) (lf 15034097868)) (node (lf 141303956299961) (lf 6272586616372495335436) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288473613) (lf 918820091662532636) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 109963377180726) (lf 12550824099) (lf 12550824099)) (node (lf 6510321741) (lf 1130496975696117792) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 7969786155846221561878) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 1035930175722176552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575611) (lf 7527172407557188288576) (lf 12953575611) (lf 12953575611)) (node (lf 65428391780391) (lf 1130514569895690302) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440961) (lf 936853187104063524) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 8412535047308448284716) (lf 1335331) (lf 1335331)) (node (lf 15436669122) (lf 9150566957436944203852) (lf 15436669122) (lf 15436669122)) (node (lf 7315742821) (lf 6494001586253917896712) (lf 7315742821) (lf 7315742821)) (node (lf 3539313) (lf 8560181059691454447664) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9463472261) (lf 85769020833820) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 13422362676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48934106587159) (lf 1130494775330652172) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056379) (lf 8560036924712169029644) (lf 2056379) (lf 2056379))) (node (node (lf 14161240211) (lf 1008892085552283676) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 981884781439172662) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690018337) (lf 1130496976098770982) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 936838892781600794) (lf 3244321) (lf 3244321))) (node (node (lf 51129505521691) (lf 109958276907048) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557171377) (lf 12885606464) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805189808295) (lf 118761215402072) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260747) (lf 7969786164642314584102) (lf 3260747) (lf 3260747))) (node (node (lf 29139809902627) (lf 8412580083304722071596) (lf 29139809902627) (lf 29139809902627)) (node (lf 128106595147913) (lf 14630469718) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927759) (lf 936845488643506184) (lf 7449927759) (lf 7449927759)) (node (lf 3416479) (lf 118761215950936) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 85767678754844) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 119853881704500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1549304248956297288) (lf 114359142408212) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3187075) (lf 972891878117277708) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 918828887084204072) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 105565599039546) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564909216) (lf 1130512369530224682) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309867) (lf 936839992695898144) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186381) (lf 119853881704488) (lf 103914386186381) (lf 103914386186381)) (node (lf 1859779) (lf 136352327729216) (lf 1859779) (lf 1859779)) (node (lf 8121032805) (lf 936825697433911304) (lf 8121032805) (lf 8121032805)) (node (lf 3440987) (lf 8781505954281794551846) (lf 3440987) (lf 3440987))) (node (node (lf 125355869642884) (lf 1008900880974135340) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 125358956118106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 8560145008904202862600) (lf 811059) (lf 811059)) (node (lf 119852807553035) (lf 8191327250706466537534) (lf 119852807553035) (lf 119852807553035)))) (node (node (node (lf 81000833945388945089052676) (lf 9150422815860589019164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 8043618185729653817398) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033349713947) (lf 1130534358420930582) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 8191048005539336503318) (lf 3326217) (lf 3326217))) (node (node (lf 12416458901) (lf 136347495333928) (lf 12416458901) (lf 12416458901)) (node (lf 12685107373) (lf 102261695627322) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418583777378) (lf 999895882152001584) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3359031) (lf 7969741127546529169444) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 819749693805723692) (lf 6375596055) (lf 6375596055)) (node (lf 1876173) (lf 1026930673317609544) (lf 1876173) (lf 1876173)) (node (lf 128108541542600) (lf 936831194992132104) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539301) (lf 855785096081817648) (lf 3539301) (lf 3539301))) (node (node (lf 57727112241161) (lf 1026915280154820652) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480331) (lf 15301689444) (lf 15906480331) (lf 15906480331)) (node (lf 958517) (lf 6051198665889813790732) (lf 958517) (lf 958517)) (node (lf 12482723851) (lf 999913480042299466) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 1597573) (lf 868363) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 105558888153140) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 1130514566271811592) (lf 5839151123) (lf 5839151123)) (node (lf 141303956054201) (lf 7453178237092054122508) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1204243) (lf 8486421093999130017820) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 8412634131997808754742) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 138002669240352) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 114361558548502) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 105558888153128) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 8486403099391829803072) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 1130534361105285182) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 972891879727890468) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 100067101294636) (lf 3422871587) (lf 3422871587)) (node (lf 57729259986953) (lf 1008918473831350348) (lf 57729259986953) (lf 57729259986953)) (node (lf 893005) (lf 936839991085285384) (lf 893005) (lf 893005)) (node (lf 3252619) (lf 999913478297468976) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 6715389547731715719196) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 1026932871938015284) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 1130507969470382092) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711434936395595868) (lf 936845488911941644) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 29139004465157) (lf 9150611967044938924060) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091735) (lf 1008906379203444790) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401323098144) (lf 1130512369261789222) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162407) (lf 936842191316533274) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521685) (lf 981896874993221672) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197630113) (lf 9150566950839874437184) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076843046387410583718) (lf 127557308473448) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440973) (lf 855785095410728998) (lf 3440973) (lf 3440973))) (node (node (lf 29139809902597) (lf 7527172396562072010796) (lf 29139809902597) (lf 29139809902597)) (node (lf 15638143177) (lf 125351439925334) (lf 15638143177) (lf 15638143177)) (node (lf 7449944113) (lf 8781442887394336833544) (lf 7449944113) (lf 7449944113)) (node (lf 3539325) (lf 999917876880851032) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205152082650513412) (lf 10469408796) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709976289488437388) (lf 123152416636980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711885001) (lf 1130488178931875862) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 936838892378947604) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 1035922479140667432) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 8486403096093294919738) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 1130522265135022122) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 855785095008075808) (lf 3457325) (lf 3457325))) (node (node (lf 846764701413228692) (lf 1035951066443415592) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161633475) (lf 8486421118188385828936) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 7305577260705321746440) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178845) (lf 8560181054193896308774) (lf 3178845) (lf 3178845))) (node (node (lf 10847144904496058220550) (lf 1116987273641639980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119860459299010) (lf 14630600794) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023651) (lf 936859782294880264) (lf 2023651) (lf 2023651)) (node (lf 819749693805658123) (lf 936859786455629894) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 94568470126724) (lf 864776896133988380) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362477609) (lf 837769593363054646) (lf 4362477609) (lf 4362477609)) (node (lf 104576584816600607743361050) (lf 1130496975293464602) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293453) (lf 828752501456273430) (lf 3293453) (lf 3293453))) (node (node (lf 14563942537) (lf 918834384642424872) (lf 14563942537) (lf 14563942537)) (node (lf 12684992669) (lf 981886980462428218) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418583777316) (lf 1071953476190060592) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3391803) (lf 7305703376888051138596) (lf 3391803) (lf 3391803))) (node (node (lf 53328528777233) (lf 94563771777068) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026932878649868420) (lf 1117002666804592712) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 61030211084331) (lf 7010456377123196321800) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 972878686393663536) (lf 3359083) (lf 3359083))) (node (node (lf 57727649128457) (lf 1116987273641803820) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323533) (lf 16643981418) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147447) (lf 828743704692031500) (lf 8121147447) (lf 8121147447)) (node (lf 105560230330379) (lf 1044953874765250648) (lf 105560230330379) (lf 105560230330379)))))) (node (node (node (node (node (lf 548869) (lf 119852807929867) (lf 8781695132953935151192) (lf 548869)) (node (lf 1400875) (lf 918834384642424884) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1130484879457419272) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7969660049559096819724) (lf 16712130743) (lf 16712130743))) (node (node (lf 253969) (lf 105563585773596) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 864791191127326774) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331868874) (lf 1130514567479771162) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455))) (node (node (lf 972878685320429716) (lf 100062672109608) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356211743) (lf 1026922976736215098) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676901) (lf 16846028984) (lf 15906676901) (lf 15906676901)) (node (lf 3162431) (lf 855785095276511268) (lf 3162431) (lf 3162431))) (node (node (lf 87046201075363972919820304) (lf 94565113954348) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 1026932871938097228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 6125057697579801018376) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 936853187909369904) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 819740897712603164) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 12885426228) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 1130531058946473992) (lf 1728659) (lf 1728659)) (node (lf 1121531562716496056) (lf 6493992581253686394892) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10403094675) (lf 85769021210652) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 1026920777310191670) (lf 34638307680279) (lf 34638307680279)) (node (lf 15034212570) (lf 1130496975964553252) (lf 15034212570) (lf 15034212570)) (node (lf 3293467) (lf 8560145016600784257046) (lf 3293467) (lf 3293467))) (node (node (lf 119857237680274) (lf 1116998268757737512) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115691421881) (lf 8412634137495366893632) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777063) (lf 1130531063107223622) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 828755801064947750) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 837764095804915756) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 125358016593996) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 7453250292487068925960) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 114361961480254) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1351813) (lf 774704904928591900) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 123151745466420) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526963769431) (lf 1130488178797658132) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105533) (lf 7453376395475658784780) (lf 2105533) (lf 2105533))) (node (node (lf 10537312389) (lf 10469851164) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 12214681654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 1130522264866586662) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326247) (lf 7969849208440028119066) (lf 3326247) (lf 3326247))) (node (node (lf 10478164980977407000588) (lf 13690830888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933327044768) (lf 1026926275271098432) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 1130534363252768862) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178841) (lf 999900283486847014) (lf 3178841) (lf 3178841))) (node (node (lf 88253503491431971867082756) (lf 918828887755554860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035209) (lf 16643981398) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 972878683709308936) (lf 1007735) (lf 1007735)) (node (lf 94560953106443) (lf 8191246185913173721150) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 352267) (lf 9150404801462079504412) (lf 352267) (lf 352267)) (node (lf 1400999) (lf 1117018059967332404) (lf 1400999) (lf 1400999)) (node (lf 16711950553) (lf 1130500273559961622) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 114361558532116) (lf 3547567) (lf 3547567))) (node (node (lf 10805764233) (lf 105557411659816) (lf 10805764233) (lf 10805764233)) (node (lf 11585104749883086422042) (lf 8412634134196832010298) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504023779) (lf 138001058758704) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 1044949473497514016) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 1117018059967332392) (lf 2214846487) (lf 2214846487)) (node (lf 15369609411) (lf 13422477384) (lf 15369609411) (lf 15369609411)) (node (lf 66527500509225) (lf 6124994647185017716744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490145) (lf 8560262118987189125158) (lf 3490145) (lf 3490145))) (node (node (lf 127005875298467) (lf 9150566939844758159404) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1117015860944126048) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 8191327221019652587528) (lf 2056371) (lf 2056371)) (node (lf 11543085067) (lf 1044949476047650886) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548875) (lf 14630469639) (lf 548875) (lf 548875)) (node (lf 10994736873683535806474) (lf 1026920777309929524) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123159329734856) (lf 1130493675550572552) (lf 123159329734856) (lf 123159329734856)) (node (lf 1693419988264583272) (lf 6272568601973985820684) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9961593097067841011718) (lf 8486403079600620503068) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12550856883) (lf 8265042165009354391606) (lf 12550856883) (lf 12550856883)) (node (lf 6510321755) (lf 1130531060154433562) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 7305703369191469744150) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 900822184887795752) (lf 1269787) (lf 1269787)) (node (lf 1432179870104207390) (lf 126456320278586) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 61029942616103) (lf 138004280049768) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 999900283352629284) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 7527091331768779194412) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457260597442) (lf 8412697194487219961932) (lf 126457260597442) (lf 126457260597442)) (node (lf 109412288167125515646877738) (lf 936838891573641224) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441009) (lf 936857585955946544) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409392645) (lf 981870486713860124) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 1026930672914726964) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728661) (lf 1130488178260787212) (lf 1728661) (lf 1728661)) (node (lf 1007707) (lf 8560027917512914272268) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 981870487788011548) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 12214517814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827034) (lf 138001058660388) (lf 1827034) (lf 1827034)) (node (lf 3490077) (lf 8560262110191096102934) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 1008916274136809512) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 1008911876090413120) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143526599) (lf 1130525565817438282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457353) (lf 7010555472807673069606) (lf 3457353) (lf 3457353))) (node (node (lf 15235113123) (lf 864785692227010604) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013063) (lf 136353133035596) (lf 119311039013063) (lf 119311039013063)) (node (lf 1957999) (lf 828759097586614280) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 864776894657495068) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 704564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1549291054346977352) (lf 1130500273425743892) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17249018049) (lf 8191264172823892541452) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 837764092583575592) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8043645209526441345082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345375905) (lf 1130500274902138922) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195179) (lf 1071971070859132954) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638235) (lf 7114244136) (lf 103914654638235) (lf 103914654638235)) (node (lf 1630403) (lf 126456722931776) (lf 1630403) (lf 1630403)) (node (lf 7047274537) (lf 6493884492663606050824) (lf 7047274537) (lf 7047274537)) (node (lf 3342681) (lf 936853187238281254) (lf 3342681) (lf 3342681))) (node (node (lf 94569074278532) (lf 918828889097732140) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 9150593986731289870426) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007699) (lf 936853185225015304) (lf 1007699) (lf 1007699)) (node (lf 100059182333963) (lf 972891881472720958) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 42333143932933) (lf 8043618171436002656284) (lf 42333143932933) (lf 42333143932933)) (node (lf 1958055) (lf 868404) (lf 1958055) (lf 1958055)) (node (lf 51133398212635) (lf 1130514567211335702) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 999913476418420756) (lf 3227913) (lf 3227913))) (node (node (lf 14563860617) (lf 123151745187880) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150619963546) (lf 981886979388653626) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007331) (lf 114361021456432) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 15435874344) (lf 4228112411) (lf 4228112411)) (node (lf 1876169) (lf 8486511190180933402696) (lf 1876169) (lf 1876169)) (node (lf 136904835899593) (lf 7010438362724686807048) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391845) (lf 8560081977201117233194) (lf 3391845) (lf 3391845))) (node (node (lf 57727112241189) (lf 1008900881645305900) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254456089550860) (lf 9150621013826612281444) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 1126035161941164210) (lf 5534689831825006821388) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 864793387331960843) (lf 8560289158177139441734) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640199) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 12482723892) (lf 12550774955) (lf 12550774955)) (node (lf 15034097864) (lf 1130500272620437512) (lf 15034097864) (lf 15034097864)) (node (lf 136905775456441) (lf 6493947545257412608012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731785) (lf 8043699236229295472668) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 918834385313693750) (lf 12550824083) (lf 12550824083)) (node (lf 6510321693) (lf 1130500274231050272) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 8191147084731138834454) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 102261695397928) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325111) (lf 900825484362317888) (lf 12819325111) (lf 12819325111)) (node (lf 61029808136231) (lf 138002669486142) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 8191210142822503530532) (lf 3473729) (lf 3473729))) (node (node (lf 2617548835) (lf 8486322023603420708908) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 119860458373196) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 828753600028393480) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 8781541988576371720240) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000343173) (lf 1116978477548240924) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 112155958018100) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 1130496974353940492) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007725) (lf 7453250294686092181516) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 9150593952646429409308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 119858981978166) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457348696) (lf 1130500274633703462) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277089) (lf 828753601236353050) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 1117002666804314152) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557105825) (lf 8265123235300205346880) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394310) (lf 118761215451224) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342667) (lf 8191147093527231856678) (lf 3342667) (lf 3342667))) (node (node (lf 29140078370853) (lf 864785693569187884) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564335817) (lf 1026943867054456918) (lf 14564335817) (lf 14564335817)) (node (lf 1648378493627318350) (lf 7969786148149640167432) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3441021) (lf 122059750834270) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740061023700435124228) (lf 1008892084880834588) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707655931444491223180) (lf 1117012562409111604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101272265) (lf 138002669142036) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 8781695091172493295628) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044238822162438) (lf 94563771711528) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 7527172404258653405242) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564843680) (lf 1130514568553513002) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375405) (lf 7453250305681208459296) (lf 3375405) (lf 3375405))) (node (node (lf 103914654638221) (lf 1117012562409111592) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 918844280918343752) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 8190984947447971807240) (lf 7047258185) (lf 7047258185)) (node (lf 3473755) (lf 936857585284857894) (lf 3473755) (lf 3473755))) (node (node (lf 1368103) (lf 1026915279752052780) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1035947768177016922) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 936857583271591944) (lf 679987) (lf 679987)) (node (lf 7113867275) (lf 8560262132181328658494) (lf 7113867275) (lf 7113867275)))) (node (node (node (lf 81000834017446539126980612) (lf 102265050841116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 8264979114614571089974) (lf 3288703017) (lf 3288703017)) (node (lf 104576584825608357357961290) (lf 1130491477735243802) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 8560009908611962896406) (lf 3178765) (lf 3178765))) (node (node (lf 12416360585) (lf 426024) (lf 12416360585) (lf 12416360585)) (node (lf 12685107357) (lf 12482953274) (lf 12685107357) (lf 12685107357)) (node (lf 107598678076773038304280612) (lf 1130525564072607792) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 8560036937906308562980) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 864785690750517292) (lf 6375858207) (lf 6375858207)) (node (lf 1679493) (lf 9150611991234194735176) (lf 1679493) (lf 1679493)) (node (lf 1117020816129425608) (lf 7969669054559328321544) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359079) (lf 891813893100847152) (lf 3359079) (lf 3359079))) (node (node (lf 26940786647049) (lf 9150611975841031946284) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980237) (lf 136354743648356) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543)) (node (lf 918839882200645643) (lf 1071971074080358474) (lf 918839882200645643) (lf 918839882200645643))))) (node (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 981890277923356724) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 114358337101832) (lf 6107586627) (lf 6107586627)) (node (lf 136904835801273) (lf 8191048000041778364428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 918820093004709916) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 918834386655871030) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690034775) (lf 1130522264463933472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 972878684648833046) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 981890277923356712) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 109964048269376) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 1130514570432561222) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 1044949473765949476) (lf 3162439) (lf 3162439))) (node (node (lf 6644097059) (lf 7084387488397454164012) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745161) (lf 9150593979034708475980) (lf 57730333745161) (lf 57730333745161)) (node (lf 892973) (lf 7969741112153366380552) (lf 892973) (lf 892973)) (node (lf 3375481) (lf 1044949474571255856) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 7527046286976412385308) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 112157300195380) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 1130514566540247052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105595) (lf 8560081960708442816524) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931262867980292) (lf 125354795368476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505339063) (lf 123157516910646) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025179345) (lf 1130514568285077542) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211559) (lf 7010555466210603302938) (lf 3211559) (lf 3211559))) (node (node (lf 51129505521677) (lf 1008918473160097832) (lf 51129505521677) (lf 51129505521677)) (node (lf 7121298999747529801888) (lf 119859653066816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266164902) (lf 138004682899566) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 891813892429758502) (lf 3457357) (lf 3457357))) (node (node (lf 55528894308389) (lf 900814489246040108) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270217) (lf 15301640278) (lf 14564270217) (lf 14564270217)) (node (lf 202317522370664) (lf 855785093397463048) (lf 202317522370664) (lf 202317522370664)) (node (lf 3383707) (lf 1044953873154637912) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152083120300038) (lf 7527091322972686172188) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1450155) (lf 1117015860944044084) (lf 1450155) (lf 1450155)) (node (lf 1777865) (lf 1130491477466808342) (lf 1777865) (lf 1777865)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163))) (node (node (lf 12215050386) (lf 94565113888808) (lf 12215050386) (lf 12215050386)) (node (lf 34638576115739) (lf 109963645616186) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 1130525563669954602) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 936853186835628064) (lf 3522861) (lf 3522861))) (node (node (lf 846764701413228684) (lf 123152416636968) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235375299) (lf 918844282260521032) (lf 15235375299) (lf 15235375299)) (node (lf 57731139051561) (lf 936830095480487944) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277151) (lf 972891879862108198) (lf 3277151) (lf 3277151))) (node (node (lf 88859811120682653817520134) (lf 11543429164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13691871426) (lf 136354072559706) (lf 13691871426) (lf 13691871426)) (node (lf 2023635) (lf 7969903241739952013320) (lf 2023635) (lf 2023635)) (node (lf 918828887084204043) (lf 8191264204709729747014) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 112160656171140) (lf 8043645193033766928412) (lf 112160656171140) (lf 112160656171140)) (node (lf 11215908654132547092496) (lf 9150422830154240180278) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122610245066955) (lf 1130500273828397082) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 7010501420816051503126) (lf 3162383) (lf 3162383))) (node (node (lf 14564139169) (lf 100061329932328) (lf 14564139169) (lf 14564139169)) (node (lf 864795044787617948) (lf 119859250413626) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15638241507) (lf 1130534360165761072) (lf 15638241507) (lf 15638241507)) (node (lf 3440955) (lf 936845490522554404) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293661) (lf 981879282806980652) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 13422641224) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 7305604282303086018568) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391851) (lf 999900284157935664) (lf 3391851) (lf 3391851))) (node (node (lf 10920940892388331929636) (lf 11543593004) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062963875027697804) (lf 137999850315814) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798679) (lf 7010429357724455305228) (lf 7986798679) (lf 7986798679)) (node (lf 12885426187) (lf 1071975472529522776) (lf 12885426187) (lf 12885426187)))))))
set_option maxRecDepth 524288 in
private def p33330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c0ae50cd8c8600d401b81608d7b10142048d1e8cbf1af436286550cbe19ac39390cca1fb1a0c0474723811e19fc34186550cb619ac39190cda19a016a87dc79d0e4543e60cd81dca18b18cc86250f78c6612ba87ad0bb192d43ce3198405081243c6676906719d543be8338d24a1db32148338c86a1d7028c32e50e980ae000c06950e78072413232ec65d011d438e34b90d78f3a1a0a32ec65d0d091b9e32f86e6a19b001c1c350c980ca019c63e41c18f5a1a4a0dec1bf131506e60dc81c1037a260a85bc04b005a025c859c0572163023c859866aa1531e1c35250a38c6a082448d509b85760c621c0c38104c633fa32ec65d0d32034a1c0c3812152190c320827304d209526a2c04d0c6a023c37086830636196c18c86c10546076a1c0d0e3070204bc01f90b100fd1be686686bc8703438c854824919fe1be461490b7070207c484d8ccc8703438c1c08ca32176324485b82a30df230a402490a9047e338c6a286550d261af485c8ccd058a31d4851816d01a5351685b90e32152092467f86f91852026402483811946179c2ed866b00ae35140158c5b01ea09b416650bb829a436285bc381194618d486483189a8b012407080570056316a37cc381194603ec6884381a1c642a41248cff0c6642ec04d826d199a01341c08c290df20a8c68882bd020231d46a290a301a61a4c32a86b3030a12c425a90b68df309b4666804d21c642a41248cff013642ec11f8ce300ce18d431983190636060c35986550cfe023c856909e8703438c854823f19c609b4666819b049233fc03386350df20c6418d83808df3438c854824919fe07c411f8ce303360a8c86b86f8a1cb1eb435e50e3a152098c39a50e18f5e1a8239ac6430c8209a412c471f8f5a1c7a32cc7af0d01002608b86a10d4a196432e86810e6a023c00483d2a15342a468850df8d66061286ec09b21b7060c04790b30d65436631a86330251434e32a866b00ad42a6854826919c6019c321863504da098c6668cff0336087c1108cb3188600fc03e812f21a60c6418d832d19460e0461481cf01ee007c850815c870307c404d90bb009a060c35986b50caa196c33f86bd0cde023c0ee805f0a160e0469490431a7d434e1348ce32152098c67f821f19660884621803f00fa09b4666819b05460af48698c74a1af01340ed86bd0caa19ac04c90bb21ae000c02b50d3807e073c00f90a1192205b405190d321ae03dc61450d7809a07c406981db21ab1a643c386c2a1a73244051816d009a190c62d815d01f630a401581f1013243460698057219f1a4c866c7ad0cd51a363d7868ca153238c854826d04c6333467f81eb03a232ca865c3e707a543261968d10a18f1efc3cb50c587e60f82851c09d0146428a861c65f0d89430607d8c288eff1ed43bf50bf8d8a023c32f868683ab18d431990b483a3074400d81d4a17b18d415e832d063142ee31a863302ca059c64890b518e942e60cd81daa16f12ac6a346f98df231d285ac0ad02591b8613f808f0dc242ce3d6867ea1630fec69f50af807a01f2856c633080e100c855cd2920ce34ca854c26d04c6333467f88e303e230a43c8c03b06de0182332c6650f21429e00e8023039d429601d903ea147428464847b18f6218f2850c6350c6604b284fc4af1a8d427622489dea1370aec68846f9857a344237bc2d70c4919a622585610ec9199e33386f88cc30b9437d86fd0cd21984374879f0dee0a6c30781ef055d41e683c86fa835706a40d585eea133117484bc56d0c4142560888142a0e741cc37d50938f421bae3da86ea8cc71e8c3318715063d4246139831ea11f17fc1c1843ea11b108c219507f8c7a12ec83f87b2a117181c32782d50c4942268298024a10f110c21947118cd21c42842c3210562420e38886f58f7e1bd2840c48f04fa40ea83fc7b50ec541f60bc907b8192057283cc7bf0dd141de14e90558c7a415437646118be218423cdc79b0bb11d463a887bf0d511c0e3ac87690e0541d63df8750a0e71efc3cf5071831e13623a1c7bf0e8541be356906d8f4a1bb2835c4590c9a18823b2c60d096e1e8c3d28764834b06940d1905ea0d30bb4134905ea0cf0d5c1f25063a0c63782832c64d0c51418e6f283991bad41863d686e085e318d417a82f0a0bf18d417847078f5a1c1a82ec2f90c9514a63c386988a3f147c29485eea0b7166c82cc5f309fa415e31e877120ab1e943db5053834a069c2f750518c4218141ca504f8c0a189a826c3c700c1412e2638416a09318d4588504787820182267c4cf0c951316262864aa08b30742398c2487bb0d441ee5043874e41061a7838ea07f0eec030503d898e12aa1eec3f107b940ee31e831f0f661ed4389503985fa192a81bc2fb0c9540d6248862f079a165c23b90338c7a1d44818c7bf0f6116363178597079a1632817c5f10c1e13dc816c7a10edf1ed43b7502b8c5e12442d29029845e409e31e86dd0f261ee2812c5e5204716ac32550218c5e12441e6847ca03f123c23c501d8c9a0b5c80dc4670c49406605a8126a02f17c42b3844b0c2540562f885fd0c21404e2128427004940462cf82790b89403e318828d06060b8a806c48f0c5e127c20d8476965f167424a83e896332cbc223844916312cbe58b844b165d2a368068a8d08962a92806c44708922a3a805c2790b3e08ba306c5f10c19) (ReplayFast.packedGroup 6 0x1bb438e87bf0f4a1eac37d871505ce0c94103827303fa09d430989ff0886096468781048d9718ac4b881290cc20144645863516220b4c5a98a6f05ae2ff48a181d50bce176c65382d103ae0a242fa831d22ba0a6c37787930d9607fc2b3855d16fe0dbc5fa515d8c5625c4094866100a2322c31a8b1114de0b5c5fe81d50bce176c65382d10512190c32081b303f606dc4ff915d0f7e1bec173820722cf098412a515d8bea1ba43cf829d0c2602e42218104a2870a2489682e503ee4572653c62b06020aec89681f703da098c65b4c8b83aa329c08146fd8f6a1bf2369c7870da519863308c47191603d46404c8b8cc2311c64591671815322e4b881290cc2311c8a18c7718fe07f40f88c81191e31ec16980f901ca0aec62e8c8319160c74599516781ee32028b0c63f22e9450e8a19161228604a42f385db22d2450c3309179188d450e1319142a2c70d3c1c651438cc2311c09485e70bb6098416480e522c519f636a87610cf9322e64586330c7e10e421d8c8d190a12a429684d90d270ec41c9466182520a8c4b880b919020b4c8b380e901f603fc62e8c0b1916012c01586611906458c0b991430d261eb4335917b04c231fa8bdc1fd0132323c02c839b191232148b9c52d2085198615d82630cc1459e8b98c7f0c8602e40ae88c7185e459c63c917b04c204a464082d312e231ec8b181ed01da302a8bdd16522e702e42f2843318ee04a464082d312e2040460581f118f60aec641831d16a5459e1249112a2cb098c63f4c73832213625ffc7a30e29198663d81f118fd04a68bd81290c662f742f2843308b62fa42548bc5093e3232094c9710cc245ec8b38ac703aa04a431f864320c245941808179068a428400c826118c607645fc917318c229bc0f681bf03de30245fa8c730ad60182094c63f0c8641848b2830102f20d141a182a9055a09840bc86430c6618d4094816317ba178c315864117fe0b64537917317fa32940db81bf13fe2fd403d8509175a150c248859d2307183c8c0c63d0f421ed43d9517f8dde45ae3c986caa2cf198483091650602190c31f8ac722ce0d1463b81d518be0aa41308c92a2cf198483091650c6618d48b5917b22ce32028bec019006a058c095517b8c6618d48bd80a7019204aa8bdc66120c2459418086430c7e45ec1a080f5068945ee330830120c245948bc8c5d158e1984154826118f545e6321863f01ca03841a1517788b610ca330c66120910cae31a832b063119863308ac6a2e718cc31a812d0252190c00f8019014e45cc0e75175896a10e424e84d5177145ce1248162857b0af465b47538f6a1d4a8b8c5690a1145be1d884128cc30a344b8862b22de2ff42f885fd0cc229ba8b7c28d14de17d44b8862b05ca1bec3df86e922de3404136826314de32e467381eb053545be2f186410bca29bc14d829d036606fc05c8bf50a12187c219516d84fa0c7a8b5c18b025145a616982ca8f471e943d146878d0e023a635cc8303aa31aa8b3c5e501fe10ca8afc5f505120a72830c31b22be4122366c6cd20c209fa8b2c63522be2b4a8b1cc7b1906179c2ed863518ba0b44154915f14f945861958c80a2bf2b1c1818b52a2bb0c7c388c7110df5456e10986d10f3a1b048acd0f922af142c2dc515585120a6a8a9cd15080a34728a8c6350436007c850514f8a8e40ba687c6330c6a029c0a8812a989331244714caf98fa16146434c4984da312465c81eb03e207cc6578c191a1e439c6835045a08a302a89dc407080644ea8a6c1f71949329e05390a09893329c13882bc985f31248a68c2b026230ba8a6c13b0266311a624cc4918ee04dc618514582024512896c5f52259452e64d816718dd44b6144912ca29332540b2816718fa07546325147820217948a2c0f70865450e06980a3013e311a8a0c20f011e196436751238f5a1b32653c63511c626ac0f581f3194e267418c828d05b228044c585f10bfa448a653c2d304fa26ea619cca7186630da89cc63319ae419c66a4d45833635148518970a26b066c28b81e2a2531e74360511f8132025460250bd83d607c46074ca7844a0884653466f8d6a196e3ce866e865b01340f8911e857b0e041368635227a195432d832d03aa0af485e8c7b0632324c18d816501da03946088c4b009204c486d432d84da196c32a863318c60cb40b381752272324a32dc0672281195604d913519250cb61368c632252012c1c0913d0c6a023c33f86830caa196c359869704d232d48a18c93065a0c6415180d2a28744a402586350c66034c06a82a306320c6c0c484b10952332421e849f197a2f748338585197d45061348cb4a27f04bc0c1513d8c661014204913b997e419c65e5139998a40f466451378096023c87180daa26b0264899c0fb182144a604e80a3225144c6319843d225f12bc664512d853641e4172512b8f7e1bea693c50f0a2e349a894d0a118f5449e04d8099181944962fa91238536424c307512181f6304a619c21f1865447e0158056a23b32fc28b8d1ea2371ebc33c51198c6631ec643851720ce3212818c5d90c7a40c43cb511789ee431e2ec90c70ed944562d88bdca22700fc03e511180ce01340cd90f9041e1afc887c7af0d9d435e86b86c0a21b063c1a4510b809a43e2884c1650266441e04780750cfe1eb433b5105806a01f2881c635161d440632180e721ff)) (q (ReplayFast.packedGroup 6 0x478639091c98f5e1cc288ac6330bc6176c6948541222a2f628d9c049011e19fc3d6866b00b6001485f51aba352334a66ec04919b9441e2a090e38a2e2f62868c25f19a541260b7819f00ca004c1a6811b05c20a9a68ec27108e132ce04790e301a9067e87b819e980718cc68b903d1931300631983e48d2707c44b745bb8c66325c81e8cf08afb097c66d451584be338a289c31d15a511d6024850b217e07c40fa91b288df19fc3d6866b19c6099c66691a319650b7e15490d085571004153c26b19ad0a961549136833f0a9c0cf863307ba34ea0cfd107054e351c697819f013233dc1318d1904be0a920cfd107054e351c697819f1a3209a466f8585055609b466442ab854e098c67b81f112e1067e88382a71a8e067c13382a5a3ae337a0cfd107054e351c202806502de012404786810f5e1b3c664819f19be1614170819b0425067e1538cc9220e351c202806502de012404786850f0e1c2c2378475180618ac12f8cf703e216ec0cf831120920aac15285812061067e2dd806502de0b7c0cf85150a2640c2236c221239211b215ec2bd197111c61c08d1c854f467c153446d805201da153c473220e42b40b880650d26335c1538d1504da098c8f391e0854f11cc3498cd7220e34cc600846d08e242b40b88065009218ac31a82e1162215f42c191ab04c233b404c808f0d0a1e1c3858311061a0c7464d8d03054e03a48ea51aba20e11cc699869319ae0b84856817100ca012465f8d31011e025c64d91ab055247b48ea51ab8602179c2ed863515020b4407482c89a6311cc65f863505c22c442c1857d180211b423881710c561a143c3870b23560c42349d10708e642b40b88065009209a4133825f1a2a32fc6768099011e1a143c3870b0d260c4418682a9063a47c48ea4693a20e42b40328171009211cc12f8ced0132099c65f81f11a6609a468a91e5180211b4238862b05be067c285850f223a1a4c698419f811e1a0c3ce86c1217e07840cf82ab0b7640c28f3c09923cd47c664d91ed81d2340a8adcd330bc6176c31a915aa3c332fc6768d4583e235128adc541223a2c3a883c633233a441a368c65b0da1441e8f0910700ca0124697826504de09c41358cf71992346466f8099033607c40b791ed079e456a8f6c04923d14786319847304e247848f683dd1a2947b68f0847302e2441c032863307ba47b28f7c099012230e28f6c26b04de09940248cd719da32fc0f891eca37b02642038511237947b60cd85b90a160774360879d0da21c241068279061947ae0f890bea3d3455c85f51e784c633b24cfc221133d47962398d2aa3c7087c6245107a20e478c1388d18a3c70b841358cdea20f11cc8838633233a09c468a510785c2441c13591cea20f0b842398111022601940248633080e09ac66b91db07c2024401483e7220d47862398633233a34aa8efc4cb082d47766a3843d18e9473631991cca3b7337c61b8cdb08e6431466b4cdd800e01621e8c3d123850ebe34287870ebe1a043d7873119aa44e464a8cdf07a60f9c25184b1096a336c66e83af082147663198635238f0b8457f51798c6632548e38cdf094605fc8bc8b3e8d131a2404751d785c218d48df51d598e211cc63750ab9a8e11cc85551d398ea101463750ab8c6642aa8e8c6331a26346483384731a29473e89c847319bd47366328cdf087a2ed28e5c6330c6a2bfc1708c6519be10f425251c987ce0f828e3cc95026231328e2c6cb195f32bc64851c38b0a0f628e0c63308e622c28dfc58516210f461708013002a046c1e88212a37b07f41ce872380921c8a156c2e115a90a9e15682a7206146ee8338d2ea37309dc13c89288d7b1af469484011a6546de33f808e933f0c74170899ea36b432463e819b217d43b63198403080e43b28d9ccfb0a4a33aa8d8c6330806101c68a90671a2543be8778d2ea35f0c7459f51ad8c66335c2398bd8a3570aac1529030a17f42fc0ee51a98b0a2f723ccc7b50f3217628d3c1a304b9466e319863523360c0c57f51a58c662cfa8d1c04903da00b402b51a185c20c2a371c65b0dc545d604b81f121a132ce67191751965343e033806300d230dc66b90c519b5312e014802b186a343c625513b8c6644ea8cfc633233b0d441f250d1809243a43b086c503b6004400290d0a1d30124339869b21d142b620590aca1af435c0f0519b8c662ada8ccc7870e15465e201808ea32b33a41548c66a0c341845694659802e023c32c86568dab1d8436a5175834645d28c9c1a304b1464612f8cb48e531c3c394518f8e1a46363b086a6a31700fc11f91898346073a8c3c681011d461666782e119d1426e31a909aa2f72ffc19251758c6a08dc10d516985c208328aec48f0836127c23c5143893e2f8a653c0670419322e13a83248d9729bc33086cb217618d45888c8b03aa04a465389ff0c86179c2ed862b0c8244b418082d104ce098412c4ca7a142006400f90bb03aa179c2ed821d22a2073c6198cad04c609841684c8b8cc225c40d986cb2176322c53781b713fd322e32186410df70974376c25f04b51b2e094866100a2322c16b82d303aa25c431a8b1116a629bc5fe85f505121b2c376829d053602e40fb81fb020a0c94221871b0c261c743d546ed8d9618ac4b881290cc20144645863516220b4c5a98a6f05ae2ff414485f503aa190c32086f30dd2) (ReplayFast.packedGroup 6 0x31ba670c6330c6a04b404e81d5033e0a9c63a91dd199a0aa489b857d812e02442be4ca584be328e0cf91c49887019c89b4bd7887a2f0a15ec5db0bc60dfc2a0846f05792bee0248c750b763332577c17318ea31bc4f1c58518c916ee15480d28afb328c85d8c4288df338c28b8cb4857b32d463282a915890aae38f866a854f05cc0bb8c7103aa32320cfc633033e0a9c04c82ab057a47bc67890c523ce09c41c0826d13c632dc6758269199e16144aa805503ea16ec5b542bd84c60aae1538099033e11bc8f9826108de067c153809901220aac15e86330afa30f42388cbb218a34542c28ad912aa11bc1558471033e0a9c04c8091057a30f48628d150b0a18cc02a81f516d60ec468d4ad9997611c431985e30bb61504689851717ad244e3ca871d0e360c922becca508dd145607482d088df067c153809905560af4319846f199e099c65b91f919d625641538099033e18cc02a81f50b762db2237c261054e46441558515033e026415e863319ba445412f8959054e067c319805503ea2db41d88ce0857b18cc31a8cf11a2e471c2be42ab854e02640cf86330c6a0aac13282bd19d20b841378cb708de33ac48982a70132067c319863500aa07d456c85bb876233ea237c265054e026415e8ce905c20a9c04c8097192e16ec0cf86330c6a339c07491f515dd0aae153809919e2345c652857c854f067c23782a7055643bc1c0826d07a22bec89e50ef84e20aaa68ecced080633da155c19f0c6618d415591c71a39438e18e8ace9a3b0a9c68e863322a611c483384092375347613782a70c6634748d890cb895e346268ed0f71a3a18d4319819f05560b848c28cc903e2244a68ec2a7230a44ec0f882ab05c218d40cf8633122511b68cd91a485570a9c237819f055642b41e8846d094a102420290f70e61247e18e91a48e6318cc87744a58c8618cc31f847119c6351c133903d199a0d1465181f1063a247a236c2a70c6634fc20484052376419c69543d1a1e633fa155c2a704d60aac89c840321ee337a155d19f05550af61358cce854f11bc0cf83d1054e11b413682bd0c662562236c271054f0f440cf8065009218cc824808f0d021ebc35086cf0e621294153846d23b211c468990671a2a16148e183d7002600541f38117041e04bc10e8221010630f2236c2a7094a4124032804907a2023c34087af0e6219fc3d68677033e18cc68e8d1708e247c468a90c508da30f268ec2a7194b18d4319819f238d0a9e25283d1054e099c6718cdb19a2329466a91730b7a3382662c52d07253296153826719b6334c8248065009211bc04786850f0e1d7c0cf86430c6618fc652919b234a0d1481e80e9239532961338633058212bc8e644a584de0a9a251c50b20850a9e252904900ca0124153808f0d0a1e1c3af819f194a333465e90f7198a128c6644ca587a2067c57dc63303e22562252c19f054e2bec2ed85e306fe150482480650092023c34287870ebe18cc6528ccd21ee12946644ca5854e41242ed85e306fe15040cf863321c6067c57d80650092023c34087af0e620f4431990f71a8e0f748de8d331a920d341dc8d1c95f7176c2f1837f0a8218cc66290e31a7d0a9e824846f00ca0a9c57d8ca523fa32ea652c0650092023c34087af0d9e1a841e8846f033e0b8408d8119002204bc106821d0442087c8fd8ca495f72bec82482a707a209ac89c8cb522ae0e5c0328049011e1a043d7873108de067c2dc847508260054865504982de059460191aa854f0a9c1e8819f00ca012404786810f5e1a84367904919760b8408d8119002204bc106821d0442087c652cc3522263292824c6830f3a1b0402481f122b10a9e1e8819f00ca01243198afb04d6334c0b7808f22ae1a041cb87af0d421cc41ee9049054e34761e983e708252bee1358cda87a311bc0cf863319e20f4468e8cff13c643c413491a9199d278e1368cb719fe190c31985e30bb6190431a837f0a2e15045eb8afb23ee081c2c2820919da278c8628258a3ef09a46674d1d87a20c042d78d1c87a311bc678819f00ca0124674816f230a33fc04786810d0a1ebc3c386a10d9e1cc43af91f719d643c4900826707a2333a900cce919fe05bc0cf90f719ee128e25184b10c662f742f185db082e16c41d8853917b147de2379185033e47e413391f6a30b11bc0cf86330c6a09ac8c251ff85c20aa453a50f18c6643c215ec1f1057947f60cd91fb88ea16e28fcc37f0bb6178c2a08633196e438c67f515780ca32d40f89157236547de3198635230b461457f51f599ee10f463351f3a3b233a2237c26108dd47c61a691c2a3db18cc31a8afea3cb10f406a51ab82de05c468c446f84c611ba86bd0d7011d11be237819f0c66099423891071a26419c68a825f2355441e2388cbb19bb18cc2f185db06fe441a237c19f0c6611bc2578cdca37718cc35e83dd1a4533763198265215a351c204840523764452237d0f7033e18cc31a846f15fe0b848c8446f82de01940248265011e1a143c3875f0d021ebc398867f0f5a19ac0cf86330c6a11bc8e3837f23ca337412f9138a3cb097c66f4cdd82de067c25184b104be336c66e8397082d3376258819f00ca33741e983e70829331e09991c088df067c31985e30bb6150488a90e308dd12962528bd9086e0e0c2868cc716da0f0c665446f833e18cc31a91c708dd))) (q (q (ReplayFast.packedGroup 6 0x42ac8ec466187a2039c2ed85e30a820f4432186350cc2345465d8d1308e2441c28b8585161a044487f88c08cc30b848ad857d8c6612bc1708635237e0ebc6a34475995e19821e8c0270c6618d460d8c1d18520b842c28afd21ee41121d7c2e108e647b21c0c0271841067e0138c1301ce335c1328ce3080a32d40268027182631f486486430c66178c2ed8c95033e023c0498c3719b600d419683c7076614e469391ad19be12ac20690ff00fd0cb601a8060833f18cc25786850f0e1d7c34087af0d42338c2028cb519be11cc8bc811719ba004c1d74027804e09b4319863507a20af4013819f065a09a463e432d865a067c63f8c7b03e218cc1e890670796009c36585e30bb615f41c085412232428c46e8735218a32221e8c02704d218cc31a83d1025a006400f81d5065a009c0cf86cb0afa0e04349847521761cd462481cf18651a463c3869088eb11d40cf86cb229216148a54475a33e009c13684748b77062c1a44475804e11d42dd826321dd16ee04c8027033e459223ac475004e067c365857d0b660e022bec271004d11d6013826908ea019c0348cd688eb067c365832d004e0f4413482710d260e04024808f0cfe1eb433590d10b0a351465f43d1804e09a41388ca2865b098c013c19f0c6618d40138c83025a008467d819f004e1b2c1968cbb04ce334c2c2826f08e10cb60cf802718d60cb40ba816718063462196cbd7004e33a40cf8c830c6618d409680a718a243bc196866b0f5a19fc0348049011e100c8654027a33e009a15ec12d047f00841f24027833e1b2c23a802704ce328c0ea8aef08ea009c1338ca30c6618d409680a700422f5c87782bd009208fc68f8c5319ae00ac03383d1011e42b4252c4af1a5d0f46024867f0f5a19ac1e8423f88ea009c1338ca30c6618d409680a700422f5c877819f0d961a4c15e804900d208fc0478403080a427a11fc19f0d96099c024867f0f5a19ac11f858519aa313401583d180b20e5c1c6423f8cfe1eb4335804918b634a4015805700b207f41cb8d490a5a0e42013c19f0c6643cc5eb8475057a009c87781d5047e4454878423f88ea2f5c15e802703aa179c2ed82d1033e1b2c2be8207047e0f442018405079e129469f423fa2a2087403486330c6a04b404e90d9025e43bc0ea8049011e19fc34187ad0f3a19dc335869715f616ec4048c4b00e630d402b823f229920260348049011e1a0c3ce86c10cfe1eb433b821d033e1b2c0f886e10b62466c85f81e1079a00140cb82a900ee318411f8c2c8b77012463385bb196d15f667390f70af9009e0cf8c91194631fc6438c8518f601a420290f503e202640cf86cb0092023c33f87ad0cd6009c62e82a90b62435a013c1f10132067c01380a5065a311a013c19f0092468c02b8c79004e068c1a78024857b11d45eb819f0d960af41338ca303aa43bc57790f71011311618e81829013328c3198635025a02740ea837f0d7a067c3658049101201a404786830f3a1a5c4f18c450b0a477406a4c458092479466f49e393c631d2404c04919ae31bc6978067087a32ca349cced199e161467f42bda22618cc257847517ae1a4c0ea90ef0c6618d4096809d06fe1af40248809011e1a0c3ce8697189e11d45eb869303aa20243198635025a02742f385db05a243bc1bf86bd057a31148a8821d18d920262ed837f0bc615040348d3318de34bc88e843d101131b60f8837f0bb6178c2a0804919c21b8428b91030606435a622cced232a319c8fa8069226d0af634981d521de0dfc35e8049188a0af42be8ced00ce066c88e91ea8d270dfc2ed85e30a82067c6488c7b0a2e067c3498c7e88eb09bc8898633095e2f5c652913121de18cc31a812d04d600840248475196e32d465e8c4b1992019c1ca913b0a4a023c665867f03fa434a23acbd7194a44c40ea90ef0c6618d4096826b004233ac0f8913918da0e5423a82df18dd31b616f8c6c88eb066c03380490a1611d487c84030d8a31c43b082a921d133ae5eb8ced19d601a468e8394a2730b7c6324d1d999e34740cd8474a263067c3198c8718f612bc0cf826b18fa066c0348c7f01320a9c64690ed23f532961378ca503aa444c5eb90ef04d631146769115997e31bc0f882dea227067c87ac63321e712bc15350ef812e026487a91ee988b0d3420080690c6618d4096809d03aa0124047867f0d021a0c3d687af0f3a19ac32b86970d8243446228c4f98c644c406a4c458c6618d409680a7013a0754024819b002e00ac6278c4503e20aa485c50d18c6618d409680a7199e31341968cb4994b067c643826f17ae067c63f8633095e067c63d81f104d631f40cd840100d2026402482a723d12f5e0cf86cb0c6618d41328bd7190611c40968021194a161467dc3e51a2932968688bd784c2067c319863517ae329483383e5190a00840964ca597ae09943198ca5095e097c3198635025a02740ea819f0d960124153857d19ce44e465f8c6f03360aa406986990f0e1b0c2d881e299cf18cc31a812d013a07540cf86cb009201a42028585196a319415480d30d321e1c342808f012e024464a90bb186d15f60cf82a70c6618d4096809d03aa01246718d4715f6019c85686990f0e1a142be808e97af18cc2578633233a176c13285e306fe15040cf86cb0bce1af465281d505a2097c15e806719c2161488e8d2f17ae) (ReplayFast.packedGroup 6 0x11c4674802718360f1c38542ad9a2e083631f8643033e0d1408c82670c6a08346768c9b19ae0c74156420d8232067c31f8643068a083485283ae894b101469f43af8232067c31f8643068a0834289803b04ce18fc3218345075e18cc03087310c66119425443af99b60ebc1708cf719420c74252451384de0462106c267004e305c1378512833f098408cc19f0232320401380fb1815067e87b819f0232320c63d8c7f18ee026c0b48c8d21da009c6058c89041a1b3c23a8c910d9616f464746cf809a16e4135850b236908360138c0b03d607cc63c90e7191d046608c820d1a0215f601380fb1835083608c819f1a2a019464c8165041a454c3af8d0119d2326404d8cbb009a023c34087af0d9e11c40138c1b1a2e15f43658cd28afb009c60d864303361614107821d044230f42be91048ebf11c4674870b8b7a346a365c6430c8218d41e390e700c2006c01a825d0435083665d90f704190f4601c8060841b32640b2863f0c860d140328d19080611cc68b826b19d2026c026808f0d061e743608cd3041a013413e9158841b334c0138c1b19d2013432186330c8218d45678b3b041226c4370825503e6439c68d41198c660f4408c903d1a0e0f443198119207a0832350d03d0701145631a82e11181083607d838082330f4408c80270d41046608c83d1033e009c1068a7b184908362f385db08e6083428a846c861f009c609904523b104661e8819f004e190c31f8341023203ec60e41198c7e067c321834107a21b2c013811922661d7c3f6831b009a0c3c07d8027208a18cc4ac918b21790c3e20287ed02de019407d911f011e1a143c3870b061e0a8c07488088fdb009c07d8c168ebf009c86044a58c6618d45678ad308e616146a343d18c7e190c0cf83450d9618cc1e88cbf19da326c026831d0136129464d816f00ca18cc31a90ad011e2cfc56a867f02221eb4359818287a3067c57d90f70c7e190c0cf83450d961d7c3f6891f07a22b64664491f8c7e190c1a285e70bb62bbc65043d1806a18fc3218345123e18fc321834515b20c745eb83d116192f5e2f185db0a82349428b8b4e923f351c239891e8fdb009c3198c0d208a46ba3afc63f0c860d140af875f0fda190c0af875f194211cc8e0820d01ee30ba3f6c31d15b21fb46204b0d8c7e190c1a28ad91a751d7e0138c0d0ebe309257dc63f0c860d140138633182e2b642578cf695b3179c2ed8aee8fdb04cc4434513804e18d46148c13181a161417085128d431a8460e46cb84d604621e8c3b300c104660cf8027023230741e886a181f6340a1e8ccd705c233b4321863f068a326c18e863515a904660cf81190d961fb41e886a10c6640f42398a7b81f634324d1c6430c7e03ec1a043d18c6640f40cf802707a24114074820c8fdb18cc81e8cdf08e6083401391208d97067c0b780650c8618cc31f8635068a1b2c65a8cb719260b8418e809b0fda2b4c56783cf08e6023c664867f09561eb425886b303111b2e31984af0d95267e342808e8d97013431f8643033e0d140b780650c6a29ec4cf8ad905c22bec4d1847319420c7404d8ad3079e023c34287870e16468436580ed1a19268e31f8643068a179c2ed89a295f7179c2ed8cf715df11cc4d1c20d134611b256cc06b0c7e190c1a28ccf192a476c48f49a381da0b424cfc6430c8218d412c815f15b20b8457789a308e632844cf8c40934718cc31a8acf13460c741108c3095df18cc31a8c97187233dc099847310dd2b663198ccf186e325466f8133063a11cc43f4a7b804e18cc31a8c13182e303482282e121c504661c0811914f603ec65c4a7b823232d4170819f196e190c319863f0c6a0d14649831d159e11cc8974119833e0e0408c90f71a7611cc350c0fb041b190c2f385db0c7e0b241a0846c8233067c1c0863314f612bc026816f00ca336c170819b15de1a043d786a10d9e083410e910515b204bc08c811501464752577ccf1193a34ec04d919695b3190c87f910494f718fc321819f068a18cc32083ff02be12bc321864104b218cc31f863509ae336c1708d3b08e621bc5718af9159e268c038817f186129d607d8d00918316148304809804e18cc6088c09208a0aa455b475f998e3012398c4d90951198623284d88afb03dc0ae419f84be067a237c5b1158d067e0cf8265209211d20cfc0270c66067c132847508de15f43308c1b1a2a11c42c28d0101f612bc0138c1b06fe18cc8e88d170766018401b8035219a30bc45746618bce176c168863505c2198465f8c6f05522a02330c2e10bce176c16886330c6a19843988afd13c616141548ccc8e63198431984af0d9711cc8ea82a91991198617086330c6a29d453e84730b0a427a2bec46f04ca11d42be8d1508e2161456c847321ee34622bec5db04ca178c2a0846f08ea179c0cf82d10c6a0b842be8cbf18de34cc88e82a914f515f623782650afa11d2237c26508ea179c2ed819f05a218cc6698cb518ca0aa4237837f095e18cc8e78ab688df178c2ed8cd50a8211bc56243d18bce176c16880270c6618d46088c09183641148ff419f833e099423a83d101ce067c13284750cc243dc1bf83d10c661b2c68a8c9923a211c42c28d170766440419688af026630f2365d0f706fe11d486486cb23ae32fc64d8731009a42b48ec8d2b1a620ecc047832d012630fa365d0f706fe)) (q (ReplayFast.packedGroup 6 0x42fa3bec04d21ad1dee04991088cbf013c32f477782ce42da3b9c06722d11dc603491f08ed3013c89a47678a86418a3b0c63520d10ab60b382ac8ebf059c8ba475d8c6244b202dc04900b5015e024805680bb012402e40598092016202fc04900bd163e316858e8b1718b42c545898c5a162223dc62f08f511de317847689f317cc27c44fb8be613ea08ac0650229076e02681da80ef018c03b420f80ce083a08bc065022d046e032811a870f013c1c3407380c601ca1eac06907a90e1602783848717013c1c54389809e0e220efc04d03bd078e02681e283bb01340ee41e1809a078206dc04b01b5035602580d481af012c06b40d980960362069c04b01a50f4e03483d287af01a41eb407580c601d214fc5f5053d0a762fa829c854317d4150429b8bea0a6a109c06704250f6603483d88c1f17c430742e38c620b8a23ec62f08f911e631784788eb318bc80f42e78c620b9a172c63105c9184e2f886128423019c10844fd8be613f227ac5f309e913de2f984f68e9f1e943cd472d8f4a1cb23a5c7a50ee11b163da86c48e771ed439d46d98f6a1b62355c7b50d551a3e3ce868e8e3b1eb48db471b8e3a1c6a382c71d0e091bce38e86f28dbf1c7436f46b18e3a1ac23a2c7690ecd1d063b487588e7f1da43a247378ed21d02357c7690d5d1cc63c987828e5f1e4c3bd470f8f261cfa386c7930e5d1c2e3c987728bb31efc2ec47098f7e1df236ec7bf0eed1b4e387874e8d9f1d843c446cd8f0e1d2a35bc7870d6d005e3d780168d731ebc35c463d8f7a18f2365c7bb0c791b163d9863c8d831ee431e46578f6e18f22ecc7970bb1126e3ae849a802f195c00b430b85c205bc18546bd809a42e2359c5f522a91a96317915c8d3f181484c42ed8c6a0bb2244c6330911122e319848a891b18cc24644878c66121a177c63505dd0bae31a82ea82970f2c0a5469986ae0e3234bc02718451a4e0138c1c8d0b009c60b4683804e304a340c027181d19fe0138c048cf3009c60d4655804e309a2f3c6cd041d15f62d3864a8a2b1bbc252c7930db911d62d5825488e3026c18e827e868f019c0b782e1068e0452236c651077f0be48114347868e084a1d7c4c309590d1e36986a4867f1d8438642a7a31a1b12106c6c10f3a1c220eac3470c8e0cfa0cfc70f0e6d052e131808e82331eb434f408f894a340c04784a51a01023e08c81d5094a043c2f385db059604a4047826704de11d2047c119021e179c2ed81d5094a0b2c094863f033e190c1a0846d079e0efc0a586330c6a04b404e90d9217601a4320820d075e11c41ff903d01fa0eec1538625031a31a406986990f0e1a140478515012a30ea28accf719e610e45468aac877f129435081190a2a12940ea86330c6a04b40538107077e0182289c063012a08940188072894b067c08c8027094a03ec60e8c1b029701a486c814b025e42ec0ea80270c66305c604911f180a301c0258173005e144c03986790f5e1a040478c21080640f46124513804e08741109151182512962528119004e306c28a903f1a2d12960cf8119004e129460e8ced193603dc04d831d020234b40ea8c6f18a6027c0258c9b2296436409781830d6a1e7434b80d5087243dc69744a5833e144c08c8655020204640cf86550afa05cc02585150c6618d4096809d00c21294341869301aa1a643c38685207e19fa349cc9f087243dc65044a584de12941d986bc8d07046486c812f0afa05cc02580690d06026c18e90da8d07067c1338cf304de1a4c8b090f719ed15f6034819f0c7e190c1a2811903aa317c633831d0d0615f413791d28d07099c3fd826f13c519560ea8027182e449c6048c0d02e60c7401381d51812012c034863321b204bc0c186b70f0e1a140478403095e3092289c0270a26451c60d4513804e179428991451839144e08c819f03aa179c2ed82d10c7e190c1a2846d021e04a41e78513020214540308655078e188416d465583aa0834034857d02e619fc0ea820d0c6618d486c812d025e027432a467f80d2023c678809b193919560b9867f0d061eb43ce86b30d2e034c1548cb719261954622457d83aa317c633816901360c74047867f0f5a1acc0c1812f21b1144e236810f02520f3c03481d5041a009c31986351822305c8938c09181a0aa40b9831d011e19fc34187ad0f3a1acc34b82ad180e029c89f812a855b027c069419f84c2097c08c819f03aa179c2ed82d1004e0ab43198635025a006486c90bb021e04a40ea857d0d42062c132903f0c820ffc289447188e211b21d7c3af18d11a860138c188afb03ec0138c1d182616141328c2888eb33442c28d10833f097c08c81d50bce176c168819f0a2a09940878129207e11d228ac0370c8618cc31a917c8a2734ac23689e3079a34fc5508585055232d223acd2b19b6161469f4471879a2a821d7c2a919710c3e0df902e841b012c0268c62833f043c0948027183a0994614858504be304a08cc11904ce067c1378474833f067c680819f0afa0832156ca751835067e156820d0232179c2ed830f033e03ec07382cb04de0ebc688419f841a0c3c0cf89a2861f083408c82670c661a8418743af8a2a340a156c119041a009c1338c1301f63342106c11904ce009c3218641033e083460d8d1519d2334c13784710b0a0ab41d78061006e00e401a90cd04aa30cc6178846875f) (q (ReplayFast.packedGroup 6 0x447e3079093053944761cd839d1ff944660cd8782a22f34b427e4acf83da2b3a88ac1eb0f05444e67b8d2a8d27478c341414b82961a4a884c121051e0bb2883c1ed1e1544162e5829ca2073f8c1cf8fe6a20317643cf50ff89be165427b50f989ce142286fd0df1b451dee032877aa1ef472435f50f589ba13d229fc6eb054114ee29f85dd0a751e4e09d879287a70d341e94ce782da339a879c7a121e31bac14d50ef837e1aca6a2cd450c2543b60e285a309f91e4e3c98074980b00540028c04a1b70bdc86d4e418b463902764c60705aa3b22404c287101143a613e83249cf310ec73c4ef19de207dc79850e38f5e0a6a7f7c1eb03da36da7b5ccdb1ed334b414d4f5b9fde3da47ad850d1ed53fbe8718fef0a1e3fc2871c5110a2e402261bc635186d437e0f58dba992f0bf464b50db8242057286bc1f103da3bea869c4e70a7943460f88f768cbf197c0ee508582da05bc8425083a1060c82866c5e90bda06c2865c28f05ea0bb2864c8a5088e22ca862c19703b94306240812ca17f0bdc32550bb88e6046a85cc16d0146036a85bc35f0bdd42b60228024a15702c406f50a39882184a84fc15318f11d5e398875699330bcc64c47518f421dbc27a41458ea20512617c635185d42662d283e8a0bb194482e5069884a0df2831c4df09e941863c685c4a09319240af815d007a0202823c5a500e22cbe360870f07dd0d1e24a8347165d41162d884e30b110dce17e85ab00f609621b1c36306e6009281fc45b2119407e02080849a4b17d4692500d9e4e3d042c28f4a9fbb1d2c3c74edd8c0a3b2632786229d87195c836829a9d57193c73ac4610c490ff61fe805a9c8306ec27e4e3d89ba17cc8184d7b997a12e26b9c1910691351e1e6900c9a8b1e84375915e9a7f0a7437987ab0c2134ee2c8864a9a6716a43254d318b263462697c4f71a5b1c2c3774d2b850e0a72694c0c902c1349e83686b29a4b41543594d1f8f421bac3594d1d8bfa34662f88d189a37137c27b4d19a302345e2b1860e9a2b156427b4d13879a11da688c3cd0b1d147628e85ee9a1b1b0438584f4986b30d42c54d038c621b12679ccf31d85199e2fe86669a0316743654cf78de633da333c2b10c22199c3d54cff851241da67dc6650d8133de3d5860e99e739040998edc99e30104040422b8bea1bac362822b054106be31f81ad835a06bc2f74ced80ce1a1a675c08105fa01fa1ecc401069a0e2c8f083d894f70d3c53d4ce9880a0d3428b838a99cf028c6594ce380d2100c38e4ce181323bfa66fc23b0101337619c828299b7166c6444cd58aaa334e27e8cd1a05a183a667c4df09f533368c09014999709e481d4c239846162a664c5c1198f19943d346d38da619d265fcea91d56143c743467d844201cc33e8ca6997b1d143654cbb816604b265bcd7b0b0a35ca659c04b196532d6023850503a532be0238024994b13b4651c6090bdd32860cc821f041d327e05680de993b0c0410382ea993741b438a4c9986260a3c1754c9780f6058a64acc9311ea15645334c938ac615544784c8f84c60d22646c46720c90d0e0c883429913137427b4c8389ba445a640c46709a931fe327864a98f3029c0924c7788b242321a1c34904c60d0a63ac5f50d8131c613c855718df1b04636c6650b8931ae14386f3053531a62ca8c2498cf167432b4c6580f6318e09081608daf1c2436b4c618dfe41b48af4c5f831e0d0a62ec6af0d95316e3b184b698a704842444c518f521842627c7a10c2131362ce83ea89d313ac2748024983b125c60e4c4b8846121a623c121188b108c2444c4197fe0c8261ec4430c2130ee0648432987309e41184c3785ea192a61ac7310d8130ce31e85c70c2130c63d8828922560b9a617c2f30c9530b68c0860c98531c3c3ab4c2785120b9a612c06900ce305a611c7a30f0130868c08610983b01940318c1b82fe051260cc6a50eaa1e8c3084c1789be163a393c04d0e4e43ec86190fd001a0772609c069080a1c72608c019039d0ea61a783a90719303e020807e981b0b841884c0b8086074a604cc0b02da3022605cc0b1ce605d47644c0b82e605bc0bb8e74981305c40b78ea4980f024404c8e3c980b0e1c155805a8cef00bc025809318060ab40e08676980704ec0394aad80662ab25ebc03500fd2c36056812495f7120480c4aef8076411a56cc46b094d2b5625f84ac8a673fd42038fdc8a5f14bc29985ee95a711ac257435b884612321acc35b06b217ba1fec6f903b90cf6265840e866f0ff419e83370c950ff60ab84cf050601ec20a424d849a0ff2567c19723461be40ed4aad836e02fa53dc3ab071d0cd619a864a94eb123c32b411585c205bc08a49e3851e417a4d8c0a501bd268e08c8116923f0a2417148c19c8e1444728480985361fb63758713063d1efe82981d28f7b035486a81e2849f0944127864a865f0cbc32547bb80460df23aec75d017d1ee621e80da8f6f1c7486f47b5834a073a3d9c34f07291ebe2ec86e887fb0ff404042578e3618f2129c2570c92094a3d6c59b0d891e9682b84fa8f3b14140e8479b87f602023cbc6d5041d179e033821f0332179a3c9c67b0d1f1a3c06043558c7a1c6c190435386aa0d4c2f74789855e1bd437442cf826e0b3a3c3c6cb0e8a12da1a3c7370d950b3e0508346858f0b1c2f082ce801301a40044783809a) (ReplayFast.packedGroup 6 0x123c5cf4b95979e12545ca529b8c1213bc2f75299838a06fc470529794761244528529584ce0baa941c5e90bbe4a0a949ca59091e29828dbc5f1236d4a3e947848f092a2e5a559cab9091e2aca948c5f118414a3e5d0849117a14a367a181f11b894a2e9458b2509222cda945c48f092a2c8a944cb9909222f22943c5fb17692d8e2258b62a50b17e42fd8bc2a507079c2a04c2d8be230b2940c30105dd30f63d18c3c97ff05fc5ff527f8e9613ea93ed02d0c1949ee846927986a249de022837ca4eb02e4695527393e206dc4b051b7a422195c2e591b6a4e311245db526f836e256a936d237192149ae2248a46a4d306ec47752679a5e0a82932c28f062e0baa931d25d1a55498622f8432a4bf026c88a5257a4ae125424b889aa4bb02e48464881a4b62c9424c8880a4b7125424b887aa4b3126441852579732126445952558c1244d2929d2531742126445c5253892a125c450525197c612545d34857a4a228ec24c8856a4a3125424b885298d717d4635524f85a64652906c48f2419198e331860e99a316546689062a46709cc919524d8b461b12925c1bf101123460e281bf11a1492682b9062a48f062c0b152438de6490a922c5990d95313e1438799189d490e2e5829aa4830714905523f8bea3b0a91ec28f19320c4c30382d504ce0b2291dc1bf11c5453e26e85f9229d48e614386010bb142461809090a46f34b41505235838a481e9039014a1e7071414390f30c2142fe31a90bea46705e4192523183221352917c1c5245b0a1c14d519f85ee467a85bc35d216d449e893863ca44f1654913497b8b32165c4bd4c6b98d618f2915c2f3051e0c4c1765229a452168c2d089cea45327d42d28ba2a44f16642cb89cca44b00fc03f5213850e484a911c17f06a94886696829ea43f09cc12a521d8bf622a290dc6b10e3605fc17a82f105d6043c1808c1b064601ac1398258a433165c2ca8b98a42f165c2ca8ba4a42b424c306521383660a6a908c5f51841329631a828f1949483e1ab83dea41b0a1c20d9030a41718b426f85952413415c27b5207850e43ca902d15f053a0a1c53c5203979a111c5d952018bfa2aba5bec5550aae2df263fc2f918fd47fe3c0874b20c547f62f885f314cd47ee0bf84bca3f3112c2248bb8a3ef0c0c8dd51338bf644ca62dc75318b547d60878c26a3b7166c8ed51f386020aba8f8c64d0c9545ee8bd8610a3df17ec5df4c178b2a305a8f6c62d09c617e43cc91dc99ff18c42fa8cfea3d71d5c23e51e98ac218328f3c2cb23cb02b409351e3a1e6184a8eec7a10c1d476e2aa91aaa3b31e8430951058d8a195c3d0906d220a183a8e7c56909ce473a8ebc17f0291475626e85450b3634328e9c78d0b7d474626f8d14a39f181429b51038dd20a6a3b3c7672205473669591cb99360c92187c55d061d2ffe1928bff0c1d007600e81d2980b301408551c78aaa40ba12bc257064541e661390790d6547161c18518a38718348e0c5fb149d46fe2a085390ada0e328dec6f3053946ee6209014a36f41b414e51b58baa0b9a8d8c27d18dd46be3d0860c828705fc0a14c318c6230c28d6c59b17e546ae8c08612a33717f450951618c5a29ba899c447184142ee2cd859314c9411e0bf8cbc9ed715147b550458932411a2a3c54722c119f604a867c9d57025c0c24d158b36345203bc03100ed336e0269132999f05c485d4c81831a3202601c02f1805319617b8c648ee310043b842b783520ada03ac02f00e932462ca8cce990f0b647554c858b26411263ec54519b50ab602582ac98f701943198069190e419c642806718fa099c63d826b1922178c2ed919aa353468c04051a586a20f7a8d1c01d07bd468628b865ea33f048424485ed20bd46760328067184d466e28b854110350fae3f583eb1039465e0e282328f8f1e8c30743eb8b221f1c31685f500d2018c360870f07d51f1e3e385a71009309681382308f8f20642c891970f8e16ac4018c2509be1e043a58d150fa5465e2c8806700c6071411986db20da1b7c2fa829b0ba218f23e3c5910fca309426f87810e9634543e35195851e0b2268ac1bf1a290d260bc8273069146462ef8620a31b007c00c81d2856f0adc0f4518b834207a28c2c59b09e945f62e28cc70c2545e62f682cc980b26c4086465f980a197a8bac19b03c545a62c9859d0b362e8a860c557218145963048390a23b155c2a6856117dd2dde5bd85b116fd24ce2a5856312651d9e5bb8766a20737945bbd11d220524c68608b770ac624c2860c5650ac2259a05ac0b5218142562499094a26b17bc1a98ef189de0092422c525071d121605a8485025920ce77881f12269208e4118833107606fc4224833836e06ec42c4823904620cc0e2882480fb010403e51618bf213743a8860ea2bb0a1c818515b8a2e07728acc1f12165455e3358056a2ab053403f51538b3616fa88ac1972229453635f81dc997b32f425e514b897e2b628a4c483024d451e19284bd0e8a1c628a2c3f1082544fe0ba843d01a944f684683dca27709e41924c5182e60b7a0abc1570c951cfe22d84d8887f17ec21f873f18a144e625f8104a26b07b477e4075827601d2899c0670336005a03ac09300e944c62ef84328f2700bc0498792a25f0aa43af4077844a01da19dc7a70c250cd619d8334a25b082480751278de60a82890c5fb0c21))))) (q (q (q (ReplayFast.packedGroup 6 0x1a943acc18b0192161e087815c88ef321c2ef92b0868f48ec4c542ed988e12ec176834717aa2e9c5fa8bbf14d2106c24f85f520690d1e25d82ed244e311c96c858708ee17cc1a389d313fe48a44ef4347891e17cc17b82790c7a1ec436f86f320ea1d641a38a6f178a0714352902b245a043c10389e3158d0d1e2f983468eb3290c5c581c50d4a402c916810f040e278c55044778976311c176922705ee4a3c4f48477021e4c422c3c5f3165a2cd459f922916a50bb625d92a705d90f3e36283238e2644ea176c3230976311c96c82ed021e2efc5ea86a5091e1d0436585f514d10c8e2f982ed021e311c96c83cf0b0e277c19189e88b0f11dc247929317ba071406492b109be17b499984fa88ef17cc96c86570f6241b483a847714b21a9452744778be6071491684770d4a2f1455792410c0e0b5c2a185570c4e11a45b344778be62f7455b92410c0e0b5c2a185570c4e11a45b643cf967e2cd4191c48f26610bb625d92a705da311c25d82f707ce4b645a58a6917ea27e440b8bbf17aa17d413c849f0836123c3d890750eb211dc1e7832315864a7418080c925ae095a191c5f50d8a1c4c32b906d04f2180c8ae922d064a161c0e1877b18490bb625d93470be60bdc62384bb0646420418082ed268b17b4958c0c924db118421950818be60bdc96c926d051e181c16b905f040e032423081610c4e01ac2a19345210149b696c935326a20a1c9aa8713064205e40ae80b924da4ac29aac5f30dd61b1414d848f038a27a29a8c5f3156e26742478279038a1b0412b84a502f208d4035815ea4db49b40e2899d13d20a1c9a853538be64b645448b3f166a2d4c1438603091e106c26f903086474b6417b8a2713164a4c13c86c50e2603240b0815d00d605e4612928106454ac69589351891e41da9a7c4df0b15420647189e9210226ea99fc1bf267d4d362d88a6aa69712b462952a78b264a9a9a4c1b712c54d1e2ca92a6a49318b49245345838a43b411986df0ee94d0e1ed92fa984b09e4612534186ee0d9497d533fa45a34b468d533d8c5e18b44f2533b8aae0a1c99cc1c5266f3da468d4913922617127eecfdd0b894cd6317862d17a54cce3a592dca66340cc35252f389c618042d881d90a3542de85b83e49d870714761435b82420d6a914c41b25e5489e9139228a41717cc90552458c5a491260cc5fb18314cbe2b1827d22f94cb62b188faa65709dc2e05329a0ea11e2993c62f0c5a2e4a992c04102c14c8e16b8626a6430f34642531f84f21702939c28724e60a6a3c5c6dd0f15248649089b304fa2362490c27904ee248298ec62d17f928fe1439076930f0f341f4497b92f628fc4c3531b8c5e18b45e651d988964762651c4e719454b6631692d8a63330cc379829b0ba2172c6105317a62e165c2cc89caa62f2e742d289eea62b174414d4c239846183a95ec277045d34e614385fd055d316e13a831e972f4bec1754763891e316a25dc37506de0bdc20792b9257a2e5c2548a61261234e451c8a5501921b143b184bb02f24c4e6788162a57b108c09092bd09194c460648cf102c14c3e987844b088a2932987ca331457111c5154a4594ae111c5224c5b8d4a127c62d530d89c616c42c54a558c5e18b452a530b8bfa30b2984ca59093e293a983ca511476408452e53058ac2158c47453038be246aa51fc5a5147d28e624a848f14714c0697d82eca5ff0bdc97d8025023a1d8297ec9e70d4a27727e8cfd1096a3b7a97dc295052e009297cc4eb03614bde24a84b6a0ef17d483b52f585ee1d82979c49f20692cee317862d167530ce3d58c32953312542478a98a5e317ec2fe8aa4a5df1ec483a9020972f2e5c623c4ad188d4afe24a8786a57b0dd48d2509988c20b643144b97972e35ee2c992be972f42642fa82f706ea0dbc9478d7b17ba2e5c5b6862d176a2cbc222806b197a05e406481629af717d46bd92bd0c5e0dbc1ba92ef093e106c222903516c14af61b78b7f088a2f126bdc5f50c5e1b2c3a292bd1af64bbe1a392ed86ea2e2a6bdc62f0f6241d417b8d7aa5d718bc3d890751af7127c3528d7b021e41f21a3c3cd068d4ba6223844b16cd4af695e84b6a1d7012c87552cb8b264b2a973c5690c4d4ae62c992b8a48f032492350998bea2fa44f88bd10c5a16641ba928f17421b041e6870f21314b962ef842d0c41493e189924ea5c706dc14d52e1871a14f2940c20725012ac6558849115354b7e82981cea53b181c14782f725394b7613c82f70db61c548058235040e01ac1758163060205e419152db837e237a96cc62f17b94b5e0bc815ca5ab11a482752d3836e48b2968c56122f94b3e2fe9210a59b1b14952c713064905260bf92a502914b2e2cf89fca53b0bac133929ca59343b47ee9010a58f18d4012829522694b163278c2ea587089415052c1892e125444f52bf8b3e27fa95ec49f17894aee1a883e2a57316742cf89cea56f17f456352b5888e2f12959c5fb24214ac659d89e517a62ad413c81c5101146de8db85c70ba234fa957d02f0f4217548784cd593de2f840e285550b3e335487692ad8b963da2955c495091e2e4a954c497091e22ba953c9ff0b462fd2952c5f50d5a1ac4836863d0ba20a720a1c49702852d96223844b16c94a8e20d8476a54307143d2529f892a123c5c7529d85ae46525e7c1c5037e23625cacb950922) (ReplayFast.packedGroup 6 0x58c1fd84af09a5275632284af13a9297614a8a1f148a29740c682f701924c4a52ed341154612bc14a82db14ba134c2068ab5193e2cf41b2838c967b3a7c7de8fab087a2f1a55ac2f720f52a8e17b8a6582421d8252ec18d052929169a28a4494ab0c5c94e4a4b87f21362522c2950c9a0bdc31a91f1143e16b497a89d5024212ba519c3df0919287e22d8294942317b49a1848c9417063426c49e7967a4b744f349d587f213424dfc5570b8926462d891c4930f4ca43d84661a666346a27dc6050c9a118c84b44bb8abe3902176c40d0cc10a5614a84bb17c60a5417684bb09f62fcc4c88987091e311c5e94991888e2ef24c3c4bb052a13ec5de84bb05da0a5427d8bf30bf629946239335254e484227dc295097613ec2478c4717a913ee14a84bb09f616644fc44fb89f618b414a84bb0eb22efa476c0b908651d662f8913289f712ec14a82ed17ed0c3e64e831e852b0bb418785ed050a0a5414b828f09f623b452e8be713de2af40e2829b0de61eac2fe92070c1e110c2ad84330eb22dc2476c30f0bda1dec4c388ed09be18b427d830f051e17cc643899113262784627841b13a926460e29207157d261e47684fb149523b61768beb09f70c3c2f684fb0ef7110c61d44fb89f60c3c147877b11da261c4c8848f156a48d44f24991861e13ec3bd88ed130e0a3c14284bb254e17cc61986f30536071499e8ccc930f0a3c14285ed05ee04842468a3301724adc69f48ed8ef613ec176924113fa4c746438bdb091e4cc23bdc4fb14dd1d660668361004913ee3ac830f051e17b49a5877b09f627a44c884df0c5a277c20d929489f7137c2ca862d1416123c96b84fb232a111c551477b861e261c2f6934b0eb2137c316828f050a17cc17682f723361dec4bf897d12ea438c20d91008ef70c3c2f6898726960a3c3ac84df0c5a0a142f982ed05ee23b48cd877b149d23b68cd8a4520fa23b24c8c44713bd261e643875909be1654316830f051e17cc4c390f3091e282c4c88443088e112c4df4a0b8be64a824c3cc870eb21654187828f05da0bdc5088987091e291450f8a0b202a1e9c2aa827918d928464bf897d088e30624c3cc870eb20c3c14782ed14aa261c61049db8be63b0a3abc5890eae11ea3acc4df0c5a0c3c14782850bda17cc17682f713b64d2c508899b13ba279c301841b0e9e1d543ac92fc94230bdc17685f3061e0a14147862d09be276c2f6934b1422165414b8295038a49fc66a865694232844526860314ae1dee20d874f0eaa1dea4edc2ed13b6137c2ca862d061e0a3c2f98ef1133627743019293241a279a778c2ed13b6137c2ca862d061e0a5c14a85f3038a49fc32b8c8719ab2e541bb83650049321e949830e946705841fb91a493b70c3c2f682ed14664d2c52b49c789222e72187c9db138e0c3c1768be709763352638c62d09224bba528d2ad09ed23662f4842525c10c3e52889db138e165426f8c7113aa17ec18788d898e3294426f859513b6271c0e2923b1775297e2768ef094a3271c1768bea93b7271c52e8a5f13b6271c2f9862d0b2a311c5238a5108361124516836b252e4bd40879033260d297e4e38a5d13b6271c525c981148e17ec64349db938e0bb452f49c7938e31c495a89da938f165463889db0896111c2218a4b268e123c31785f3248a26fe31782f7137e03241b593110866271c087841925dd49162ca85f3038a195c3a58c9093b74914525934718e212ec4ed4ccda59e26624edc48f0c5e33344ed92a7256533362f985a319994916525934718e21654247862f25d6165492252eba566277a4c8c62f25664b3c4c852458be63332871d30f031603241b583710102058a83ec5950376438a525cc7120fa111c4be8a4b18e241f49a382ed130f1654223848f0be64c3c1b59245146e1cdc4c3507d94de4d1c17b8595091e17cc9758a4e9833123c4be8975093e405460c87a9021e1d1483e84b89843466c2ca848f0c5e308219dc33b09ed4d1e6388c4709764a9c52c8bdd176a137c2fd830f12b113ee2d184fa94ab291452a44fb838a0a1c14d86ef0e1613ea879d2d721e62794901c55519a143ce96b81c521e6137c8e34f699ed23242879d2d7156a480c87953318be60714694c6570e9641b414d85d509f531c6176933114e2123c317924118e2043c176848f0c5e49042f987b120ea1a945e34c718be60bdc82f8a01040e18f436f919700d634a2519c48f0c5e0bb492085f314da26245128a4d093e106c81a8a4106d631c4519533185da311c5ef4c19888e306296bc5fb0bfa2a8a94ac5f11316313c4ce52938bda4d2a934c6d90e2549062d1859513f929562d185f314aa33360e2931894ab29546668a0a86771c2c19d51ffa3fe4d3a816d02d0c25321e2ca88ef190e438e2ae90e2989f17f46275195838a4652880d101202948ee2aa85fb205d476e2f991daa4531294103822ea32b1554871c60d205b40b468d4c218be63082840c60317751ebe61483e885db1ebc17684bb17c51ebe17687af17d1321e0e2926893c70a3c94a9194902f0a1c87147af988e205c91e84df0c5a0bb42f98bd10f5e27c240bc2ed188e205c94e8301168a27c4530827909be0c7c389876f1a2a258240bc9f117a2137c31685f30f5f2afc5dd8a61038a0a1c20d86030f5e48b223bc93f0922254a1a3c1c5068d0bb623b82ec8ef7)) (q (ReplayFast.packedGroup 6 0x30ca36ec6dd0dd14d9e2d885bea43f0c0c807831f040e487a9b2c62d09be457223fc35d08fe0f929b1cc7909194d860e28a50a6bf0864178535d9b1e0e6c78c47bb80361eea042c03d01094d6e0df8a50a6b316a428450df9fba13f277bcc1924a926462a689909b273bdc86f8d929def3bdc0f881ed1e093bde77b81f71e7135c6024804b009e35c2790cf1908123c829abc0971db54d56011801b05ee2e5a9a9c1a118151b8e37281f70dc54686319864a8ecb17ec24f8764806b00d40404d138836344a68bc5fd1a2d13861128095002a001c35f911b0d7201cc03b81c90932166c2708d0c94bb177c52e4bef88124682300c60103b20aba4b6d35317de259c2a2896c91eb259c47a81c511c1299e0db81bb14cd48ee91d85c4a6a7158c2aa854b12c54d0e9a18a0f036e26529a1c1bf037625d25f7c5590a9e2fba372c02d2685061e0c386b70dc94d460148072a69f414c605534b87e246929a3c2fb02bd4d1623581268dc71b8c13f45218a4217ba9a1c1f700ad4cee21d844ea6670d342008386a66300a402c532988b60434082843305a642aa97ec01925f90b9614682e4a61f019c0328e14a60f37ec6fa85e71bf14bf6010837c921b008c010890ca5eb429426c52efa44243b2975c64d09b13f467e88fcea2e3139c8b852dd86ae0e52007c00f002a1e0a8a6c40b096d336e66d914ca5b7116c5f152af84e61712528d2af0b922942957d2af0c1d313e2fa8c4ea5af070c35941d585a6062c0ea51ab89261b12381c5f1093246aa1f9c3f3082911e63818478a5874c0405680249fef100c2058ff69f5b145c2878faca42f164c2ce89429757485c5f985a117554ad610b8294a56716ac14152ad835607a2952c17508723902950c401069a0e1294ec3a722c54a5e0508165022d468e8d1807e8f7305d43dc5295878a12fc20852938f161462933c1bf09f93dae0df8f6aa4c30324930524d85120b92922c00301a948ee663860ea46b10f47a352318c620a242ec520d9b2e145c6e042af851a0c0c1574dcb893a372a84cc64f2131418e2ca906280ef025403b4c818c9a3202601c0931805435e2d490d6a3fb17d48fe501d8c0e40728aec5f522b91976025865ca10b059484243438ca20d0a673c06519cd472e114920c8457472c8af42298c6e08a411592a4a41b1b1432b871320da4b0c19251ed8be649328e3c4910cad425622b84d4920f4cbc483506fa12a41bc8af4c419882183a8e1c45b246146562c9859d1755463e140825ca267037416651178bbe178405b4a3994724a5a880c2fb031e058a879c5970eb312543ac50e38846109c09650d789d6072c2844d1b9a362d5284ec025023a4c0283ec0c9031a116c26a815b016a10ca83dc209045d40ce474844b11dd1a0e03081048cff1a14341867e9f57032481f4f8d87062f1a79bc21f063d3bc6318862d16213bae317863115fd2be67758af909222b92775c48f092a2b8a349c5a50b322ca2340c685011e1a4c3404ec3895a122a624c303142527f608f89fc85c70824171468384d2312411086829823007c6084e9f86a20092720c09f01a9372e20185328d2709a43494da18b0a083a6c5cc01011d30366e38f7d03e23d1208ac0a1022a463c606475f9dd637a47d28eaf0ebe3d9a610cc211401346e589830315913356215811f146533361ef8486993b047405b80eb02b932463048c190bdd02ae05588e6990f00ac02c4c6d8b4a08d2623c90b12360c0c4944a4b9496362c86b8eee986706dc0ff4c31836e1aca610cbfd04122c4a60cc29118311e6e020879a96a317c48f649e993e227a424f89de94972d445254c19852600925f3cf8d1baa07c47a94bdb97b63cdc0fe8da097b707cc0fa8db896fb125425e4b5183ee07ac6cb4b3d9b963e040f88f48956b404c01280c508652a8e096816094db01ec1ff4a5d8bda0b2252ac5f51861134e0c684d294973cb486b8dae921b0a641a940ab8d662432054c0a9015617ba522c4690c411d463a88f2d03ea36ba508c289050e29da4fec42b091114fe29f878c902f1674637475183e607f46cb46618ea2110c508875106d619844f388170cc20dac953828f14aa2d445be8a6d019227f40e28ab525b919863a8836b254e19845228a5c8cc3205c3308a5514012916525855509be2a8a330ca4506d64a9c40b828f14aa29c40e28b810aae03243304a458ea20a5422182f70c6a2d548f8864d14892a8e0e291c70b964cda4eac1c524cd205e3a889d506d6205c52ed09d1389205e3a889d5254e0dac40b89e796fe11245e248178c5a0dac4f38a4b038a205c2aa80c915124d043304a4b946a11245274a45831a292a4ead2a713aa2912476c41911d929165fe836b148a29c24eac75108860a5417b863523e227544f3c9e715451d4614a82f70c6a1d44328864b14ba16b2595d1170535205e14385fd09be17cc0e29339102e156c5b3841b16d9297614a875108b62842522cb8114024cec5644a118c6a0a5417b86510c96063c52549e786ee04845084751948a279c3a892a70c261e843b7906309fa43b496d4a458aaa279a3a8d2a713ce29bc2aa84df0ea2470a50fca43092229624f3ca4517fa29741478a1f1546291498e92a70be629c494c80c919221c2c3a586c113ce12444e892dd16552ad63a590ec943f29741478aa305ee287c14a80c9031a) (q (ReplayFast.packedGroup 6 0xcfa28ec1db1c021024267c0151bde01940b683e5813a197219fc1db1c02383420480151bde05b4032804b013a00841308dfb279e099c8c38df921c20b8408d846b07ca380c66793dc861b043c0ed80150a8609bc88b93910a6e17a405b430b84c609a46fd8df9279e07c456a42a7802a37bc1318dff04c20aa46fb41db80420e341d38e0482e343548ba40b1854607a2057c6a7067e1b54351912903360aa43b981db04ea0c2a00ac021015e4f7c00a8e0d04ca37ec1378df7016202b46f882711bfe09ac6fc82e1279e05c46fe80ed1a964ebc074805f1be619ac18e8707061902c60f893d2815f0054706826f1bee09ac6fc819b04ca37ec9e782711bfe02b46f880b1015e30ac285852f0a3a380470581f327c60a9c0ee401582e202b46f88065016202bc61580151bf6097c1308df91bee148435f85350a16442c9d58d4b03ea382c267851f1c01133e6fb804d0812461c04b8e05099e37ca29ac521002a37ec1308df7009a02b46f8817100ca4f0c8c393ab1bfa352c04b93d68a4302b46f880151bf6098c6ff825f1bf20b841308df7033605c404e8021221e4384109811b0b0a4f8200ac0b1015e008461580151bee148470085350729148600a8df7279e4eac6a58409003e02bc05885211bfa02b46f8817100ca007c16081e90a164ebc3914521985607f47058dfd058207a42958520802b456c00a5115a79e145c88a8df5277a38128a3d1b3228e142c53d8e0a802b008400a84091c0a38049ed93ba802b4f3c9e68171009a02b46f8806521fa00849e08e01276200529e0c395071a142c1cb91b282e302b46f880b1015e0084043817102ca05bc7048df31bfe09c48ab826304da38346a58dfb1bee07c49f28e0117de0e5c9e084171c094f9661586cf1c16147c1ca53e382de027401082e115aa046c20093e188d60f9470153df872a38029e1c409080a4f0a29ac5310a6a17ba9eec4af1c114f6e1d8838ca5070a44941929aa17310f428b90b8a7b337fc0b98def02d24f5e0748df2a22307ac0f98df521ce382a66ec09700b1133e1bf85af22ae352c6158df70a7644440f68dfd1bea33741258247099e0ee420b51119bee142c6fe8cdd04be08746fc91110b0a4d2e9a58e02800f1b1c87287290cd60e1c003805ca7ab430c8ba53d3a756352a422c4071c02102c2018e0d1c060d5c42253d1874e1a628a3c1f5228d4f3e04d80991be6455c6a5469d81321b921c4c69d0e520e229e6ce05214a352a8efc3c323bd33b68528e048f7b068465a46cf84c616f46fd45b7872e0e4a0c4c50b1c0a099c6fc82611bf609bc706804b19da0b0c36790fb0b6e16f42c28e0b1c0614b47008389072e4512006c31d0311002e0b9804b0552002c87e9137225200440f1400b801600343de53cb84c2098c6fb8dff03360aa485cc1e321aa42e29e4c3f107bd4f1e0cc81ed03b94f1637c805aa787380c96e8e00a7830e6c70284bf1c0d0b0e03390fc85730b0c15c93bf81d237f2161c0f11bf90ae670282a31c0e30ac9d58d4b021a0b0416182b91bee4efc7008359074e0e329dfc08907361024706826b04ca37e46fd819b03e2076c657c6f900bd0d4e1a98caea2af03ec6fe51198d32380256ac06722311df60b58ad51c1107860f0877d21ca00048ab53bda1ce4eee2de8e0aa2b707cc0f581f11c1637d46a590e71c09005628b840921f644a41c3801522b5451e28783fd228d4ee60bb816f1c12120c6f843fd800200341fe53b78d32380a9dac08702e637bc07393b380be352a16fc2df1bdd4eb69d68dfca76337f49d7c0ed01e2352c1cd8e06a75b03a46f98165193e37c29d5c0ed1bf9148e630924c830f11c418e8169030d1476291851ca7530eac4224c9b98b6326c97153a7886630ec63c53a5969e2c3c1818ac4a7472b0c5a5830316154e764dd899d060626aa35dc16708760362348c6910d75451e0fa91b29ddb125c8a34b3d80260e123a8c7511679364e5068993038a2ae2059c0b30249361e6c9939d1dda361c6c9939d1dda36229d0caf7155e0c0c59a539f91ce2344491539d9b2607e40fd81ef1b29361e0f98d86a73700ec03053999bc60e747f24c718b2e31c29cbc495197941ce80a9073201d4e5622b8432a72716ac81c53918bc217ac29b4ccb8b3e332a911c49724453bb60fa81fd03f63bb29c7c5a920b9411e24b9046996f32dc6b4538d826606129c5c62d0b2e1264362533f8b2a4cfa8ded06319a21dd42e591bca71300842149387824a123293ed27d20c54e1631d935b8aba4d6a458c8b1092e2f428d3c18b0192325a08fc2fd00f616ac08f80250502469c1b952ab85ea4aac10c8b96a55700940919300979b18d43198afc90e3125424c8870938f4aac4e38bcca70701fc12d52a9a55222d42498bcca70318b42c99290a6ff0a2c05d829ca6fb125c362537b8ede43c687885d509f14de6130853881af027c06b419d832e067414d41df832e07b40ef53778bfa33dc916526f91de296c0dd8980979f2f3c93789eaa6eb06fc41b53738baa0a6a9b8c71f0e8d4dbe090922aa6db166c52842ab85564a829b0c5a326c1431e86384f4a6d70fec607524982e639028f5c59b0b3a2e1a620c59524911d5e2fe8c4085a31824168458d8eae0f342c685d323d51d5e2cb83cd09221d5a9b4c28904120b9a611c4e30b62152c6114c33a2fe) (ReplayFast.packedGroup 6 0x2360039118802b001c70083570d9e4f6c705400f9c0a001c700800f1c1a10149e88e02801f000c0068df7279e33b46a581f1002a003c08d4015801605c2003c00b000e023400a81718572037a003c00d1bee38140038ced1a96000c0f88171279e197c1cd8e07072e1df46f980eb1bde05d48258e0882e300346fb8e05000e000c6768d4b03e24f3c005801501be0a8c0f040078a2e14440038e0c802b3814001800d1bee33b46a581f1279e37bc0cf850b03b638340038171080e382400a84c70959076e6768d4b000600346fb8def1c0a07c49e78bef08120b841cb839b087a381c70484bf082d067e001800d1bee33b46a581f1279e01240cf8e0d0a2e102440d8005800a1e0a0cfce05000600346fb8ced1a9607c49e780070a220e741358df9195e442a02dc17303bd0036702826f1c1a000c9dd800d22e63802006d34b04ce37e41378e0d0b0a09b46ff8003279e09cc6768d4b00b61ef46fa9307001a0c741538df280b733b46a581f70f7a37d2001ce051bf6000c705805b04c237dc0ed825f1bf2066c1d88417000e38348b7819f05064acc10e82a50d7e443c6d093b6854b0a0c6768d4b18564f1c8ba8df50546091c6fe91f105b5076e00181db1c15016e0018e0b1c0a016c0edc3b908260fe40ed405b80b6000c7058e05054a380c16fc3b922890a9670080031c0a001c7068409033e33b46a5834d054a025c6f982a7070e1c84887828304be08746fc819b1b410a9e6768d4b072e0e6c20b84cb1c0d0a9603480031c0a001c7068e01081233b46a5804904c60a0c6fe825f043a4f646fc86870b0a066c3cb41df85464eb46f741db98560cd46fe419f84c237dc28580031c160994706851714f638020c4c1d9016316c44b8400380b6000c28780b0813b077c01693c4800733b46a5809d04ca150c6768d4b031209846fb853b04be37e4001910b21ca19ac02f8ced1a960e7c1d48e068313016c1328e0d19da352c12f8df90006442c872866b031238042048170831316dc67693b282e30e7432f409d83ea016e1308df6801f37bc0b982de801b00b49e7805b0cd6448c6508bef1bf2099c6fb4007833e09946fd8e0b031237f40b88df3279e001c70383c30c3e105c2bc84bf0a1614947048e01013a05ac007843d01e237ba003ce0b1bfa09946fd818915de352c0b88df3279e001c02f86710d6e0ee49e78417096209c46ff8169001906261378df703e244446a54171a2ae352c0b881f1033d05c68ef8e07279e09ac0c48df90cd605c40cfc26f1bed06268ab8d4b00be001e1cd80071c0105c687286bd01d237bc154811b84e237fa003c34f2751000e6a593cf1bf60224132826104be38346fb8df90a1e07d488580031c020e7400340039a96025c6f993bf1bde4f3c6fd82611bee098c6ff82a903ea0994706850f04be37e488590e50cd61b0c294808701a6000c02e839722c5036e0968df0815f05ac671409d880e38041d88844802b12b40679138801700546f781db1c0202bc6f8800b0812101c2008e0d1c12380c7028483207a37cc137826504e237dc6fd8dff214a44bc6a5400b833e06246fb81db1c0200546f7811b013a05c47068517001637fc13182691bf637e48ad910b1c0a1b1c3948ce907ba380a04ec19f031237dc0ed8e01002a37bc04e8087279e37ec153826504be036c7068df90d36145c9ea4171833e06246fb80151bde0274138826b1bfe37e40b982a91885046e0cf81891bee046c70480af1be200546f7809d0906380c0348171061638341388dff02e60a92185c171015e37c408d8e090906380c235819f031237dc0ed8e01002a37bc28b800b07b237fc2c282691bf105c60cf811b1c1200546f7809d010e4f3c6fd82a704ca097c06d8e0d1bf21a548e48170833f06246fb811b1c12076c70080151bde10ec703819f279e38146fd84bf054e099412f84a71c1a37e428b917521ee05c20cfc1db1c0200546f7843b1c0e046c704819f02ce0ebc6f9419f831237dc0ed8e01033e37fc131826904e237ec6fc8e0d00ce066c28b915b0f05067e00a8def031237dc154811b1c1202bc6f8819f00d2380c24184ae833f00541f28dee8313046c70482671bf209bc706806704c237ec9e780151bde012c1368dff02e61a240cf84af02e302bc6f881db1c0211ac24187711c05046e08d8df7067e076c700809d002a37bc0b88175087a202c89b4171823637dc1308dfb279e0a8c00a8def02ea076c700843d003e06240f4411b823637ec0ed8e010616383428b81db1c0200546f7809d04be098c6fc8dff055205c43dc430b823609946fd411b802a37bc0ba81db1c0210f404e93cf0616383408d8cb286174f3c00a8def02ea076c700843d05c3145c8ad800e8237019c1358df8801f1c9c007838a815f046c0578dfa82370c2c058c2651c1902be9e7830b1c1a02c46fb80151bde05b40ed8e01013a09c41358dff1bf20aa417080af099e046c203846b27b90c2e0588df7002a37bc0b6806503b6380428b8409061a37ec9e791150a3a352c154830b1bfd0c360ed8e01016237dc28b80151bde05b404e825f04c637e46ff819b27960b8415490b908761da47048e070d7e4384702914b0235001600290b281630cfc186851f003e02c4267451f83b63804204826f1c190c36136830c867f4f3c1308dfa861b37fc1868e0b0a4e)))) (q (q (ReplayFast.packedGroup 6 0x3ee4498c9370aaa24c249bd0c11262156449b4039807242b403040d98876427406c417382ce05cc76f4e1d80c601a470e50eb80ca43aa1c4c38901a9445617a82eaa22317ec900510b80ce018c0348e36a20b2cd413e89509f2710ec21c8f929f8b441421e84391f8944167e3843b1fa9438631985ef085710ac87050f7831a0d12870c429004902de2f480b6a1ab19041338258a1a73ddc21d8e8ca19f10ec7d450b991c209e449350ad807206841b781d2a13b10241c44c238bf2308a844c03f03a5420e24a9258a0f718c458948878132012420490b290ef221c43b44f989ba06fc27c5067893e2d9a68fcd1f0c193a2e17982ea9cef05ac0ba8e76809b419c773404b809601347455067896a3ff27e0c34711ee06f60dd81bc9f5b3f047d68f4894171914505505587a647849504c5da2fe08120a1c143092e3172813c0b518f210ca80ac43708723a82600d0a1004230025f9d24113ee16645f94e3d8b4238f277cc1b30d653bde2ce87b09ddb0d642a044f98a9213e2774c1111c093b6e2f9859b1a0518068418600988317cc6204e39a29a1b82717c27d249538362fe911e9c1717c488245518bf21544307456b8ad643e2704c2db020d38062c98a6e989316549ad44798b3614da172c47905c9221e700888682df05bc0b68ea294bf312450b40b7816e297a572cae5092e21b2703c97304fa2d52702c30305c9380e2aa8a509c030c0c4344dff9db616f47744dfd851206fc6334dfb84a6099c6c34df994b621640bf8a229bef2d2c2ca8b529beb17f45504df38c062b22116c49f045937c606190ac9bdf18443d3870d0ac20e826a5c0dd1ded0cce0b283329a7f167c98f4d1382ce0362676c3db271133a62cc907a99c712446894cdb83224ca2330c4f10cc1306e24b8c1a87a710041e94ccf8ca2470a33fc7350cfd332604c9356995f0244998413182624a5a647c063261d095e2fa825699130bdc84e4c7d85f2463a633c595266d317e2fa9318989b18148df411582de0452621c599267130be2d19196985712546264bef8b2a47fa595c29125352b5602190888667024c9c6422184424d42194c3290666192a536c5df22f126c622c864d09a1211606680c514bd1ef60bf8eec8f7311848c892b08f5f1ebc14a46f788c21bda3d7c5ab217d1e5e30291cf04de434a3c7c4970cad1e0e2118c3a8efb1ecc1e4477185ae071a3b4c42325611cf621192608e4f16742df472383ce06c2383c18d08b24baa37cd01d01bd1b9622c901d0dab42ac4d88432854f194417d8c8f054d1afe22d8c3a8d73332430745878172161a289c5ab186d138618182e5026246ea0e3c56d25a902ee2cf92bc80ef2fec2d88bfc806307ac0cb804d044a00c403186bf09c2446c35c80170a2601dc0e3828b0932167405d90768d9f01c424c902704691b1e2d2937c8d87019c8a046bd84da0baa353c54f25e51a8e91b8c888d1348dc63e4687837e48dc68a419b8336336a32fc5030ae9197601a81028bb317f42dbc5f12305160624a88168ab705fc4894537837e14be2fa86c10c7a1c2c379852e8a6b168c0e2876f0dd614be9b984f68a43058c0ad82f721c5147e0b381848a3b0a24595435986b20e32267c651185d132e20384b5086e0e149b8844e894f1c84336838501120162251c303163d0ff60af803d02b90f96021803f02c10f66024915887af195c2e684f4878716842cb8bf4875f029c093433f837e0cfc15043a988d2181c31343678b9a40ba1a2c2fd02b90cfe69684f8861b06fc4ac430b808600e4084421f8932319a006c00d1c7e38bc10f8e3885c3191432483408573166c5f142a78ca20bec62f42a58b56104a116c4910b2e0f343d78d12842708b40f0c5150535077e2c9930c83b716c42a685be823f4154969411b9ece0aa47574113876e10ca06dca610226177c5dd811b0c122afc2fb86110f421bac06d85a924e5036e2ef80db0c122afc14385f71776046c2ed8605022618443d086eb053606cc3d3870d21f2150c2b5896116e64b4c4f882fd0c96194c69f80b903b62e841b3807b06f2047c0b041db8b3a45f40cfc1f70749044e5f185df14c22eec08d91210f421dbc0ed40db97a218bc5dd841b0bee17c406d879f0c122afc53082870bb21e843b781130f1e1cf40cf8be303b7166c2aa817709f9067e1b7837516e64a3c5d085610b3a16fc1f4858117d105de0df896082e3156c27e411b889249845b941138f46036e3048abf0bbe1dec80a408d8b560a5202dc5ab14d900562f585dd0591003e17d8344801b00347b782231e09003611282211df1002e16d861f0209001e06990cf0dc900160d083528007381400780071c02000c0068df719da352c0f893cf000a09ac6fc800b09462b52005c00504e237fc1358df919da352c001800d1bee07c408d816900b60e5c6f986bd0df24ed2002c08d000e38040b880151c0638340468005023609a46fc8585001a37dc0cd800f000633b46a581f10016442c35f910f2392084c16e841307ce0f5c235811301b5001600a8e0300d200140038e01011a05c62858392800b003c001800d1bee33b46a581f1279e0124002411b9bfe05dc0b48e09209637ca046ce0d000e380400183b1277500560038e0125ba00340038e010006383400a8dff001e37dc6768d4b03e24f3c285808d072e0ff48a393b920cd) (ReplayFast.packedGroup 6 0x17f49c048659572125c432432fa7120cba983d38117e94c16809913388be44cc21952258d6648b453c5219a4322f82903c6310c5a245a841d12d160932769e38ac2987b274c24a89f097972c1424a8aec96d32cb41818aec90bf217c24b849915352d66841893f092e20aa547ca8f132a16544cc4a8f8b32168c560492d8b322fd242fc85f092a218a45ad2c1116918463168ac6865f184419748d385fa3272456c491092a2f2a3bdd22504a918462b086112796150c86b84e726b20da41bd9013277206cc982932d240e158c49646118ac2492c456856111a600e49ea924b06ea0a549ec8ad724722a3c5ac84230ef617f430892070f421eac37e871b163e3cdc4e248d391a6158492588ad915a4f525accb59260e2da2469c56124960dd49e693d5052a2b5c9e99239050e17f417d80390192062c0ae816311a6043c64f832d05ce041461e86fea79b15849e691c727b219449e985fd27aa4a4422180c9279d4f669e985fd0ac24f348e38563125a4a429eac56124960dd450593d4a7af02e48bb53d58ac24f4c4e28561146a15848e385f1279a18f437992d312714f4e2b0932ca7a34d8c84649c3a7a226f42cb89c2a7a316642d28b5e9417224c24c8b60915b139c2a1845b115a1afc1b490f906f6177c55a81a125c122b622d80c91415226e456849111352e3e2498b8e939b273424a89ea95cf2c0424a8ae6941719240c68a0b0f36058a996c03926594f3e838879b22014f362c9859f13854f2e3058930a78f2d2c5fa89f916164f1610490729443288424a8a1aa7870da455a53c18c6218b44d3516784ce459a021c03f0086058a9dfc34f25c12d6624a848f0ac22d629dec36927794ede3289036926b18b45fc490fa0264ee2469c5610ac6234c49a8209121d4e261b7933686c7008c1b14039a66e00e41b7832e926718b44b8436380420d8a197c561126500e699b836f266e139c3048543276e435c9ac836906ea4b849de80390c660f8c9c44327864e0cba9dbd33706d24cdc9db85430c82139c30492e103ce4ef6273837b27194ede99b854321f2139c0238609039e429c9db53bb86de0dd420753b99be245da9dbd09d25c14ed606e84e8925f05fc5be492d925a111c4975225a44a0962165c5eb0bba0b2a166c49f17c90b2e166826d059513ae2758df0a767117c899908ca48f0bec92353b1820e042c01bc03700c131ce22d8c72a75f2d945b8536388464d8a9d6c8bf13f201c45d3524f84ce493a9d5c04102c54ea631984230bdd19fe0a5867ea72f04446385391892a29829c6d01319214e2604782bb0d414dce9b8843306ca37c29b8c377202513b627784ec908b17a4422843289db17a42768df10865422612a908904b14d5e0228432a66f155499b51e7851e0c4c8f3922aa2f303248bc46cf8b4a1b3a899c3611be10a4e1499132a6a316747e24941892a0dac4a0534b836645ca99cc59d272d4cde2b18968a57b18b45fa4889a57a2224445533184e648ea994cb71092a2d7a992c2fd263f01ec0af5319a4962e02987c45b1595492e5bc8adb946a166c9ad8938951f2a2c24a8a8e95af2b6c24a8ad69ae7492c03d929a801f19440c7800e950719446b942a7831e0a9a251d30d09462a0a565c18d02c6057419690b50209128e98684a315954c3656f83031529086e0d6821aa60f12445ad52f3892e16da0a2c14508f94b568098432a57b124c24c8b5891131244444486b90d6125c56d4c178412305a959c377004922364468499092e2d6a446c88d092a22225bac59b0b262dd294dd08d0866109c5514e8d89ba1a1a73ece8d1cfa07dc6b65259a4b223a2925d08d0866109c212812d249549ee096934686b749ec1ad5297893e41fa939d22d1a5649be0d980b9246549660e288d2a49744e41be4765891e1d92920ca2b145948ce64b923322e548e65168495145148de701902d14dd475617e91d49ddb17a42f68eeca4470d143cd507da0fa1afc064845b031a136426a804107f602d48c752018bf616da27ccd2d09f1050e0878142a10b1dfc3bc469982fe44ea333c17f21d1126e289866088f31a642a041358b4a1d6208cc55908f1045e1468e050606199c8428321014604d408b8119093547fe2d58c7ea20706fc26e82872472440a81dc303207547a61819222a3c34e1423c51d58b5601ec12d51c78c5a2dfa8cfc5790a11318e17b8c6298a7467c62982190855001e04c8006a387007c10c812c998f47a42b08cc70e4d26462718990a37f0a1c05c911ea37716847e2510d8ca20bec88651b38b264c0a7b2cf231bce07b47b251978bfa48ea8c8c1ed1d0545fe8358459226144262d88d3e9fb70bdc884454b8a9645fa7e5c5a920713d567ed8f550a223f2a79bc3031e6e403a8c7c15d19d6056a8bfc5f922fd460e3b786eb26e634528bfc5930b621ae27e2c62f238d3a967e28ea49c1b0a1c706433f89ba0cfa8bcc45f0a4230ea8b9c2fd00f616ac12e4e95887a3a528adc08700b145663028624a2af164c9b34eb1887a3ac28a5c1f71b3d3a8e7e28ea2a28f0324082514189ba151427a5139808a4c9289bc5f323a944a62119018961b2c349278c9ea24317ac2f0853d04de4e42677ccef18dd1bde30386f6a2331a9c3c585c0a22f16cc2df50ad815210bc56a509d89d606842844bcf979e49ba7bcc5851ef13b7e9848a60926f)) (q (ReplayFast.packedGroup 6 0x4e042fe860f0f421bac69580b90ecb40fc9f2430781920bb439e40d18bfa0a34197860f0f561c6c3168765254e17643c78873160203444c18df9227503469c4924b0bfa183c3d5871b0f3e1bd43d386650e1a1e84375828726ee34ac0688033265e0c1c45993c713d521ce3c7862d051a1d94953832f0bb217f4307879f0dea1e9c332872f0f421bf414a8af310fa0dac925911727c226443f18983134a0a1c9bb91f7055e4b44068925e8f1f0cbc43c47658bfa0a34197860f0f4618b42f8887910e642ec52d8a490eca1e3c42c47658c5a03243b28a530eb228f464b8c6502f247dc50a4873851a21cc2c9932e90e70a3419788790c5a28649ff836b2496164c2fe860f0f421bac695836507ce4ddc01982870f561c6c3cf86f50f4e199438686fd24222c0406883071166124c09e8bc9022e428c43987c386020ddc9554307a8121f0c96883a10b7e221c1d240d1860e03441584a198bfa183c3d086eb0f561c6c31692730b26494490848ed9a5623b462749cd8bfa3344441c88316c62eda441c44916f122062fe860f0f4247cc2f890c927fa48c45cc8447170d21f657393c5139921e62fe927c851b220c440828d065e0dbc2fe860f0f4221e41ba8a190892287443e9231164128662fe860f0f461e842f88593162a28642118b172716124c5914b1790f63f1443f4b158b2618b49854ad18932176250dd39b15a128663759177143602e49c58d2b109d21e650c887924620dd458a4a1ba2ee0dd405c8d2b14352b4622d843321560422441c881051a220a547c62d09be431a441c32f110617f454780b9207e33445988b1b27c611249c04a8f8bfa183c3d086eb151d220e2fe832f0c1e1e841b58cd11446220c9188b26951f3344a0849af8c5a4fda440c9af051a0cbc54785fd163218343d0862d0be20dd44408acd8b261b12547c28d135e0cbc58c862d27d62d044418a218b2650224d7c28d135d26ce31687f8935f0cbc1b585fd0c5a22043fcc5930b6d0a3614687f90d071a0c4d6c64713470bdc83e47f9865e0a34064860b05da1cf44d787f90892492a3fcc5fd0192182c176873d0c1a1e843b786eb151d1cf60c682fd02c601e464b90690d7d0bb60c684651c12327c0ae815b0c8e0bb4675868b8032037a341c18d0192116c1b7815d193e0dec34142b393461a2a146c5fd065e0a3458c873d23b90a3619785fd16720acc19785fd0c1a1fe41ba8593164a0da43d386650f421bf43d1832f0be23f1459b802114660dec0878121004a2b4414682e7040e08244d982fd0b52072c95782548ff30dd431685fd0ff2164c948928b06d20cbc519810f0242164c2fe860d0f421bf437587a70c5a4a445108495245a2b3458b9369135928ce2118a32962f1994386821d074a1b8c2e247f98c5a2c5c8798b1485670cbc2fe8b3924960cbc8f98593065e17f430687a10dd6288c9168d2b00660a1c3fc8b310f3e1bd43d386650e5e1c349f983a51bde16fc2e2869d03ee221c33580d121ca43141594b39a35e1cf639e876f0ea6418c1b5836f164e2d045988d471671310e31693dc935f28744d78c43166150466958a22a3e717f46684f37a02617b49fa821903ae47cc88a49a7a45a0cbc79b940d25a6269a79bc8df1e6e245a4b2c96525a627d2896c59b12c921960df922c8677184c3d1862d0be244b4981886506762404a0488268677137c2ca81bf0675503e09e8d2aa81b17f4916866303d634e2a05c277135d016e74f805aa813125c9814a8f951e248c4da92d314452a3e87f88d191a24e7c0dd8976907b0cbc2f88a8f0d8a219441e93612259501e03883eea80b27bc5be89cea7e348bc9f8540389261244450540190ae1762841c295210627c29ffc32f24ae45a42ec53fd90b24e2c51e53fb90ae1b129fcc4950bb144b6425878f14192bce4eb912d15e54fde2cc937ca7eb404c10c90cca78f04f489d4897a78e225a9f9c991166141c622d9070a46317d49c551418bea48c26f9c5fb1be50886048822086cf171c1b34765888e1d92611c593184531ce3288c72a1ab166c8a04cd58c864352010c02119a938760328e1ca39717d48e54c358c5a30d21ebc5f307ad42ce02490b2a6cb16549b2521b892e486a1ecc09907b14e9e2b4879686cf18dc1b341db8b26076a04ec1ed0139061e04d81869a4b438c9d346e381321b8a2c6c4910b192a963188d24932317fc4c84a97952e125455253f19e6e2c1a9f7c32f15824d844cc53ed8b36164c56049a78606269a621c28718854fae30987a125131dbc83149c7938e418c94f9288a6c70f7c9b153e9885e17ba9f3caa1093221a29f2c8bf09262f5280cd0190ec122c6458848f092622e29f1c88309262ce29f0c5fd0c1a1e9c3329010907b20f424b8992a7bf2a7424a8ab8a7bb44442db53db892612645c952c1a58222d424c8b9ca68f17c432b85b70e9617242fd85fd09ea2a9a631c18f2202029c9a34845987621142ef83ad0a79314e22b90708973436c631817900f212e424e8c52a7b303241a24a7d8c6218b453e4b01976e125c452487390e6125c58053d5914a12645c353d3974e4f3e24c88be928325044ad53cd8c8a191c12a50718192194483890a519b54f2e1248080971f17f447f489b913612645c7538986d6495a417d389105e20aa9e3c48f113120be248882ea7131264249893ca65b) (q (ReplayFast.packedGroup 6 0x3f12176c0a3051a0abc53784a1065e17f430787ab0e360bb414a84b9117627d434c8be0897317f4197860f0f521d149b089ef108e125c0bf836b16ca12f2250c5fd065e183c3d086eb0dfa1e7c37a87ab0e36269a176c0a3051a29bc157922709420a5417644a1a44e0cbc9bb85fd0c1e1eac38d87a10dfa1bac9f8832f13de273c9e093f8855f028c5a380a3051a26dc197936114dd0a36157837501460a3415784a10bfa0cbc307879f0dea1e8437e876f14de0a1c88f80b90f464ddc0d9860b0be20dac2c18691207e45dc20c83770f1e1e6479b93190eae12e42798bbd160e11242704757892604e47028afc8d2329bc14385fd065e183c3d487450f421bf488f860b0eae4c648fc84e10d222c0a3abc5fd065e183c3d4874514de0a1c88f87570ff2166c5f0888323f51d5e1b2832f255204f43e187568ff317f4197860f0f521d142ec91c723f21fe48fd8be08ff30cbc2fe83d78c1e1e843b787a307ad160e19785fd0c1e1e8437588bb10ca20d2250ca6f168e17f4197860f0f421bac4328924855f12842fe82af065e183c3d086eb014629bc69580b926ee06cc143828d0f3e1bd437e87a30be240fc8bb858306f61d649ed878f0bb2167479b8b931dd22ba23c7cf371de11d6644f9351115d160e2fe832f0c1e1e843b787a30be2160c9ed916909730cbc25c93468b07227c45d91bb115d1286157832f014617f430784a106de1ea43a2828d0b06227c5ce82310d23125c8fd4583855e0cbc05185fd0c1e12841b7828d0f521d144638be909cb05fc5b28b7c89730f5c99a44a1851a028c157916905db17f4197860f0f421dbc3d182ed113e2e745d1849707ad0bb6176849911690bb62fe832f0c1e1e8c3d086eb14de34ac05c87a90e8a1dbc2ec85cd05da1284846844309ea24bc5f044a18bfa0cbc30785d90f4617c47e287a90e8a2ecc98d844723f50bb61eb88ba855f0bb414680a3110a2ca424c859d055d0bb614680a314de17f41978b43110a0a1c88f8b291666111c2ce832f0c1e1ea43a287a10e762d0c24c8b7d02760fba157c0a30bfa29bc143832f223e16dc05c903f16750a3605185fd065e0a3430787a10f561bac38d82af24e629ba157c2ed0d060abc176c28d01460bb42d485fd065e183c3d5871b0f421bf43d182fd14de4ddc0d9921f175a167430585f11f8a2f3415842ed81462eb40518a6f019217f4197860f0f4617c425083c31f8a0bb4221908d17b9128624a8be885db0cbc30787a90e8a484477892d909722fa2146c0a316660a345a1868301462ccc1468b43055f182c183428d81461ff43fd812f0bfa0cbc223860d0f4e1ea43328745051a2ca41ba80a3168e166c19785fd0c1a1e843758a6f247609cc9099172851b2df497b859d02d6171425090dc83371264248887e81a312542db40a381a20dd40cd80a301a217f4197828d0c1e1e842f8868306de0abc9c5885508922142157ca37089228a2146c28d06de4902146c44b24d5066e0688375065e0344051819b051a17f430787a10dd634ac05c836f0c160b6c50d428d8bfa183c3d086eb1a5602e4221908d051a0dbc118428d8bfa183c3d187a10c5a17c42cb938b1f8a176424a88aa846308c42258449170908c65ab844716b5066e0688375051a028c068868308860cbc316823125720a542ec85fd0c1e1e843758d2b01724ddc01982870f3e1bd437e862d0be230ec846841915f22d443cc83031c0a403c15784e5281a02840cd4231865e110c2fe860f0f421bf49bb81b30b521eac38d82fd243e1bac69580b9050e1e7c37a862d187642341bd8f3715f21fe20e4cdc31b9a16146d240a381a20cbc05181c90d060dd42fe860f0f4217c442e938b1485072605180d1051a0dd4316832f0b2650042c985fd065e183c3d086fd0c5a0da42db8a391466043c0908e05142d045e2bc90d68147034427885fd051a0cbc30787ab0e361e7c37a87a10dfa1bac316860b0be20a1c9bb8d2b036602e41ba81c90962116c341903f22ee23b41b483e306f608c490880a32716124c09e811715c644ec79b89c881474ddc0d982870bfa183c3cf86f50f4e19943d185f1014622847e2886f20223cdc42042318afe0b6c7d841c981a20724996837524a50726146832f01a20dd4278860b025e028c9968231039218d414a82b18b52194c81c4231851a17f4197860f0f420dd4278812f01464cb431d87a70cca1bf43168231052a0ac43ac9082856340444d04231865e0dd4278812f01464cb430585a904622be432990be84630bf42d4860b0ca646820e4cae1092a2bc2051d3770bfa183c3d086eb1a5600cc143879f0dea1bf49e283031c0a41cca0682b1014606640e48691018103462fe832f0c1e1e842f880d104620bb42c1878f27fa2924224836b24951e3e2fe832f0c1e1e84375862d1a5602e481f87f911360dac9258449114a124c5d84583865e47ca176c5fd0c160324176924b089233445df4231865e08c4440836b139908c622185fd065e183c3d0876f0c5a03248468cd111060dac2c989c70b6d03462fe832f0c1e1e84375862d01a21e3c43992a70bb208c43b280b91a5629a2118c78f10e64a9c068845b0bfa0a34197860f0f4e19943d086eb0db218b464e823111da29a2118c18d01920bdc0b189f900d634fc13c8583046121ce3c780d10c160c1c53485fd065e) (ReplayFast.packedGroup 6 0x46dc62f9303270200cc60f85c50132015c2f3866b19b2439413390c51985296e19788af081e2d6469e93028d8f23bc8b086c694a722bc52946c79196209436388ea94a7103c5ac8d052605291e7868dc703ee3df251ec36f146f028c519c41318e528b613b88f69457164c2ce8b5f08962e7250ec73d08922222445c88b0892228a4dec7a30f4217c47e2938b16d611245d9487da64e21f436248958b3a167c44a89bc943328642258a2a94374e84251838327492866523844914590fb624c83ec942b251c7e2895893df06dc9bb410981be04223e3c5c70f8d27ae10c938293cb303c63e49d193a62cb45d491091759273e0f3872304d229724e6c651234121c64388ae49343167c2ce89a0938f07d479a4995932a42e24e1c4e9036243824dcc593225926de2f781b12025269e07d92f4907b20f46ea49a59066366c0f58db2932b09f44ca422f845e49a462d48b58b3e22d24ccc55913ed23b601f93ca8ebf1d7c6d6447791da11da483c3cd120d265613b89b892cb24642ac8b08816f17ac05b493d8bf62e3a492c59f0b36236a48fc1bb10f1241e64290850d4d156e13e855a907f50249488495107d23b624784951279233e13c88ce91b3404c8bb48d5a2ee0dbc2f4919e916b09dc35c48b38b3e16744e848af8b3e167446a488391062a8a456c593235922ae7c68b808f4b17cc3d248a18b9221e2441c0411105225622589ca8b5b0fe42d648878866177c46c488587721362441c08115452206287850d1e990c0e5828b4506062afa436c86d17c921fe326862490fb124c43dc497171921e62f9920890e7450c5ea486f8b622fc2436cbd9093e2f0a0e4c1c92019214620984d8908f01c4636475f9ede07c4795411b9fae046c3af4841893247b241ecd790552368a3acc7591f691ff632791588ff71fec28785111f5d1fee79f850d1e951fe63fc8fef1b2207c478047f99e6a452c77a42239dde38c41118f2683931fe40f881c88ff33db47bc8f828f872db48338b728f3300ac01480028b0b36a46f585851bbd1e3e8048f730b0a3fe23accdc507363ea23abc6331a651cf65c1849311291aae4568b91091e2e6a118c2310d3312542488499115508c631d8231112e50242498b8c8d271a4c24c849110811a4e41f849313911a463488499092221ba348cae3092621b22d2c5fb250e124c24888948337066c591849310f5160e42e849314b113ce064873c89cb108c19dca3306a21232183c49309222262176c1f721650ace2fd844718590a362ce8a9e8147028c1468ac682e305c4341828d014605c4305830727de29ba0b8c0a3051a2aac14680a305662a7c55e8a87065e17ec223860d0f421e9c3b7866505da18ec1b58a9306ea17148088ac104e626649a5817085db028c14682b3153e0dd4051828d157a111c19785fb0c1a1eac38d82b3153e4fb4051828d150e29bc9f791b724de317a159c0a3051a2af45438aab0b3a111c483428d8566028c146868306ea4f9c1764305a1ae072c10c852b03610bb6197911113650ace15980a315850ace8889202851b0acc1ba828c85670a3405184f306760bb4051862d065e184c3d087a3107a0a54182812f05661392182c63b08d6123c5598d9320590ace37e86eb2512283c4ca8a79240a4da496b82090142247c060830505650cee176828d01460cbc19d84f386d62a3219dc63b067613cc30987ab0e361e84375863b0192160c9198cd10366283c5598c652449160e2fd80c92466466c55381b314a113ce30987a109cb1dbc8318a84897309dc67442ed81460a3417684b906da2a32176c0a30c5a0cbc17684e51572165497885b689cb111c6218595154d0bb6051862d065e4fb4981428d81460cbc14682ed10be0abc1b783691466043c0908a8d152e17ec30687a10dfa1bac42f863b09e6283453b8c2726d21acc10384e5132513ce31d8495140e29cc61393690d66081c4c784e5836616a417e825509c309cc8be44b9865e128631691b285db0cbc051828d0c5a0dbc54691b2851b028c197828d10be032454b85fb055e4234221927d27bd0abe54c8ab0851b028c146862d065e4d1a146c5950b2e2a72051c2af06ea028c5378287065e0a342fe911f0172183c3d182ed055e17c4341903f27b61d62146c28d06ea0aba146c28d25720cbc2ec80a314de0a1c19785fd223e02e4176903f25b10bb617680a3051a29bc2fe832f0c1e1e8437587ab0e361e7c37a86fd134e26dc969892485db028c14682af052a0bb41ba92c085db028c14682af14de17f4197860f0f421cec375922d052a0bb43d48745094212e42d2822706ea0cbc98b8bff113d12e64f7884702fe0dd41b789c308965012250c5fd01460cbc30787a10dd629bc14682af0f521d1414a873b05da176425092d30c5e25540518a6f065e17f414682af0c1e1e84375922d06ea1ea43a282950e760bb425086ab06d228cc08788c70972501c5ce44b997fe089460d44a193de211c1ba89cf06de1392176c9b71686221424b837516521a4ca0342af8bfa0abc197828d014629bc1439377223e02e417684a1097222ec81f933517a6124c953934689730a1c19785fd223e02e430787a10be24d84423903f22ee279499e841909261e64279934689431284143832f0bfa447c05c860f0f421bac3d1818d21b6259419785f126c219844e789e5244e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d41b7829514fa067c5468613260613943d0810f0dfa0f64539849514ed0f661ec8495153e4da44c743d9957a4da44c940d1940e466c0688a0c8657125463741af951a184a09aca07140625d45068a090c6204d206dc36906f6031410c825506522e5a05ec0bd07de036c2fe832f0be2183c3d08477035d031697d8ab52026031401241afa42e1b14317862d12a9036e06d8033004205c41f7828d0bce0dec1b4802506de4d6405e81ae860b164c25041af88463bc419785fd05fa1d5c30787a10b52182c2f88579242e1b140d784430a5640ca0d7c2fd035e12544a3428d8242139206dc3ef017a00cc06d832f0bfa4ae414a8eeb08ee16da104c639092a123c4e440db80660fbc05e832f0bfa4ae414a92070b6e183c3d086fd09ca043c47b8bcb184e25c410488e2817b0fbc1ec80bd06de28ac2fe92d9060902f61ec83ef006605c417d828d0bfa0cbc30687a10e7619a42d492d901b602f43638305a51e346206dc033051a05c41f783d9065e19a495d85fd0c1a1e7c37a832b0c160a1c18286a10b5205c40c5836f27360bec305825504ce361c3fc84ff0af210b49ec80db197617ba182c36f06d20dec97d8f370dc213fc2bc85ef060a0c5464446e1a5f64d6486b84e9156a031606288d28cd317f430687a312f617c495c8295278218e433489c9091e3462334c4951a310f6614685fd065e0f64221852ba37e42321ecc03306f6008427484230c660fbc0b882fb051a17f4197860b0c1a1e843d3873b0e1a19a42d48fcb26b20dbc1b4840f0af200940d780bd0d8e2d841ec852b03551b1e2c98bac817b167424a80bc835f036c0d782550d4309cc5d0859d22f919a695c897b052a4f042fe8c3d1a3118e64f08fc513950cae2f1808f26b20c045778d390d4242f419586848bcf16a4274807918f912862ce8ae8851b0cbc2fe83ef14864e4414643ef8d0600ca146c9b314dd067e2c9828c82fb164c2ce889e80670dbc019417b8b3a1712041c4a114dd014e9c58a6e806728f40418a8d0106110c0298a3d065e17c42fe860f0f4200cc515817b0896471c44686c482f70cbc2fe860f0f421bac2f888991a5602e4846887c80670cbc2fe860f0f421bac04184430066014c51e859d02f60cbc2fe860f0f421cec2d483ef014505ee9318698810700cc2d480a305f20dec9c18267147a103c041832f0c261e9c386817b02fa2a2c1ec8593153d05f60bd832f0c261e9c38680330b52028c17c837b2706099c51e840f00a6020c0be819f07b30e948be81f703e23bca0bec17d0b262d7a0bec32f0c261e84375922d0f4e1c342d4840f074a009c0fb81ed1e860cd4799417b865e184c3d0873b006616a405182f9147a05f442f817a82fb16740298a3d02fa067e8e3888d259d05f6029832f0c261e842ce87a70e1a1bac04185fd245a067c91d40538106028c01982f9147a215c0298a07141a281480b844b0f421cec2d4832f02f716740bd4053947a286401985a901460be41bd938304ce28f4207817d065e17f430787a90e8a1e9c38688570106179c3f48a290cd237bc25e83a502d6101c0298e0122fa0f640fb8ef28bcf00cc51e85fd10ae028c2ce85a9065e183c3d0873b07df0be405ed331017905f619785fd0c1e28f442b803301460be451d87a10e7616a419785e702f745f413980bd84ba01ac1f740838066020c31c821d147a028c18d832f0d8e112c30980bd0f4e1ea447e87cf104e1f3433287450b3a2df497b87270b8a05ec0be840b0dc11b1e5ac91c71256167436340bd865e17f430787a70cca02f413992170b8902f619785fd0c1e1ea43a287a70cca1e843758083147a103c019863916b216a405182f904ba01ac19692170f9220ac3e985c50b7e34ac05e92cf097a026c8a68c1f02f642ca3e4c32f0bfa183c3d0873b16b20fba31cca3d065e20c4480893f0bfa183c3d0923112bd020e51e8b5900660874051831b065e40cc47787c90f9623a441288e511d6184c2fe87a90e8a2df40bd817d0c261ea43a2859d22fa38e46634033947a18e449e8273065e17c4019844b238e223404188171515020e225888d238e22542ec4033947a103c0198639127a020c139832f107e210c4c98a9b10c606dc0388e2c9087110c2fe860f0f421bac9699317108520fe2f39197141918e61978a3d2572254c01988fb081e18e441f4953865e23ec0198a3d0b3e254a4bdc5fd242a4b4a47dca3d11f5254e309909312a524f60198a3d065e24f495c897b107e294c421c8430896471c44685d91319210e4218993139612642fe91130bb202e4317908d13c1294e51e840f04ee06dc77f483f881e184c3d086eb12a6294c69b883f2605294e42189931396126469b92ce92f7103c19785f110ae23ec677827712f2112c4c0493d947a103c019832f0886184c3d086eb127a4ae44a9863992f6110c30987a10dd6254c3d386650b8a294c31c883f90be17f441f4a5388864c0c62f8d0503ee040460f497b947a27c24a9c1b725a6217c62f493d888623ee197897b10ae458498145e78b3a28ea019c033147a22bc2078b59065e179c363862f0b8e17448e3911f017234dc846844b12a51b1e98185d91202112c47d45e7865e17c447788e90d8e4762019c32f147a110c529893d02020cbc30987a70cca1e84457840f16b2028c18d860b0be2296c2bc850b0d8e) (ReplayFast.packedGroup 6 0xb2c1689227037a0cc415d87a70cca0ca2198c367187a14bc4c542d185a20a9a194c2770b890b2e165800d054d0b8669690ec85970b840de800d01a20ca41658367066214d4420885c86631e8415d432981a206f41b392271092267456889d285c30034168ca69158627bc4fc42cba6c2290a15dc60f26c2466a15ac27704690a9e471896926c223da0cfc85d00e2290a068c0c9054e034466d413591c625a491788f681a300d407b910080670bec8d0400d8c1600cc006800701a2139c2d4856b06f60da409a82c526b2067c17e8aef0462103c32983811f9508c6064930e833f00cc00380d109ce0dec1b485a90ad6067c0818033000e034419784e706f60da416292d90b5215ac11893030b3a0ad432193bd19220a440f3842d04724e6c3fc859312850ad660786fa833f243c10a8290826b139c1b4837b0c6a138409a419b85fa1d5a068c36f000e00cc19792b901a20aec0cd821b033e040c22182b5019241f43238aca833f067c15a80c90595067e14a819e85970ad417b82be856b28742d282b50c1d086e319842316564ef20cdc5f10cae16dc83685cb0bf625444ef92e3149d03461978033000e139c95c819b1de2184c3d086eb0f460dec1b482c501a2116c10d863f1a16269c34b42c58c66108c648419b865e00cc006800709ce4ae430987a70cca182414793a925b24c0c9d4863527d2066c17b8295057f0634989420984fa233a003c36f000d045e1b4837b1832008427493a881a317c49818af9147208246188476800f182c0068007057e194c06885a905fa15e41f740d18c160afc1978007250a183c3d081171de217c495c86c5251e0afc0684117822e0a5215fc0070c160afa08bc37b06d2045c06242bf831a032435f852119e216a446a40c7818e4eaa15dc62d13cd0ad62f887a3137a3f1444542938bde13ac219400786de001a0cdc19b0d25001e00382bb001a0cbc942860f0f4e199422182bf052618b42db8a1d002a27442d482b4857f4a1430787a70e5e1e842f889e70c5a4e2c2db8a0b1152264446142bb86de16742c98293971211245af400786de001a0cdd0110335001e19786130f4e1cbc0038bad17162ea44c88b60800f00cc19786130f421e9c33282a30be21674003938b26ce230a003c59d250a184c3cf87430f4e199438687a10dd629bc5e288c717f22dfc149838309324dfc2e783a3088210fc62f85c502ea001a15ac42305ea0dec1b4833b27060ba495542afa3f24eba149c703118d0a0609184e484b718b45e241af8c6218b457a414b8b2616745c4412d8836450206dcc992456099c096400d86de003200ad3d1211a0d449b1400d802a040c0068651002a110c019841309b209841988339058e29740708432801b0054221800d0296036c064818b1a4a0d120b8c2d30192062c92380350219003631c80330c1606bc169800d0c92190c12d4103a5d205c45b9400d80660054081860b035e0a04134800d27360ad2006c60b08860cbc2dc8579203e003469284e509524aec4ff89e90f1d0a06019860b035e0b4c17083410c7e096e1bd836904b6139c10dc21b05224e3212dc5790a124ed415741af85a618d4147922b059644a4651410385a614aa00ac0150066182c0d780db2736096c16980c903164f6485a810284b70da41bd86330042108c2f38c91077906be00a814b946600cc14a80d105f60b4c064818b02ba058c85a865c826b0a449de40d186d206ba00ac01500660a040688c0f273616a417c825b09ce18241bd83691832099c9d492bb029604d2068c0330502034495c832f1de228cc1684281802a0a04019801514660cbc95c92530652097c64c41af895a0f7c625412da3ca0b1a00ac033002a139c30482c505f606bc2d4825504ba01e406d836904ce30649d482d30192062c149812d068906be0198015058a06bc14a82fb0192062c0b18035056b0dec1b4860909ce30649d492bb0d024ef410d8290835f0bec30484e7221a063c00782b506260aec13493a9035e00d415f8641136e328c87183fc858b0b142d482f9181e0972280c38d0a81138631a821927190b160198015065e034477882c525720b469299302858b00cc00a80d109c10afe328864b139a4aec340429185221c8a10dc60904ce09ac776821a81a318241478313193248ac1338b0d05a10056019860b0c220bec06885a904aa0b4c2bc826726b209a400a40d181a218443058033057e0a542bc85010c8a18fc28482af0bd217ac2ee821b06f60bec0ea931101ba0b144e190b48a03184417d80d10b750afe17d8651221a003c15a82bf057609a42bc83ef0c820dec28089b68c23184431cc5a913c91846068852b0c164ae40688033065e0b2c92983288a572a0c17984e1a34a128622d8ccf27a212ba1f7c5090bc6192a1ecd2bb011d0ef62bc935886533bc49428c2c85970bcc18989e305c217748cf42af859614220d7c18f18c649ea0cfc699143905c62248bba826b0ca419a82c881a30b4c01940bd877a2212019c033017a1a0c308819f065e17c406882af0d8a1e841b781ae81a30cbc05e803302e20bec0cf81350d0616a430880d101b60dbc2728a81035e043c3d086eb0dfa457c61380b9040e423412a844309c1036e2d482fb0c6a036a09ac0bd0066067c19783ef052a29f409a82af26060dbc5464135817a00cc1f78295065e)) (q (ReplayFast.packedGroup 6 0x211623081b1072e103c212838d0b5e23ec285842701be064c14a837d0076011c3b382650a86149c1298031040e21145f7895e923f2fbc53781bf129d00c61d78d371f3639547af8d3500610ebe9ae8f1c8363108c47d84af0bbe1184211818d075e41ac2a1901d09f605e421285ed0bd226c40d89373082506c60f28c4d036216bc13581b303a20bc448f89230ede1bac91690bb09fa29a2491c7130f1a454c4b490e91695247e9f691d30ede1bac27e9225141d24765de8c711761243e4918277136923ee2308005884a177c2f4836f0ad24b8421385ed0bca1884322800522e123be51a86b315bd23a60e681cb0049067e0cf898a91bf22547c848d79eb210e474348d597ce23540fe81f51e5d23566d881f31b3107760278069080243f2018c197006207ac0ee46438c864e7c51181b71369234e7c48f5103e23742376c6470c8a1bb41414883a11a10cc2138882837706ec92c487390e62efa468d3d720ed233e02381d2918717d40db9126917715942e244f989f243ba455c5f5224d1bfe93f86fe914303244d6818d02c51b7635386dd1a55227e3dd8cb4913306cc3c7440783821c7c21e8407167a44fa44bcfa3112b3e4c74b84371d1d21164228895112e07ac4d2843b1acd225e6c6843b1ac9225641981f703e239e2445ca65095d2116422843b1cf646446b54885a02a3a9243fc24b050513be27788d704f22472277c27d281508be13a822e8363008c27781b104d6313243ec2a5050521ee0f98db690c7099c130825290bf049c3b04845934a3bf2421c60710fd001e1ba8006908333dc15046238ad2188a41fc27d04f2236a418cdff1dcd0a4610c82909057117484543bd893a0ef240bc3691be11fa61bd9012835b414c0d647d38c5e4a5a3e7c369121d0ebe89483af22ed1f3630385008f9712641b58ba48b1742142c547c989c630d23e3d39920011e3e1ba800c8f17108c319804725bd1a5e2a686968eaf167c67d932a8527108c9ab836918320a4a391c4a90bea3b7c6a047038bea23c237ac96d0ae63c12370c2830dc10afe1b589ad057d1b86498857b1e091b1e2ac883681b70c4c06d46a186d62e52280c64d203506ee0df81bb12f10d4e0df920a85931bdc23086070c4e15d427686470c7e191493685ed084a0d4c0f3850105910d4e21385ed20260d4c02086fa8d33053412c4697a2ae1e2c4c841ad835a4e0a340c8ab17f50c1e34c83068cd32fac24a8bae8cbb17cc64143ef892e123c22388a2860f0fbc183887a8b9f18cc21185cf06ee0a3c92a464389e2234231cc21926a918462cd85c48bd7097c0ea45e78c661482280c2710a01173e319842319da2cac95942bf81920afa2ddc45f01924a6a2c3c6eb0dfa13aa279c36b09e5157608e905e8a57028c220c555025214ac8d384410ca204a4295849b20f9110622087a10ede10b6831842c8883184c30785fd088114ae06881b30a5615742c3859b1bea40ba2c3c5a1222240ba2aec5c90baa4492295c0d10366166c8cd8cd2803b008c00e44eba2be161c926447783a20342220cabf088e2aba21fc5a3123d0d1e71a85171c910cee7e485171ea504a605185550252165419d83470bfa2afc434849707ad0d1e668812886770cec09483470b560be44e6859507ae33442fe9287092621a21a3c3470252466c6684129867610b42d588c70252133c5f4859b092e10fa094d2b7162204a45f4860f092e1102094c2f920ba2734094811117b910b62788a6f254e4d849ad88de868f10b41a39376885b4d844ce433b89e2155419d842d08ee10b450385fd066206cc30787a109d31dbc87f8a6e88ef1574475442d866206cc2d08e031926168419881b309d60b42198c00d085a0cc45d3442d8b3a0cc4068800d085a495c23b8039169613a42fd85b70c1e18b43d4874517c222ec223892e89d30034198859d01a210b492b8477169600e445284e9176e05fc874894a885b0cc400693cf001a0cc423b8039096216745df85fb0b6e18bc534842d01724b6c29545a583b2298a295d08d17a9146e2da851a8a43108c59593b289d317c438987150f8e1b12198c4e90b360cc452144eb89322172274c477007213a424c88c7243a3342274c5a100720f5a23bc0d101450f5e2f883d70b92171c68644419db61e8221fd11107ad10b670585c70ba2447a1f7c699112d0a462778290860f123c18343c388be21121dec59d257d0e8e17e8d72828b124c0a242298c7608a21b3c5f522050ce60b690ea85670d9c8f042a7888e25f20dec2770d9d034619781bd001a034415382b3128e31245d642b387864d6c4b08971092a3102153cba7257a2f8c92883c305650346068800d054e0ce40de833b8b364d6c4a3883912e21264620433981a200344b482a7001a2e9c1e192bd27a647bc68c4331a6b6251a159c2b3177d0a9e62984f2837b0034534817191ee29bc8e0855d19a1034600682a702e20344913803926c24d6c47140d1801a0a9c0b89227007223dc52181bd01a2298424a82d186ce22842db40d181a200341538171007223dc0de83671486489c2f8885d0932415c24c836709ee172468c4171854e00349138a6912d227e40db82d10662494462f844302e10cc606882d1801a0a9c9d689f914d225a40db901f05a638a2165d24f19310a9e0069337054d0aee2aa856311b50a9e00682a7001a) (q (ReplayFast.packedGroup 6 0x100c0b58069116a461c25891c907a60f9c20740ef873a24b2057cd97012e029472f804901c63d04008840302d601a423981312152267a03ac2a51e8a01d405780ef1b2d02be0718f410022029472f80490056025c02c80af0cd501d600880a51cbe3a1403a8d970056025c02c866b080e24b203ac2a51e8a0edc0bc80751c620fec0838b66854b0844008816b014a397c25a8385044700ac110ccdd0cde3aaa108c0a51cbe04bc09d8165a6d638c2008c0e31e820044200895f1e7d00460088f3d02d2038c7a08069014a397c0b28e31005e024c7a18211070a01241104211878a3d141cb82111b2e0e6c227421182ca38c47a180a51cbe024c0088f3d02d20f147a280e31e8201a494e8f3f009e0e648c38f492236439c1118c0282cb3d1c65c8211072e3d0c3cd936b07f60592108c0111e7a05a40718f4100d2029472f82111b2e01240158097044342c466e42119e8e32e47a1879b26d60fec1dd816585fa0a94262841080233d0c1c28f43078a3d14008839b125900460528e5f00563d0c1348f2719ba19b488d80111c6204ec11082631e590046336868d0cd6448c32d8097014a397c015804904d23c9c18080e31e821e6c9b5827104c608740978f4b201a3cb46d082c30422328400881650eb9113e8b18f3e878b3d1c7a183c5082e12fc7a143c5876e3d0a071cf43078a0edc071443189060f821e2c0a5227a3d0a199c7bb11b1088e77782251e5a01ac12f8222830b0fc43dd40e387e2038c19e8ed280eb029472f813b005e3a1404f868f00e9041e74280a5253a041c79f9295246901d60528e5f0276024c33d86b500ea147c1f384b107761042071c0e31b2e0f1420940e3814a397c04b80e30ce21adc0c2812f0276468c7184185882a12c425f818502d63d1a071c097014a397c0158059072e104a070c46b07b902962188f450192132c258895f1e7e013c7a1936b1c62018c0528f41080203840718d97195e02444bc866b0ce210dc35b8f47098e3b4c60283331d6e31e418b891d1e79038e070895f1e7e3d0c2188f450776038c4a78e8481c3257c79f8f4308623d141cd8384814b3d0c4af8f3f08623d148528d9707363d0c8528d9701924dac718895f1e7e32bc33886b70d9a10c47a280c9099612c499d844f1d0a10dc05280e11e8e452475b83331da5257e94e8f42870b42946cb40138e3e07041c2801301a9132e7a18415125a257c76984311e8a0fc47a0834d12ea038c6cb839b099612b47a3497987360aaa4bac3f11e82257c76984311e8a0f9c742897507323d24577810a92eb10ec1a684cb20aa2b647a3495f88623d141fd83f11c623d0407980e11b2e3a144a9c39b08760aae1558cae929f10ec5b3493d88d60f82497c65b195d24b694e8f3e845f0bdc14781211fb6417c1808207045d24ae6748d270db50b9e0b0820723e908ae8af86e922560a2417e91d522e6081c13982e70456043c0bc931e924709ac29c491f83a20a0c7824793836e09d431d878d0f2a1b64375871b046a4b8c1508c8b05161e4a33fc6050c410de62c98c3486db0de41b6867f07f60cb41c0467f80c2247c33f808e923f0fc41c0491d82d21c72487c59d208d13ae03d88a086ab17d4318859d1dee0d5431e912b02f21bcc27542b58b3e4b4c0db86ef094a0ad247ac5f51a0522d604b87b6913f164c2ce8b5e908b3f3c4228dce910b2214751485f9dce3b8c1ce8d84908b0e6c7e1483f907e23d2066c0cd202520fe41f8a672532262241fc96714ce27da3e1c92d13f11c8e19785c48d7b181497346238c7a490c2db45158c0a15d2251c6050c450ebe27385690c0a4b84137838d239d0e8e2a7827703b230cc96941b184ea06c21acc27703610b262b188b483770cbc9bb40bb837e02ec36d906d0e964b8c2ea8d14836306dc67485151861049e21b843d1d5d00c623080310362049c34f86470591049e0d8803108c223ec09383a30325049e21181b1095200c447d81d1024e0c641d783590376128c3e18f1686b306c420b8358875f0c6414184a910e64e8c1ff8f8a86b3049c49580fb11f607442308283084606c42549163075e3f0439142c9a536064a093c8fb03a206c423084230bda17a42f285df05ae273c35e93732736103c1ac8758806306c447d8427084617b401882d70dee071c32382c9024d1af60e8828309521f0c7bf8f0f03760ffa093c29510bd00c60d88425084e108c2f685e9006220fc17a8761024e313495a86bc907f06c414a81928e4721cc7ce83ff907e243a018c8fb0362108c2f685e50bbe00c442283ff0e45211621284230bda1a7c3238371202609c480c8761172e470c14a472382f2108c2c68b7916c21f0c8e385a1251e41fc5b9458d8be617d4517403191f606c42308423108a163401885f30bea1c8c2228a48908b0e5c21185ed0bca177c1ffd0b7082e0ffc046819280630e5c49580fb084a0e340d8846111f6108c2858419081e1d9c2a1852704ca227c01883af0b1a11142d7819305ee0a540b08253021e081c48f891d170d16361cb892b11f61184212838d0362103c07d8767113e09942d784230bda248c17a876104a6043c103884510e62e645e4858d17c1211647d8461036210941cb838d081e24ac49180fb0ece099444f8253040e150c2d7884517de2ee2495c4610213109c9cd8108924703ec0e88bcf075d) (ReplayFast.packedGroup 6 0x1c543d1860f0b8e172c2fd80a501262f3c3e183250e261b1415f87648127110c04940a58dd60292027c3ff03a20a0c77d8ed90c860c9438987150dd61e8c30785cb0bf6013c052c0b9053a2922027cce503a23bec221804f179e024e1b5908d244e4a7c362404f83a20634027403d80ae15ec1cb857301420ffc03a804d03a20a0c05280af01760b6c01e8092813b0eac77e409387723bfa01ec643007a06e446d81c311e100f61cb80bb02f2142c221803d020a0b040498097013a0ee47994093877236d201ec0bf0126025c0c08db51a9e2f3c01e840d010102fe1cb80bb01ca142c05f80cf01a635ac6de8db30a4e1aec6ca869b032e430c0f140d38a16337404e866b0382034c2938f970d763a6a069ce830d763cc2067c50b0a4a14b46de809d1e7502fe1cb80bb01ca1a1428580bf1ad6059c06c8db3076236d205fc39719ba19ac1cb80e507720eac7c781c10e3e16bc28593330d763a441a892831be102ee34281790a16110c0e88efb021604346d7802d012e337404e866b00221c7c293852d1f063ddc20483870696032c602842f1a9502be0bc844303a20a8c2fe82db0c1e3bec08687a70c8602e43328e0d2022260a052c057078215ea02bc0a107fe01d402681d105063c147c08cf90c860b6c15180af017e015c05d8e99019e03dc0528e64819f07447c080bb02f2110c6c3810503ce03249b9833081770b040768d86814b06e40bc850b088647f4067809f055a041434a869b00a21a3486180a501a6183c05d87a7130645ac0da81e30405034e2fd8c6f0b3e275a02bc2a319f23e040e88f050886236c47889250386015c6dd80f701da399474c809f055a1a54346894b0bf616dc052c13d0181015e0bc82a31f02014404b80a500ae041474c866b0172059c0e08d1301a617ec145911e817f01d414183ff009a07447828643064a1c543d1860f0bf61c5c332901113ad02be0e88f05015e0c9438a87a30c1e17e44f9934914c502be15180af017e258c49280e2817f074478280bf13e606dc53140bf9f0236ec07b8e6501da3a6415686950d1a027c0e88f0519f217e405d86771c7e0cb41b580348177167c556813d0b6d02be0bc8f8103a23c1422180510092025c05281051d3202e40b380af03ae099c7b78067017602fc4c18a630b3e038e2fc923a817f06640db89f30bf215442a5911f0f4e1b0c2ea872f0a3502ee4b189250eee17e42da86b8815f01446c38f3912c631442fc8662814b0a8c1608acf1e7102861ff804d00ea4a9c8be4075809a47f4498803905b60aec141855507fe33942aa80390ac6240c2cf80750c7a1bcc09a407592820afc02ec1d1009f0dac198404d809e01344cc88e0809b0a0c4ca81d1107e1bd43708efb05b6013c6568cab17e6013403a805c809b32548fe863d20522a94026871b0dbe1bcc1038965199644ec11a82a1051e0c0409d82eb05ee1b1c45e40758142156403a82bf106d01d6249852112ad013e14181d1132a20fc37086f517e647f402780a5132a0a0c03a8a01132a0a0c77d82db015e289429a9060815f25cc2328f0109620a8c1cb850b195a02bc24984550e9a430c05d852114ad02ee29a80bb0d9245d40ff40afa5920afc42d40a5932a074441f82830dc2013c5f991fd00ea02863e582bf117901d66558c6e809f0a0c0e88995107e3bec37082db195a32ac37a8bf323fa0174360804f0cca27dc194896680bb1484350404f850607444ca883f19562fcc8fe86c10a5e01343329011131101364938a2502322d2201fc04d2001005e6cf887b1bd1004e13293788023257c0088ed30026039c0088ed300263cfc6cb8017073603ac7a24017814a397c0158f43015e04bc03a80e31e823cfc1a6804f00223b4c0348cb905564a842538e310e521a340a686751d6e017464380a10132005c05f8f2d036a0cdc777803f049902be7a1807500223b4c00980e31e823cfc0738d9701d63d144bc816480eb00447698f3f014a01d47a284371e8e3d0c846903c80eb004476980eb00273cfc0088ed31d0a01d4009843b01fa3d12009c07500263a140718f411e7e02bc95080111da603f47a2839915de3d22057c0a51cbe038c7a0834d08021c8439291c90a520f549248f3d04e209a480640759d0a3cfc0718f41014a397c6cb802b015e03bc03a92a081df365c79f80111da63d0c1cd839d1e8a477c7a440af9b2e004c7428f3f00223b4c21e843b1e8e3d14057839720963d0a057cf431e7e004476980e31e8240f4057846b07f60f4c718892f0e6502be0088ed30986105203ac7250e5214a433a915b1c81004e7428f4307ce3cfc0098e3100ea365c1dd841280eb038c7a0807512a63d1203ac011015e3b4a009ce851e860f9c0718f411e7e10040088ed3014a397c65c936b029a3adc0b680751e5a42946cb802b0132004c7a280af876e0cf2009c39b08760164009866a80eb4dac020824d066d00467a18011015e3a1407780a51cbe027c03a839701c63d04201816b00d232cc04b939b1b2d03be21e892c815f01d41cb821101c63d04008840302d601a48528d970092025c0578eb701de3d240988f45253a041c79f846b069a479485a88b503ba12c424f90fb0716142c2bc86190f5e103a098c04901c63d04008840302d601a425a88b4820f4a7479f80e31e8201d48528d97012e01241cb82110022)))) (q (q (ReplayFast.packedGroup 6 0x92c14985f5021a18a42a186250bb6422c1fd91c713822a5449c859f050e09dc83b832b07dd0fee32786290a0a092c14985430ffa422c1fd844512de27ec0db8f0c87f72aa44a689d903730a1c0db81b91e120e6c78643ef892e40dc1ba889c870b0a1c0e292ee868347fc207424b8c9e0be431285db1a661ff44b7864f0c521ff42ba83710b7218942ed82f92046469449a8aef02960abc2a185df086631fc256848710da1aac1a081b303a6068c12581c920b62fb21a0c4cb1e1e07b46e4433387be4e1a173c277108d0abe32786250bbe422c145862885271ff4535425b8022052e1368261068104363278625017244c2081cd771bce10f46ec40858be61c0a00ad071199e31cc25782e707e20052026c085065e013412d810d0f1e06cc1ba814b02050436042832f178a31045df404d810a110c08685fb065e01342e892d922c2497488f410d88920434140cb7502bb0dd444f410d86d60dbc8b44103846a293a063c427084a23a43c7409d85a6036a042c103013a3eac042409d865e043424880c702ba2e2c2fd8cd1013a4e144a1415d818e110c0818085025313c40c688a1135a1afc06484f307f6057433080b509a5031e063836b06ea0a02063c085020604a40c688a1135a1afc06480c720260ccc3c781cb19e104a61b7810d09222e9a086c10d065e4a1c668809d270a2552086c103010a043445086bf084a109c5ea878f11d233c2086c36b06ea2de42248bb0810b04a4042810d0bf60a4c90188c68527124c5ee85fb240504360948085021a0a4c249928724050a4e0948855270a20b2094c08502520a4c45188a509220dd439e42938932124c5c18375176104a60428449025222241b7889a82530dd49f2410d914e124c5d940858252279c0428443065e423405c91bd2382480a042c1290206110c197908d008a030c140878f06ea0da43e785070a0a005450588e90342133c22489df010a22a45c5807101460da4319821b052645942dc810d17850a065bc8449177d04a63198443055e17ec846842306d60e14022836106de0cc41408ad50bba04a2162c63b14a104a631d93d30252480c162854717f10abe2218633211a108c1b58385008a0d841b783310502009456a81a70bee4f5431d812924060b142a38bc08207110c08182af0896111c1f7840916cd0abe08188b10206110c1978633211a02e420482af14c2383454691bd080e1e3c14981b30bee2102204c423211a18cc1b5836106de0e1496083310502495c56a85f72405040e22187830205101e9388b788207040c1b5928e880b41fc0bc816300d62cba19ec33d1201100e8838dc487ff1acc58243f5823224e21eacc8d0a2a140204acc07012a35521e9c01f26e50f3e14387891a550f163029096877f09f408c859b0966244a1dbc5f30f590e2e01c860e82f709f40bd4389865e183a1c3c4dd10ca06fc2a48d2e870b0dac00a403d8b26153c01e43638b36155c86f411f8242047a1a6c76f037e43c21a5c60720d50d1e2b4906a867b23e40bf8826866f191437d42bf8be60afa194d18b10c50bb61b1801c85cf41c425042d1805a0bb2118c9ad04610afe2ca8a8e8577167c61c42ad892a3402155c02b11420dd467842a78626326412f800e854b3234233901d25d630141e3904d0d164ec2145c19118e64d5c8268c04844f0b4c7df4225892e08941138148849b011c1be42358be2188a108c369075d082e1b683be819b03340b042038b2e34420eec5ff0aa64712037c59b243101b61e68597022241bc291915f02d21bbc37486f10e6241d489586af204211ec61381470ba6107c210820b00de01b42c4840b0cb104fe0ee85a3038a09e411a85f5027e0a8409d8141079d04fe37986eb0c7a1c4c09f913a83bb07142d185f50db61b7c252906d0e2e0a8414d913b0ba204f431e41c384be49920dcc277036e317497141b58b3615640df922109f9065e2ce88ba8303399c30f8e6c82db36bc30f8dba82cb09f445d4135837e09f410291830d9104c69a685c0823f108c24683f509c904361a38e568217137c3d241078c6a0bdc8f8829481fb15a433f40ef8b3617cc32b40ed862a0c5c05140eb81d6100c2058fe081d73f7c2028ff081cf138c2cb858b0a31038e7c18f1303ee373206cc7fb1f59035e7ca8f5d1d523b947e4912f1bb5034e017867c819f4d0c47288cd038a240a05fcfc112d227e40db8a688177216c46288bd10ce4cfc41b40af979e05fc32140a5907e3c42050cfd31f860e746e7409da40629ba049c2fd00f60b9c8ea408988de2b12043cdcd03e23e0a03ad20d1b99015e2cd90de809f17d408f404d865e480201ec5b104fa4462015c03d009e013403a802b26c2015c2cd80870b923f7427b40878b3648ea02bc27904ee239a027c03d0056166c0268075009e021c02b917d0b364d6c153898080af166c02b408783a2013403a802b0b3600f4027914f010e0b6c9b68977130a09f437082bf0bce20ec4bf849305a1021e0e8804d005600f403a859b009e0a0c77d805784fa29444bb404f94a2232a01ecfc10057013403a91fd03a20a0c1ff80a100ae15cc2bd850b007a013c16d82a301263b4407a80e901f6396c73d8d89005610ec04e402b813e00ac1cb80d70a5219c402c8087011233841c483b11df9024e8fe804d00ea028402b857b007a0ffc32183250e26) (ReplayFast.packedGroup 6 0x4d6c3eb4035806a111a045c7a1103220743bf86fd0dd6000403480670b26308c2c7881b0baa1fac3ec919d25c61fd43f38635051e326410c80658fd2328a02dc001065e00660268612800310fc3ff801900021f9a00cc7d9003206dc3f5401981ce1fac2fa827900c6019c15d84a50e2e0c9436d906d04260a842e8813d0031000641080ad1026193400087c501162044249806500d2018c405841b08fa05143ad81790d62051c05c805a815b00043e2843f01160194034806310221ffc0bf81450836202a045c0e7104210fc3ff808b0c9a204c60e817f0d5e1c6487487d88117022c3fa82f5000204740568812823b022c3fa82f501ce2084000844723e2144c1f584991009039e00087c4815b111c8d0902308220faa045c0010f8a2084045881318ee02e4056408b81163074354912b233a1faa045c43f0ffd016e39f845b22ee4dac1ee84d515f63872000c00110410066031806700b5000621f80010031016e2cf8c248033006414a801900c6019c3ff87e70fea11943f540198ed2006402d808b00d2018c0738e4e80b7016c3b482bd01161da400c806500c6387c073c80b1026127c408408b8ed212a202dc01901160bf402d932502c2019403180f51c31016e045805b05d2098c1b9405b8c72047400c808b05fa1ebc073805b008e0cda073c3f100d2018c03382171c6d022e3b4808a815b10f43f5401980f60064045c08b1025006600c80ad05fa01940338ebd048a08ec13591a11d823b3c2de8ec50c363b32056c3f31d8500660568813024201ec00c8804815b204c03d808b900a019403480631022202c6158c290d49006640e806900c630ac39c87092256167403280670b1e46d43fa4001825e022c032806900ce12c4326800105fa00d49c991f101ce09140568ebb02a205347308ed708b2006426c839704460eec6d340e78c9a00d49c980e7191e442c08f84831901047e1f0910a81cf1164056806900c60bf401a91f1047a38ec32693931c9a039c72784d104d6394c08f8e47086e202a08fc06900c645bc2de8e5081cf018c03480ad05fa00d48f882411c5608f471d821d04d23914031806901ce099c71940e7896204bc034806303d6039c0c38e2481cf01a403184c71c9502b601a864d2726469201ac06900c618cc63d8035047e30fa01ac63300f6343c13483d8800301a4033800118f645446008cd6800310fc0004019829a104c97540018e0e00d408f80e7031a118c32684b1025e1354824801902a20eec1cb84310002022c03480631c4a08846a9401988c6192400c8162806b047c07384fb1036118c326806900c6019c8f8846f029e135401a815302aa02b408283c7076612bc2418e3704ce107a056c0ad0df100d623184fb02ae056400cc0350102006437c810482af206c032806300ce3854133826b1c26388c28b850f1c360ec4710414fa3e21934032806300ce055c0a78e1504be385c3f382790ffd11be8f8881b0c9a0194031806725d6055c0a78e151c3a09ac1338e231c26145c96e8e1a823f0dac073c7eb08b212848f883eb08de47c4326806300ce11ec24d857d01fa047c40d80e70fee200c15d86d703bd039e03384911002201c40683830bfe16c42a680e68937206432684f109360d6c402806300ce30bc36d874b0922200425d87d488f7129c3f1849b0fbe0d6c23d44a78afa1f7c08f847b89221f82237c45909421f9c8f8859108de1fc43f784a70dbe1e5432682790b8a26fc2a6847b0fe5129e03180670575128632689a288f703f440d446f80ca018c033919d20f21c040db84a505761f42232d19d0e02129415d444f88b2043211fc23f2141111e86c8c7a887f1084410443d98c24672210c4610219107e0348063118238ca208c497092a1f02206c4f10c1600aa1a4c349065510261a7927684bb464c12e4407804a4bec9af43fb812e026c6dd43a38c7a41dc3798289054224640db89a8868318e414a42e1915a0dd48ca403b80764b5216fcdf3178d0a2e145838c856f0eac1c642af884612ba145c3950ada4142128c25102ad096e170922e849706fc2a486a2836b099c15b826d2229052e8208766821b0b64086908b142604340da864f0c52150c0a5856f11ee29a426e82af14c2092c17d82f305f2217450b898b092e18c421f424b836a043447b81d90c9e096a0a5c1b5021a293c51a869714dd04360da810d0c9e18a42a1828b049615bc0a5896921aa1dbc3c6836b128e02c4393424b8496193c57786288497092c1458287036a04341d1818b07f6092c32787fd20820a2c143810d0c4a176c2ef86290eb20d0482582df070a4b1424388b11dd635ec83b43fba38e224c5b9849720ee44dc1f7c59d16f20f4e1ba8b608747422c602438587f2103a152c3d325f90a4e7f18fff0a2e3d7a145c64f0c4a177c314908b051606d4327908b155e18a4149856f152a0e0c48587fd2082141431285db157e111478d8fe3036e0d044ce4293a1162b0c0da908b021a3a34485424b83220a920a5c28703b20e8c008814b05f21b747b589f48373167c02741b584960a4c086864f0c52150c3fe908b037215bc1dc81d1070a27cc4cb88dd050e06d21c2c3ef120a0e144b143ef836e3c2a0dcc24b055e0a4c32786290a861ff484590410aea14141f78abb12ba2dbc0dc89ec87df193c31487fd0aea197c32787fd2082)) (q (ReplayFast.packedGroup 6 0x2e040ae8a35065e2dfc18380a3163e0a8c00c87a10f4e1eac49c86eb22d61c6c13e90e922da152c0a8430786222a5400c87a10dd6226415388ee84370dd4505415d860e2de40ae8333060e2de4191815d17020cbc19b837506f600345b3804d0366072c2fd8d1f04362b5a19bc30716f20d040ae4323860e2de40ae8b81064600643d086eb066e0cec1a0c37511190cee14a8375001a3be456b433782ba0c1c5bc833386ea48e2191c30716f22e041978a95146a0c4644c937682bb0c1c5bc8b810be2471c1868311152600643d0815d0d890c4619791c702ba1762186c32f0be2471c2c980630b6e1e842fe801915290c1e56d8b80860b4e1449c42e9836e24e2173c21903964e0a168c2831df5084e36286370c5a084c53742bd9c021acc18242bb89ba4572159c3670c6e0e1a155c59d20fd0a46317898684d7145c7d440a583a20292126c62f235509162f891810031090612480d0847f423422f824c80db1674036408b8846022a11dc4371d61013e557804f149d07fe4428bc303fe3d52119c6eb0c621acc9fd423187fe2982111c8f30d662452110c3492671086e1b480c4837722640dd4213807201b2106c62f14e907fe440833a831b3f6425a8ee0823b167c0db8aa4802f047400b40838d6e063202ac37506de020c2738609051e1e3c0d993a903fe08741658055003200e41068213052908363d386650b3e01b4444882f04ee22ea0ffc0830c6a139c304828f0bde07fc0f187e883ff020c2738609051e1e3c0d993a900aa00e4165837503fe084c95c820c8427182c155420d8d2601b20ffc3750c12020c02a84e70f1e06cc14793a9007207fc14a830683ff4ae403641e383960a4208bc36d271d020e02a84e70c1200643d086eb0f1e06cc08b81e305360a149d4837500321e8437581b30d6600e44d0808283c71e3c0e58117036601549de862b0c660db400c87a10dd61acc3488305007208d208bc36f022e0dd43c781cb00aa00643d086eb03661acc3048039060a4ef40f182fd0b52139c0ff873504b23354047826b08f107fe19685050ca9078e00c87a70cca00e4957411786ea01341b7805500321e84375878f03661acc30489a1022e317c1188af881071a44036405586de0dd402a8a4f146a290c51388f708921674997405580321e840f18651010616a417c820b14de38044e6805514860f3450f873b07d1020e0ff804d010507fe3c781ff03c606cc00c87a10db229bc2c182a7040b23dc4c584b9142d020e01c808283ff18243c541e38f1e182400c87a90e8a298450c837503c61e2c9848a39096d078e530837514321e3c00c87a90e8a072c0f184b7147218cc9de41e394c2086c98441e180321e842f886c50c5e015200cc039003101b611a85c70ba24492000c00100d9077600082d0833b00043db418d8002267a0c3c0010e3905b68dc89bb04fa238a0b4c1bf1271058608c81bf262905668c5916681b70a1c13c88092502036a0abc7e9102e10ca0aac36d07b1054e20d865c829f06dc173411f83164f62049c0930e2248ca06dc1e12015015e1a08c88800f25640038b6d06de2f5452c8055156e0a1c0df855918ce2f7202ac05517be001c5b6805710562cfa02bca5901b62f6402b8bd509ba25642ac859b1a2a09f47ee40db800e2db402a877117bd015652c80550ac6256202ac05517aa015e003836f16d9015618682b312b1001e02b8959023e2f7c2b386130f421dbc0038bd514b206fc87f8bdc800f256408f8bdf0ace015c30987a10dd6001c02a81b3245a296202ac11f0f1e2f7a003c11f17be053c0038959023e2f7c2b380570c261e843758a5903661acc57f814f17b22adc06d8b3f04fa015206dc2d319320c4c2f580da80ab00044ac811f17be159c02b86130f4e45ac10280550f421bac35985f90f3e1d0c397880f23c645ec33185d50bae05a41889199176a267c0ee840b211d053e55b86090a16047c5ef8153029e1e3a0a9cb3f14b2256413e811f17be159c02b86130f561c6c3d3916b0f421bac874916d02a305a444c81ff0d660674188820d03c5053e0d98959023e2f7c2b380570c261e8437582d314b21acc57f91e719320c4c2f5411f88c2047c4ac810d167e09f40a7864d01fa2f5452c81bf06c5053e52c811f17a225642b2810d167e015c1cb8417095634dc7fd8ffd077e15a45ea414782da36da0a2c2f723e1047e5da8bd90d2e2f7202bc05717be11245da40578886256408f8bd50abe043459f805714b1047e4ac8443021a2cfc08f8ab7176a11145e8864d01fa2f6401e8bdc823f40745e884451769015e13e81bf00ad016e2cf817f00b5047608e81f103fa3d9a08ec9c71f49039e1ab835f0a8102b62ac8b788117429c608833280d3181c99140678172024a02dd37d0645000602d87a1015a000201acb2b2771000640e8001065e00d43c087a3003100d600080350636028c03480670b2620642c785c90baa0e2c3d086eb0fd6226414d40638c5a2b3201ac001006a0e2400085fb101500d63ff808b01ce1e8417c800108821cec0348063103200d4328881318560dd44024035806a34ca073c00108821e8408e88190b26000444c86eb0db2047c07387dc823f018c0338232823b000422087a10db2018c03388150fca167c44c823281cf48b43ed408b8ffe1e8404580ad8b361dfc634800114de) (q (ReplayFast.packedGroup 6 0x14ac00c87a10dd6090435981bf0dfa08fc03380070f3e124c122812d0a5600643d081710dfa1bac11f806711510916003849309be20d2120c171056a06fc11f852b007200643d082411dd60aec48b859504890aee003849310510916122852a856b14ac01c8171009a3bac16291da848316ac17e807b0df606cc9bd423f881a110400c87a10ede00e4216422986d611da112c487000d073e6228006825b17ec096418386ca0ddc60c818309e904a622d88a1025233c20c7d37510b5062e53489f906b225a2083c107158503ae299840101d505260c591cb0291062e31d822923ae1ab4357906d0e320a8411283248307136c9d4416b800e21cc67140c586ee031208ac5a905ea0a3c0e5821922ce4be2032c28f0c6a0192078c41b0bfe0aea033c6b322be06cc03340a1915628fc067408394e20a24589404381da0f440078375009a0454021800f01da141451b80a3065e19542078507010600cc30987a70e1a0e847fe837f01fe03c419a832710be3ab47cf80a102d637948978f6282d7427413381cf05f21dea08ac00f01da141451b832f081e3ee2041c37b001d010e197800f01da010c08a80a3027e103c18d812f0316491c1e893d906d209044748c9f0a0a00841f184a900660e346b8885f0f8e0fec0b581831b96020a021c0a305f60454076818b248e010c040411586ea003a076c78f001f028c220860b001e0ad44988ac3017e4dda007c0ed088200cc007844b158622fc2fe8497260d003e007844117c503b600791a701a21104305801d019208fc25488731262103c2bd9000801f045415a8441158617f4197860f0f422fd42c9818f05f248ec139800f0602161c0768b0a822b194417c82b508820cbc56182870bfa4ddc88f81b30172045419842b5888229a20cbc19700650a9e2578c808503153401941358ab204d20a2c1bf028908ae15382948127024c11542758b46276a110c49900db0cbc03641e3838a1a22032c1e300c9086e17a8d3282a30dd4198413f839a072c3e74115a04a45da086caa51609041e9bb8a6881b716c45fa40ad90de2fb2019c03316f605441088151146a045449c81070c9a02b48e38b79152a11640868b1f1c5e4c3406d8c37112604fc4e24115822a041c3e68150822b00cc5bd815105aa24e451a811516f22c7c0df821b0a86166c13e918320c1086e0a8834b020d04560a881070c0e0d1a083ca350066041c0a8811508422c72083c10702a2086c31f86f68437041c0a8821b1d92088210dc21b0443045458f421b96e6054449c854304362de408380ad238e193c91e90370232125c4358dfd1121086e0a8821b020d04560198b7b020e054408a821b8ad206c62308068822b045449c8b79028b166c13e91830ab2418208ac0ad02a206cc8b88144812702e4049410782a2108458f8a35152a0a1c5b98151238e04544498281020e48fc24781698ed2001a083ca350502041c0a2c16916f1041e54a828716e6041c0568151238e45c40d9923f092a0f4a08ac2810bea471c9be87130cce24e2083cb7b006728d45bf8593020e2a5401991c718ea1cbc3538938820f2dfc27181070066142c0568151238e28d42fa893916ee153c2c9806306f218f43c682070de61704139827d163e0be491e8255036623ba083c107138a09e418d80330a16471c2dc8b771272153c3ab828319f9041e58f842102a100ce08381510c9e04340568115000e00cc4498497043504560a8848f0435041e0838115000e1244249848f16c2224c2758b72822b28d405681510c66045432691f1186e0bf456f8a0b06ea2de427c8938822b05445b98423092e4ac44494107963e045456f8a351272153c4e280ad02a2041c5bf8a0b22120f9c3c94115938a28d449c81b116fd036e31a8144815b28d40568b1f0c9219041108b790c8a34cc4e282e9022a1924320822116f2191469989c504f2169c5b08b7f0bea471c49586cf245a2b7c449906d01b64d44117c121000d0456324864104422de43228d33138a09e42d38b6116fe17d42c891c7152a24e40db8305037a0a3c4498275045e175c0038491205631c445581151995088611089c5015a2c7c15a92c884eb09d4324859119360a6c18086ef24520baa15ac559127108868e385ab04420ad499483f4856b24e42d580ad0ab247443b7878d163e05ec5b0422182a216ac27891c70442181c5bf8b6108b241ac2a189391bfa046456f8a0b09220d6c003422196fe2a5414381691ed102b60568b7e829f15646fe40ad82a20b643228151015a2de42518b7b061a153c49c40ad815a054484c8543062224e2056c2b512720c1c2a78add0442053c2d480ac8443169c056414f938208845488a3125a61bbc2528151021a2d740a7888f08b20a52183c2b502a2150c16c8edc856b0c34183407180e20ad2186c5a70c9219143208d33127205440868591238e28d44e28b610bea09dc195821a860f24e41108b79146a4cfc54a422192720c1c2d4858d16f219240a885ab1d92150c16a810d088619142c891c7061a0c8c5af822116e10c8e0a88ec90a8648f456f83119bfa28d2186c44f02a10c1e49c8151247a0c165bf8a3515be0d644e2421b88b22dca0a8cb810be2471c1978151061a086c36285d90f420064563421b970205441f791c702bb14ac00c83b70f41054651a8b8102a20c145bc41518436) (ReplayFast.packedGroup 6 0x280201cc00d14e100ae4fe80068043036c05640198846001a007c27d15110036007804300aa003c026878f00ba00341ba83690041003600780430f1e06cc01580190f421bac0068ef10f4e199419780390be2028c02983750d662f2a02ec0070086003c3c781b3005600341ba80190f421bac11887a30be20af4106400d809a0034021404d808601b4007809d009a3264915812302a2011c0d183690049013602180190f421bac015800f065e00e42f88ef106ea0544045804d250a06cc118805d1a3e4df443880aa813b027496c802b1162010c00c87a10dd6003c197804d018e4c0a04ec043013a01b2063c3750115010e007836f0085008601088e8815717c40be86c480bb00643d38665065e29bc02e934d0e4d0036036802b001e0a5464c831306ea075411b800c814735ec362406d8c1600ac051800f0ca601b405580c706ea16a400681b300321e842f88233042630dc43840c78b52182c32980a300321e8437587a30be2066c1ba8007001a06cc85f820d046102ae007859d0b260dd45d6408b801a06cc15e406d82da35ec04580a280a735ec4c58a6f04ee04c2015c02b001e031c02a800f015618cc029938f018e00643d38665001a06cc01c805d0b3a0dbc019816516a6076c5a74053a572031c036805302da022e00c87a70cca1c8a036c039001e02ac06380d100321e84375800d036627fc4c592310d66212403689aa80a700e400780c701a2003400c87a10db206cc2f8805322c229bc0de820504562172029c0c700321e8437580ab001e00340d980390d664b8c2e58055011601b45888053161d022e06380ab001e0034023808b23123262068c00d0366015402e40c7947a003a055c00f001a06cc01c800725b2031c0519071280603442ce80ab1a3a284a055c59d015503465508bad0bfa34c2063c00f000e00340d9803900321e843bf805500ba031c537932114d5031e003859d25b21244055c32f0469017600c87a10efe1bac5d68a4317521acc2a581df15da09f41038c991659014e2d882c880570dd4007c15d00a622fc05580530072057402e800f03a2006419887a10dd600ac0688007018e27e45348423091a06dc150814102720fdc70840c78156017400780190f46057495e85f1018d034600c87a302ba4af42f88493018f1f0c32b402b80ba003c00c87a1015600ac003815d0be21f0c126402b80a602ac0e8833106ca108c02e800f00321e8402980ab009a0cbc0ae860b0be200ac5fa89f9135e2f8a015d0d92772116c5958577044e00aa02ec0ab00a60172055c05301560574534845b018e0cbc0268bbf0bf618343d086eb01a231cc1a190a505a6336c93a8ac281a30cbc026815d177e17ec30687a70e5e1e8422d88bf17ea028c9188ba706d64dcc019801f270226449f285cf17e1031e0ae88bf17ea0cbc17c82f501462c2c0268bbf0c2635143d0879f01721d4c8468433000e4f940f08419022211f42bf812c815701340ae88bf065e2fd45f192bd1441014e029803902ba2fd48388be3018e03440078ac31a2e1e843a9836b02ba02ac5d340d182ba41c45f18007091e2fd42c981e0818f05745fa859314d2014c25880c700324dbc3d08b0b0dd61bf40c588f500ce4942063c00f06d60574029832f01a206cc08340ab82d62efa029c60b0056014c05180190f561c6c3d086fd0dd6057401c8b4b14d243a403381791616325c17e80b9054206cc0e1917280a7028c00c87a70cca05741978039174e05ec5a54039815600e42588053052a0cbc2f8893312e2238c41c8599135e4bcc3d085fd0032242a055c9710156010c00c87a70cca014c11480650066076c4b740ab92e20cbc01c85f106d6013430987a1128e1254031406d8242045a029c22906de0dd400681b311ee00e402180190f421bac3598911092a01b201cc22906ea02ac07680190f4217c401c805311d500e601c8331036608a407680190f421bac3d185f105360a842e880b9043e24fc8bb903f018e001c457824c815720e401cc15d12d22584838837501da00643d185f10072001c9a88946807300e44b08375001a072c0e6842b03360da466684c1278500e6076805506ea22bc006813f001a06cc07680190f421bac1118039015504fe07680190f4617c408b81211429045e17b83e50f6903b6051811701da2584341822081db045c05188f7044203b41b581bb01a103b601980ed0ac206ba08bc0a3030608a408b813f01a108a60ae8968844308a400741bb836608fc0dd8221104d08fe47581bb11f9060e0ae8a610306256a0d7c1b326ee242a0c1c1bb120100e600c87a70cca00e4471910912e10576295815d00321e843b7803920c629bc0df897082bb05742d08039009a48da0aec52b030605745d6417181724e520aec52b007200643d08171069a057427889b907ad0576295815d047e05c401c863b14a206cc0d782f5042e11d20d7c1af02e214ac01c863b14a206cc9c2823f02ba00643d5871b0f421dbc139824506ca0ddc27a90f509b60ad4270896a856b0a3c31a8c9905e244541809129063e32445a64245a3aa090610c80c586ca03120d7c52b030700643d080392511057629580190f421dbc01c90630a5600643d080390ede06bc31d815d0a8e060c3048bf8835f090402681af23b50906778836b006611248ed415d84823bac0ae424182e2))))) (q (q (q (ReplayFast.packedGroup 6 0x8a431e8731051e045403287e9043e077c103921b031e03b2114c0c5007217d400680ab020e014c0c586c105d61c3c1ba81210452106c1e68c71026e0fb2114c0c505ea18d400c82291a6503be00680ee85d728fc026406d947e01b2173c2870099042e029818b02150b6e6af8e7105be39aa0d2c01f268a0692153cddd08e6378a0afc1ad004904fe2fa849520ee02e420240db843e057c02940a3814604fc06d83071549057e03b87c8800f00e4003815f036e04b2003c15f0b3e18d400393b70199001e00382db054e124409042db86ea04a2153c0070c5e057c17b8039024617d4635863d009a0a3c116c2790e361b7c116412982520332120c04d070e04b2117cad309a908b6187900a8253089c062812883870064173415f818a010a073d071019902061628762800f08bc17b800701ce0aaa003c0cd0c6a0bdc32580c50386001c264815f07fa08b482f92fb054e0202116c2f723520a9c101c2692601070e17b80e78bda1d82066c295018b014c06680c504d208bc015822701ce098c1b9822302421244083804d08364d9401c40e7862e0316066822f03760334117810f0056089c17b81c305d64d54142828f04460314029862f0be6137c3a7875501cd070e066822f021e00ac113820700a6137c12081c30f0a1d04073d0210241033607380cd0d7d070e1018120819b17b417b82f10432033403c901281cf039c09080ed045a041a073c7af234e194a015c0530c5a00ac1ba80550242124401c85f50d961d04073810f204206ee20d810681cf0154015837500a60cdc09084910c5a00e42fa863d0e36048c09690e902f245b41808fc520da432c1a29275009900ae19b82f70c6a08bc0158d330ca613241fe821724ca06ec82f82ef080e17b42f0827104c609b415580e700ee0b6c0e18f82866f0cdc015907109590cde8388ad920e2014c1ba836f081e0be409083cd127a3fd219ac375043e01dc2dc836f081e142c2bc8281200500ae11782f7066a00ac003835d2272101a19ac22f05690cce1228375119e16ac03d82fd04320974131935486630bf410c825d21224d52197cb2b2265092e0f1836f043e15e414081e30b5201dc2dc8d4920b9078e125857312da078c23680770b723522125c227035e04b410f82af049600e20f1c21f044e0abc0f1432b8d4e04b20f1c1e300710c9e068829c83c7078c02142af999e02e41579176863f09dc62040b381660aaa188c36906de150c1c6879685f7150c18882fb0c0a41ac18f832386d6105218fc54306220bec302906b082d0c46188836f057a04b2188c2270ab204b2186c5f31a510c1e11381bf00710c1600c843285f70bec1b7830517e2153c4b443058ab215144b742fb85020af44b742f981da127c0834139891e124409c42e980320892173d1a5055501661cb805880bf0e5c02f416b872e05aa0b2c39702c905761cb815c80670e9401942e1873600ca16fc39d00650b661cc803285ab0e7c01942c9870600ca162c44500650af62b28032856f11ac1f1412b88d604aa003c489000d0ad624580068557123400342a787b6001a14bc481000d08c6319800683cf3eac15341558c6605520eec34f056d0256139809483770bdc11840f3891e1f4a063c2f50ec102ee04c81dc815b05fc155408b89be071437f9368806b0dac019837521810036162803506d600cc15e829708b60d9400680070c66108c81f93d105762cac1c683f707e231cc63c82b5063206ec07b80f319e602aa006c375044e0dac0198493001a155c05d400d852e0aec22d82bd09da00d40568375044e0d94029836b0c12079c04592e10512150c0068c66806b00d41ba8226806b00e41b580330aae014c26f82970156124c00386350c7600d4063846d06ca0ddc27a92ab0eea0c0438d86f302460134a078320818f0a5c0558493000e00d41b580330aae014c26f863b207e02e427a87750de60b2469580c68577116c9b940358156124c00384230c6a0af414b82bb00690b2631d89d4857b0af4162c0ab0932048215ec36b072600cc10280770b720dd488e85711fe50aee2148ca4856b0c640dd8844852f03b424b80aa84ef155c019423b9fae10ec75341278476049c13b8cbe824f1434093423b847632fc21c8fec851b3d6c5e1427791ae10e42878fea849b0c6411f83032742127c44b423f9f0a3afc2398f8a8297052c01942359bba10046eb40d185120a1c068423394c2148c5824231852e1572116c053045a08ae14680068453194c0c7c2f50b52116c1ba815726ae0b9a0a4c17f02910036006818e844f00345fb4083801a020a052c00d0149088e00682de844300341d140bb801a02ea10fc00d17f5084e006883e840b003434041e1801a19a20edc00d116507560068bf2839b003483d41c3801a381a03bc00d00ed06ee0068d1a835f00345d5419b801a30820c5c00d2639060e00692ca82fb0034456417b801a207a0b5c00d08990596006845282bb003422a4151801a11420a0c00d149904fe0068a40827300345cf4131801a22da096c00d12e5048e0068b54824300345d74117801a2c4a083c00d178d03b60068bea81b7003457540d1801a29fa063c00d133502b600688748157003446440a3801a251204ec00d13b9022e006885a80db0034484405d801a465202ac00d05c1014e0068bfc809b00345644043801a) (ReplayFast.packedGroup 6 0x480e80a5000219342cd8a2709ea04843ba84990e36290c190913b14be144c4c541238a8a125c090cc4114dd047e7f9900705c237b208ec5010001045e05280010c0a140423092eb0217303c07a803122ed041e05c8142807709f401d40f18c5e124c07840ef857a03b62ce91b081b70af42ad40d18b3615642ad40cd84c20042055c289050e2a02052c421000102761538d8081170c44000408383d2007c06f40819ada370403a807788762f0a038c0b112dd01be141888509de08fa036cdbf1e0e07dc7ba40659eb60a442f98bf080c74e8c2a48c4680bb0a0c0b68f0480ab01bc8d8895a80a70b14277404d86de103a021c0f7029500e65098a6b11ee241c52140359fca3fec1708de28057000431086050295003600c91450555001e000864d045d000602a80ed009a00ac006800700020194055811700720dd4090859d0002001c03281cd0bea00d420c8019272e014a015c055000e0134000802b06ea0484091811701da010c02680070b3a00e42fa802b039a0bf41aa8cff060202e40aa8fcb165e01ac94d84cd02c50156003804d000212c402a82fd00560dd409082b1020e00e40e680830b3a08c424f813e80ab01341b7804d00ba000400380650246041c05581cd058a00e42fa890e80770b143de4007800e00ea021c49100d9001e03180070072048402180ab0bea062c8224007800e018c11580190072015408786bf03b6045c0f0819b14a901b600c86be80ab001c03181c2800f060c05280630086015431781070242124431e87b10e3641d489d817900da001c82280aa80db19140298ce3093a0be484a841309ad018e1ba804c80ab0154248804d00bb0dd40904055823a00e2026c04d0072089c029814f025901360778129022d00ee0008122806b0a24468401584ba00ea004c5ed2252417a000c01505e6000411880090ca200d4811938f009a1eec4678062809b00040048015006a006422b836126ae018c98292fb03460c54745403580120054267865108b631cc0c883f910a20dbc2d640158012116c00a4001809a002401a9071001a014c01c8651055e05ec055812d022e053c000822704160482026c009006a014c01c82af0c6a4e3c11384df0d0e04b201ac043009a01dc00480350c120b2c006862f055e00e42fa8183044100d601c8183001a18bc00482af006901368388008806b230c0364009820e013401a800905f203340e6803901da17d4162848f01021e1c08781110306047c055404d819a045a01ac36b0012033402e805302720be40e680390bea1ec40909075079a4a8c0834009803200249308009019a00ce1b582288013002400680db001200cc038400980aa078402a80cd00660274029803906ea089c1f3863b025e00d411180d1057e137c8c2876d2256041c20e876f0f1a1c242e285bf0086013408b827b0b660b8c0458c170612002202ac05501b70dd4113831f00a50156052803303b603340e68121165e01ac9234033806600348d381e080670154066809d007203442fa8019039a01dc31e86570de61cb406d822709ce16a40968327053602e40d984330a12110c2a1803303ee31ba06dc039019a07340c740cd813a033400680db007204c40a0810b00c505060c580530bea0334006822306ea089c0be84df05ce06ec818410b83660dd4113817d021504c602e818b00a6036c01c809d0bea033400687b120ea041c076812105ce04c417c8ce28263033400685f50c7a1bcc098828e81b70334006809d0072010c026812d031606e2038c09d00e102962fa803880e304840218039025a013403880aa813b01dc30482cb0139028e1b89012813b01dc04e82d30146105400c8231014a0cbc2bd893681470b4c04e80a5035e0be456c81390146014c1e6893d1f65029604e807709ce0dbc207836906f61e441c080db05a6029206dc0191921029617c8ad91f6d02761ba836b0af624c404e82d30149027601c836b234e0034498822700a60d4c096407781b601dc125833480ef036c1b7821f0af20a040ea85b900ee3c94820821f050215e40968ff3059205040db809c83ab036c853839106ea28cc10f82810af2103c1028fe681b715cc0f1896d043e089c26e81d5007204b468a83070b361dd437986b3022e036c12041d5844e137410981d103aa00e465884f710f21dd400686f3019a020c14d41a5834a0064829422580320892147c29f0366018a08ec043025a047408b42298032117c1828361044b31e40624207824a0aaa09dd29322ad04c600686cb0e8a02e40ef800d0d961cdc05c8019060a110c59783e902760f2c09883bd0449077e5be80f3045104561628cbc811f108431f86051cea17942b6861f086603dc8b185e30ada18141c09145011e426c138854081cf42240d093cc81bb0b345e140dba47a039c64c8219062648ac17a82d304ce0b1c06e934500c6011c4678369258503161ef82aa80c700e406280650bea0034029859300c6326410380db0c120b2a031c06500a6164c2fa80c5001a062c31e86f300c61e34395831b043a0134173811503be089c2d490f90ad6150c2e28d2b05361b8c05c80330453006484341df818a00340c5818f823204b208ac05300c61de4195821e80cb019406280ef8316089c077874b00a6137c01c8d150259019601c80530b26062c06280ab024616a400685f518ea)) (q (ReplayFast.packedGroup 6 0x42b4803b017e07440b68283012603b46c482e122c63bf2076d0a51dfd00ee000805b0ad202f431a82f501da0134247803b01fa186c95880c9021100ee0408119014a2d2c5df803b117d03f600082f50ad2150c31a8d3b01fa02e406480810a6e28fc56140fd814a000417a8635204610cc212837d008200c40b18217001103b605280010c0a193408e9023000e079c08540bd8002006407680fd00ce0c149ab80c3002e02f40948605258e0d941a882e9024212b2094c00101da03f40948067060a005c05e82f5046215d40969023186e18a407a804310a20e12096c00101da03f409480170aea006403393570c9a04b2098c023027104b620b8061029502f6000805b01da03f40948067002e0af418280c300324d5c11882071d3e02f40d88b2b0ae902f602d801901da03f40948067060a005c061820724f20fc40968081017a21a445f933f118d04b600092eb01ea0f5205ec05b01da03f4040812900ce0c1405c80ab053a1bac3898017009a029424b90770cce37da040c03d10b9005e033805b06d604b40988229000200649ab830506c2028c0ca836b0172087411882dd05ea086409c813b0daa09b413891a500fe1dec17482530c8a12b414581a5096202041e4801705f605743a4910f194e1d7a040c001014a0f1405e861702f2004460681c9010229bc5638b5303e2473209dc0010c0e1bdc32281ac82734bec10c9114826300649ab80a306c20dac11492fb0432098c88a412d8002028c1b5830507822f5c07b86290c4e191432385e104ba098c12f9115045104a6000846102ae045e00c836906ea4d5c18285a90396089417a89ea81fb029400080ed003208c402d80fd06de05b41418461060a4d5c0618369004a458c08b80f7214a3dea08bc00108c20dd41b7811701ca407c0948db71b6630546a78d6b0876067c4ef8b8b115206dc0de4129800204a417082df1f4a141430b81ab0ff104a60008f9105aa3e542828617035620ca08bc00106de36bc35e8f7d20820b847bb40fd81da03f4088c06706d6407c18280bf03a2041c08880e5022b02940e880bf02da0a0c0498e271cf63624048802900b219c4366816502ba10e425884ad1e05044607b8107814a05b416840fda73603c605281d1017e019c8b1816d0506024c6c482e11df9034605281d1017e05b41418efe80cf1184000405b811a019c02d883901a20a5490340d18002016c41c8169015b02344b0848f00ce23dc056836b06de4ae44b480bf061902b6000846112a202344b0849f15b2123c03388e311ee0b147de82d712160a1c13a896927763fea02dc0a50002019c47188f70bea24a4046896108c202b405c83050c5e016a056c0a5125202344b088f700ce238c24b89330291019e052893312e2254449488f70bea02344b0859300ce20e424b817f015a04541b5894680cf00040b480d1123625c42c9893312a223dc2fa808d12c2123c24f820d083618f481a906d0e0a019c4a340d1814a25c42c9893312a224a447b85f5011a25840688947055a1d0405688391a8e03b60b48000815b0ab43a2849502fe02b407981df093a041c0e740d1814a254447b85f5011a2584494836b06660b148238838816302940e880bf02da0a0c6554093814a074405f816d05063c02046c001016225a404989470b4223dc0f3808c81630dbc000864d016603f44b7828112a217fc16489710162138c09d40b388b20002049c00108ce000405288f7203a242c326836b03ce0dd44a882a5273620e44b4809304b6238c289891b0632311c06880b9016634aa068c00122ee0c1420c8493022204ac37282e51d8e10e473940b3800219341b582bb0036018423386ef0e16024c83189708127150c17d802a811b02340008443107212641f3864d0dee242c049896f022e0bec6208970812725440788305017224cc51f408d814a000432686f712160f9c22c89511072023405c9177060a03c4117896f181e00c2046c001093211646958a3f0dde17346848c590e1603d427a82fb25d50136530804d01a202cc15c8be304ee02345d080930a5e1474248822b1609024e0598be302ee2982046c0a5168a0d941bb808d036607144f8824501262c12046c0a5168a13f428e937b0eea2c1438982f726824bfc046822d13e201ec19840b3800201340598375174212440b440b3814a03445a28a610bea0dd40598ba081a318b45f440b381de2582026c0a500022d145308bbb0166034438b896104fa45b4026856917ca410416493bb000202947d48d231f1e186c16b828304360c0a026c0a512c20af45a285f506ea01349298ba11a7a03b2068c0a5168a298445c8be312c21c5c377816121d206fc09e82a081670344059896081a32584332827d032e0dd45d040b3857a09f433282b90b8900f60528a27000200f4068860508c2293c47b84ed00760af4530864d20d6047407e808f14d217cc2cd812905760d9400d801f025a124c00c83050bde03d496380b327924baa096d161236104a601e80d1149e23dc01d8a610243104c08b40d1800202941b784fb14c2289c47b80d114d1028e0519132807b02945138a4f024229a41b7803d14c2125c0bf82c5097a1dac38d90e911ed00f600080a514d600f45134121800202945358a27024205fc530803da03a284c47b803d14dd048e2d88a6e824313742a2812314c2) (q (ReplayFast.packedGroup 6 0x4ac40004187a5ca00020c1c0a524b506068f8800082fb3204000417b8d3e00020bbd065000105ce827800082d3029417f41638c5200020b0c6210001057e30d800082ab1934000414f8c2e00020a4c6150001050e303800082831814000413f88ba000209ec0a5164904ee052884e825b029418c4129814a064a091c0a5168104860528a26823b15a4000410b8ada0002084c0a5050503be2b7800081db187c00040b58c4e0002054c6250001017e0528a88809302945a7402d8c3a000200ec001181600740d3864b0c2a42b2013c0a500020124016802700a200a40238469079201141a7805f0c8a191c30a828306d60324061842f02bd017e8288000809302940008049005a017c01380510052011c7cf8f3303ea031423480e501ea0f247498cc9008a0d3c6288f870632414497d8615008a030c21791350f650126016802900be098402440a785ae0002024c02700a23e7c0628049000218140238a450c3a0f24022834f0a6202a40f280248093075c8c580ef03f6016a016c00100be00a402380a705ae00042b780470c36185c01380e501ea04247448ed5012e059c016934f01d900b60528f330506009c016887f048e192a016c0a51e660a0c04b8027009203bc01680590cd6196c891810b04c602d2085c23d0472192a05acf4f0bda0874794911503320b0c3b98eb9016a12141328ff71ec10426000856d0ade011c30b8027009209849a9826f255a09b477f8e9319923e84016817300b219ac0c38c1308163e6423f8f9c820310bc95640ef9de6098477f40a780be016c053800103da15b42b78543018a03bc2cd85c509d21e3207ec01d072903be2d28a0e819b029414181d11dfd029e02d81ed00be14fc2a186110002150c2e1856d0ade008202fc05f03e2016a02fc001014a0264014804708ba0dbc0538c0b26a607440ca81a3198633047af821d1e52033402f82d701ea032433586710ce64bac76a91230d9a1b9c238833d041e329c0ae816504fe180c2c991e9079e2092066c00106de011c9a98c0b034e007401381fd1ec6185c85640a7813200a402d81fd03ee3c7c7798361000215b4023861708ba009c2179357255a03341d582a3058209bc0538e811e420ce475a40ed8002011c072856d0c2e117401392ad07563bcc7af8f571d1200b421d8068819b06ac01240c580020b5c02340298002031462a845d06de0c140148e7122fe2b6473780cd177e156405640cd893e016c048c55917c500a600080c508ba10cc7368047075639ac16b8029087642ac72c40298002029462b80c506d6117421985df0bd217b41b880290006011c0488e630782357c30d8e6d02ca1b3433884ef0d3a093c72e409199be098447689b680530004062845d0782357c0488029075639ac2198e6d008e016433886cd02ca10ec72c82d72155031600080c51ce206048b18e6b05c22bbc6af40c5a2c6150c0238e6b05b60b640808e6c8113029459a4077808e07bc0f680f71bc9014e052831905ee222a023c00100a601dc2b7856d008e3c2c02d80891f7603140df8020818b00040448fbb00a601dc2b6812314d50226000805300ee15b42dc40779f72016c02380cd1e15011e0008053038e011a034c0590da60592023c00100a601dc7dc856f231a01a46838089193e1be430380c51f6e2b6402382970f7d0316000805308d23ed403b8fb90ade00740628437072a3ea2062cbc3018a3dec0529104818b000402980771f7215bc00e826504c23eec008839504d50226000805300ee3ee42b780c52316004474e801d08d23ed41ca8fa9087616e45e18fbb03120222062c00100a6341c303846906161efc0e981a114d901de00080530a860ea402982ed00d2327c8c58e9d002200040298469072a3ed47d4851100ed01a6000805308d2071c0628fb900d203b48c5801101de3dec0f9805a81df00040528053038e11a4062806901da462c00886270bc23ee41418265046e3eec17882630a1e4e947d340ed818a3ee4785805b019b07e40f780cd1ef5031600080530ade03b478580bf01da014c02d80c500220f0420140c580020294076805308d23ed40e380c522ce191c17a86250c0e09b40f480831f4e008c74e93a1072a433a062c00101da3c2c029856f08d2071c32285ab0c4a16e42ef86071f7607a40108023037e031401cc03914dd03b600080530ade00748c681d1008e00940ca81a303423dc407780ed00b503be1e0805281db08740298ec51b8a4a347bd824904c6390c7d3809100521dcc368805880a70004230800101da181431286450c8e03bc19683d10df6000405280ed0d7a03bc30283d11e1614047da8283179e014c7bd40ef9f6a371417091631f5103b68208fa91f6a0b849cd8dc481b7016c06d804d081e34dc07680bd95b202f206dc0a5000201341628b35149e2e2c06d85f5092a03bc958862f003103b6052805b1a6e34d47fd80bd093e123c59a80ef1715036e0528b3511522e2c2ce80da8127000422c864d09a202062ba83750825001e000845922fe419407a80068077000405e805b0c0a00ec835804d15b2123c049808108c203b4162849f057a4012076c0a50bea2cd40a280ef25da2efa049c0010126118400082f70c0a188410886450192221c073c26104ce039a049c0a50002016c0b68283256223ec05f81d1057a3c1201dc067014a) (ReplayFast.packedGroup 6 0x28b442b884d104632a481d403b806a042401d804906de0744913804f0172018402f803d104a20ec516885900a2208c65485590b010186024836f0161017e00784b1014e02840c19257028a2d62028c03d10a5013e02480350962003c0338433084e17b42ef8305014e1b549a28129020a0f040b086470ec1012601d80478962019c06d403b801e00d42588067014e0dac01d8129193e4dcc00d8061008e041201dc36b096200ec023c0b9082e007201dc00f00ce0c14317843306ea0dac01a80a7008e191c0c3803b0ae9011e033843306ee0d941018008806b12c414a800f009212c402380671876006456c80c9014e064c096804f01d2014401a805f06ea034202fc0c900ce30ec67888830062191c53d81ca806b003c0338c3b003212c456c8049014e011c0c9812d0192013c074805101f605e4247862f006a22141b7836b011207244be91eb04ad014694e80e100dd013e7e8922302b501260338c3b21c612c414a4047801e167c0338c3b0032123c3178419019212c4053810915b2011c13c805b009e123c317849f1f4633d414882c5259a043c1b5837102f2463a023c4b100ce30ec00c8ad90212022424f816d01123e8c162836f03a20644781400f80ce003a010c6470c8a039a008d39b0201003e010800f02e609940848011016a05dc2ef814304c6098425687b301464d5c36a80230245004600881650041004601080ef0a86003c0b9805b02aa06dc05482610bbe004402381d914262b0c0df81710d11011e5f88ac517f24cfc5354021804204ec0bb8081008d00860a080a902aa04ea007c00f028202a40aa81aa801f016c0078049004209f47be808705c2011c8528dae804300840078a6b0092016c077814517e100860bb81aa801f003c0b180b50c8a17740a180210a121ecc8c585b901b1008600780b50286058c323864500b6041c0ac80110ea20764028805e801f2bbc010805b001e16e403a4021804203bc02d800f076a03f4525402183aa003e136826f026a07a4011800f1f0600842ba838f02423dda010cf751efa07a40d4802304ce03bc0839115072a020c86981ae801f09b409a81e90046362c0d4801b2316099c02d816d001e44549e6832903ba03bc010904d008d0086041918b04da09bc02d8a4701c601b473e8021035e03e421a82b283bb15d47e5936b008d04d60db81aa80bf284c561813500bd075602d801103b206ac0db8aaf001e0b24043d0411eed01d6008808700ea145c868410783a202fc0834173821605ca09ec93f04fa04f20e3c3d1065a071a0d5c13b02cb0c8c023413b882e011a090c0ef05920482093c15509a9048e09c80c4824316c45e24035820200d402a81ae818f04b41348263018e1a6409440c5825a0312080cdcf1f860b847e740f994be0482062c1ff032e06bc0938f5a811707545504077807a04ea02ac49f0099011678e82e11e310076023802901ea0074013c1550e7d007602d8029008e03e400e80f70702009c0158543029e031453085f5008a04042c880770a0610bc15281650b5644d420482850192022c14e86ef0e16499c92b8055024504060148045018a011c00e80f701f2009c015814f00b6029c1c08101023a10bc152808d02ca30dc89a8299025a06c40d58f4f1b9e07b478a4165979e076c0664101803a011c01480f701f2040402280c5004e00ac0a780e5014e0e042ba80c9018613fc1b4864b27d2059456c92fb02ff04b40d888851775059601292fb022e05a2080c01d20810316062801d008e00a407b80f9004e00ac023814f0052007407b8381085e02340808d8f05c2458c78c4101805200741628089008e016c07a80f702ca05fc17081f7020233147c7417f9b0a36d40f5831d1b3a09b46e741658052007416280890192011c02d80f501ca029c07b827304c204046ba8d851b3a05fc43088551a560aa43f6410185c207b40ee8f56818b011c00e802901ee03e4013802b029e016c1c08de1085e023478e81f703da3e6c1308f5e811b14149a7408b983e34dc1708d2080ef0074023802901ee191432f802a804f01dc00e8029008e00b40af804701ee0af40134077803a011c016815f005203dc021807704ee022c4b44077808e057c01680279bca3ff417091631fcd0076014804701ee009c014801d00ee35d200ec027003a00a4046813f1bc2077c6c280c5095a378a062c439096a252200ec0270052031408080771aea077c00e8d8480ef0394023401d827e36740b287b31b3a0e041b78047021605ec03b86450c8e00746c741659bc2375c1e4843b021605945e1874703b2070435d41df81ea011a080c02901ee011a062c047005203dc014802706de011c9a983811b1e09846da81f91bca053c08580c5020102966078252801f0294007406f814a01ba0edc0a51241018e052806280bb029402e408f814a0932000c08f000107560528b6883a7079c00041cd814a286a0e5c7b90001051e0a3800083930294277416d814a05b2005c0a5001502be05280ae800b001400041c7814a1bb2018c001014a00c20e2c3af0001070e052891e837b029443e41bb814a21fa0dcc0a5188d06de42180008363029418141af814a4e820d3d17f0001068e0528876833f4e9c000419b936200020ccc0a52745065e05293a4832702949ce4191814a190a0c7d06b0001062e97580008313)))) (q (q (ReplayFast.packedGroup 6 0x374c7ea82e11f8d00560968015253a0bec011800d81660ee409381d3204e02cc004822f0019008e05981a700433f2403a823a802b02cc00084c70daa410c4424011802204b403380010006004e8208045020100460138a61004e2c14318812d1422004c0338011083600240268abf06de05ec1b5908117c62f945d080411c79004601381cf060a043c05c801080272c1431880bc80233f441194009803a002400880030012028c011801b06de011c010801300760554008801504c604e436a84ad04ca14ec06240158012191432380a300360dbc023802100260dac01d81550022097403f8415025e4f640c484ad0792043c64f8419003246948b483c30b7203ac00a805b005200fc0128061177500a601d8155002200bc048806100520a32017c15503e602447b0802982aa004406e84b50525009604d804b007e04f40ce84911cee019200ac5b9007620c2009c7b3003a0024000836b008e004405183ad0036004c03f86d5228d004e00d800906d6011c323863f0062191400886d522f2041421781ac801300ec0188011003a004c00484ed004a00849df401380261914323801d007600440a5800f038e0cb400a4025803a00ec0188011001213b4010853c8027055420b400986de0da40e2400386c20dc40028433084e0074012821506c20dac00283050866177c1b8842706de009401782b70086004c32281610756000c5698047025a00740378045060a0dac000819b01d605fc2478009034209841949155011e00a40cc81b9009e00e2014cc09110a027405d80991d66339c73f40098866177c023800100de04b432281610a86192400e8045084e17b42f485e5060a0dac4db81bb049e16ec095805b00a202744698885180e1e64034400388661914324801d084e00940ca821d00de011402385ed0bca000416e8077172e4fd4004826300a6094409780030051010e002836b0772069c20a401386c20dac00283050866177c00e837106de01bc02280470bda17a42f2800100e6010c009864705ea0bf40b0812d181e150c1d58c070f32016433886cd00a23f3c034815d110a12c456c4051a2d218bc0cb8199011617cc87a849120ad004e15b91690c5e00040bc81810c96056412a8259018e1dec56c8057007606cc035915500a2123c02e805f035e06e424f801280e709844db877d048e00ec325404386c20dac0028305003a0dc415b80450086455460790f715b20272021c36106d6001418284330bbe00741b88427004a00bc15b8195043a01bc022804704ba191c17a82fd02c204b40928543075635c411a804300f6020c0398147012a01f2039c12d00e610ec04a81af1b61020e6b48d6f1ac6353465b82cf1ab101ce21d807280fb16146c18da902de1b0a03dcd5d1aa204dc6bf4073825a06bc6738d7c808704b40d18dce805f00042dc4029805235846ab8db901a636aa014c0290086027c03986950d1a03040178d5480e705d404f92a502060352021cd691ad6034c6a64003980e1e6402c866b0cda448c88d868d00e6000c060809f194e383a007c043001d01e607f800e80ef06d4007400b8016003a03ac0e5001d01be074800e80db03dc007404581f6003a01dc15f001d00d60a7800e80630524007402d81da003a008c02d001d001607a800e8003003c07a800f000a042c08e80010f7603b4219803b25a9000600780a7001e001400080ed006a042c08e815f0a8603d400e84330a26408c0189371049e090c86681d70a5a04b400881b901f206640df834d0d9201141004035800a042c20b800f000a042c82580f502fa4dac01a406191be225c44a8e94800b003c07f800480272f6c8004005803a001486b8156800b05040b0801d0042003c00280f50866221c018836b181d00160a0800509da004a027cef1023100160a08161003a19140028021213a055a002c00f01ea00740a081610c8e03a4027814d00f202dc03d806b01f6011c0aa81790a7214f4491920f04e24f3417784ad056a06cc7788433000a45a4028848f00ba017c0dc81af0332127c5ed905880bf23540428b2e80bb022c46a808501e624ea028c1b100a208fc248813c80a30434530404f82820584323801d0c8a096413384ed1245011e053800e8083123c2488ba0807701040184035806245da00ec00f007600740038067008e0dd40cf804f003a00d2027c04901ea0c1456980928093019c209818a808f02fc003879d02da00ec00e806702123c0477e82e1019a42946c4403b803a001c820811d253a034200ec0070772007401d81db06de2f3c066403b801e001c0af80670076062c26880f5007b2b4c182403b8772001e0078067000e0dbc01d81d3034e42bc07280f7022900ee003801d03b60dbc5e781c305f60332003c067000e08c4182801922c600ec20b800f00ce032c06180f70056010c0a49121226900ee007800700ce0c1407a818b0826003c0338007060a03dc1ba80f0800f001c01ac04d003b00f41b5837503a2007405f805d057a016a00ec00f006a00ec0b4803d06ea0dac03380a702be15d4000864b054a01f49cd85ad003a02e4219803101be041201ec03d06de011a01ec03b006a042491380b1001e12c403380a7007a17d402f80b9060a123c10686c520da1c4c02480cf104602bc0c891e904120c92024c30d244900f600781d1014e01dc01e884b1076) (ReplayFast.packedGroup 5 0x582000caef005a011c01a800b0c6a00041b5801d05ea028c00d801f0262086406f8003034a003a001c0c900060412007c26301490006006800b001200742ba851300020124016801d0016002428980da801b002c31a800904360072005c047001e00340008179001612c40968067008a0014182862f00064104011808917862abc57b86010159003e005800f03320dbc258806706ea036a007c00b0962003407c80ab035e0004007808b06d607341628067000a41041828ad90025003e2d0800e802701547f4400f89e2003407c81af0002065c2ff8067000a018c0dc8305037e18bc0a9400d8016003400784b115b200640c480328023005c088400f801a04fc004817b06de002c0968011060a02e40078199032e03e40318014802318bc006836b001205ec1b7800b025a003c0d78199032e022c20d85ff0b4203e403181b9037e02ac32e400f827e3f441dc8fd105f60042006c067001200340b085df028210cc0078009001a05840a09041001612c409684ad05f600440d781cd058a3faa008c18d1fad003600584b1001a04b40088ad9082e3f42008c00b096204b40048231060a458c0368101070a12b4325909f039d003600584b1001a0c1406480c3095a04940e7400da736002c0d7849f09622b6400686d50209003600581af058a350c01a807500da10bc6f3808d03723d9479192ad04c207dc29680608017002c0d88011004e003400581b10022009c00980b3024e4a7400481610282073417d8ee503a64dac0d190271c9204cc7654013801606c4008802700120dbc0bd8199032e004c0d380b905f603e400ac33f0371004e00581b100220ee40134011801606c40598003001606c40088005034d004600880010101004600581b10166002426880050079002e0968011002a002c010800101661b548208025000202cc0094025a0960014182843301c2438c0148045004900a67e68fd508e63b1a012c1510e8e070401282e11f8e3a849528e68804b374c6b792a51ab5002e00a812d004a0084059800b253a00dc17d800d1baa3f5c1708fc8801702cc0d38433215642940054025804e00860088bba802b004400a8021004e2eea010c13f000500560968011077204fc00481610bbe044c03a800505f60eec7eb8ea71baa3b840b5809702ce1d1c03481c124890046096800900220054010813f004a01d421983b9030d009609f8025076212b44424025827e0e9c17d802880430044096802500ce00240b085df028210cc82082fb004100a611d8fc8804b00541c2929d005a00d40968009214a19e4486864b0046006418281891be2030c0b48207022e0612011cad900aa)) (q (ReplayFast.packedGroup 2 0x47c13782711b0e035c08d82e11af220f421d88fe800f003c0028027000200240e5936b034e01b40038dfb00e1004e0028027001600240de8c370039003e007801300ce01b4219401380260004005800900ce001c0158513081d004e000813f06461df2002c00f00f20014219400f800200240c3400380ce) (q (ReplayFast.packedGroup 1 0x72c0068007045e0042003c00f001a00040d3800b0012001c0e88c0b0a261eea003c00f002600040d3806d031e050c03a8005004e02cc17d929d000e) (ReplayFast.packedGroup 0 0x48001000a050400140058002003c00280b30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33330 : (runProg 6 (evenMask 217) (s33330,get4 s33330 0) p33330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h84 h87 h90 h98 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4483,(R Z7846 u40 40),(R u1 Z4 1)⟩,⟨(R Z994 u28 28),(R (R Z5312 u63 63) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1990 7),Z5930,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6894,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4984,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 Z1210 87),(R (R Z5430 u63 63) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2334,(R Z6256 u28 28),Z2334,Z2334⟩,⟨Z3384,(R Z7210 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z592 76),(R Z5095 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1553,Z5566,Z1553,Z1553⟩,⟨(R u98 Z2592 98),(R Z6536 u28 28),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3594,Z7518,Z3594,Z3594⟩⟩,⟨⟨Z778,(R Z5201 u90 90),Z778,Z778⟩,⟨Z1771,(R (R Z5707 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2731,(R Z6774 u40 40),Z2731,Z2731⟩,⟨Z3805,(R Z7695 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4731 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5345 u90 90),Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R Z6012 u40 40),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3118 u122 122),Z6930,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5011 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5463 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2406,Z6340,Z2406,Z2406⟩,⟨Z3443,Z7258,Z3443,Z3443⟩⟩,⟨⟨Z635,(R Z5120 u84 84),Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5599 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z6635 u40 40),Z2643,Z2643⟩,⟨Z3644,(R Z7560 u40 40),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),Z5224,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1839 u34 34) u40 40),(R (R Z5737 u63 63) u127 127),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R u62 Z2789 62),Z6815,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3859,(R Z7726 u40 40),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4929,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1109,(R Z5371 u90 90),Z1109,Z1109⟩,⟨Z2213,Z6092,Z2213,Z2213⟩,⟨(R u126 Z3197 126),(R Z6992 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5047 u117 117),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1375,(R Z5495 u117 117),Z1375,Z1375⟩,⟨Z2486,(R Z6429 u40 40),Z2486,Z2486⟩,⟨Z3501,(R Z7348 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z670,(R Z5142 u84 84),Z670,Z670⟩,⟨Z1654,Z5632,Z1654,Z1654⟩,⟨Z2665,Z6689,Z2665,Z2665⟩,⟨Z3677,(R Z7591 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z880,Z5253,Z880,Z880⟩,⟨(R u98 Z1860 98),(R (R Z5807 u107 107) u117 117),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6841 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z4079,(R Z7768 u28 28),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4957 u107 107),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6180,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3331,Z7112,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z573 76),(R Z5071 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1461,(R Z5533 u107 107),Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z6488,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z7459,Z3545,Z3545⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R (R Z5662 u63 63) u127 127),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R u56 Z2683 56),Z6745,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3756,(R Z7624 u40 40),Z3756,Z3756⟩⟩,⟨⟨(R Z942 u23 23),Z5285,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5839 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6874 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4223,Z7822,Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4603 u107 107),Z7852,(R u1 Z11 1)⟩,⟨Z1032,(R (R Z5318 u90 90) u107 107),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z5964,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6898,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4991,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u110 110),(R Z6276 u40 40),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3390,(R Z7222 u40 40),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z596 76),(R Z5100 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1565,Z5575,Z1565,Z1565⟩,⟨(R Z2608 u122 122),(R Z6555 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3609,(R Z7524 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z783 u12 12),(R Z5206 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1790,(R (R Z5721 u107 107) u117 117),Z1790,Z1790⟩,⟨Z2740,Z6795,Z2740,Z2740⟩,⟨Z3824,Z7701,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4907 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1092,(R Z5352 u90 90),Z1092,Z1092⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3123 u122 122),(R Z6949 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5476 u107 107),Z1358,Z1358⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6357,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3451,Z7276,Z3451,Z3451⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1634,(R Z5604 u117 117),Z1634,Z1634⟩,⟨Z2647,Z6652,Z2647,Z2647⟩,⟨Z3651,(R Z7573 u40 40),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1846 98),(R (R Z5746 u63 63) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u126 Z2816 126),Z6825,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R (R Z7749 u28 28) u40 40),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4936 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5384 u90 90) u107 107),Z1114,Z1114⟩,⟨Z2250,Z6112,Z2250,Z2250⟩,⟨(R u126 Z3208 126),Z7020,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5056 u63 63) u127 127),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1389,(R (R Z5508 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2490,Z6440,Z2490,Z2490⟩,⟨Z3509,Z7367,Z3509,Z3509⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5158 u84 84) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1658,Z5641,Z1658,Z1658⟩,⟨Z2670,Z6712,Z2670,Z2670⟩,⟨Z3726,(R Z7595 u28 28),Z3726,Z3726⟩⟩,⟨⟨Z887,Z5260,Z887,Z887⟩,⟨Z1869,Z5817,Z1869,Z1869⟩,⟨(R u57 Z2939 57),(R Z6845 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4125 u84 84) u90 90),Z7780,(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4965 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u76 Z2288 76),(R Z6196 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3341,Z7138,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5076 u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1487,(R Z5538 u117 117),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6500,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z7482 u40 40),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z5680,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z2694,Z6752,Z2694,Z2694⟩,⟨Z3763,Z7630,Z3763,Z3763⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5291 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1945 u34 34) u40 40),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u121 Z2961 121),Z6879,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4271 u90 90),Z7827,(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4647 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1047 u23 23),(R Z5325 u90 90),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5980,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6918,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4998 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5449,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2356 62),Z6292,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3417,Z7242,Z3417,Z3417⟩⟩,⟨⟨Z609,(R Z5104 u84 84),Z609,Z609⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2623,(R Z6568 u28 28),Z2623,Z2623⟩,⟨Z3614,(R Z7529 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z803 76),(R Z5213 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5727,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2772,Z6802,Z2772,Z2772⟩,⟨Z3829,Z7714,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4914 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R Z5358 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6044,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5035 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5481,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,Z6395,Z2454,Z2454⟩,⟨Z3458,Z7289,Z3458,Z3458⟩⟩,⟨⟨Z653,(R Z5132 u84 84),Z653,Z653⟩,⟨Z1640,(R Z5619 u107 107),Z1640,Z1640⟩,⟨Z2655,Z6668,Z2655,Z2655⟩,⟨Z3663,Z7581,Z3663,Z3663⟩⟩,⟨⟨Z859,Z5239,Z859,Z859⟩,⟨Z1850,(R Z5790 u107 107),Z1850,Z1850⟩,⟨(R u56 Z2826 56),Z6830,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3873,(R Z7755 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R Z4940 u90 90),Z141,Z141⟩,⟨Z1121,(R Z5390 u90 90),Z1121,Z1121⟩,⟨(R (R Z2265 u12 12) u42 42),Z6136,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u126 Z3306 126),Z7025,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z512,(R Z5060 u84 84),Z512,Z512⟩,⟨Z1393,Z5514,Z1393,Z1393⟩,⟨(R Z2501 u110 110),(R Z6456 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3521,Z7400,Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z683,Z683⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5648 u117 117),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2675,Z6724,Z2675,Z2675⟩,⟨Z3733,Z7601,Z3733,Z3733⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5266,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,(R (R Z5822 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2944 57),Z6852,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4139 u84 84),(R Z7788 u40 40),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨Z267,Z4972,Z267,Z267⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2308,Z6224,Z2308,Z2308⟩,⟨Z3355,(R Z7165 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5082 u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1498,(R Z5552 u107 107),Z1498,Z1498⟩,⟨Z2560,(R Z6516 u40 40),Z2560,Z2560⟩,⟨Z3569,Z7494,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5689 u117 117),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R Z2713 u120 120),Z6757,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3778,(R (R Z7647 u28 28) u40 40),Z3778,Z3778⟩⟩,⟨⟨Z976,(R (R Z5297 u63 63) u127 127),Z976,Z976⟩,⟨(R u98 Z1951 98),(R (R Z5856 u63 63) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6885,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4375,Z7831,Z4375,Z4375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4691 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R Z5340 u90 90),Z1054,Z1054⟩,⟨Z2083,(R Z5992 u28 28),Z2083,Z2083⟩,⟨Z3114,(R Z6922 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z340 7),Z5005,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),Z5456,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2368 62),Z6316,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3427,Z7246,Z3427,Z3427⟩⟩,⟨⟨Z623,(R Z5113 u84 84),Z623,Z623⟩,⟨(R (R Z1602 u79 79) u127 127),Z5591,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2634,Z6592,Z2634,Z2634⟩,⟨Z3618,(R Z7547 u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z817 1),(R Z5218 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,Z5732,Z1826,Z1826⟩,⟨(R u62 Z2781 62),Z6809,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R Z7718 u40 40),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,(R Z5365 u90 90),Z1104,Z1104⟩,⟨Z2196,Z6060,Z2196,Z2196⟩,⟨(R u62 Z3182 62),Z6980,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z440,(R (R Z5041 u63 63) u127 127),Z440,Z440⟩,⟨Z1370,Z5488,Z1370,Z1370⟩,⟨(R Z2477 u64 64),(R Z6412 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3489,(R Z7327 u40 40),Z3489,Z3489⟩⟩,⟨⟨Z659,(R (R (R Z5137 u63 63) u84 84) u127 127),Z659,Z659⟩,⟨Z1649,Z5626,Z1649,Z1649⟩,⟨Z2661,(R Z6677 u40 40),Z2661,Z2661⟩,⟨Z3671,Z7586,Z3671,Z3671⟩⟩,⟨⟨Z876,Z5245,Z876,Z876⟩,⟨(R u98 Z1856 98),(R (R Z5798 u107 107) u117 117),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6836,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3877,(R (R Z7761 u28 28) u40 40),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4946 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1126,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1126,Z1126⟩,⟨(R u106 Z2280 106),Z6155,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3320,(R Z7048 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R Z518 u12 12),(R Z5066 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1439 76),Z5524,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2506 u110 110),(R Z6475 u40 40),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3528,(R Z7434 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z695,(R (R (R Z5171 u63 63) u84 84) u127 127),Z695,Z695⟩,⟨(R u65 Z1700 65),Z5655,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2679 56),Z6731,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3739,Z7614,Z3739,Z3739⟩⟩,⟨⟨Z926,(R Z5280 u107 107),Z926,Z926⟩,⟨Z1897,(R (R Z5831 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2948 57),Z6865,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),Z7794,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨Z290,Z4979,Z290,Z290⟩,⟨(R u56 Z1197 56),Z5425,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2318,Z6240,Z2318,Z2318⟩,⟨Z3373,Z7202,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z588 76),(R Z5089 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1541 126),Z5559,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2584 u34 34),Z6527,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3579,Z7510,Z3579,Z3579⟩⟩,⟨⟨Z758,(R Z5196 u90 90),Z758,Z758⟩,⟨(R u98 Z1757 98),(R (R Z5697 u63 63) u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6762,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3786,(R Z7691 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z983,(R (R Z5302 u63 63) u127 127),Z983,Z983⟩,⟨(R u98 Z1962 98),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4447,Z7840,Z4447,Z4447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4539 u117 117),(R Z7848 u40 40),(R u1 Z5 1)⟩,⟨(R Z995 u28 28),(R Z5313 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1992 7),Z5942,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4985,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5431,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2336,Z6260,Z2336,Z2336⟩,⟨Z3385,Z7216,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z593 76),(R Z5096 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1554,(R Z5568 u117 117),Z1554,Z1554⟩,⟨(R u98 Z2598 98),(R Z6548 u28 28),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3595,Z7519,Z3595,Z3595⟩⟩,⟨⟨(R Z779 u12 12),(R Z5202 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,(R Z5717 u107 107),Z1773,Z1773⟩,⟨Z2732,Z6775,Z2732,Z2732⟩,⟨Z3806,(R Z7696 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4904 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5346 u90 90),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6016,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3119 u122 122),Z6931,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5021 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5473 u107 107),Z1341,Z1341⟩,⟨(R Z2425 u63 63),Z6348,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3445,Z7261,Z3445,Z3445⟩⟩,⟨⟨Z644,(R Z5121 u84 84),Z644,Z644⟩,⟨(R (R Z1630 u30 30) u64 64),Z5600,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2644,(R Z6636 u40 40),Z2644,Z2644⟩,⟨Z3645,Z7561,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),Z5227,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1843 u40 40),(R Z5739 u117 117),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u62 Z2790 62),Z6816,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,Z7727,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4930,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1110,Z1110⟩,⟨Z2242,Z6100,Z2242,Z2242⟩,⟨(R u126 Z3199 126),(R (R Z6996 u28 28) u40 40),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5050 u63 63) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1377,(R (R Z5498 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2487,(R Z6431 u40 40),Z2487,Z2487⟩,⟨Z3503,(R Z7353 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5144 u84 84) u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1655,(R Z5634 u117 117),Z1655,Z1655⟩,⟨Z2666,Z6692,Z2666,Z2666⟩,⟨Z3716,(R (R Z7592 u28 28) u40 40),Z3716,Z3716⟩⟩,⟨⟨Z881,(R Z5254 u117 117),Z881,Z881⟩,⟨Z1861,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1861,Z1861⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6842 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z4099,(R Z7777 u40 40),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4959,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5403 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2285,Z6184,Z2285,Z2285⟩,⟨Z3333,(R Z7123 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1469 u30 30),Z5534,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z7469 u40 40),Z3547,Z3547⟩⟩,⟨⟨(R Z704 u110 110),(R Z5178 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u98 Z1741 98),(R Z5674 u107 107),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u56 Z2684 56),Z6748,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3759,(R Z7625 u40 40),Z3759,Z3759⟩⟩,⟨⟨(R Z943 u23 23),Z5287,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5842 u63 63) u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2958 121),(R Z6875 u40 40),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4231,(R Z7823 u40 40),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1041,(R Z5319 u90 90),Z1041,Z1041⟩,⟨(R u7 Z1997 7),Z5968,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6899,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z308 7),Z4994,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),Z5443,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u110 110),Z6280,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3412,Z7225,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1574 u23 23),(R (R Z5576 u63 63) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2613,(R Z6556 u28 28),Z2613,Z2613⟩,⟨Z3610,(R (R Z7526 u28 28) u40 40),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1791,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1791,Z1791⟩,⟨Z2741,(R Z6796 u28 28),Z2741,Z2741⟩,⟨Z3826,Z7702,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4910 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5354 u90 90) u107 107),Z1095,Z1095⟩,⟨(R u121 Z2128 121),Z6032,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,Z6953,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z422 65),Z5029,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,(R (R Z5477 u107 107) u117 117),Z1359,Z1359⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6359,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3452,Z7277,Z3452,Z3452⟩⟩,⟨⟨(R Z650 u69 69),(R Z5127 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1637,Z5606,Z1637,Z1637⟩,⟨Z2648,(R Z6656 u40 40),Z2648,Z2648⟩,⟨Z3653,Z7576,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5234 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1847 98),(R Z5748 u117 117),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u126 Z2818 126),Z6826,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R Z7750 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4937 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1115,Z1115⟩,⟨Z2259,Z6120,Z2259,Z2259⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7022 u40 40),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5057 u84 84) u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1390,Z5509,Z1390,Z1390⟩,⟨Z2498,Z6444,Z2498,Z2498⟩,⟨Z3512,Z7381,Z3512,Z3512⟩⟩,⟨⟨Z679,(R (R Z5159 u84 84) u107 107),Z679,Z679⟩,⟨Z1659,(R (R Z5642 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u56 Z2671 56),Z6713,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3729,(R Z7596 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z897,Z5261,Z897,Z897⟩,⟨Z1871,Z5818,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z6846 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4127 u84 84) u90 90),Z7781,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z247,Z4967,Z247,Z247⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2295,Z6200,Z2295,Z2295⟩,⟨Z3351,(R Z7153 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5077 u84 84) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1495,Z5540,Z1495,Z1495⟩,⟨(R u121 Z2542 121),Z6508,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7484,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5183 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5683 u117 117),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2695,Z6753,Z2695,Z2695⟩,⟨Z3764,Z7631,Z3764,Z3764⟩⟩,⟨⟨Z971,Z5292,Z971,Z971⟩,⟨(R Z1948 u40 40),(R (R Z5852 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2962 121),Z6880,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),Z7828,(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4671 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1049 u23 23),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5984,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6919,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5001 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5450 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2358 62),Z6300,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,(R Z7243 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z615,(R Z5107 u84 84),Z615,Z615⟩,⟨Z1580,(R (R Z5586 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2626,Z6576,Z2626,Z2626⟩,⟨Z3615,(R Z7530 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5215,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5728 u117 117),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6804,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3830,Z7715,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4915 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R Z5361 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6048,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6965,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z5036,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5482,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2458,Z6400,Z2458,Z2458⟩,⟨Z3469,Z7311,Z3469,Z3469⟩⟩,⟨⟨Z654,(R Z5133 u84 84),Z654,Z654⟩,⟨Z1641,(R (R Z5621 u107 107) u117 117),Z1641,Z1641⟩,⟨Z2656,Z6672,Z2656,Z2656⟩,⟨Z3665,(R Z7583 u40 40),Z3665,Z3665⟩⟩,⟨⟨Z864,Z5240,Z864,Z864⟩,⟨Z1851,(R (R Z5792 u107 107) u117 117),Z1851,Z1851⟩,⟨(R u56 Z2828 56),Z6832,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3874,(R Z7756 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z157,(R Z4941 u90 90),Z157,Z157⟩,⟨Z1123,(R Z5391 u90 90),Z1123,Z1123⟩,⟨(R (R Z2266 u12 12) u42 42),Z6148,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7026,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5061 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5517 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2502 u110 110),Z6460,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3522,(R Z7413 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z684,(R Z5165 u84 84),Z684,Z684⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2676,Z6725,Z2676,Z2676⟩,⟨Z3735,Z7603,Z3735,Z3735⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5267 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z5824 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6853,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4147 u84 84),(R Z7789 u40 40),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨Z268,Z4973,Z268,Z268⟩,⟨Z1182,Z5420,Z1182,Z1182⟩,⟨Z2310,Z6228,Z2310,Z2310⟩,⟨Z3357,Z7179,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5083 u84 84) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1530 126),(R Z5553 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2567,Z6520,Z2567,Z2567⟩,⟨Z3570,(R Z7496 u40 40),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1754 98),(R (R Z5692 u63 63) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6758,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,Z7685,Z3780,Z3780⟩⟩,⟨⟨Z977,Z5298,Z977,Z977⟩,⟨Z1954,(R Z5858 u117 117),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6886,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4399,Z7832,Z4399,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4707 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5341 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u57 Z2095 57),Z5996,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3115,Z6925,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z342 7),Z5006,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5457,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2370 u42 42),Z6328,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3428,Z7247,Z3428,Z3428⟩⟩,⟨⟨Z625,(R (R (R Z5114 u63 63) u84 84) u127 127),Z625,Z625⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨Z2635,Z6596,Z2635,Z2635⟩,⟨Z3619,Z7548,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z5733,Z1827,Z1827⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6811,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3837,(R Z7723 u40 40),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4921 u90 90),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1105,(R Z5366 u90 90),Z1105,Z1105⟩,⟨Z2198,(R Z6064 u28 28),Z2198,Z2198⟩,⟨(R u62 Z3191 62),Z6986,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z446,(R Z5043 u117 117),Z446,Z446⟩,⟨Z1372,Z5489,Z1372,Z1372⟩,⟨(R (R Z2478 u40 40) u64 64),Z6416,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3493,Z7337,Z3493,Z3493⟩⟩,⟨⟨Z663,(R (R Z5139 u84 84) u107 107),Z663,Z663⟩,⟨Z1650,(R Z5628 u117 117),Z1650,Z1650⟩,⟨Z2662,(R Z6680 u40 40),Z2662,Z2662⟩,⟨Z3672,Z7587,Z3672,Z3672⟩⟩,⟨⟨Z877,(R (R Z5246 u63 63) u127 127),Z877,Z877⟩,⟨(R u98 Z1857 98),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2882 56),Z6837,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3878,(R (R Z7762 u28 28) u40 40),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z164,(R Z4950 u90 90),Z164,Z164⟩,⟨Z1127,(R Z5397 u90 90),Z1127,Z1127⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6168,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3322,Z7084,Z3322,Z3322⟩⟩,⟨⟨Z519,(R Z5067 u84 84),Z519,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),Z5525,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2507,(R Z6476 u40 40),Z2507,Z2507⟩,⟨Z3530,(R Z7439 u40 40),Z3530,Z3530⟩⟩,⟨⟨(R Z700 u110 110),(R Z5172 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),Z5656,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6739,Z2680,Z2680⟩,⟨Z3741,Z7615,Z3741,Z3741⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5281 u107 107) u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1902,(R Z5833 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2954 121),Z6867,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4191 u90 90),Z7796,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨Z293,Z4980,Z293,Z293⟩,⟨(R u56 Z1198 56),Z5426,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2319,Z6244,Z2319,Z2319⟩,⟨Z3375,Z7204,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z589 76),(R Z5090 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1542 126),Z5561,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2585 u34 34),Z6528,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3589,(R Z7512 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z762,(R Z5197 u90 90),Z762,Z762⟩,⟨(R u106 (R u98 Z1758 98) 106),(R (R Z5701 u63 63) u127 127),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6763,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3789,(R (R Z7692 u28 28) u40 40),Z3789,Z3789⟩⟩,⟨⟨Z986,(R (R Z5306 u63 63) u127 127),Z986,Z986⟩,⟨(R u98 Z1963 98),(R (R Z5868 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3021 57),Z6890,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4453 u117 117),(R Z7843 u40 40),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4551 u63 63) u127 127),Z7849,(R u1 Z6 1)⟩,⟨(R Z996 u28 28),(R Z5315 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1993 7),Z5956,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z6896 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4987 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨Z2339,Z6268,Z2339,Z2339⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z594 76),(R Z5097 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1556,(R (R Z5571 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u98 Z2602 98),(R (R Z6551 u28 28) u40 40),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3596,Z7520,Z3596,Z3596⟩⟩,⟨⟨(R Z780 u12 12),(R Z5203 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,(R Z5718 u107 107),Z1787,Z1787⟩,⟨Z2735,(R Z6788 u40 40),Z2735,Z2735⟩,⟨Z3808,Z7699,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4905 u84 84) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1088,(R Z5350 u90 90),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6020,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3120 u122 122),Z6940,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5023 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R Z5474 u107 107),Z1352,Z1352⟩,⟨(R Z2427 u63 63),Z6352,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5123 u84 84) u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5601,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6644,Z2645,Z2645⟩,⟨Z3647,Z7566,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),Z5229,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1844 u34 34) u40 40),Z5741,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u62 Z2792 62),(R Z6819 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3861,Z7728,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4931,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1112,(R (R Z5382 u90 90) u107 107),Z1112,Z1112⟩,⟨Z2247,Z6104,Z2247,Z2247⟩,⟨(R u126 Z3201 126),Z7003,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 Z473 106),(R Z5052 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1384,(R (R Z5502 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2488,(R Z6432 u40 40),Z2488,Z2488⟩,⟨Z3505,(R (R Z7357 u28 28) u40 40),Z3505,Z3505⟩⟩,⟨⟨(R Z676 u30 30),(R Z5146 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1656,(R (R Z5637 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u56 Z2667 56),Z6700,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3722,(R Z7593 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z882,(R (R Z5257 u63 63) u127 127),Z882,Z882⟩,⟨Z1862,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1862,Z1862⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z6843 u28 28) u40 40),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7778,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4960,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5404 u90 90) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u76 Z2286 76),Z6188,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3335,Z7126,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5073 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1470 u30 30),Z5535,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2524 57),(R Z6495 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3548,Z7472,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5179 u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R (R Z5676 u107 107) u117 117),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R u56 Z2685 56),Z6750,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3760,Z7627,Z3760,Z3760⟩⟩,⟨⟨(R u87 Z956 87),(R Z5288 u117 117),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5846 u63 63) u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2959 121),(R Z6876 u40 40),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4239 u117 117),(R Z7824 u40 40),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4635 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1044 u23 23),(R Z5320 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2067,Z5972,Z2067,Z2067⟩,⟨(R Z3092 u64 64),Z6900,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4995,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5445 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u110 110),Z6284,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3413,(R Z7238 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z598 76),(R Z5102 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1577 u23 23) u63 63),(R Z5577 u117 117),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2619,(R Z6560 u28 28),Z2619,Z2619⟩,⟨Z3611,(R Z7527 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z797 76),Z5210,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5725,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2743,Z6799,Z2743,Z2743⟩,⟨Z3827,Z7703,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4912 u84 84) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1097 u30 30),(R Z5356 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6036,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6954 u40 40),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z5030,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1360,(R Z5479 u107 107),Z1360,Z1360⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z6360,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3454,(R Z7285 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5129 u84 84) u107 107),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1638,(R (R Z5607 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2649,Z6660,Z2649,Z2649⟩,⟨Z3654,(R Z7578 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z854 65),Z5236,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1848 98),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6827,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3866,(R Z7752 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4938 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R Z5388 u90 90) u107 107),Z1118,Z1118⟩,⟨(R Z2263 u42 42),Z6124,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u126 Z3302 126),Z7023,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 Z484 106),(R Z5058 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1391,Z5510,Z1391,Z1391⟩,⟨Z2499,Z6448,Z2499,Z2499⟩,⟨Z3517,(R Z7390 u40 40),Z3517,Z3517⟩⟩,⟨⟨Z680,(R (R Z5160 u84 84) u107 107),Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5643 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2672 56),Z6714,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3730,Z7598,Z3730,Z3730⟩⟩,⟨⟨Z909,Z5262,Z909,Z909⟩,⟨Z1879,(R Z5819 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2942 57),(R Z6847 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4129 u84 84),Z7783,(R Z4129 u84 84),(R Z4129 u84 84)⟩⟩⟩,⟨⟨⟨Z262,Z4968,Z262,Z262⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5413 u90 90) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2299,Z6208,Z2299,Z2299⟩,⟨Z3352,(R Z7163 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5080 u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1496,(R (R Z5541 u63 63) u127 127),Z1496,Z1496⟩,⟨(R u121 Z2547 121),Z6512,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,Z7490,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R Z5185 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1750 98),(R (R Z5686 u63 63) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2700,(R Z6754 u28 28),Z2700,Z2700⟩,⟨Z3775,(R Z7633 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z973,Z5293,Z973,Z973⟩,⟨(R Z1949 u34 34),(R Z5853 u117 117),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u121 Z2963 121),Z6883,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4369,Z7829,Z4369,Z4369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4679 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1050 87),(R Z5334 u90 90),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5985,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3104,Z6920,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z337 7),(R Z5003 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R Z5453 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2362 62),Z6304,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,Z7244,Z3424,Z3424⟩⟩,⟨⟨Z620,(R Z5110 u84 84),Z620,Z620⟩,⟨(R u87 Z1581 87),Z5587,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2631,Z6580,Z2631,Z2631⟩,⟨Z3616,(R Z7534 u40 40),Z3616,Z3616⟩⟩,⟨⟨Z811,Z5216,Z811,Z811⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5730,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2777 62),Z6807,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3832,Z7716,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4917 u84 84) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2193,Z6052,Z2193,Z2193⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6969,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5038 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,(R Z5484 u117 117),Z1368,Z1368⟩,⟨Z2461,Z6404,Z2461,Z2461⟩,⟨Z3471,(R Z7315 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z656,(R (R Z5134 u84 84) u117 117),Z656,Z656⟩,⟨Z1643,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1643,Z1643⟩,⟨Z2659,(R Z6673 u40 40),Z2659,Z2659⟩,⟨Z3666,Z7584,Z3666,Z3666⟩⟩,⟨⟨Z866,Z5241,Z866,Z866⟩,⟨Z1854,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1854,Z1854⟩,⟨(R u56 Z2831 56),(R Z6834 u40 40),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3875,(R (R Z7759 u28 28) u40 40),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4943 u90 90) u107 107),Z160,Z160⟩,⟨Z1124,(R (R Z5393 u90 90) u117 117),Z1124,Z1124⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6151 u40 40),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3318,(R Z7027 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R Z515 u12 12),(R Z5062 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1427,(R (R Z5520 u63 63) u127 127),Z1427,Z1427⟩,⟨(R Z2503 u110 110),Z6468,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3524,(R Z7418 u40 40),Z3524,Z3524⟩⟩,⟨⟨Z686,(R (R Z5168 u84 84) u117 117),Z686,Z686⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5652 u63 63) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u56 Z2677 56),(R Z6726 u40 40),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3737,Z7604,Z3737,Z3737⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5278 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,(R (R Z5827 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6854,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4159 u84 84),Z7791,(R Z4159 u84 84),(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨Z269,Z4977,Z269,Z269⟩,⟨Z1193,Z5423,Z1193,Z1193⟩,⟨Z2313,Z6232,Z2313,Z2313⟩,⟨Z3359,Z7185,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5086 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),(R (R Z5555 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2581 u34 34),Z6521,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3572,Z7497,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R Z5193 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z5694 u117 117),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6759 u40 40),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3783,(R Z7688 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z980,(R Z5299 u117 117),Z980,Z980⟩,⟨(R u98 Z1956 98),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6887,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4419 u63 63) u127 127),(R Z7834 u40 40),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5343 u90 90) u107 107),Z1076,Z1076⟩,⟨(R u57 Z2099 57),Z6008,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3116,Z6926,Z3116,Z3116⟩⟩,⟨⟨Z387,Z5007,Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),Z5458,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,(R Z6332 u40 40),Z2401,Z2401⟩,⟨Z3430,(R (R Z7252 u28 28) u40 40),Z3430,Z3430⟩⟩,⟨⟨Z631,(R (R Z5118 u84 84) u107 107),Z631,Z631⟩,⟨Z1614,Z5593,Z1614,Z1614⟩,⟨Z2640,Z6600,Z2640,Z2640⟩,⟨Z3620,(R Z7557 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5221 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1828,(R Z5734 u117 117),Z1828,Z1828⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6813 u40 40),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3854,(R Z7724 u40 40),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4922,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,(R Z5367 u90 90),Z1106,Z1106⟩,⟨Z2207,Z6068,Z2207,Z2207⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6987 u40 40),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z457,Z5045,Z457,Z457⟩,⟨Z1373,(R Z5490 u117 117),Z1373,Z1373⟩,⟨(R (R Z2480 u40 40) u64 64),Z6424,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3498,(R Z7338 u40 40),Z3498,Z3498⟩⟩,⟨⟨Z665,(R Z5140 u84 84),Z665,Z665⟩,⟨Z1652,Z5630,Z1652,Z1652⟩,⟨Z2663,(R Z6683 u40 40),Z2663,Z2663⟩,⟨Z3674,(R Z7588 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z878,Z5247,Z878,Z878⟩,⟨(R u98 Z1858 98),(R (R Z5803 u107 107) u117 117),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u56 Z2885 56),Z6838,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3879,(R Z7763 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1128,(R (R Z5399 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u106 Z2282 106),Z6172,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3324,(R Z7090 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z522 76),(R Z5068 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1447,Z5527,Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z6480,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z7444 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z701 u110 110),(R Z5173 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1703 65),Z5658,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,Z6741,Z2681,Z2681⟩,⟨Z3742,Z7616,Z3742,Z3742⟩⟩,⟨⟨(R Z940 u23 23),(R Z5283 u107 107),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2955 121),(R Z6869 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4195,(R Z7818 u40 40),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4982 u107 107),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u56 Z1200 56),(R Z5427 u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2320,Z6248,Z2320,Z2320⟩,⟨Z3378,(R Z7205 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z590 76),(R Z5091 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1546 126),(R Z5562 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2586 u34 34),Z6529,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3591,Z7515,Z3591,Z3591⟩⟩,⟨⟨Z773,(R (R Z5199 u90 90) u107 107),Z773,Z773⟩,⟨(R u98 Z1761 98),(R Z5703 u117 117),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2723,Z6770,Z2723,Z2723⟩,⟨Z3801,(R Z7693 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z989,(R Z5308 u117 117),Z989,Z989⟩,⟨Z1966,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1966,Z1966⟩,⟨(R u57 Z3022 57),(R Z6891 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4455 u117 117),(R Z7844 u40 40),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4591 u107 107),Z7851,(R u1 Z7 1)⟩,⟨Z1023,(R Z5316 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5960,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6897,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4990 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R Z5439 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2342 u110 110),Z6272,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3388,Z7220,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5098 u84 84) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1559,(R Z5573 u117 117),Z1559,Z1559⟩,⟨(R u98 Z2605 98),(R (R Z6552 u28 28) u40 40),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3606,(R Z7522 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z782,(R (R Z5204 u90 90) u117 117),Z782,Z782⟩,⟨Z1788,(R Z5719 u107 107),Z1788,Z1788⟩,⟨Z2738,Z6793,Z2738,Z2738⟩,⟨Z3823,(R Z7700 u40 40),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R Z4906 u84 84),Z35,Z35⟩,⟨Z1089,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1089,Z1089⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6024,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3121 u122 122),Z6948,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5025 u107 107) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,(R Z5475 u107 107),Z1353,Z1353⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6356,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3447,Z7263,Z3447,Z3447⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5125 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1633,Z5602,Z1633,Z1633⟩,⟨Z2646,Z6648,Z2646,Z2646⟩,⟨Z3649,(R Z7568 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),(R Z5231 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1845 98),(R (R Z5742 u63 63) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u126 Z2815 126),Z6823,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,(R (R Z7736 u28 28) u40 40),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4933 u117 117),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1113,(R (R Z5383 u90 90) u107 107),Z1113,Z1113⟩,⟨Z2248,Z6108,Z2248,Z2248⟩,⟨(R u126 Z3203 126),Z7016,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1388,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1388,Z1388⟩,⟨Z2489,Z6436,Z2489,Z2489⟩,⟨Z3506,Z7366,Z3506,Z3506⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1657,(R Z5639 u117 117),Z1657,Z1657⟩,⟨Z2668,Z6708,Z2668,Z2668⟩,⟨Z3725,(R Z7594 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z885,(R Z5259 u107 107),Z885,Z885⟩,⟨Z1863,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1863,Z1863⟩,⟨(R u57 Z2938 57),(R Z6844 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4123 u84 84),Z7779,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4964,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5406 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u76 Z2287 76),Z6192,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3339,(R (R Z7132 u28 28) u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5075 u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1472 u30 30),Z5536,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6496 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z7481 u40 40),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R Z5181 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1744 98),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2686,Z6751,Z2686,Z2686⟩,⟨Z3762,Z7628,Z3762,Z3762⟩⟩,⟨⟨Z958,Z5290,Z958,Z958⟩,⟨Z1924,(R Z5848 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2960 121),Z6878,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7825 u40 40),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4645 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u23 23),(R Z5321 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5976,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6905,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4997,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1274 121),Z5447,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2351 62),Z6288,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,Z7241,Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z5103 u84 84),Z599,Z599⟩,⟨(R (R Z1578 u23 23) u63 63),(R (R Z5580 u63 63) u127 127),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2620,(R Z6564 u28 28),Z2620,Z2620⟩,⟨Z3613,(R Z7528 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z800,Z5211,Z800,Z800⟩,⟨(R (R Z1814 u67 67) u103 103),Z5726,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2744,(R Z6801 u40 40),Z2744,Z2744⟩,⟨Z3828,(R Z7713 u40 40),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4913 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R Z5357 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6040,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6957,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5032 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R Z6364 u28 28),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3456,Z7288,Z3456,Z3456⟩⟩,⟨⟨Z652,(R Z5131 u84 84),Z652,Z652⟩,⟨Z1639,(R Z5618 u107 107),Z1639,Z1639⟩,⟨Z2651,Z6664,Z2651,Z2651⟩,⟨Z3656,Z7579,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z856 65),(R Z5238 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1849,(R (R Z5752 u63 63) u127 127),Z1849,Z1849⟩,⟨Z2825,(R Z6829 u28 28),Z2825,Z2825⟩,⟨Z3868,(R Z7753 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1119,Z1119⟩,⟨(R (R Z2264 u12 12) u42 42),Z6128,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u126 Z3303 126),Z7024,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,(R Z5059 u84 84),Z493,Z493⟩,⟨Z1392,Z5513,Z1392,Z1392⟩,⟨Z2500,Z6452,Z2500,Z2500⟩,⟨Z3519,(R Z7391 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z681,(R (R (R Z5161 u84 84) u107 107) u117 117),Z681,Z681⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5646 u63 63) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u56 Z2673 56),Z6720,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3732,(R Z7600 u40 40),Z3732,Z3732⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5264 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,Z5821,Z1885,Z1885⟩,⟨(R u57 Z2943 57),(R Z6851 u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4131 u84 84),(R Z7787 u40 40),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨Z265,Z4971,Z265,Z265⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2304,Z6212,Z2304,Z2304⟩,⟨Z3353,(R Z7164 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5081 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1497,(R Z5551 u107 107),Z1497,Z1497⟩,⟨(R u121 Z2548 121),(R Z6515 u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5688,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2706,Z6755,Z2706,Z2706⟩,⟨Z3776,Z7641,Z3776,Z3776⟩⟩,⟨⟨Z974,(R Z5294 u117 117),Z974,Z974⟩,⟨(R (R Z1950 u34 34) u40 40),Z5855,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6884,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4371,Z7830,Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4689 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1051 87),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5988,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3106,Z6921,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z339 7),Z5004,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5455 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2364 62),Z6308,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,Z7245,Z3425,Z3425⟩⟩,⟨⟨Z621,(R (R Z5111 u84 84) u117 117),Z621,Z621⟩,⟨(R u87 Z1590 87),(R Z5589 u107 107),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2632,(R Z6584 u40 40),Z2632,Z2632⟩,⟨Z3617,Z7536,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z814 1),Z5217,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R (R Z5731 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u62 Z2780 62),(R Z6808 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,Z7717,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4919 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5364 u90 90) u107 107),Z1103,Z1103⟩,⟨Z2194,Z6056,Z2194,Z2194⟩,⟨(R u62 Z3181 62),Z6976,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z436,Z5040,Z436,Z436⟩,⟨Z1369,(R (R Z5487 u63 63) u127 127),Z1369,Z1369⟩,⟨(R (R Z2475 u40 40) u64 64),Z6408,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3472,(R Z7322 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z5136 u84 84),Z657,Z657⟩,⟨Z1646,Z5625,Z1646,Z1646⟩,⟨Z2660,(R Z6675 u40 40),Z2660,Z2660⟩,⟨Z3670,Z7585,Z3670,Z3670⟩⟩,⟨⟨Z875,(R Z5243 u117 117),Z875,Z875⟩,⟨(R u98 Z1855 98),(R Z5796 u107 107),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R Z2851 u23 23) u63 63),Z6835,(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨Z3876,(R (R Z7760 u28 28) u40 40),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4945 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1125,(R Z5395 u90 90),Z1125,Z1125⟩,⟨(R u106 Z2279 106),(R Z6152 u40 40),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5064 u84 84) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1430 76),Z5521,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2504 u110 110),Z6472,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3527,Z7428,Z3527,Z3527⟩⟩,⟨⟨Z692,(R Z5170 u84 84),Z692,Z692⟩,⟨(R u65 Z1698 65),(R Z5654 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),Z6728,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3738,(R Z7613 u40 40),Z3738,Z3738⟩⟩,⟨⟨Z917,(R Z5279 u107 107),Z917,Z917⟩,⟨Z1895,(R Z5828 u117 117),Z1895,Z1895⟩,⟨(R u57 Z2947 57),(R Z6864 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4175 u84 84) u117 117),Z7792,(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4978 u63 63) u127 127),Z270,Z270⟩,⟨(R u56 Z1195 56),Z5424,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2316,Z6236,Z2316,Z2316⟩,⟨Z3372,Z7200,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2582,Z6524,Z2582,Z2582⟩,⟨Z3574,Z7499,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R Z5195 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5696,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2716 u84 84),Z6760,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3784,(R Z7690 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z982,Z5301,Z982,Z982⟩,⟨(R u98 Z1957 98),(R (R Z5862 u63 63) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩,⟨Z4427,(R Z7836 u40 40),Z4427,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4729 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5344 u90 90),Z1077,Z1077⟩,⟨(R u57 Z2100 57),(R Z6011 u40 40),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3117,Z6929,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z389 1),(R Z5008 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),(R Z5460 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2402,Z6336,Z2402,Z2402⟩,⟨Z3441,(R Z7253 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z632,(R Z5119 u84 84),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5597 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6632,Z2642,Z2642⟩,⟨Z3642,(R Z7559 u40 40),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z827 1),Z5222,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1838,Z5736,Z1838,Z1838⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6814,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3858,(R Z7725 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4926,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5369 u90 90) u117 117),Z1108,Z1108⟩,⟨Z2210,Z6080,Z2210,Z2210⟩,⟨(R u126 Z3195 126),Z6990,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5046 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1374,(R (R Z5493 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2485,Z6428,Z2485,Z2485⟩,⟨Z3500,Z7344,Z3500,Z3500⟩⟩,⟨⟨Z667,(R Z5141 u84 84),Z667,Z667⟩,⟨Z1653,(R (R Z5631 u63 63) u127 127),Z1653,Z1653⟩,⟨Z2664,(R Z6688 u40 40),Z2664,Z2664⟩,⟨Z3675,(R Z7590 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z879,(R Z5249 u107 107),Z879,Z879⟩,⟨(R u98 Z1859 98),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6839 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3881,(R Z7764 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4955,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5401 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6176,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3326,(R Z7097 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5069 u84 84) u117 117),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1459,(R (R Z5531 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u57 Z2512 57),Z6484,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z7456 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5174 u84 84) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1704 65),(R Z5659 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2682,(R Z6743 u40 40),Z2682,Z2682⟩,⟨Z3754,(R Z7623 u40 40),Z3754,Z3754⟩⟩,⟨⟨Z941,(R (R (R Z5284 u63 63) u107 107) u127 127),Z941,Z941⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5837 u63 63) u127 127),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2956 121),Z6870,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4211,Z7820,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4983,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1203 u23 23),Z5429,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2332,Z6252,Z2332,Z2332⟩,⟨Z3382,Z7206,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5093 u84 84) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1547 u90 90),(R (R Z5565 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u98 Z2589 98),Z6532,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3593,(R Z7517 u40 40),Z3593,Z3593⟩⟩,⟨⟨Z774,(R Z5200 u90 90),Z774,Z774⟩,⟨Z1765,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1765,Z1765⟩,⟨Z2725,Z6772,Z2725,Z2725⟩,⟨Z3803,(R Z7694 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z992 u28 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1974 u110 110),Z5902,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3032 57),Z6892,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4467 u63 63) u127 127),(R Z7845 u40 40),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33330 ok33330)
