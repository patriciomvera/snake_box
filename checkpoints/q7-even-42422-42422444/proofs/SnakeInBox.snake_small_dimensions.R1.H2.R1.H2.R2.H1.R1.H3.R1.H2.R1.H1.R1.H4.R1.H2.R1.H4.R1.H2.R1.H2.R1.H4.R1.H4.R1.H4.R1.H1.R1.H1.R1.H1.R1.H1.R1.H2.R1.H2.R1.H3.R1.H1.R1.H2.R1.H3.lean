import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s29333 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112162400288779) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 7379517379178834346028) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 1130525561388253192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303956185273) (lf 7969885233938512265236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221195) (lf 15034171527) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 136354072559668) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1130507971215212582) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 936849888569327652) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 837769596718497846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341807) (lf 9150485882748046737466) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 1130525565817438282) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 999907980739330118) (lf 3342667) (lf 3342667))) (node (node (lf 1826975) (lf 105557411659816) (lf 1826975) (lf 1826975)) (node (lf 98531217821735768159698950) (lf 1035937872572366920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7231979435594699227144) (lf 1957999) (lf 1957999)) (node (lf 109961632866376) (lf 8560289168072744091736) (lf 109961632866376) (lf 109961632866376)))) (node (node (node (lf 1204363) (lf 1026922978950807610) (lf 1204363) (lf 1204363)) (node (lf 102266125508746) (lf 1008916279237083180) (lf 102266125508746) (lf 102266125508746)) (node (lf 1062963875027648652) (lf 134701986775060) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941693) (lf 972874286602321942) (lf 1941693) (lf 1941693))) (node (node (lf 112711552966797) (lf 136354475335800) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617327796375) (lf 7379562420672666271798) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 1130531061228175402) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408169) (lf 1071953479478394918) (lf 3408169) (lf 3408169))) (node (node (lf 12416376981) (lf 102265051234362) (lf 12416376981) (lf 12416376981)) (node (lf 21475369022) (lf 1026922976736215098) (lf 21475369022) (lf 21475369022)) (node (lf 128108608413863) (lf 7231790284410349322248) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408231) (lf 936856486981271620) (lf 3408231) (lf 3408231))) (node (node (lf 15101075613) (lf 864793387331960872) (lf 15101075613) (lf 15101075613)) (node (lf 44535120453641) (lf 15034171478) (lf 44535120453641) (lf 44535120453641)) (node (lf 24696963176) (lf 8560181037701221892104) (lf 24696963176) (lf 24696963176)) (lf 109960223064104))) (node (node (node (lf 4630683653) (lf 105562176831552) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 9150611975841031946284) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1130507970141470742) (lf 13893198023) (lf 13893198023)) (node (lf 3260675) (lf 8560262110191096102934) (lf 3260675) (lf 3260675))) (node (node (lf 1302663) (lf 10469408808) (lf 1302663) (lf 1302663)) (node (lf 34638576050203) (lf 119860459126838) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321433) (lf 134705745100904) (lf 15101321433) (lf 15101321433)) (node (lf 3424565) (lf 8191246172719034187814) (lf 3424565) (lf 3424565))) (node (node (lf 14564139145) (lf 109961632628808) (lf 14564139145) (lf 14564139145)) (node (lf 6644359235) (lf 1035933474257289280) (lf 6644359235) (lf 6644359235)) (node (lf 8121032807) (lf 6272631650169745866760) (lf 8121032807) (lf 8121032807)) (node (lf 3359091) (lf 1044953873154637912) (lf 3359091) (lf 3359091))) (node (node (lf 12013854883) (lf 1035937872303685672) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614661) (lf 126458467795046) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056419) (lf 792727002301153292) (lf 2056419) (lf 2056419)) (lf 136348502523944))) (node (node (node (lf 581639) (lf 14631403659) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 123158187737140) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 1130517866014703642) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178765) (lf 6272640672762163413028) (lf 3178765) (lf 3178765))) (node (node (lf 1712273) (lf 112161730035756) (lf 1712273) (lf 1712273)) (node (lf 12685107373) (lf 9150611981338590085174) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 1130522266477199422) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 108864000622662) (lf 3473729) (lf 3473729))) (node (node (lf 10537361549) (lf 126458870857830) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311491) (lf 1117004871196672072) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915977) (lf 101166882029576) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441023) (lf 8560226106682844512324) (lf 3441023) (lf 3441023))) (node (node (lf 125355869642914) (lf 15033253928) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035209) (lf 1130488177992351752) (lf 128107132035209) (lf 128107132035209)) (node (lf 974903) (lf 7674584206371291693076) (lf 974903) (lf 974903)) (lf 105562444922932)))) (node (node (node (node (lf 548883) (lf 1026920779659116598) (lf 548883) (lf 548883)) (node (lf 1333122667058085924) (lf 7084387488397454164012) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 981897982089117834) (lf 1130485979237498892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9445854497302812229816) (lf 8781587009179482718228) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269899) (lf 126458468065382) (lf 1269899) (lf 1269899)) (node (lf 1387137825643986964) (lf 1035953265466703924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 1130522264866586662) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7969930278730879074340) (lf 3195163) (lf 3195163))) (node (node (lf 10537312389) (lf 100066027814966) (lf 10537312389) (lf 10537312389)) (node (lf 106115691405495) (lf 112162669150266) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616103) (lf 1130525566220091472) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 999917876343980120) (lf 3342673) (lf 3342673))) (node (node (lf 12819095703) (lf 15032811560) (lf 12819095703) (lf 12819095703)) (node (lf 927851487757353094) (lf 126457528238166) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 909359) (lf 7969849198544423469064) (lf 909359) (lf 909359)) (lf 10469851147))) (node (node (node (lf 1597587) (lf 1116994971229945914) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 123158993928236) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1103490770289606676) (lf 6376005711) (lf 6376005711)) (node (lf 210014640652350) (lf 855785094336987158) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7527046286980775231620) (lf 1035953267949748324) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 1008911881861595190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331803290) (lf 134702926528574) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162411) (lf 909828290939273254) (lf 3162411) (lf 3162411))) (node (node (lf 1777815) (lf 105563585953856) (lf 1777815) (lf 1777815)) (node (lf 12953575601) (lf 900825484362317888) (lf 12953575601) (lf 12953575601)) (node (lf 135805726941351) (lf 792716006916276232) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342697) (lf 936857586492899398) (lf 3342697) (lf 3342697))) (node (node (lf 1008911880251736208) (lf 1026922976333217832) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 48933703852101) (lf 126458870415446) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 8560226073697495678984) (lf 974899) (lf 974899)) (lf 9060401192))) (node (node (node (lf 11074084997) (lf 109956934729735) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 864791188308672564) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1103500666028621846) (lf 16040714439) (lf 16040714439)) (node (lf 3326211) (lf 828753601236353050) (lf 3326211) (lf 3326211))) (node (node (lf 1187857) (lf 109961632350248) (lf 1187857) (lf 1187857)) (node (lf 1414162721943142426) (lf 112162400714806) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272273) (lf 134703329247300) (lf 15101272273) (lf 15101272273)) (node (lf 3408183) (lf 8781623047872106397734) (lf 3408183) (lf 3408183))) (node (node (lf 1270046982769172490) (lf 125358017052772) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 15235326147) (lf 123158188081216) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 7305649318299359805448) (lf 8121032805) (lf 8121032805)) (node (lf 3375481) (lf 7305793463174249873470) (lf 3375481) (lf 3375481))) (node (node (lf 8338730055520019054755) (lf 15034056744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013063) (lf 125359358820452) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859763) (lf 972874285931233292) (lf 1859763) (lf 1859763)) (lf 123156846174252))) (node (node (node (lf 1630343) (lf 13691076619) (lf 1630343) (lf 1630343)) (node (lf 12886352044) (lf 1116998268757737524) (lf 12886352044) (lf 12886352044)) (node (lf 1728595) (lf 138000521789476) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 792727003911766052) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 94568469839916) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 918839889582620730) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727339076) (lf 1103490773510832196) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227973) (lf 122058140155998) (lf 3227973) (lf 3227973))) (node (node (lf 12684861581) (lf 1117018062383415396) (lf 12684861581) (lf 12684861581)) (node (lf 125907840311429) (lf 1035937872303800392) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 936845488643768328) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 13691314187) (lf 8781560015069509140550) (lf 13691314187) (lf 13691314187))) (node (node (lf 125355869642884) (lf 126450951569448) (lf 125355869642884) (lf 125355869642884)) (node (lf 8560262138234951729288) (lf 134701986676744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712130743) (lf 7674611227969055965204) (lf 16712130743) (lf 16712130743)) (lf 15033524276)))) (node (node (node (node (lf 1138821) (lf 100064887128118) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 7379562415175108132908) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 138000521592844) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056379) (lf 6272631657866327261206) (lf 2056379) (lf 2056379))) (node (node (lf 9887652990688889487364) (lf 125359359058020) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 7379535399074901999670) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 134701986955306) (lf 8120901705) (lf 8120901705)) (node (lf 3178789) (lf 828755801064947750) (lf 3178789) (lf 3178789))) (node (node (lf 10256777031044682629126) (lf 1035927980323160118) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144299327646) (lf 123159933567034) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 108203214782563847118798886) (lf 1130531064315183192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 882809992917844030) (lf 3318163) (lf 3318163))) (node (node (lf 1581215) (lf 837769590141796392) (lf 1581215) (lf 1581215)) (node (lf 1035941177349128326) (lf 125359359623268) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927759) (lf 7305793433487435923464) (lf 7449927759) (lf 7449927759)) (lf 94567328481320))) (node (node (node (lf 872488965) (lf 112163071459339) (lf 872488965) (lf 872488965)) (node (lf 1351104630041640972) (lf 1026915279752052780) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 1130534358286712852) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 1044936278686892054) (lf 17249018049) (lf 17249018049))) (node (node (lf 647215) (lf 1117018061242564708) (lf 647215) (lf 647215)) (node (lf 9076653868811560468630) (lf 918844287360761910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 138001998282822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 1044936279760633894) (lf 3309867) (lf 3309867))) (node (node (lf 1220745) (lf 1035933477881299008) (lf 1220745) (lf 1220745)) (node (lf 141300197695665) (lf 9150485886046581620800) (lf 141300197695665) (lf 141300197695665)) (node (lf 8781695141208057757862) (lf 7674521149379438624776) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539307) (lf 1071965575314260038) (lf 3539307) (lf 3539307))) (node (node (lf 2886000675) (lf 123158187737128) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 1117018059967332438) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 8560289124092278980616) (lf 2056437) (lf 2056437)) (lf 15033524264))) (node (node (node (lf 13221601413) (lf 123158725189704) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 123157516566580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513254010252492816) (lf 1130494776270176282) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3482023) (lf 8191102050933888303130) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 125354795368488) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 123159933534262) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 138002669437008) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 909823893161197610) (lf 3440955) (lf 3440955))) (node (node (lf 120409073885339) (lf 14631010390) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 1035933474525855808) (lf 14161633475) (lf 14161633475)) (node (lf 57731139051561) (lf 7010510420318724866056) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473785) (lf 8191246185913173721150) (lf 3473785) (lf 3473785))) (node (node (lf 55528357437477) (lf 15033090088) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147913) (lf 136354475212906) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007269) (lf 936849886958714892) (lf 2007269) (lf 2007269)) (lf 94565113888779))) (node (node (node (lf 9740205138888510980100) (lf 15033491542) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 123158724673588) (lf 1466419) (lf 1466419)) (node (lf 119860928987282) (lf 1130514568150859812) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260687) (lf 882802294994272292) (lf 3260687) (lf 3260687))) (node (node (lf 10403094675) (lf 109961632350260) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244527) (lf 8412580091001303466042) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474425509) (lf 1130514570432561222) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 972881984928546878) (lf 3260743) (lf 3260743))) (node (node (lf 4228112411) (lf 819749693805658152) (lf 4228112411) (lf 4228112411)) (node (lf 1026930679425286276) (lf 1026940575230492744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545429098570) (lf 882806691161735176) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 94568469331979) (lf 8560262136579375169606) (lf 94568469331979) (lf 94568469331979))) (node (node (lf 88859811084653856798556166) (lf 864785690750517292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1486230763019452426) (lf 1130507969201946632) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 206716307161192) (lf 1044931880506163220) (lf 206716307161192) (lf 206716307161192)) (lf 126450682724363)))) (node (node (node (node (lf 1138823) (lf 119859250782266) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 864785693569187884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027697860) (lf 1130517865075179532) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581))) (node (node (lf 112711552868493) (lf 126458870718566) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 1008908583326662710) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 1130512369530224682) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 101166882275366) (lf 3211559) (lf 3211559))) (node (node (lf 12282159251) (lf 900822190525055034) (lf 12282159251) (lf 12282159251)) (node (lf 105015844192414) (lf 1026943872825851962) (lf 105015844192414) (lf 105015844192414)) (node (lf 128108608643239) (lf 828739306377019400) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424613) (lf 999903583229689918) (lf 3424613) (lf 3424613))) (node (node (lf 1581213) (lf 100061329932328) (lf 1581213) (lf 1581213)) (node (lf 57729259987013) (lf 1035953272311824484) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040902862) (lf 7453376393276635529224) (lf 16040902862) (lf 16040902862)) (lf 102263641554984))) (node (node (node (lf 1409392645) (lf 1026926277217255488) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059301) (lf 1035951071141085228) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 1130496975025029142) (lf 14027448523) (lf 14027448523)) (node (lf 3187075) (lf 7969876227838769135638) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 1117019159478976523) (lf 1302673) (lf 1302673)) (node (lf 16711688377) (lf 8412616117599299239990) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 138002669371472) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457325) (lf 8191210143922015158310) (lf 3457325) (lf 3457325))) (node (node (lf 14564139157) (lf 109961632464968) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 1035940077366984768) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 6272586614173472079880) (lf 1908841) (lf 1908841)) (node (lf 3441009) (lf 999913478834339920) (lf 3441009) (lf 3441009))) (node (node (lf 11476967587) (lf 112163608395816) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 15034171498) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056439) (lf 6125012663782550487052) (lf 2056439) (lf 2056439)) (lf 126450682626059))) (node (node (node (lf 1105927) (lf 109960223342664) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 864793387331960884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556881) (lf 1130507970409906202) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 936849887898239002) (lf 3227913) (lf 3227913))) (node (node (lf 1187977) (lf 94568469397548) (lf 1187977) (lf 1187977)) (node (lf 9224227824150619963546) (lf 123157516992566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 1044936280029069354) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539944263818) (lf 15034171548) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6778593349) (lf 123158994157640) (lf 6778593349) (lf 6778593349)) (node (lf 66527500509225) (lf 7010528434717234380808) (lf 66527500509225) (lf 66527500509225)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 125358956118056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 1117019159479009382) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121147479) (lf 8560262104693537964044) (lf 8121147479) (lf 8121147479)) (lf 100064618266676))) (node (node (node (lf 13490069641) (lf 126452897726550) (lf 13490069641) (lf 13490069641)) (node (lf 12550856883) (lf 125351037157428) (lf 12550856883) (lf 12550856883)) (node (lf 5973254165) (lf 134701986922534) (lf 5973254165) (lf 5973254165)) (node (lf 3227925) (lf 972874287541846052) (lf 3227925) (lf 3227925))) (node (node (lf 12013723795) (lf 15033663540) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 900822185827434554) (lf 4362592287) (lf 4362592287)) (node (lf 130307497435301) (lf 1103509465343000646) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 972885283463430212) (lf 3162443) (lf 3162443))) (node (node (lf 6375858207) (lf 1035922479140667432) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 123158724952136) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 972878683709308936) (lf 15906676941) (lf 15906676941)) (node (lf 100066027552779) (lf 8560226109981379395658) (lf 100066027552779) (lf 100066027552779))) (node (node (lf 100066766635142) (lf 94565113954348) (lf 100066766635142) (lf 100066766635142)) (node (lf 113813212455107) (lf 1130512367248523272) (lf 113813212455107) (lf 113813212455107)) (node (lf 141303956299993) (lf 8560145015501272629268) (lf 141303956299993) (lf 141303956299993)) (lf 837769590141796363))))) (node (node (node (node (node (lf 286725) (lf 100064618528822) (lf 286725) (lf 286725)) (node (lf 57727112241189) (lf 918834391084875820) (lf 57727112241189) (lf 57727112241189)) (node (lf 927853687049044106) (lf 1103509461182251016) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835801273) (lf 8560181044298291658772) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 352267) (lf 15034171531) (lf 352267) (lf 352267)) (node (lf 837769598262853778) (lf 125359358771252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641470487) (lf 1130512369261789222) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293463) (lf 1044936279626416164) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 864791194482769974) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 119860459159610) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 1130531063375659082) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178833) (lf 1044943977013116998) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 109955995041832) (lf 10671579287) (lf 10671579287)) (node (lf 113812943986883) (lf 1117002666804592712) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449960551) (lf 7305766411889671651336) (lf 7449960551) (lf 7449960551)) (lf 10470088790))) (node (node (node (lf 1335435) (lf 1035930175722176523) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 900814490588217388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 138000521658388) (lf 1695823) (lf 1695823)) (node (lf 1153058959936815292) (lf 999895884366594070) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 6346382602072256233604) (lf 136354475368568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015642742935) (lf 918839889314185270) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 1130534359763107882) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 855785095410728998) (lf 3424553) (lf 3424553))) (node (node (lf 14563860629) (lf 1116994972639232058) (lf 14563860629) (lf 14563860629)) (node (lf 2621505) (lf 9150611983537613340730) (lf 2621505) (lf 2621505)) (node (lf 131407143526599) (lf 7305577260705321746440) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 972885284000301124) (lf 3424615) (lf 3424615))) (node (node (lf 1843345) (lf 112162668757032) (lf 1843345) (lf 1843345)) (node (lf 57730333745223) (lf 126458467762262) (lf 57730333745223) (lf 57730333745223)) (node (lf 24696963152) (lf 8781541966586139164680) (lf 24696963152) (lf 24696963152)) (lf 109960491499560))) (node (node (node (lf 4630814725) (lf 105562445267008) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1130512368188047382) (lf 14966972619) (lf 14966972619)) (node (lf 3285391) (lf 8781623039076013375510) (lf 3285391) (lf 3285391))) (node (node (lf 1695879) (lf 100066027552808) (lf 1695879) (lf 1695879)) (node (lf 1414164371814629418) (lf 123158994010166) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345490641) (lf 134706147754094) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 8781559997477323096102) (lf 3473717) (lf 3473717))) (node (node (lf 972878684649324680) (lf 1117002669220626504) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13356277955) (lf 123159933616192) (lf 13356277955) (lf 13356277955)) (node (lf 7047274569) (lf 792723703497785352) (lf 7047274569) (lf 7047274569)) (node (lf 3391859) (lf 1071975470918910040) (lf 3391859) (lf 3391859))) (node (node (lf 15235080355) (lf 109958276907048) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 1117019166055792742) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056403) (lf 101166882062348) (lf 2056403) (lf 2056403)) (lf 136348770959400))) (node (node (node (lf 1122439) (lf 15034056715) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 1026926274868150324) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 1130525562596212762) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 792724804888477732) (lf 3195149) (lf 3195149))) (node (node (lf 14027202705) (lf 119858311430188) (lf 14027202705) (lf 14027202705)) (node (lf 12685107357) (lf 9150620988537844842550) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 1130525565012131902) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 111063023878218) (lf 3522881) (lf 3522881))) (node (node (lf 12684861595) (lf 15033663594) (lf 12684861595) (lf 12684861595)) (node (lf 125907840344261) (lf 119860189904968) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899593) (lf 855780695350951944) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473791) (lf 8191327254005001420868) (lf 3473791) (lf 3473791))) (node (node (lf 1026915284114751620) (lf 136354475212840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 1130493675550572552) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798647) (lf 792724803814735892) (lf 7986798647) (lf 7986798647)) (lf 109960223064116)))) (node (node (node (node (lf 548899) (lf 1026920779927552054) (lf 548899) (lf 548899)) (node (lf 1333122667058085896) (lf 7379535393577343860780) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 114912724082885) (lf 1130488178260787212) (lf 114912724082885) (lf 114912724082885)) (node (lf 9187586568371679461560) (lf 6125012669280108625942) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1400971) (lf 14630600715) (lf 1400971) (lf 1400971)) (node (lf 169328347742228) (lf 125351439925300) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973401673) (lf 1130525563401519142) (lf 5973401673) (lf 5973401673)) (node (lf 3277083) (lf 8191327236412815376420) (lf 3277083) (lf 3277083))) (node (node (lf 85771907383428) (lf 119858982518838) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 119859250380858) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273252903) (lf 1130531063778312272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 1044953872617767000) (lf 3359063) (lf 3359063))) (node (node (lf 14966841503) (lf 125351036878888) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 15034171596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960551) (lf 8191210127429340741640) (lf 7449960551) (lf 7449960551)) (lf 10470121578))) (node (node (node (lf 1597603) (lf 1116994971498381370) (lf 1597603) (lf 1597603)) (node (lf 1351104630041640972) (lf 1035940076024807468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 1130514567077117972) (lf 7449747535) (lf 7449747535)) (node (lf 210014640521278) (lf 891813891356016662) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 253969) (lf 125351439925259) (lf 253969) (lf 253969)) (node (lf 9076653869361651925142) (lf 8412580088802280210486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 138001461411902) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195179) (lf 936849888703545382) (lf 3195179) (lf 3195179))) (node (node (lf 12416376969) (lf 119859653607488) (lf 12416376969) (lf 12416376969)) (node (lf 106115557171377) (lf 1008916280579260480) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 828744803935240200) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 972886383511928902) (lf 3391851) (lf 3391851))) (node (node (lf 1335331) (lf 1116994970222805032) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 15033253974) (lf 57729796874309) (lf 57729796874309)) (node (lf 811059) (lf 8191327221019652587528) (lf 811059) (lf 811059)) (lf 9328836648))) (node (node (node (lf 13221568645) (lf 109960223178824) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 900819985864507444) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1130525562327777302) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 7010510430214329516058) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 13691486248) (lf 1140957193) (lf 1140957193)) (node (lf 105016045559979) (lf 119858981945398) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248821465) (lf 134703463465030) (lf 17248821465) (lf 17248821465)) (node (lf 3424567) (lf 101166882308138) (lf 3424567) (lf 3424567))) (node (node (lf 10404224882845061103626) (lf 126457528680550) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 1117015865776078912) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 6272640657369000624136) (lf 7047258185) (lf 7047258185)) (node (lf 3408249) (lf 7969876249829001691198) (lf 3408249) (lf 3408249))) (node (node (lf 1351717) (lf 125358016593960) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1117018066946818148) (lf 128107132035271) (lf 128107132035271)) (node (lf 1728691) (lf 1044931879969292300) (lf 1728691) (lf 1728691)) (lf 1026915282369413164))) (node (node (node (lf 1122313) (lf 136353133158520) (lf 1122313) (lf 1122313)) (node (lf 11879678096) (lf 112163608395828) (lf 11879678096) (lf 11879678096)) (node (lf 712787) (lf 138001058660388) (lf 712787) (lf 712787)) (node (lf 3162383) (lf 7010528450110397169700) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 1116987276057837612) (lf 1812127763) (lf 1812127763)) (node (lf 864795044787617948) (lf 864793388808405050) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1603338648727339044) (lf 1103500669115629636) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162439) (lf 127555698294888) (lf 3162439) (lf 3162439))) (node (node (lf 846763051944411276) (lf 126454307045478) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878649893058) (lf 109958277021768) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136355080093896) (lf 972874285662797832) (lf 136355080093896) (lf 136355080093896)) (node (lf 10470088744) (lf 7969930297422576746566) (lf 10470088744) (lf 10470088744))) (node (node (lf 1368103) (lf 1117019159478976552) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 138000521560072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781943) (lf 891809493175287828) (lf 16577781943) (lf 16577781943)) (lf 125351036878859)))) (node (node (node (node (lf 1204357) (lf 1116992772475125814) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 918839888643096620) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 1130507969470382092) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105595) (lf 792723704437309462) (lf 2105595) (lf 2105595))) (node (node (lf 1206973497100812292) (lf 125359359090788) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512784544503578662) (lf 918836590779252790) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549304248486510664) (lf 138000521838634) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3195173) (lf 7010528451209908797478) (lf 3195173) (lf 3195173))) (node (node (lf 10256777044238822162438) (lf 100066027978806) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565935583414) (lf 1026940574290968634) (lf 105565935583414) (lf 105565935583414)) (node (lf 108203214755541699262988326) (lf 1130534362850115672) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 891817192172601406) (lf 3342687) (lf 3342687))) (node (node (lf 1843359) (lf 864791188308672552) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 126458871251046) (lf 1646665) (lf 1646665)) (node (lf 1958118) (lf 7674728314962298044424) (lf 1958118) (lf 1958118)) (lf 9060122664))) (node (node (node (lf 1409359877) (lf 105562176667712) (lf 1409359877) (lf 1409359877)) (node (lf 164929764360204) (lf 1035922479141011500) (lf 164929764360204) (lf 164929764360204)) (node (lf 6375989319) (lf 1130488178931875862) (lf 6375989319) (lf 6375989319)) (node (lf 17248821441) (lf 7305766419586253045782) (lf 17248821441) (lf 17248821441))) (node (node (lf 81605370723245044590002182) (lf 126450951569419) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953526455) (lf 900819986804178998) (lf 12953526455) (lf 12953526455)) (node (lf 123160269373646) (lf 134703731834954) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375405) (lf 1071957877524906022) (lf 3375405) (lf 3375405))) (node (node (lf 1515669) (lf 105563586117696) (lf 1515669) (lf 1515669)) (node (lf 17248559281) (lf 112163071639616) (lf 17248559281) (lf 17248559281)) (node (lf 9076843046387410583718) (lf 7969669054559328321544) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3285391) (lf 936859785516154954) (lf 3285391) (lf 3285391))) (node (node (lf 3422871587) (lf 1026926274868150312) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 126450951569494) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007267) (lf 8781650052977196253192) (lf 2007267) (lf 2007267)) (lf 125353386082344))) (node (node (node (lf 11074183301) (lf 1026930675263766600) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 1026920777309929524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 1130496975293464602) (lf 123709085573325) (lf 123709085573325)) (node (lf 3383707) (lf 8560036932408750424090) (lf 3383707) (lf 3383707))) (node (node (lf 1187981) (lf 126454307012648) (lf 1187981) (lf 1187981)) (node (lf 105015911211163) (lf 1035947773277290550) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 138003608961118) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 972874287944499242) (lf 3473723) (lf 3473723))) (node (node (lf 120409073868947) (lf 126454307012694) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 9150620994035402981440) (lf 15235375299) (lf 15235375299)) (node (lf 8121032777) (lf 7305658325498614562824) (lf 8121032777) (lf 8121032777)) (node (lf 3539321) (lf 7969930293024530235454) (lf 3539321) (lf 3539321))) (node (node (lf 55528894308389) (lf 125351037157416) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311039013061) (lf 1035953265735155812) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023543) (lf 972878683977744396) (lf 2023543) (lf 2023543)) (lf 94567328989228))) (node (node (node (lf 79791760605864921497911300) (lf 15033524310) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 1117002666804314164) (lf 3691421747) (lf 3691421747)) (node (lf 680005) (lf 1130525563267301412) (lf 680005) (lf 680005)) (node (lf 3293455) (lf 891809494249029668) (lf 3293455) (lf 3293455))) (node (node (lf 12013707411) (lf 13691486260) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 8486367067296275890234) (lf 35738356244511) (lf 35738356244511)) (node (lf 125909316706469) (lf 1130517868967493702) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 1044939578966605886) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 864785690750451752) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878448541828) (lf 119860190068808) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098538) (lf 891813890416492552) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 94568470110252) (lf 8781623065464292442182) (lf 94568470110252) (lf 94568470110252))) (node (node (lf 88859811120682653817520134) (lf 900814488306352172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 1103489669972656136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 206716307161176) (lf 891813891221798932) (lf 206716307161176) (lf 206716307161176)) (lf 126453166161972)))) (node (node (node (node (lf 1204359) (lf 119859250815034) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 9150449846254446313516) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 1130525561656688652) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105533) (lf 7010510428015306260502) (lf 2105533) (lf 2105533))) (node (node (lf 95118293049477) (lf 15033491562) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 8412553067204515938358) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 1130514568553513002) (lf 16711885001) (lf 16711885001)) (node (lf 3227943) (lf 891809494383247398) (lf 3227943) (lf 3227943))) (node (node (lf 819742003734659206) (lf 112162669559866) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 1035951072080609338) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 7305541231908302716936) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457381) (lf 1044939579503476798) (lf 3457381) (lf 3457381))) (node (node (lf 1843357) (lf 123157516566568) (lf 1843357) (lf 1843357)) (node (lf 40136939708425) (lf 126457528270950) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902862) (lf 7674737322161552801800) (lf 16040902862) (lf 16040902862)) (lf 102263909990440))) (node (node (node (lf 2483134469) (lf 1026926277485690944) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 123156845903916) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 134701986791446) (lf 14027448519) (lf 14027448519)) (node (lf 3195139) (lf 8781541974282720559126) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 1117019160754192486) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 900819988146356278) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610177917086) (lf 134704671359064) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522861) (lf 8560145025396877279270) (lf 3522861) (lf 3522861))) (node (node (lf 1515657) (lf 119860190478408) (lf 1515657) (lf 1515657)) (node (lf 5033730115) (lf 112163071803456) (lf 5033730115) (lf 5033730115)) (node (lf 7047274597) (lf 7305604282303086018568) (lf 7047274597) (lf 7047274597)) (node (lf 3457393) (lf 1044949475108126800) (lf 3457393) (lf 3457393))) (node (node (lf 12013838499) (lf 109956934729768) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 136354476015736) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023651) (lf 7453178237092054122508) (lf 2023651) (lf 2023651)) (lf 126453166161960))) (node (node (node (lf 73735) (lf 109960491778120) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 123157785034804) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 1130511268944838682) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 8191210137324945391642) (lf 3260681) (lf 3260681))) (node (node (lf 11879456905) (lf 819749700650844204) (lf 11879456905) (lf 11879456905)) (node (lf 9224218816401005428890) (lf 1117015865104990262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 1130512370872401982) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 8781505956480817807402) (lf 3375425) (lf 3375425))) (node (node (lf 8043618171440365453450) (lf 14631010410) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 1026932878649098312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 7305676339897124077576) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359103) (lf 7969885260326791331908) (lf 3359103) (lf 3359103))) (node (node (lf 125905692565667) (lf 14630600744) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502109321) (lf 1130480481410842632) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147447) (lf 7674521155976508391444) (lf 8121147447) (lf 8121147447)) (lf 100064886702132))) (node (node (node (lf 900799099506311300) (lf 126450683002891) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388643) (lf 126450683002932) (lf 12282388643) (lf 12282388643)) (node (lf 565269) (lf 138000521805862) (lf 565269) (lf 565269)) (node (lf 3162391) (lf 1044931881579905060) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 125354795368500) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148527) (lf 981894682412384314) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229124) (lf 1130531063107223622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195211) (lf 1071964475265761348) (lf 3195211) (lf 3195211))) (node (node (lf 1302683) (lf 94565113888808) (lf 1302683) (lf 1302683)) (node (lf 98530627489893313900199942) (lf 1117015866312949832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 999900281473581064) (lf 15906676909) (lf 15906676909)) (node (lf 100066028249142) (lf 8560262138778398425162) (lf 100066028249142) (lf 100066028249142))) (node (node (lf 126455045701766) (lf 1116987273641361452) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416455883) (lf 1130514566271811592) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956299961) (lf 7674728321559367811092) (lf 141303956299961) (lf 141303956299961)) (lf 837769595577647158))))) (node (node (node (node (node (lf 548869) (lf 119858982379574) (lf 548869) (lf 548869)) (node (lf 57727112241161) (lf 1008906383632285740) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300426) (lf 1130531058946473992) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9445854497302812360920) (lf 7969930269934786052116) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 614411) (lf 126458468032614) (lf 614411) (lf 614411)) (node (lf 169328347856932) (lf 15033253940) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 1130514568285077542) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 8560145024297365651492) (lf 3326231) (lf 3326231))) (node (node (lf 1243022085866012676) (lf 900819991501799478) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4228309023) (lf 123158994042938) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 1130534361910591562) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 1071965574777389126) (lf 3211601) (lf 3211601))) (node (node (lf 12819095707) (lf 13690634280) (lf 12819095707) (lf 12819095707)) (node (lf 127007083520195) (lf 14631403606) (lf 127007083520195) (lf 127007083520195)) (node (lf 909419) (lf 7453340364479616499720) (lf 909419) (lf 909419)) (lf 126454307283046))) (node (node (node (lf 1597579) (lf 1035930178205564986) (lf 1597579) (lf 1597579)) (node (lf 102266058326154) (lf 9150485875051465343020) (lf 102266058326154) (lf 102266058326154)) (node (lf 5436465227) (lf 1130507970007253012) (lf 5436465227) (lf 5436465227)) (node (lf 7449862207) (lf 1044931880640380950) (lf 7449862207) (lf 7449862207))) (node (node (lf 7526974222789667537028) (lf 1035953267681312868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802505322663) (lf 864791189785149494) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967331868874) (lf 16443179184) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))) (node (node (lf 1237129) (lf 900825489059938368) (lf 1237129) (lf 1237129)) (node (lf 106115691389105) (lf 9150620990736868098106) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 7674512142180183867400) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 1044942878038360132) (lf 3457383) (lf 3457383))) (node (node (lf 1843393) (lf 119859250151464) (lf 1843393) (lf 1843393)) (node (lf 48933166964745) (lf 14630600790) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696914000) (lf 8191264170624869285896) (lf 24696914000) (lf 24696914000)) (lf 13691314216))) (node (node (node (lf 9463472261) (lf 1116998269764829248) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 1116987273641803820) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1130514567211335702) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 8781695096670051434518) (lf 3293443) (lf 3293443))) (node (node (lf 1695903) (lf 102265050841128) (lf 1695903) (lf 1695903)) (node (lf 1414164371814629402) (lf 1026932877441138742) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321425) (lf 138004682637422) (lf 15101321425) (lf 15101321425)) (node (lf 3522869) (lf 7969930279830390702118) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 14631403676) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1026943873228505152) (lf 13624713411) (lf 13624713411)) (node (lf 7047274537) (lf 828752500516749320) (lf 7047274537) (lf 7047274537)) (node (lf 3473779) (lf 1071978769453793374) (lf 3473779) (lf 3473779))) (node (node (lf 12013887651) (lf 1117002666804314152) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147973) (lf 136354072559722) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056371) (lf 855780695619387404) (lf 2056371) (lf 2056371)) (lf 864785695783780396))) (node (node (node (lf 1237127) (lf 15034056843) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1035933474257109044) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 1130534358689366042) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 828753601907441700) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 123156846313516) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 1116992771199942710) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1130531062570352702) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 114361558761552) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 136354475507832) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 123158724788296) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080093924) (lf 882802293115224072) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539327) (lf 8560262135479863541828) (lf 3539327) (lf 3539327))) (node (node (lf 125355399856260) (lf 1035953265466703912) (lf 125355399856260) (lf 125355399856260)) (node (lf 7969930299079227113608) (lf 1130494775062216712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575)) (lf 9060401204)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667058069512) (lf 1008908582655574060) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 114912724082829) (lf 1130494775330652172) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445854496202495295672) (lf 7010456384819777716246) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1663115) (lf 14630871146) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 1117018059967332404) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1130531060959739942) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 8560262117887677497380) (lf 3293467) (lf 3293467))) (node (node (lf 1237015) (lf 123157517402166) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 123157785264186) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 1130534362313244752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 1071975470382039128) (lf 3178841) (lf 3178841))) (node (node (lf 1302685) (lf 126450682724392) (lf 1302685) (lf 1302685)) (node (lf 1035937878814244998) (lf 14631403626) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076833839) (lf 8560145008904202862600) (lf 61030076833839) (lf 61030076833839)) (lf 136349911810059))) (node (node (node (lf 7158066364012550996100) (lf 900825487650652224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 164929764409380) (lf 1117004869317623852) (lf 164929764409380) (lf 164929764409380)) (node (lf 5302214727) (lf 1103503964429336596) (lf 5302214727) (lf 5302214727)) (node (lf 210014103650366) (lf 936849887629803542) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 385041) (lf 125353654567012) (lf 385041) (lf 385041)) (node (lf 9076626847213796245654) (lf 8486367065097252634678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 134703329181764) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 972878685722574886) (lf 3244331) (lf 3244331))) (node (node (lf 14563860617) (lf 123158188490816) (lf 14563860617) (lf 14563860617)) (node (lf 12953559217) (lf 8412616123096857378880) (lf 12953559217) (lf 12953559217)) (node (lf 9076870068535266394310) (lf 7231799291609604079624) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441003) (lf 999907981276201030) (lf 3441003) (lf 3441003))) (node (node (lf 2617548835) (lf 900825483422728232) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 136354475212886) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 8560262102494514708488) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 14630871080))) (node (node (node (lf 10000375941) (lf 109956934729739) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 112162400288820) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 1130534358420930582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3416479) (lf 7305658335394219212826) (lf 3416479) (lf 3416479))) (node (node (lf 5435957261) (lf 14631010344) (lf 5435957261) (lf 5435957261)) (node (lf 105016045559963) (lf 123157516828726) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248821457) (lf 138002266783818) (lf 17248821457) (lf 17248821457)) (node (lf 3359035) (lf 855780697632653354) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 13691486314) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 8486529200181396406336) (lf 14161600707) (lf 14161600707)) (node (lf 7047258153) (lf 792724803009429512) (lf 7047258153) (lf 7047258153)) (node (lf 3424633) (lf 7674737351848366751806) (lf 3424633) (lf 3424633))) (node (node (lf 29139809902627) (lf 126457528238120) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912455614601) (lf 126458870448230) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224480056518695862450) (lf 855785093665898508) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035922479140667403))) (node (node (node (lf 40134926016521) (lf 136353133191288) (lf 40134926016521) (lf 40134926016521)) (node (lf 105564995944592) (lf 109956934729780) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 1130507971080994852) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 101166882258980) (lf 3211535) (lf 3211535))) (node (node (lf 3422773267) (lf 100066027552820) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 981890284365807674) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 1130525565414785092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 130854233178222) (lf 3211591) (lf 3211591))) (node (node (lf 1302559) (lf 1117019161895043174) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 1117002666804428872) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080077512) (lf 1044931879700856840) (lf 136355080077512) (lf 136355080077512)) (node (lf 10469310475) (lf 8191291226307494019142) (lf 10469310475) (lf 10469310475))) (node (node (lf 56628540153895) (lf 136347495776296) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262142083443753096) (lf 134702523547656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2039929) (lf 936845489449074708) (lf 2039929) (lf 2039929)) (lf 125353654517812)))) (node (node (node (node (lf 1335429) (lf 864793387331960843) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1008911881190506540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 1130512367516958732) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 8560027923010472411158) (lf 2056429) (lf 2056429))) (node (node (lf 9887652990688889487364) (lf 126458870685798) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 837769592020877366) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 138001058709546) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309861) (lf 8191120071929467584550) (lf 3309861) (lf 3309861))) (node (node (lf 10256777044239291965446) (lf 1116992773615976502) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565935583390) (lf 1035947773545726010) (lf 105565935583390) (lf 105565935583390)) (node (lf 108203214782563847118569510) (lf 1130534363252768862) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375461) (lf 936853188446388286) (lf 3375461) (lf 3375461))) (node (node (lf 15101075615) (lf 900819985864507432) (lf 15101075615) (lf 15101075615)) (node (lf 44535120453701) (lf 15034056810) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040902862) (lf 7969876220142187741192) (lf 16040902862) (lf 16040902862)) (lf 9328558120))) (node (node (node (lf 2483101701) (lf 119859653468224) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 123159933452332) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1130493676490096662) (lf 7449731143) (lf 7449731143)) (node (lf 141303889002688) (lf 7969849206241004863510) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187979) (lf 126453166194790) (lf 1187979) (lf 1187979)) (node (lf 136902151184567) (lf 981894682143948854) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373598) (lf 138002266718282) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391789) (lf 7305766428382346068006) (lf 3391789) (lf 3391789))) (node (node (lf 1777813) (lf 1116998271174115392) (lf 1777813) (lf 1777813)) (node (lf 9445602264933595545776) (lf 123158994092096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266164902) (lf 8191029983444245594120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375473) (lf 1044946176573243466) (lf 3375473) (lf 3375473))) (node (node (lf 3422904355) (lf 1035933474257109032) (lf 3422904355) (lf 3422904355)) (node (lf 57730333810761) (lf 1117019159478976598) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007251) (lf 792714907673067532) (lf 2007251) (lf 2007251)) (lf 125353654517800))) (node (node (node (lf 13221666949) (lf 1035937874518523976) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 1035927976698888244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 138000521707546) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 101166882177050) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 10469851176) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029098) (lf 1026943872557416502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778806339) (lf 138004280049768) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 1044931881982558250) (lf 3522875) (lf 3522875))) (node (node (lf 6862900449933387776138) (lf 10469851222) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8338874188302428700867) (lf 112163608510536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032745) (lf 7453232278088559411208) (lf 8121032745) (lf 8121032745)) (node (lf 3187075) (lf 8191327250706466537534) (lf 3187075) (lf 3187075))) (node (node (lf 55528894341157) (lf 126450683002920) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035269) (lf 9150621013826612281444) (lf 128107132035269) (lf 128107132035269)) (node (lf 991351) (lf 1044936278015803404) (lf 991351) (lf 991351)) (lf 1116987274648551468))) (node (node (node (lf 9740205152082650513412) (lf 125353386082390) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3959857203) (lf 15034056756) (lf 3959857203) (lf 3959857203)) (node (lf 729157) (lf 1130534359360454692) (lf 729157) (lf 729157)) (node (lf 3326223) (lf 909823892758544420) (lf 3326223) (lf 3326223))) (node (node (lf 14161191059) (lf 10469687348) (lf 14161191059) (lf 14161191059)) (node (lf 4362592315) (lf 864793390150582330) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132933) (lf 1103500669249847366) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 891820490170613828) (lf 3342663) (lf 3342663))) (node (node (lf 4228112407) (lf 900814488306286632) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878649892996) (lf 1117012567778066504) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1630363545428901930) (lf 909828288926007304) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 10469408779) (lf 8560289158177139441734) (lf 10469408779) (lf 10469408779))) (node (node (lf 88859811120685952352403462) (lf 94563771777068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1486246156383641610) (lf 1130511267736879112) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 206716307046488) (lf 936849887495585812) (lf 206716307046488) (lf 206716307046488)) (lf 136348502523956)))) (node (node (node (node (lf 1335431) (lf 123157785698362) (lf 1335431) (lf 1335431)) (node (lf 837764100167843978) (lf 918844286689673260) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027697804) (lf 1130534357749841932) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007277) (lf 101166882144278) (lf 2007277) (lf 2007277))) (node (node (lf 112710479093893) (lf 15033253899) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 8486340043499488362550) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 1130517867088445482) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260711) (lf 972874287676063782) (lf 3260711) (lf 3260711))) (node (node (lf 1237141) (lf 119859250954298) (lf 1237141) (lf 1237141)) (node (lf 21475369022) (lf 123157785428026) (lf 21475369022) (lf 21475369022)) (node (lf 131407277777063) (lf 792714907404632072) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539301) (lf 1071961177267748926) (lf 3539301) (lf 3539301))) (node (node (lf 12953297041) (lf 1026920777309929512) (lf 12953297041) (lf 12953297041)) (node (lf 48933703852103) (lf 1117019165116268646) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944145) (lf 7969885227341442498568) (lf 7449944145) (lf 7449944145)) (lf 105562176487464))) (node (node (node (lf 4630618117) (lf 1035933476472012864) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 1117015864433901612) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 138000521674774) (lf 14966989007) (lf 14966989007)) (node (lf 3227907) (lf 7969930271034297679894) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 136348770959466) (lf 1302667) (lf 1302667)) (node (lf 1531963) (lf 9150485880549023481910) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 138003206242392) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375413) (lf 8781505954281794551846) (lf 3375413) (lf 3375413))) (node (node (lf 1777801) (lf 1026930676673052744) (lf 1777801) (lf 1777801)) (node (lf 6644342851) (lf 123158187917376) (lf 6644342851) (lf 6644342851)) (node (lf 66527500755045) (lf 8781343808202534502408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 1071971072872398928) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 119860189790248) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485877828) (lf 125358956167268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2023635) (lf 792723703766220812) (lf 2023635) (lf 2023635)) (lf 9060565032))) (node (node (node (lf 188423) (lf 1117002667811340360) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 900825483422728244) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 1130512368456482842) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293449) (lf 8560181047596826542106) (lf 3293449) (lf 3293449))) (node (node (lf 14026940553) (lf 864785696924631084) (lf 14026940553) (lf 14026940553)) (node (lf 9224227823600260169882) (lf 8486529194683838267446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 104465954111550) (lf 3408193) (lf 3408193))) (node (node (lf 8043618172539877081226) (lf 136354072854648) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 112713432342723) (lf 1035940077903855688) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835916005) (lf 8191120055436793167880) (lf 136904835916005) (lf 136904835916005)) (node (lf 3383707) (lf 8560181070686570725444) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 125359358771240) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 1103463281693196296) (lf 128106595131529) (lf 128106595131529)) (node (lf 974951) (lf 8559982885914686996500) (lf 974951) (lf 974951)) (lf 102263909990452))) (node (node (node (lf 1138699) (lf 9329000534) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 15034171444) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 134702523793446) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211543) (lf 882806693040783396) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 10469851188) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148511) (lf 1008916280176607290) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003074085041039229092) (lf 1130534361642156102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244363) (lf 936857585956028486) (lf 3244363) (lf 3244363))) (node (node (lf 1302679) (lf 1116987273641295912) (lf 1302679) (lf 1302679)) (node (lf 98531217785703672605851654) (lf 1026930673317609544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 1044936277747367944) (lf 15906480301) (lf 15906480301)) (node (lf 102265051504698) (lf 8191327260602071187536) (lf 102265051504698) (lf 102265051504698))) (node (node (lf 1035927981061849222) (lf 6863008545114027376684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 1130517864806744072) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905775456473) (lf 7969876226739257507860) (lf 136905775456473) (lf 136905775456473)) (lf 864791193341919286))))) (node (node (node (node (node (lf 286739) (lf 123157517230134) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 8412535047308448284716) (lf 57727112224777) (lf 57727112224777)) (node (lf 981896882577490058) (lf 1130534357481406472) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9445854497302812360888) (lf 8560226080294565445652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1155211) (lf 126458467762187) (lf 1155211) (lf 1155211)) (node (lf 169328347856916) (lf 136354475212852) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511405016791359471638) (lf 1130517866820010022) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162395) (lf 8560181053094384680996) (lf 3162395) (lf 3162395))) (node (node (lf 10537312403) (lf 112162401124406) (lf 10537312403) (lf 10537312403)) (node (lf 96111964126363120197550110) (lf 1035940076964331578) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 1130522267685158992) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 972891880533196880) (lf 3244369) (lf 3244369))) (node (node (lf 14966579355) (lf 5771788328) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 15034056790) (lf 127007486189767) (lf 127007486189767)) (node (lf 909415) (lf 7674701293364533772296) (lf 909415) (lf 909415)) (lf 126454307012619))) (node (node (node (lf 1335443) (lf 102261695397899) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 119860459044908) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1103489670777962516) (lf 5436465223) (lf 5436465223)) (node (lf 210014640652382) (lf 1071953478404653078) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7527046280383705464964) (lf 1035953265466703883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010591510958326464662) (lf 981890284097372214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868826) (lf 16845832368) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522857) (lf 891813892429758502) (lf 3522857) (lf 3522857))) (node (node (lf 1515671) (lf 112163072213056) (lf 1515671) (lf 1515671)) (node (lf 12953575609) (lf 918844288031850560) (lf 12953575609) (lf 12953575609)) (node (lf 135805726941383) (lf 7969660047360073564168) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178857) (lf 1071964475802632260) (lf 3178857) (lf 3178857))) (node (node (lf 15101075601) (lf 123157785034792) (lf 15101075601) (lf 15101075601)) (node (lf 57729259986953) (lf 125359358771286) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 7969930263337716285448) (lf 974947) (lf 974947)) (lf 13691346984))) (node (node (node (lf 10000343173) (lf 1116998270033264704) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 837769590141796404) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 1130517865746268182) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 792723704705744922) (lf 3318163) (lf 3318163))) (node (node (lf 927828394321723526) (lf 105563585773608) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1414164371814563866) (lf 1035940076695896118) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345441489) (lf 138001461477438) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 8191327237512327004198) (lf 3359031) (lf 3359031))) (node (node (lf 1270031589404983306) (lf 15034056860) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14161584323) (lf 1035951072483262528) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 7010501413119470108680) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 1071984267011932264) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 13690912808) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 1035953273654001764) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 891809492638416908) (lf 1859795) (lf 1859795)) (lf 900814492534374444))) (node (node (node (lf 1368199) (lf 126457528238091) (lf 1368199) (lf 1368199)) (node (lf 105564995944592) (lf 105560230330420) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 134701986906148) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260685) (lf 8781397866791225835556) (lf 3260685) (lf 3260685))) (node (node (lf 1543675923) (lf 1026915283510263852) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 7379562422871689527354) (lf 12953559197) (lf 12953559197)) (node (lf 57731139018789) (lf 1130534361105285182) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 118759605272664) (lf 3195205) (lf 3195205))) (node (node (lf 10537312397) (lf 125354795417700) (lf 10537312397) (lf 10537312397)) (node (lf 125907571875973) (lf 1026930672914841672) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108541542600) (lf 891809492369981448) (lf 128108541542600) (lf 128108541542600)) (node (lf 100064618266635) (lf 8560199086184591867974) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 1026915284114751620) (lf 1117018059967332392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560226109437932765320) (lf 1130496974085505032) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712130791) (lf 7674593213570546450452) (lf 16712130791) (lf 16712130791)) (lf 15033491508)))) (node (node (node (node (lf 1106053) (lf 1035927979182309430) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 837764095804915756) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 134701986709516) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 8191048005539336503318) (lf 2056411) (lf 2056411))) (node (node (lf 1155085) (lf 136354072715384) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 1117019159478976564) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 1130534359494672422) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326235) (lf 792727004045983782) (lf 3326235) (lf 3326235))) (node (node (lf 10256632915856606773254) (lf 1026920781068402742) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911309471) (lf 1035930175722405946) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118798918) (lf 1103503968992739416) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277145) (lf 1071984266475061352) (lf 3277145) (lf 3277145))) (node (node (lf 15100797085) (lf 136347495333928) (lf 15100797085) (lf 15100797085)) (node (lf 1035941177416278150) (lf 136354073247864) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449960527) (lf 8781505937789120135176) (lf 7449960527) (lf 7449960527)) (lf 136349911965816))) (node (node (node (lf 1089541) (lf 112163072041024) (lf 1089541) (lf 1089541)) (node (lf 164929764409356) (lf 123156845740076) (lf 164929764409356) (lf 164929764409356)) (node (lf 6375989323) (lf 1130531059751780372) (lf 6375989323) (lf 6375989323)) (node (lf 17249018081) (lf 999900282413105174) (lf 17249018081) (lf 17249018081))) (node (node (lf 647185) (lf 1117018060974129252) (lf 647185) (lf 647185)) (node (lf 9076653869361651826838) (lf 864791191127326774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1576312102153994270) (lf 134703463399494) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3260715) (lf 999900283486847014) (lf 3260715) (lf 3260715))) (node (node (lf 14564139159) (lf 1026926278626541632) (lf 14564139159) (lf 14564139159)) (node (lf 12953526449) (lf 900825485704495168) (lf 12953526449) (lf 12953526449)) (node (lf 9076870068535266394278) (lf 7453160220494521352200) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 1044943977549987910) (lf 3457387) (lf 3457387))) (node (node (lf 2885984291) (lf 112163071459368) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 1035953265466703958) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023669) (lf 8781623031379431981064) (lf 2023669) (lf 2023669)) (lf 15033491496))) (node (node (node (lf 11074117765) (lf 109960491614280) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 100061329932340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1130493676758532122) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 7453232287984164061210) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 15033663528) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 1035927976699150390) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564909264) (lf 134704134553680) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3391803) (lf 891809494651682858) (lf 3391803) (lf 3391803))) (node (node (lf 120407060603027) (lf 136353133330552) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 9150611986836148224064) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 828753600028393480) (lf 66527500738601) (lf 66527500738601)) (node (lf 3449251) (lf 7969885257028256448574) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 13691076648) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 1117019166458445926) (lf 128107668906183) (lf 128107668906183)) (node (lf 2040053) (lf 891813890684928012) (lf 2040053) (lf 2040053)) (lf 1035922481624170540))) (node (node (node (lf 9740061023700435124228) (lf 14630871126) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12886352016) (lf 119860189790260) (lf 12886352016) (lf 12886352016)) (node (lf 14698569875) (lf 1130512369127571492) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 855780697230000164) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 105563585773620) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244535) (lf 1008911882130030650) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727093284) (lf 1103509465208782916) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 891817191635730494) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 136349911810154) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 123159933681736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 855785093397463048) (lf 61030076604459) (lf 61030076604459)) (node (lf 10470121512) (lf 8560226107782356140102) (lf 10470121512) (lf 10470121512))) (node (node (lf 88858040197222780681601030) (lf 819749693805723692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 138001058430984) (lf 1663051) (lf 1663051)) (node (lf 1693419988264484952) (lf 972874286468104212) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 126452897726516)))) (node (node (node (node (lf 1597573) (lf 864793392365174842) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8412580083304722071596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1130514566540247052) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056381) (lf 792724803948953622) (lf 2056381) (lf 2056381))) (node (node (lf 95118293082253) (lf 126458870415371) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512780695877238806) (lf 981886985562439734) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 1130507971483648042) (lf 15101272265) (lf 15101272265)) (node (lf 3162407) (lf 8560054953404329705510) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 864793393506025530) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 119859250544698) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108608643271) (lf 1130534363923857512) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391845) (lf 972881985465417790) (lf 3391845) (lf 3391845))) (node (node (lf 1286289) (lf 112162400288808) (lf 1286289) (lf 1286289)) (node (lf 48933166964805) (lf 136354475901048) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958094) (lf 8560172030501967134728) (lf 1958094) (lf 1958094)) (lf 100064886702120))) (node (node (node (lf 4630585349) (lf 123158188318784) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1026943871886327852) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1130494776001740822) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 8191210135125922136086) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 1117019160485757030) (lf 1187975) (lf 1187975)) (node (lf 16711622839) (lf 1008916279908171830) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 134704134488144) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 7969849215037097885734) (lf 3440941) (lf 3440941))) (node (node (lf 14563844233) (lf 112163609083976) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 1026932878112227392) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 6051225685288554807304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 972891881070067792) (lf 3408241) (lf 3408241))) (node (node (lf 11208532131) (lf 1116998268757737512) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 125359359737956) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 828743704692031500) (lf 2007219) (lf 2007219)) (lf 126452897726504))) (node (node (node (lf 13221798021) (lf 1035937874786959432) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 100062672109620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 138001058578458) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 891813891624452122) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 136349911810088) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029082) (lf 1035951071812173878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778806307) (lf 138004682702958) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 936849888971980842) (lf 3277119) (lf 3277119))) (node (node (lf 8043492070650799079562) (lf 136349911810134) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 119860459274312) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 8781397851398063046664) (lf 7047028777) (lf 7047028777)) (node (lf 3219847) (lf 8560262132181328658494) (lf 3219847) (lf 3219847))) (node (node (lf 88253503491431971867082756) (lf 15034171432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455598217) (lf 1117018059967381604) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 1071957875780075532) (lf 8121147495) (lf 8121147495)) (lf 1116987274916986924))) (node (node (node (lf 9740205152083120300038) (lf 125353654517846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959873587) (lf 136353133035572) (lf 3959873587) (lf 3959873587)) (node (lf 729109) (lf 1130496976098770982) (lf 729109) (lf 729109)) (node (lf 3195157) (lf 936845490522816548) (lf 3195157) (lf 3195157))) (node (node (lf 10403111059) (lf 14631010356) (lf 10403111059) (lf 10403111059)) (node (lf 4362592311) (lf 918844287629197370) (lf 4362592311) (lf 4362592311)) (node (lf 128108474179749) (lf 1130525565549002822) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424585) (lf 936856486444400708) (lf 3424585) (lf 3424585))) (node (node (lf 6375596055) (lf 123156845396008) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1026943873765376072) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 936849886690279432) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 10470121524) (lf 8781695123058330501190) (lf 10470121524) (lf 10470121524))) (node (node (lf 127005875298467) (lf 123156845461548) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 1103490769484300296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303956300009) (lf 7674701299961603538964) (lf 141303956300009) (lf 141303956300009)) (lf 136348770959412)))) (node (node (node (node (lf 1597575) (lf 1026922978682372154) (lf 1597575) (lf 1597575)) (node (lf 94569476931722) (lf 900814489246040108) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062962225558880396) (lf 1130494775867523092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007229) (lf 891809493309505558) (lf 2007229) (lf 2007229))) (node (node (lf 112711552835717) (lf 15033524330) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642841239) (lf 837769593363054646) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 1130525563669954602) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 1044931881714122790) (lf 3309863) (lf 3309863))) (node (node (lf 10134659209) (lf 123157785837626) (lf 10134659209) (lf 10134659209)) (node (lf 21475369022) (lf 1117015865373425722) (lf 21475369022) (lf 21475369022)) (node (lf 135805324288199) (lf 828743704423596040) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359079) (lf 891820490707484740) (lf 3359079) (lf 3359079))) (node (node (lf 15100780689) (lf 1035927976698888232) (lf 15100780689) (lf 15100780689)) (node (lf 57729796874311) (lf 136353133035626) (lf 57729796874311) (lf 57729796874311)) (node (lf 202317522337872) (lf 8191246156226359771144) (lf 202317522337872) (lf 202317522337872)) (lf 105562444922920))) (node (node (node (lf 2483200005) (lf 1035933476740448320) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 8486529189186280128556) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 138001058545686) (lf 16040730831) (lf 16040730831)) (node (lf 3252619) (lf 8191291199919214952470) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 94568469332008) (lf 1695883) (lf 1695883)) (node (lf 34638576115755) (lf 112162400550966) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345490649) (lf 138003608895582) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 7453376409769309945894) (lf 3391797) (lf 3391797))) (node (node (lf 1777849) (lf 1035937875927810120) (lf 1777849) (lf 1777849)) (node (lf 5033746499) (lf 1026926274868330560) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 6125057697579801018376) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539313) (lf 999917876880851032) (lf 3539313) (lf 3539313))) (node (node (lf 11476983971) (lf 1026930672914726952) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527523827993837576) (lf 1117018066544164964) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603)) (lf 9329000488))) (node (node (node (lf 319495) (lf 1117002668079775816) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 112163071459380) (lf 7449468971) (lf 7449468971)) (node (lf 8265082710607389065360) (lf 1130514567479771162) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326217) (lf 8560262112390119358490) (lf 3326217) (lf 3326217))) (node (node (lf 1450129) (lf 900814493943660588) (lf 1450129) (lf 1450129)) (node (lf 12953559227) (lf 1026920777712959542) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 1130517868430622782) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 107764488994884) (lf 3440961) (lf 3440961))) (node (node (lf 10537361557) (lf 125359359230052) (lf 10537361557) (lf 10537361557)) (node (lf 125907571876035) (lf 112163608674376) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608659657) (lf 8781415865796572561416) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408255) (lf 7969930296323065118788) (lf 3408255) (lf 3408255))) (node (node (lf 94569074278532) (lf 126458870415400) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668971721) (lf 1130485978969063432) (lf 128107668971721) (lf 128107668971721)) (node (lf 974935) (lf 792723704303091732) (lf 974935) (lf 974935)) (lf 105557411659787))) (node (node (node (lf 106507) (lf 136348502523990) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 14630600756) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 138001058676774) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 891813892295540772) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 136349911810100) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 8412616119798322495546) (lf 4228341815) (lf 4228341815)) (node (lf 9003056068993060733092) (lf 1130517869235929162) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293515) (lf 972886382975057990) (lf 3293515) (lf 3293515))) (node (node (lf 1564831) (lf 100059182432296) (lf 1564831) (lf 1564831)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307430383788) (lf 1071957875511640072) (lf 130307430383788) (lf 130307430383788)) (node (lf 105563585773579) (lf 8560262142076933308496) (lf 105563585773579) (lf 105563585773579))) (node (node (lf 126456052375686) (lf 7084369473998944649260) (lf 126456052375686) (lf 126456052375686)) (node (lf 120410416439491) (lf 1130522262853320712) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303956185305) (lf 7674737328758622568468) (lf 141303956185305) (lf 141303956185305)) (lf 900819990092513334))))))
set_option maxRecDepth 524288 in
private def p29333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa140e581d315be13f429c864d05722b92326c5d50be1070e86d82771516072c32681c314cd19363268cc72056061462b4a7f8aba14ba326c5e121aa183c15c8bc50c9a29fa545c5e104ee435454590df058a1b34368875d0e9e1af436582850526074c0f68bc50b62170430a8bbd21c2183c5e04bbd8c1e2ef2870c55d09f9437e3078a7e9517178486a864d151617c43a587590d9e42ea86ec3cb08c12a2e2d885c10c2a14e42a784fd1515193613b864ca1b7436c13b8fec978b183c5e250db94ae436613a8feca1af0c9c62b50d58c1e276a869c74f0e99434662c81e91881433e13a8286a197089464b4a9f863618448658a9ea19b184457a90cb85fe0bd45574fed858a0c747f686cca19314bc29990c78892165a54fc2f7153d431613a8284a18733742188ce6a18302243088220a17f061418c50bd865e411c608822918d1309629e8f8e83d3060c0f441658112183c30880310066304c61280f102ca056a85dc27705fe0b1285cc43f0b2d1d6e3ae875b1ff142de629856f18bd42d62258596a0d310fc063505580ba327c64c906902ee4152859c64306311a760db81de8c8703142cb45918c86017c338869d016616440fa46a98eaa1aa2858c60f19363f4c64c50af836214340fa50ad821e30e232cc7470cb142ae3078bfb1fa62fe2835c56f190918fe31f906aa1530174059905f022d429e30784850976322a0e1c28503860b12852c75d0d99428e284850d19f54286307808d1fa6101460a840d19e5427e7fa85f0a13b11fc5d246bf8d7e0a1284dc6110b8a16e40bf9029055a0c6284ccc850a1a33c2331c7570cc5425e7c28714a03b16b480e8714a12b013c051507d8106017c0d8907d042e424e34c90918eae1aaa847c05f20f942362239078a11719ac3aa8660a0b3021c02280a2a033185c022804702d518e6018864700e607c432a800b0c721bac1be46978872406233ac431086a33c2325c6f50166192c33a46478d2e1a7c31c86470caa1bcc82c50898cde02ca843c0b30cd619bc31c863f0caa1bbc82cd05900e54216059837d0cde420e3a386eea103017c0308c82a0ff06ac112507d836207c280cc0870c1e406283dc33f090a0e0283cc60f097541de0138224a0eb017c30881ef202a06ac1128c92a0e7183c218843520e332d47e98cb0a0df15bc19f83f683d302240f4506d9fa633da835c67f021d41a607280eb204e314a833c06f0002043a7d5c0491f5541968148ca6a0c710e4063505da0ba02ca830c7470cfd417e33f87470cdd41763218670a0b705bc0b98c4aa0b300141be50578102020c629467b8eaa19ea808d0110ca941562428116a0a7019c14d81f88d171ccc34550518c2206fc112504f8c220c94826c29b0625412e8198cc48c87190c340810ea03f407c34b504982de043a823c161205d41162af81e4a0871d5434b5041a06640f281fc7570d1140f630b86152077184412a82592073022c0dc8224a06f110c25d50358eaa1baa819c17f0c2240c61948314a05f1844307902d81120562815c611063140a6308817f064e0c52813c1851ff5409634087330d39408e087806f204319ec80fc7550ca919de3ab8676a03b1d743a0501b8116088280cc40d0809405e323869ea0271d7c395c7590e5519ce34f80b30c8e19ca0f4c6110c1e404a0f0c1e1002a07a280ac1b103dd404e07b815ca0231d54335500f8c1e10cc217900d99fa3f4c682500b81720c62804c067200f06dc0fc50058c52400e3b1873b8b421946328873aa00318542e085b10092012c280464f8e9a193c39c85a09f0f17543148f870bdd3ffe034834307193ff600b802b03bd0f5e02583d69ff718443078fe3811205727c5c44709751b262ea8f8a8ca7111c267464d858a1b3436786530c9a1af43a486c9050a17c4101829283873f8c36641c18382070c2e64ff98baa18aa7f0cfe10d993fde1438ff58e963fce3ac86be9fcf3f9c3a64ff18bd2173c31882b50c113fbe7de802c9fdb194c36d4feb8bc218aa7f4c6db0d8f1d7436346c18d823f9e18f864f0dbd3f963ad8fe38eba1af27f0c75d0e911c2e3ae870a9fbf184416b82d904fe087a7eec74f0d813f6e0e3821e88cf189c2cf875b0eba1cd222ec45d0176119a7ecc5e105ee0a4a7ebc1bb03723f3a7eacfcf0473022c0dc821e843b06e411c821c9fa70234220834b08113f467e88da7073e3672306c62f0c193f467e58da90746366a16dc61105c20b6a7e7c61105b53f3617286229f970ed41ce8da09f9301a41c44fc78de23f1639986809f8701a42208fc18716145e28b851f0b993efe05f80c300593ef60dd81bd0b993eee034844107113ee60468c01088610227dbc0690c0a179c1c84fb58896031a7d9c6310c193ec62f3860a9f5f00a40854fad816e03040d44fab80c60f8403d4fa9892a18327d3c5cf0c193e96262843d08c93e8e03180db00f53e8603183dd00f53e7e06f8f9d865e09ba7ccc7550e0513362668622896b02341a28f98896712d406284b287af018c06e83d700f53e6e0c084b7898a10f425b43cd80c610ec1e6838a9f33102c21c84009f2f10ec1e683889f2b15f42e185b51f270ba43114f9185ce188a7c7c5f109d63e363a587178eb21c5a22dc45508b6031a7c5c5f11f1318a47c3c7491f0b1d743ad4acd8bb617ca55bcacd091e2ada7c1c1ed0411) (ReplayFast.packedGroup 6 0x318434b85972239295e62d80cf01960314307861102fe060489b90a10b2e295c84e8ce31a023454881c2c115d9427652b8c5b0196033c0629137214205fc3078611213a2c5c88186252229440e308860f213a031462d80cf0b2e05f46268d0d161611fc68984c91621427652b80c518b6033c89b8597019642840bf817d0c1e0b046208ce719ba15bc881909d19c1440e0bf80c518b6033c89b8a570582337c8818cda94af031452b8597030205fc8a1d0412279440e05c9102a28313242325137830205fc0be8c5b019e032c52b90410c1e1844321913d225a0b0458b8b0b227e15bc89b90fca27f34542428c4ca25b183c6718c4119ce337c60984850d2e44b289bd1370c4a306e60d86971a1144de60e86971a1943f66828cd98c4a340262dca5702f603143078c5b19b231747e990fb2239336662d817b14ae410482b816d018a016c0be817f030244c487e80b30cda1d5c3448147226e336289ccc4d2272339a89ed127192d44ee6218c9919b644e607582c1029544de0a3814901d60b046205135800a01c2833c62520cd44ce67e862519ed44c6898825d04be336c87d8ce6a263410464b8c9921f6403a897c7470c7944ae807912aa1fb03143078597086e33dc87e9108a01b183c80651158ade337266cc0eb1871316e88a8c5b0c86295c820860f02fe444c64b8ce719b23104242912d99ba15bc5d2512b992e097c673511598b64454321817b14ae410482b816d00b6062464b8ce704be02cc33687570df63364894d06f19b933660bd8a572082415c88a816d00b6316c3218ce7192e097c05980c5018202f4307869f88121a7c1a28cd898b74454321817b14ae410482b816d00b6403c059866d0eae1a2462d817d03022b9682b9129029603ac5725129a1de0b0488c5127a232328a892cf9f0555316e88a864314ae05ec06280c1017a183c88e84090d3e0d1462d5123817209aa890c1ff04ce0a3418d8306a23f1214622511d94ae41040bd8159223742dc63243f78ade0fda88cc625193d403e12e900e8d3f19bc3a386ef066e00ac02d839b0d3e0df288bc28d03f1445632184350866060468a5113830205fc67151118cb21c1a887c2c10012052a886c625197d421e02d9086a2133f4c6805107890a42a233ac67519fa10b468251058cd602ca87cd0f904c6099464050f9991e0984673506da0da340284dc625192d2bb62b78b1694af05f452b46738ce607c252bcaed018a295c57681811896189484d8c4095db17142dc810d15da43e488382ed05620a443078aa7032a2b42878c0c521e24412635cc6b065e2a9a635cc951ff631aa883d109198e32ac1979106a21715bc64b5109821a426a87cd0f90636043484d9107817209bc65547438eb21d0c2d650f995da04342e285b905da0ac487c499185ea2642882c18118c543e614890f8a20713241e48464952b0bdc54a50e785ee43e2576c0c52206439a553c60f0c222a9c17f8aeca2070604645810d21361894640510180b6080401a806ea19702f430881ab0362432a63acca31ff631d287fc25d195543f6062842d086233dc68a90fb8a56166a833c56f1a01408e02d8037076601c2807c26519451a7e28281fa83df016c80787110d3e07bc00380032045403e02d865d0d06419a21bc437201d43e6307861105ea2a5a87bc7330dad43d6113826695eb32ac1488c3c953f2a7c57a50f38c2231a481c8c92a1e318942cb8c64a1df43bc6324ffb83723fea877c2c119451ba63a386e8a1db06e412a50eb8db21bd2874c0870c2208dc11050e78b2e323a872c64d1fea431286fd08b01654356027823b218306e40ef50bd8cda02ca7ccc0b308a23e64335505399260b04655504d8c224132820c08b20a1409e5de83229ff71844045823504453fb60db90528123016c065809100e2299e32c8664943303ac087474d858208520e1c083042905660e1902b02b207a404486170b8a16e430a817b208e410450c82aa8d7f1d6435f4159a0561d3453380890c1e18440bd81590332065c1338c6894cf40ac0e18a6703be07a42e285b9004e06dc81382b094cf02243078611002605ec0ae4a19856241447cf825493f30bd418e474da1aa081c86f864d0e9a1d3c36f81cb205607a404481c302f643947fd9047004e439c86089f9039e0c8c53390bd065e324a4fcd02b0112072c0bd90471ff6009c8738611038607a487289f9141e3fb41598a18a1bf43540e5902b03d202240e1861102f63fec823802721ca437c0e790e7141e29147f682b51431439e30b86150c22089412b50e58b8a16e41559033194d438e128825701aa09ba367c7590d9d438605c826e95bf035456f50db8db219a2866c06908760d0c1c4509581aa090c133502b8386315c1598c552023037c1374fed84ea0bd47f64bc5810e03541219094977b434c36f4ae5989618946264adf848609aa366c6c30d4b1cf435241c38d9a070a545c0b3202201c20e1c1c3153e43340cc89128d9b1b3417f81c294af165c62641c383861b363078611162d070e545861121b6070c36690bf155e0c9462a46cd8386295c0e190d504ea0b14366875d0d7a1d2456f8bbd15c92b7e2d885c10c2a17542f882850a72153c0e584fd15bd2ef62d885b90c26182424c8ad89517331c0e18a5721b6070c55790d50b62170430a8275058a1b343ae86bd0e92)) (q (ReplayFast.packedGroup 6 0x31ae2e085b906ee14dc64581710102016c059866f0e8e1a6c05f860f0c2231ac2868b1505820bfc3128c9f20fe07d2635c1710102016c059866d0eae1a2462dd051183f0b040a443f782e20cdc040805b088a10fc2248cff1a12321c679833f04c202cc33787470dde31cc83d837d188e0e940948d06866f0cdc1fb842320f10fde1fb8c81066e295c30784bb0102111c225844319b6339c66e850d067e307c89b4c158dda1bd63ab86fa87ef0fdc2118427085610942cb900c87ef0cdc52b860f07ee12ea25bc08b018d1016046840487ef05c419b808100b6111c22590f9016619ac3aa870307ee456464143f7810205c402d80b30cda1d5c37d866b0eaa19842218447017e18441fb83a122be33c41fa83f10ade001460a43f7810205c402d80b30cda1d5c37d86890cd61d5432a844b088e110c1fb8cf118de0fc21fbc08102e2016c059866d0eae1a2433587550caa0004040817100b602cc33787470dde414425b850d1ff6421c89b820118e10cde040805b0c1e1bd462d8389066e338c66d81731fa633742cb90f9016619b43ab86890df633641f843898c1e10a4212906c866f316c37a859721f244cc3078fd3010205c402d80b30cda1d5c37d8c89076e0cdc63583f702e2020433687570d1244e40948d12866f0e4c03483370711322633687570d1219ac3aa865502e2020402d8c8921fa00061608001029543f63078fd318d719b43ab86fb010231ac8284c5b8dea020402d860f017e108c62d8ce319b605cc7e9844919ba43e467380b30cd619b43aa87570cc21bec1f8800521fa325c89ac56f07e943f630890e9044243f46094cd9810200240a34c5b88461bd4040805b0c1e05c489a90f9016619b43ab86fb22663f4c8c38c5b18d50fde1fb8cd898d718941f88d0098b71bd402d9135084602040b890f9016644cc33687570d12322c62d83930cde1d1c34d80c3066e0024005814b05820e3428281f103ea080414682ef18d5461e33687570d1205c40409051221e461a645cc8b0c4a323a62dc60f1fa619b43ab86fb1912461c3128171084602fc0408c5aa30f19b43ab86fb084602041f8900c98b7316c68083f7193d322633587550caa322289ac171084602fc0408611088a11246788c8304c202cc335866d0eaa1d5c33086890df60fc4002910f182b32648748221182a43f6113809498df05c4040805b000a443c0398c9904023fec63746f58c1e17042dc83770dea165c29b90fd1902436c67350fd8dea165c87c84270102295c02d860f02e202cc06f90fd223b023488e50fd8cde1d1c377866d0eae1bec1bb8427010243f48a2913507e24262606cc7721d2303289ac42721fa19b43ab86fb01020fc468250fd867e43f2644c05b22691bd61bb860f0b8216e437a8c8119124616673917d8a6e436e286909d8b0a2f02644c4270102111466e833f183e30d66399136983f1bb43ab86fb07e12b9660990e9192d1bd61d084270102016c0b886f521f202cc335866f0eaa1d1c32a86ef19122b9408e8071000a00cc8a28c310a1a307a572c08102e2016c059866d0eae1a2405f81450c222b9489f8c5b1ff608942428c35035619cc61b4c898cde1d1c377866b0eaa19541d0842700b645f237ac171084e020402d86f5230a02cc1308c8b090a11f461b812919111bd62228171017e0e84213808100b618448c380b304ba098484e8c77067e43a4110837b181a089c37a90db2299461e02d866d0cde1d5c3a386890dde460c1bd5185888a109c336866f0eae1d1c34486ef230631cc8a2518382e20204004833f02960b0484e51818b2e339a8bfc0b320be04428bec071000a0dea8bdc60f1f36337a8bcc2a3063145de06a916aa2eb183c7cd903319bd45ce3079171811a10228b7c26318f52c1e30a808f083a1844584858b160d45b621e844719e545ae03380c6a2d3183c7cd8cb8a2cf183c7cd9165983243a464e5163994643a460e5161875a11428a8c08d0c1e10241a2801f080a18548a79151018d457e223844b19f9457605d826aa2b710f42258d0ca2b30e842285157a2ae41e652b9078a2af410421e8c9d0b0e44da339c05b0a1a080433944b784ca02040b8805b016619bc3a386ef14ae183c64d8c77096e3e2c64c44b794ae183c2869137096e3272828c66b0eaa1954651808b20a2323c8808c7483df0a440f75155a2aa33c421290b919e545562168427217233fa8a9c26118f533b63078a5719d9427685c909c99db112c25d4c1b983602040b882c119d9306e06580cf183533b665f860f1fa633b468a8cf7086a097c02d80b30cd61d5432a866f0e8e1bbc8a980670cda1d5c3558a57229e34248aa91450a0a07ec0d5858b0431455612f800b0b0a08628a9cd1519ee10d402d8c8b0a1a44d41be4ced8c1e3f4c67b839b074233b425a8d08a29f0234307914ea2a30354210514f8872038c88ed11d0811339e8258ce6a29b00c404a514b817609ba8a4cccd064a32d28a3c6590d5944de212805b067e44da8a2c05b226f0e841be4c738a0a164a62dc05b0c2241441128c8b0372098462d8c729823032c6084001800201c288ec01f018d44562228596a143184404582250056183c2228408a13b016c3088c9b19fe022c82880cf044a0e8464281b904c231c462dc0b3040200d4337865900e5295e062817b18b6032c0678a571816) (ReplayFast.packedGroup 6 0x443219bc001088e4432091c0070002431c6584007800241940008123000e295c30784bb042732ac0a4d10d1989048e2cb80078002048c820800720ca183c30890530ce23312003c12314ae1844225800719b245e482d4007888a112c09190410742000452b805b0c1e18440a48319051a0a6c1518337000e10dc5d282131615001e1d0808100b602cc33787470dde19fc6438cd3000e447a21bccbf090a30f219bc377193e326c61c833f20aa121434290eb06f5052622280010102016c21b812320820522091c3a106ee000430785c10b72048c29b86ab066e05c40b98ce7195631ec65f858f0a1a110c5e0856f1969163e02d8c7b21e6163c28682010c8d0cde00081230d56020452b805b0c2202cc19b866f0e8e1a6c375831920960a348578c7a8dd7000409186ab066e083c1bb85b90b8214dc307861118f6414c662850d16291aae87c916f20950cde0008123010231ec8798cc5035a19ca091c0010896048c0b98cbe8247112c0008cbf0002048c19b825b18f50cde52b8611066e0c542229149000f020402d80070165048e3088445017e0e840008c93044a06ac000808100b631ec65a90f3067e00d410080730caa1d54375863706f60034242847d01d230f465e81231845163e52b861106320a3405f8c7b21e6080483a4337888a000465580010102016c8a98336886f43fc19bcc5b01650526649800194ae183c19b80672082000421181490d56165c21b8ce708621a7c07180c70b1e223221bc43714ae2bb48468c6a8d5705242118377085a1a7c8a785970ce91a7e8a88cfe8293108c213842b084a403487d915119e10006000814902e240cc8ba8cd8829340cc0a48001066e41040338a570d3e165c6458c3f0d56307a645ccdf19ce038c8a78c8a8d57183c30886aa983f426c651469fa2da1a7c50c8c1b0c4a2bb260dccdf0876336a50cc69f1a1a10ec67e46fb993a10ec64c469f887e11246794149a066000419b90410102295c02d81490b2e44ac059866d0eae1bec34f90150102016c19b9041000205242cb912b0166019c52b860f0c22344c355c2c11036189406380e31a19052600083372082020402d81490d1244ac05986ab19be10f467146ab8cda1d5c37d80010d120cdc82080811f3a306c21e844322b641bc67f4689889610fc684414980020cdc820808114ae016c0a4912b016619b43ab86fb0d121a7e64b8cdf19ce453c89446898102016c059866d0eae1a2460f8d128293020421f8cdf02923272000ca570c1e000434f90330976336234fc69f066e295c308831905460a3482782ed0002410450c91808d3f000419b8a570d3e1aac2cb8c3f19c6423466d4c3fa082295c30784bb15db183c3088cf7193e34547e982c115da3402355c08100b6000419b869f226202cc33687570df641043078c3f1a0e1aaa34fc001066e41040408a5700b61a7c2cb912b016619b43ab86fb202a325c673906f22a2337280ac66d0eae1bec19b904114ae183c25d8c1b8102345464f8c1b20de340234fc001066e4104033808100b6183c61f912b016619b43ab86fb1a0e325c673906f19ba023434f4d0780020cdc8208067028a295c307861101be031c40d862521dd30fe2cb8001a066000250cc08100b6325412f80b30cde1d1c33f8a19187d321e1bd8009067e045c6224c358c1e184458846d7890a0442003c66f0e8e1bbc61a40018002001c0b88cd9088e336a003c001066e4104643912b0102016c30780b30cda1d5c37d80070d57325c66d8ce71fa644d466e4007866e4104643912b0102016c05980010c1e18448c38625000e0b04338c585162d001e64f84471931000619b8a57000205c40b78d071881000619b9041190e44ac040805b0166000433687570df6001c671844319ba085619f83f0800f0cdc8208c872256020402d80b30ce21ccc36b866f0e8e1bbc33687570d561a2400080bb00ce3e74160814b0012001c8a282150a0a089c8904f9da082327c221866f0e8e1bbc820905122ae326a000c3a1190e0cdc0408a5700b602cc33787470dde00046738f9d1a0f341c6634f9d8c1e31042428ba50b160dfa000c08100b602cc33687570d1219ac3aa865507420004689c62520a1341e033829d03f2009c08d4c87866e4104040805b0896112466c8c8719b632640a4c2c104ba02cc33687570d12052266cc17102e6338a643c08100b633640598c871a0e09746634d07866e41046438c9499b3111462d4c8781763e7262dcc730cde1d1c377866d0eae1a2489b91452306337219bd033066d0fde12d9014866f0cdc1fb8cdf01c6295c3078c5b0b2e339c6438cdb00d23f4c645ccdd018e183c045910b1119321e6738c810c1e17042dc837722f9316e19b83f719be320430785c10b7210ec21f918519b50fde52b860f07ee108c25d8c5a98d7183c7cd8cf298b7183c62d84371a2a10d421891092265316e211859687ef0fdc19b90790c1e17042dc843d088e112c8ad916d22fa321a1fbc3f70b2e322c0b8808100b60cdc1fb859721f202cc307861118b60ddc7e98c6b19b20b048338b1699b301a452b8c898c4a342464f80e3096d31c606f80c698d705c4040805b016619b43ab86fb0d124144806910f07e1316e30785c10b7214dc89990db0cda1d5c34481710102316a1fbc33707ee43e46359133087631be68486251a19))) (q (q (ReplayFast.packedGroup 6 0x33fc0ae856f004e089464e46398192164452b8639229e31ba31cc0010426032487c80bf02b2295c30786110c7207a40ae802701ca08942c780cb224e1b5c2b79047182d18e621180bf000205643088c6518a2317c85b80851ff643a41128c4f181606ac06586728b23108c06180bf0192000452b805b0c1e184406785910ce2084c4309041201e18e40f4815d004e039407881fb0cd60fbc7e990b11886020c05981f90cde0a3431f466ba082403c0008213019e113c211815900b611342908b0b010602cc33587550caa2e942b7859d1a052e96067805b1862345c01983b900e12c2e651859d1941218600085910ce2084c06490f910c119c605f800102b2295c8af908d088619c42b78cf090c3033c21180bf14ae016c30786110c7207a40ae802701ca08942c783ef1fa642c46418c4301060a4482e458f884600040ac805b0b1e020c059866f0e8e19fc430856f190a2a5c622486180b6313454b8c8e8b1f108c05f805b0b1e31dc61c8085052202cc82f90ac8c73033c21180bf0002056402d860f0c2231746328fd3216e317c7fd90e9044202146278c0b044e02cc01a908b0129164606180bf019200040ac8a570c1e184431c81e902ba009c0788225201e001c0fd850510c2110c2c88aa78742033c21180bf00b601b42c78c2b010600cc54548618192218431c40078c2202fc3078a5702ba009c11280e503d200040ac88610886001c2c8c175189a31142b78c38800f403c06784230002056402d85910d56020c059866f0e8e19fc003805b0a1a313454bc291021d16460678423017e016c0368d05190a163c2c88c4490c3184405f860f14ae05740138225201e0e8406784230002016c109913d01063e6236bd0471839164604181b105221642355cca30a1a31da31cc00102b2319431c90410d5518e60008c6504ca0e84067842302b2314428686390d5742dc22186808c73000402d8ffb21d2313c60582010c711a260008c650d03189463140c98002295c307861121722c540648c5919be02240ae801b18e200048688c5902ca016c21184450896112466e8ce319b60cfc35540c98192165a180c60f0c2a021c046841d10c1032685c8b150002295c3078611017e108c222844b04261b5c0648c610d1233fc0f4815d010a311c072848516160c0434046d78002112c10984490846030c05f90b9162a295c02d860f0c2219c462e808304ba07a40ae80b31886039433787470cfe043c553829119050326000844b0426111421180bf21722c5452b860f0c2203242c78c5f1a02020c12e81e902ba3114072848516161a0617f90a881932a5c82080010896084c21180c3017e42e458a8a5700b6183c30880c903d2057401380e503f6141489b806d0de209743998c9f18721a0436b40c9952e4104000844b0426108c85c8b1518a609740644a978002112c1098445084602fc85c8b1514ae183c3088ba5190a163c62f8d0104c2020c54b4ba58002112c1098423017e295c3078611174a05740138225181a09741308c76981b42e45e0cb1501912e96000844b0426108c85c8b1518a209840644b178112057400d8c70962b000452b80cb019e30648238c60954f000452b805b0c1e184462e81e902ba310c01380e5222e043a54bc1e902ba31140728291220d276e06f916a8d570e84242807106f61a6e81a865488ab000452b860f0c22316464b808908a919c60008a570c1e184462e84551931163e0008a570c1e184462f8c9b08ab41dc0ae421382ea05e462581e918c50326639806d80b60214325913680030004832903300030004067858f04261a6c52b80010196033c2c786710c1e453c0648ce719ba15bc4ed8081000202bc34d858f0192339c0678a570d56019c6458c1b019619c48a78cdd20de1bf43a386ef22f644b419f8ce300b601b41bd812908fa3382064c69b0582295c00080cb019e163c33880c90d561844307881b22d62694000860f0c2201b457d845518691aae34d8a570002032c067858f0ce2183c3558c1319ce320434b8cdd0ade1bac4ed869b0b1e339c52b80010196033c3388c130d2e33742b7860f00da08145b983cb19c91bae6408ce70c1e17042dc853719b614345e046ab8d36083c52b80010196033c2c786710c1e1aac1bb86eb0c4a3e6c57646eb8c1e1aac308869b0582163c64786eb1349221639f88198dca1b8c19146eb94ae000406580cf0b1e19c4307861100da081457d83cb1a2d1aae308860f0d360b042c785c10b7214dc58a89a50b1e183c3088b170b16323c2e285b903da335c54b869f824e0ac234dc001019e163c34d8213a2d2084a34dc0010196033c2c7916715ca450c00080cb181a033c8b3858f22c6295c34d869f226601a4644469f8c1e17042dc83770a1a14dc4428c888d37295c00080cb019e163c33885c10b7210ec29b91330a1a183c84e46718c1e184465c8cdf1a1a45941608625162e34242b78cff08861a7a2c7d0b90b1d191e81f86ec8b1f000406780cb0192295c30786111972337c60c91650582021c40c80c708962694000860f0c2618440368afb186a125c2674389a1ce2a9a19bd0731989001e8358c8e800300048328001066e001c65c8213087a41e219bc001000e42e465c4007800e109c2158425071233b480641238c1e41c2003c00120ca00040918007195632c4662833720f2) (ReplayFast.packedGroup 6 0x3162059c0b300020322059c007030202ca091c56f153d02ce2e285b901660ac40ac812306ee001c05e85c10c2205248748225005611542c8844d0a5e0f320acc643000d048e0408007018a42042cb8675024633746408ce719b6432c19f850d02fa310407581590ade325c5728ffb18da00ec006863b0eae1bb483d911282b303142cb86ea824717142dc80b30562001c0c88388816705f4003c165000e316463280b3211a1a02059c00702ca31946288c590b8a17042dc853718ba143405982b118660a4433740b3800e0004091400782ca1844003808b044a0074000815917e2339c06d80c701660ddc2268c1b0b3a3392059c007041e05645728ffb18da00ec640805f02ca430c6738cdd010243e4308808b044a06ac66d833f0a1a088462080eb02de003431d87570cda1bb4059907b019a45ec6714221800210245f841598102059430880070116089400e8221044e43a47fd85c50b7205c40ac8431060210241588454889b036c00e8015086f0f4403d430180020c045fd443181c610ec0634409800e022c308843704490c060008c0708622f9402f830082b305c404081650c22001c0458225003a183c2e285c10b7214dc20482b102b219ac2268c85188a341484c829115a5113630a90e9083a022c7fd86110442089c112801d010205c431c85b90b8214dc84081ab041e11342c78673027631fa339c29118120bfc583458f8b1e19be3078ad28b1f162c564444d81023134686916318ea33f4075858e82b31844003808b044a00747fd90e90442089c0b2808102e218e406d85b90b8214dc063844d02b210242e282b1002a19bc03d845b05fe30d2337c5b90b8214dc307866f191e320c646850715a519be3078ad31596428c89f8cfc8c7319d484083010cd61642204c5b902ca19d48408611000e022c1128027003a088411390e91ff6171431c866b08120c02335c0e30c7f10f4063463982ca1844003808b044a10dc2c8c001180e189460041658c22001c045822521d200042e285b90c2a42e420e8597089611240b28c6318ba31645f08c51086e0ac46198291090a2afa0b2c0070b2e1124225861521d242e420e861101160894000860f02ca2fc46718cdb086e31042428b8482cb02040b290b9000e022c3088221044e08948748ffb2102455418084370b72171415890e9217211522c7c33f0076033404a800d225e199222ac615083a183c3088b0305fe2b0221bc027003a17142dc840982560aa408d430180022f945fe8be317b6098401d80cd0427437c04a416582ca316485a821282cb42d466c414995da0e24312832f19ad001e000800701932fc409d8cc6800f05240648165000e0c0219bc90105ee245a180c2c10b8a16e41588336829303242e285b9000e0ac43078c9718ee30e4651829102923e2c88c41498c1e17042dc8c990a6e1aac56940c98b8a16e400382b1000242e40a48c5917c2018c06d80c908920c0406340c998a230cc148860f216a31740648c628293001c0a485c50b720ac42048f9f198d102616083378712069461a41498b8a16e415880010c1e2f9c64b8c771872018c06d82910292112440280c6829330e430790b51932327c064c4851595001e00380c902ca04940a44165a23640aa0acc3e10ace400403d41498002183c3088bf117f6440c60340c98b2e00040648123824a2f82064c007024a112c85c80010c1e184c3088bf105822c4409484ce800f00040928be68003001c52b8611062a00040cc902e800318440038a57062a000486b4007819232ac0648007222a183c0468a570c2205940ae80290812110c0a4400788aa001c82080c9000210dc0ac4007800e03240008a570c1e05940f4812302ea084c7c58c4282470324003812308aa43e40648165066e021430786110112295c0ae80e50c7207a402d80b30cde1d1c33f805b187a2a5c63d400788aa03240008159000e410421bccb5192615bc662400788aa03240008165086e084c33580070c7d10de064845521f2059430786110112295c0ae80e5004e07a431c858f0976115487c80c902ca02240f486390c1e184452b815d004e03942c783770cea016c33980b30cde1d1c33f859108aa032487c816503d2183c308808914ae0574072863906ee19d421b46738b720ddc2e08537010a34146228d012132121443d4437996a2bd461e8437010a42a22c7c611044a163a22ac4550b2d19ae0008a570c1e12ec109463994ae411c6084591986e429c08844558192112465880c90c2202fc3078a5702ca057401382250c7203c4000844b042610fc061845503f614142c84639a1fe324a2c8caa719711156064843f197232d421180c922a600042258213087e2f020b2c00118a90326000815914ae016c30786110192164462c90d119ce02240ae816500521154041825f0ade33747e9840919b6108c21c8443162a337c67183a102ee2a2a22ac4550b23164452b860f097603242c88a570d12183c3088b168b23164431c80c30192410433581e90c1e184405f8a5702ba009c2e285b90ce344940fc466b8002056452b8c6118ca453c85b46398002164431f8213017e03240ac8a570c1e184487c8639143219ac0f4815d004e039411286fb0ade19c47e9914f19e519c62c78b15087633c2335cc610876317231fc0bf0002056452b860f0c2210f48ad844318c2)) (q (ReplayFast.packedGroup 6 0x38da60dc6630dd9306619f83a706fa305e34d80728c7f0604070863e822f017424287571f8e045a609c5d103c9304601b839b06fa1a6c0384c0d981a3bfc1d88ef4981b0e6c1d28ef8981701140524c098afa107a603c0db180b012c7d04c0182ea0a440874bff819a00f404a43e380920f8c03d439187be0e425fec0e304d5149e01a80728a4710f425c434f805203cc07a81e90a46149c2e6434d869e0d342e64bfb86920db25fcc26f17eb0ccc1968622959710ec1c5424984922b2a553c0e304dd1cf60298aa70e792fc6195862297df00c41d6807114cf299c0494be3862a0c5c1718be297d70ca48084be7865209ba5f2c2490c452f8e13c8fce97c3062c7da4bdf86720dea5edc44703d12f062238fc8974b09d41614b85806201ba58bc3710af2107258ac43b1f912c4e3608284961713dc564464182223f1432042af81a60aba126c24d0496188a583c3431f912c0e1a181e895eb19640394aed86860e2a572c33906f92b4e21d81e89597105405342538892031a127c2530c42093a564c343078a0dc20b4c16901452b0627b8370954f009c0854a9f89ee078254bc34306e12a2e371831e86930d241a385cc94af05cc37c46af81c2117a1c8c6030ad50abe232839108c10a9e15385bf055d0c1e35790f7060d286600b8fae842701fc10949a580d23f0248bc0551f5d01b6216806c8ebb0d2c7e1474d81061d323acc0cf22c11d5e217907a812301fc04847558b9e3eda3a7c5391fa110de03484368e8f109c8a2474580fe45323a0c25b20f91cf602981de8e670edc7e5472f8c1e3ee2394c5cf1f5101ce02d807280df016c037407580b601d2038c05b00e101de02d8076812b01fc04a42178106085a0a3c081028d052e040814a86fb01841be43f3810a0fca1bdc06106f50e06030838086ff01841bf41f380be07ca0fac05f03e907c602f81f0822f017408b411180ba0442089c05d0225045602e8114821f017408743f1810a0fc21fac08507e9024e03f80928433020c10c47238e9e1c8a37bc74f0ded1b2e3a786ca8d471d3c35147198e9e1c6235ac7590d6918f63a3863c8cf31d1c33c46f98eaa441231bc7550c6d1b963aa86f88dc71b9437146d58dca1b52362c6e50d891aee37286ba8d4f1b9435347258e7a1cba38fc73d0e491c6e39e871a8c931d7432447138eba1c7a36cc6d90e511c4636c87128e131b6438446958e221a52387c7330e1d18ee3ab863a8dcf1d5c37346938eae1a4a2d6c7450b5919263a085ac801b192400646458c8a0032320c641001918f631e800c8c7718ec00646378c6e00321fbc05f07ed2186075805d20911c060458fda8c1b173c30646ff8b9e3ec210ec08b04391bee2e78fb28ddf01a47cb46eb81c23e92200c08d080102a604380a8814f021c05344fd8ba213f20fcc06703f1100e0468402880f023420341fd80ce07f20fdc06703f507fe03381fe844b022c112421f8116087a111c08b04450b5e30882d68c0b173c30244a78c1e129a254c60f095112ae30784aa894b183c252438b80d20e2a08dc0650235029604380a48147021c05144fb8ba213ea281c5d10a0513fe2e884fe8a031744280407b80c601ea303c5cf0c0d182e2e7860a8c13173c30442dd8c220b7216cc61105b10b5630882d482af02240ab4155811205520adc08902b50e36034838c871f01a41c746d787de059235cc00121551ac61a58fba8d5701247d1468d81ba3eaa344c001180d1a1e0008bfe8d0300045fe467f80022fea33ac00117f119ce0008bf48ce300045f2466f80022f8a336c00117bd19ae0008bda8c7300045f045b1800230122c8c5790c45102636183cd8e7a1ae21c8c41509990e262be8250842b15f420c41e980d20e420b2d033000d057636c870081931d543434007800e05746634007800e17142dc81e902ba0aac30980c90c2e0cd41c4415d844203260648067000e07a4044860f0b8a16e4308817b02ba009c33840c9800e07a42e285b905620004064817b205e06641c4415980022fba091c0db04dd001e003800117c204ec62b4007800e331c1e680078246001c09d81250b8a16e41558388800f048c0038158824702cc003c5c50b7205942c88431024a04ec1558cd7000e048c6664007886204ec666800700ce41042c884310b8a16e430b84090c2a113412b8045024a037c09d82ab03f206ac0ff807b010e06448b58423070e0852226c0df04d510c606f866d04dd102609d863882cb00040b28007081242e406f80670b8a16e422685910b6210c4092813b055607e40d5826f042b09740b880072082415c0cc9059044e1d3435887110d1a1bfc10a913a886304ec06f90410c2e1854218863980ce17142dc9007024a0aaa2d8c2c1081242e4226800117f218e419f840900022fe485c8bfd0cd630141cf80610582097406f904120ae16c430785c10c2a18443368267212a089c5f184fd035e1d3435687470dde0df44d2853f162519b6000832f17dd19ae28e85928c7342e430786150c2210745814591800e00048208be7027632522c7c1b703c911560db81e2889b10b42128cf28863095c1354409889243ea1e6c00102762fc2180c063009201ea003c0070442329a091c6110582048a110c00102762faa0b2cbfb027633320acc6170c2604ec19a414982560ac2059c00117d5001e00380b321e2) (ReplayFast.packedGroup 6 0x39b27e1c06900ce3f0626d85329f7701a47704fb9801e00740f24fb79e723ece06180b708c93ec613c8faf85c20b5a7d5c339072e0dea7d4c1ad04c607c27d2c37d016207c257ac45115ea1c1a7d1c6e90df93e86224838a9f3b103c7cdc34508013e5e0e081f89f1b0b8c3114f8b86a6173276dc25b03e93af6068807a9d2f3f9c2fa487b85be21ea729c74b0e2e13a2708c61105be188a707c6331f992b4e1f48ad307d934261ac8c6389a613a242fc17f096d216e2ea85ee9023136c707480b89fa13ec02b8c628fb7160c26c85708f630ba42be80a104a91e8e1af8367005913c617b831e87c738443bb80bf017a0f8c3cb87bb0632166c17f85871e390f8e3d187b107c6203c278880b10221e1c0e987da90231e8c1f1880f102217f638b85ad8e6e1682278c7730c62173c1728cf71a110f8e1f181a511310f8e70882770eee1dcc3d187b10c62173c01181f905ca33dc05f80b5010e0094010808b0bc607b442f857b0bfa095c1418e5b0c1213dc1f1856309e20e2c2e6846910b6160c26c85ac90b7216c43ecd4f1d4a0e6c753485f83da1ddc3d8885f0bfb02fc2ca8e110f461ec401181f919be02f401281e90632394c2fe82ff1c363af475a8eb70b06120443e4e538116022474b8e5305823aea42fc6311cb6182424d85668f631e8c708877305ca1ddc05f808701161ec42b2857b0b2a095c0e5885e9cd73a44754856f1d65217e01181f910be22ec40987c3117a07b4681c5831d65217e68185f10e961d447f986a5218a1f6c3f98f830f291ec63d187770f621eec05f87bf0b2a160c7a347b18f461ddc05f808d01161ec476c8f350b2a22d42b78f468f631e8c3bb80bf0b2a008c0fc87b110223d1a42bc7190e7120462c188108f6307b475847a7917615143e147a38f4e1e8c2aa85410f751e8e3d385390eee215c3e187bb0c62150c3d187290f61215e29c87770aae151445d885709361bea3d3ce110eee02fc05e87a70bce0c64735881305fe217c45e4e6b817e15543cb82ff0f7e217e2cb85851e391e9e29c877310be15242aa85530f6a1e8c2bd84db09f60d8c3d3485f8eee14e472d87730f8615342ab88b110be15ec26d84fb06c621b2730c5e71cb718c430347738ee6384640e81a10ef92c5e58b841a9c1f157c27d4e0d811a02242544dc584b61be268bc02303f11dee24c86088ee706643b9877a9a0f0bfc05f808b0b2e221a3b9c7730332341a689cf850c51341e3c580bf017a022c18c859705fe221a3bbc7771a0e1dce68987729a2b0a1c36287530be5344e0d087c89a0f0cbc6834d0d8ba234262bd86229a0f0b94682c08701160954127857b19b5340638d86c299cf09cc14347dd810e02240b547778572339c3bb87fb0f36176c3ee81cf04e634041424d038bb6175c407477799be06643bb4cf1845237123bbc327065e1dda672c0bf017a023404484b909511dde11380110046077c0fc808b0ef61dbc3bb81cf19ca33c41608e6e9a031b143a98cf28fdb1fb40e781d50f691fb63ca81d10fd933fe26984ea99ef02f40468319000d33ce2aa85f099e339ac70882911cc133b62a684ea99cf06643c74ce58112391a671c0110046077a670c54d0f85337e05e802102351b4e39286d299b3134c66c4cdd816a09ba60cc42d1831336e008802303c933662a484ea99a7119420e4ccd816a09aa663c1bf03f533168119021021d32fe02880a6997b06dc0fd4cb998da0ba4052463780be06b431b41d7840206b40eb4cb5819e39da658c5dd0c5132ae0bf80c699470cbc1344ca181be327e0c080c6993b06e41114c9b9dc23c4c0bf832906211d6e3ad8748993315242778c979f1a17c2276c4d309d9325625b80c701123f3a649c6510ea1305e21383a1182e0dfa647c031012532360b780eb0295322e067910099130d0c0288417014e15ec1b94c8780ba45fa642c4f703c9320e02b802c98f706bc11481c298ef138463ac5eb0b9931c605d859698df14042bc857b015130d60c180f7023530ae2b988b985da083c16a48b38b4e189a168c31505a22f8a453cfdd0dbd221e10885851db521ee184827905a9219e433898f0a9a2a32433c5550a92262a411c5870fe315142d047cd893218323c3c4d109d51c4e28887130e290dd631886228593161431442318f0e221c43d88b90592173c307823106ea188a118c07f010608c4453857b11661f3439886bb045d08c6118857d10cd08c63e682311856219a164c08101060b8c3f8882304ea0b2436983cd186908c639886bb0461225e06b846286eb18bc44b423180fe020c118436b86d6005c1ba4c6d81ae029a635c051081e318e1a2836c98c318142dd84fc90f721ec3a5872b11650b1e17a82c69167021404188b298b7028462cc15102d5315e31984ce98ab09cc17b8294989f171c27e84fb00ae0d1c1b64c4d895a3fe243dcc43091a21ea459c8b30aeb16142ba4c4b85da0b5a623c151094d311626f802c988717542f94c418ba2164261fc4df09ba00b261ec5bb0a0130e61708622986f17647f385f2986b01fc04182e9045e1f32619c2ed063d30c613a82c8985715e445988a70f7302140418c2a846308c40e887b89857134c2bb4c2385a642fa60fc01303bd16b6288871f0b59307602880a482e305c40b78c1c82e305c470681771cb505c60ba817102f2383a60ec17302e2)))) (q (q (q (ReplayFast.packedGroup 6 0x40c0a14c0d859a0cac1c9806919d2303409f8eff076e0eec77e8f0300d2018c33a82af1b8e032c0338e9b1972195c8808e2f1ce532e606580330cc6024a157d067018602dc00782af082632e2606c2cd00d2303409f8d22981b33a40348393184e30321b7c0b7003e003c136857d0af60dba691cd23076e0ec47ac4d239eb60eb47b54ce9865e3f6a0f7c17503dd2fc61d98ce8859b01a4031832b059a35ca198c083036218ea166c06900c62fc4034806308f236441c9905700d2018c5fb86750662359a0b1c0c10036058c166815497e304fc6ce471189b613ea266c7510be912be25787110d090cc67ed833117e10cae266813f065534862c3850e9a3f13247f844cd899a0e4c1958c27818602dc8a044cd8656133409a8df4899b1334031832b074204d468f44cd865601a409a8df28657348419584cd184e0e940998dee9a430cac6138069026637aa68ecff70be1309e266832b1dce0e947dd44cd8656018c6b0813309992f761d183af1b21133619580631a390cae1c980c3016e01a4031905b065613346138d2317ba349c1cb8d21154e417c675ce0108c9309e19584cd20b60e4c05b8ceb07360e946138dfd1f662a9c82f8e019c1e09aa675c4cd00d237cc1978aa6899b01a42668ceb1c020edc6ff4ceb874a0e8470244cd80d2018c7dc8d2286571334675906d06563f6a675c61f0c42416c5fa8aa6899b416c1c980c3016e01a4031813320da33ac6b98d7917da0e5c6b884cd08c933ae836905b0726030c05b806908ca33ac7958ccb0762133478f4ceba0da0e4c1cd83a519d63c8c266d05f099941b6034906d210e0e94845c3a11e6d421e7959081876e3ca283dc06900c641e43a7907b073a36a27aed0811eb60eec7ae508187620ecc7b8507f87360e9c1d28f64a0f30e9483c507d890a21c283dc06900c61d3c6d6507987420e9c7bf4c7b84b631ea83bc1d5051641d668084ee99d7419c675507384b6423a82fc0c3016e417a838cfdb1e0d41be3ad864ca0db01a40318d731af20e746bb4da19b420e5c6cb506b8622360a833c01f001e17441b8505f8822118282dc0c300c6007c8b9867f8dae19fa82cc15104f20b5a82bc01f001e0dc42bc836ca0ab074c3f3505384023a02828c74b209f3fcc6735015a02a0edc1dc8f70a02b3dac1dd8f6ea01b007c007836c9fe30e4c7d94fcd8c921d227dccd27073a34927dbc4db09f93eb62b6856b09b614020f7c26103dd14d67f9828a8a6314d42dd8530984f007c00785d106e2309a79fcf3f07760e947974f3f9e560e9c7a04f199e320ecc1cd8f2e9e333c7c1d38f249d8f3ca4760c39b1e412b0600f800f15813a2e7e58fcc9c5f13dc7dc4db189ee090c0f14d8b8baa189a452c57d014210823c0c33f07e11da635f874a85a3018c03f80850ed234642078d74859f362c167878105a2229430180b700d2018c1378d6107423b826d5c8091ae5367e03480631ae60e7c6be42d19b1622947db82d0914b4054167478185720b3c45281990936362c0348fb71e5a0e843c048a58186030403184b91af520261d083ad1e3d1f662f482b51cb50b46034806305a23dd41dc8d9e85a30e841cf8db0859f3edc167806700c6003c00e8dab1d8e1ebc10082051e7e3a2c7c082b71d820792167c7af00d2019c03282cf0c623fc415c8fb71d5e18247968e2f0bce4032167c7d90bd203040338065056e0a9c1568fad062a0b3c16847d99b16113c0348063001e00744528f1907d6158c2b081e50fb220240e980b704de01a40328e731c264036240900ca09309cc5894f19914a362c05b806900c63c641ce83b704de359a78ccf19105a1f8c3ff885304e6074c14290479fe640ce36e83229e3301a40318ec10e661ffc0f688550bce3f0a760c55d1e3122966c5806900ce22947db8ec0914b113c034806320660fac2b187e7001e00740f280b704de019c0328e171cc612044524c11867230426c5cfb71b1540ce428848b10e122960e98874901320240f688a48fb31f640f687eea05f08046b5500f8f0e400668082849efb0bb41584f19900e07b444a4d8ba0020ae478c8d8b1c7f3df45538f089b1701946c58e3f201e01945538e22a01f0ae48004f6d900e22540f687ae9b17400415c80691b1612047b68069154e3c026c5d0010182403c81782b9056e0c5c6c58802a05f400415c806520020304419902f056e0c5c40182f71c6d40be4199001201e408615b87a910061f941008291051e2c4a807c0c100ce0ae415b8833062e200c17b8eb8a0033c647db806500d2019c79f8f391e5a38bc75784812002179c2f4900d90f2200c0f687a8a00318243188aa71dd13ede06180c10971362e03280631a6a0a446c54f459e5a14347a24f199e32180c06180c1093612e47db4f1981823c6415c82b70f5e0c5c4038063106e1f9c17b90009e334034403902b201a030406184b90936403c81083171e3240bc819837910e140ce17b882ca05f0bdc41e502b818601a403385e72047165c29a50218182030c25c900f1cb6179c438901506f2225280ac49b10a1403e0348f2ca01b03040338065054e17a41568e5b04f20c5261cc6111871401e2c38626a00309cc2f08feb0ebe1d847f986cb050a0a4c10082031b193fee17b8feb1ff30c7437187649fb702dc1374fd19be234741028de29f9b019c74c4fcb8402) (ReplayFast.packedGroup 6 0x3af62488b789d6f3f943144e9786c620420c1c2ab02af060c07b81569d1703842324e898ed217d273fc5490b4138fe2ae84db1c7d1c462ae87109cfb1cdc2cf4e578bba401a729c4d3197138fe2f3852c8e9f161c5a847338e9e1cca71ed04719cd38be1918bbd0be1380600b81e486eb173c1ba4dfd85ea2c8a6f9c1b90a0137be29b852f0ac23f226f5c457092a133a6e9c3630a01371e2c28f869b63015c2104d9fa0a22b326bdc7250ec618a26bacfe7159935a61b481dd0a0134ce869864c9a63161c6584d2b82f6031a3f1c0590fc534a62a489429a4f06fc1124d2381e2042a690c1b903c92bd629d900e8c6f033c57a453d8a7618da22fc53d08bd33c62ee8d2098cb33c47374c17819e305a08bc177022d0d3e224834e80db033c03647018b921c02243c5d9090d0cc602f833098bf41fc7ae4c5d82e6052a0ebc03503ad316e1718c5a97df03345f7474d84ba1d323abc0610ead0246018809098a714ec3c34c5185ee3faa124c0d7049110de06d84368e8b032c3a2472f80021cba394c62f0e5108c6040860f010a317c7e98c5d0106314c8208c51214231942e085b90461056e307861102b600a481680c522e206140034d1f808a3af267bc61119ed332e6658ced014d088e202840300560d44623822299db005410f4ceb82a212a2674c151094e172c7e74ccf8102020c6184ccb8176087c01584028463143429b8230999309e41544cb983a633b264dc54d190b1cac2d64c278a7e07443c34c0d804e004c0f2470185ae0b74170870082d3034c0b44c0b836e07f2600c5c90a652fd62d28c930be92fb62e582ac8d3b012434e4be783623b6a5f2c05302152e0679a8f470ade3b62243c48d08d6121a46cc54b11b12b062c38585170127062f584db0a5923ee2a0855513811d3e47d874e937f3f3c11a8fd48e6723ec6d487331b5923ee83c901491cf23645bf8555137d23662ab855313cd22fe2fe84ee90e303446054213819a10ac109431986320c5c41bc2df1f9d1e0e28d8fa08ecf06fc10f47138e261d9c46c81d311cd1d9e0e781d111f51c4e45f88d103aa2302336c5870c521d843658723052616ac288463789a21e1c2c38712838307040fd44c780a2028a22fc5d709a2394c2f84163891a21c2087cfcd0be1016602c8163021e019422f83a5073638e41c980630cda0e8471e86371c41117e03280630cda0e4c699839d072e34c469686371a510dbe0b080a486671a640f8432ba02e07c210ec2cb04390b46263862282c7058c02cc13f00b10abe23885cc82c7043c0b183a507420abc16881a520e10b4615781a5098a043c0b183a5074e0164195848505a220cc196d0270be90cae08783a1074a38fa168c0c100ce121443f8833056e200c17b831720423ada157c393018602dc232810f02c60e841d2839b1ebe019c762907b07262b0474482010f5d058e0878163073a018c15780591f3e35a2157c163021e12047f8819b0f05058e02c8063012b3e7c6b54059821e0cac031800f003a058c1b78d77072a367c6b88d6100b200e401f8d191b62351202cc32d05a2018c0b183930656019469580e706de35dc08783951ae23584157867d0cc6367c0338d4f17da056405b805920ae2b046a281ad0c760cfc6ba840f17ea346406690f501290cb6031816307260dbc6bb810f072a40346b842d182c6018c087836f1aee0e541688d70855f058c031810f06de35dc1cf906d0656019469580e700ce353c60082cd1af61304167906f1141058e0b180cb021e0e841cd806302b20e4c1968ee51dbe0abc6e1432d82c6032c087839b074a0e4c06180b7065a118423283330826132479143338992374a196c10f0742058c0658dd1199e018c0ac80b704de09ac199832d17c9058e08783a7074201a4033816308be3b1c7558f3b220238bc740445f82c6043c1cd806302b20e4c06180b700ce117c6648ea5220239f476f826b154e0914707846488bf0cac019816300de018c0ac839308be18dc7178e8a8c6f417c83380c3016e33ac55344cb8816118222fc0691a3e3cfa0b1c10f074e0e8419580330726030c05b806900ce019402c801d0cae198c0b18f191e7e3ac47188f3b0992039c22f840b08263cd46ea833f012a0cc4113821f1db1058e32b816306de132c195810f07420e4c3318033003e003c1b6840f01263742265c32b021e0e840328e2d01ce019c755865500660e4c7998085067e18dc5608e8086df0e4c06180b72282018c195810300ca050a166c177090a04420b1c10f07420e6c1d28f231e421324087839b07423fc4790410f8726030c05b8069059a303465c810f1012058a087ccb9059a01a46068393018602dc0878f2f0772058e8a08f28821f32e40348c0d059a019c7538393001e00746138f29019e043c32a9101190a39fa087cc0d059a0cac03280691c56039c1c98cb9184e3ca4067883709823cb40bb84290ece0bb42658ccb00c619d433d80c9021e0a347708c9b06520af41b7862302c6323472b4837981a01a47708c0d059a0cac03280691c56039c1c98cb9184e3ca406788371e5a05dc2148767016e2f9a3b3c06500d238ac0338ea700b20a9c789826105221d9c82e4837981a01a40328e2b197214e424480671d4e12b416788a1106e0bb414882a7100d20de0348ee11e260ca474b883699730cac0328c0d00c6)) (q (ReplayFast.packedGroup 6 0x2a143f387e9199604d42568f8d1df616143188882826b0b8c0a88ccb1fbe0664828813522193e267c485f2a29b194437051498aaa26528a1c5410b0e43d2898c5a10e6e44c439a513f87de106289cc3ef06ae1062898c72b1f0a32c2897c27f14f944ae2df82b98572396a37dc49b05721bea893c0a7223f01440b5510d82a20b8c1408ccb095a0b3c77d82790bd2428489880150c32029c0998606a2131e8c27d50718b0a3e1a82bc2b70c0d41467eb85cb223212aa7ebc31705ad312e2ee8b68826b0a0415b82e302a20a042b182790bd2312c30c8609026a44e2440c5871dd91afe1b384fe84ff0a0413f86311f1a22045ca906d1716332c25686bf0bce0ae43034c2b8b7a12aa440c2810aba09fc3188f8d20da2e2c66584ad172a1afe5148b93158627248388273039e1afa13fc881221a30ac7eb827e903300ac884427f85c60a045c58ccb095a0b3c4328b3504fe186440c8b930bce414240cd07110321d92828c607101704fc302427fa25609fc4054fd7850215742c285391716332c2568b93200641c2615cb9511030a0488691271102415c25682e3059e3bec4408f8d0b0a30aa77dc57905c641441b1836919a63f5a615c579059e158c66988838af215742c982691856447c2e5847509563bec1fe8369221522067c68883225e22047eb8585228530ae2c29131185643e2893c28105c615e47c6910d16922ee482b84ad224e3fec56c5127a25609e42f490a12262449c2b1911f1756122c5bc510d8502054488686311f1a2e2a886c151221a2e2a893c5810b0e2f342ae81f70a5d443614082e30af205448978f8d01122ee44408b430b0a44348a184fb09fa0d840e59127227e442c16a8ad105da412289fcf8d228617a489f8489228b0adc30551438aba180413485931dd944fe0448151225e22048868f8d223e05442bc814d213213ec1b08470a23f15742ff82690b263c32615c7370e6a1cac7c286270c5a169c615428183320a0488f8b969be7110c2014c4b9be63f3a140c281223e332c25682e302a22e5459a85851b163fec3b28ac30dc609e4625831c9997054466584a89017202c62784aa8503447c5c5427fa262414413f82810f4544f630c8502a277136c27f513985c644e25c3c48d170d44e68508015014f05ac06980a6a26b16142cf4df39be6087c899c01500560db2898d12b1faa13f263ac5d109b631d2886c4df09ba44327ebc2e3225615e427d84fd06c23f5c886512f8af2005c04e83691fc119b62f0866ca25b09cc2ed8292a257172426f90a09fbf02f47ef5057a0ae33aa669c087011a02d405f8cd2a253022400c9112a24f071c10f5109804e11c48845125a2160b525bdc01d018d2d965b28b7aa243022401190a096f72dec2458baca23f3e340cc8634a23713642c18572a233110c25c51178aa615544c14a718aa629c2889c2d705b2022c885510f8112022c16c510d85c6442c016814d2141442e13f828100593f867f0841ea2131744308827f09be1732883c5851b1532c626c858b185632c2882c55d0c15440e7fc8628a203073c142505189f6414428150ff8a6614bc224c4491f913f7e0c58fde9d2f15e474b4f8d8ba215e47c650fd9f0e43ee17b8ff8a1f314e42d050f78b0a43d6327864ca1e73ef40ef46bf8d7e1d7a868c5e904f20b8c86850f18b0a177c31450ef8b0a15c4874c5a70c51439e11683cd21bf1b8418e50db89361bfa86bc1cf19d12fd62a98bf49997332c82b81c4a1a30b543b390aa9f1721ec1848f8aa19707542a490c78baa42c2861c345080d42fe2a4855316f942de0ea9048a16319347c7874b0b561afa857c04d014542b6176908ca1570adc664497783aa074c4bb50a98bd6138c2e650a783aa074c4be50a38ece0b5284ec5c70b7a4272850c21f1f9d34561398d14a13b07dc29b509b839e277282ed05d09d942662e7861104f217a42e64df39be6087a84ac5bf0a65423e0e7822ca11b3f9c2f8508784f20b7283fc1d520f70bdc8244c97992e318a4b9c1d503a625ca6f9c4df1be541e60fc85329f1b18447c650718b161774313506f83a23e3a733c1ed1ccd41b613c887b061217a415a87670551419e2f482b50551309626885d71849417e13985e30c91311628184fd06d2311282ecd010515416e7fc8f86a0af0b8c1fd81511996129c2e582d7043e065c00e885ea0a317247ea50418bd60ab25b2c48d09222d92566c1d50ed31da456650158be61d2c38b8ff309da11ec1454f8b8ece332245cc8b90c5133b60ea8ce984e60a12665c2e319d10ffe1a88f8a844712345d341c5a02a33b46658767011a088c1718151018a0ffc7df84a702d63f7c0e285bd023a04cc0cc82ad062d40b622280c6a0430b7c13c830905ad4056013821ea01f01643ff500d84e640325e7c58b179d40360e582848f0f074c3c34c778c2209e463b500786961104201476984e61da27fbc43908c93fc62f385369fc345c421c84209fb7031418b4fcd8a92152c5c14fbb85ca0dd27dcc05910b920b602c882c9aeb0bdc6ba4fb3804e0892618c14518613e862e7862f0c453e1e2f082f70c513d760c680c69e7f040c0a2816a9e67113c2cf410f89b2175c0874f2d85ea19347f08ba49dfb111477e4f1986a60d1427d41c7838e06e427e4efd844a00ac8b84edb8a82395c763cd330ec13b16246849116d5) (ReplayFast.packedGroup 6 0x2846044d698afa35a28c9c57b232546ae2f4862f056e1dea67ec60f19fa412c7e98006a353035c5fc51a7875a00dc03851a580aa0db28d1c0e120d11d6e3ad885aa343089412b519f810e023420f519d81120234255517598be36548ba8daca33709d417a8b12a33316f42df8100a2530b8c044808b017a2f8c8944bb58baa2ed2294c5290b99465e0c58314a32b17ac2994ab7956e2b6a203c407000d464e26f81db09f9464607a816a838f071c112518f829e041c0b5518d805a05348894f7d9efa423275bc2f51d6e43128c5c211058d4626108822c9db312342488b289bab3a0c6ea82291db1229e0e788a6a30f02240458fce98cb31947665181811a4602769c18b05ad37267698dc9045239e24fec2f705ea27f28c2c0b504cd460e05b8266a0eb053c83a4c1f804e307a8c0c345005945fe2488afca2fb039c088517b8ade085a8bcd173000d2ed62ef8bb4825f0aa409782b08717111c1c54c558bc23152453c31d114e43128bac3991b3945be15d81429f7f11bc0a78fbf1be612aa7dfc4a5094e100c0a78fbea2db16f487f516b8bd645842e6516985ea2a424d0c03300e126464d089911325459e0e78208a2cb073c8625163855a03ec2e6516184f64582851c0672145458613e802c93430bdc17f89a09f1317547c44fe382d606347f1515f8142107254ac2f5152945562488af89f973a647e58d60a2a30a0c1a4514f8d961d82897c0f301ea1732890c49b0c0944762ae85e70a653d760cb8f5ca1e33a641028d609bb336b40488dd8a1a30adc1544a4d85ee293285bc1ed1fb142c617a8d30a14701940608315054d41d623784a68a6b14d439b506f85ea1b2204bc251012e09ba763c2ef2091296652482ff14b1362e7638d8a851309e4144506d8bb2212a82ec491091a287a80ad07505093fc61078ff0a02705442554bb58bba2ed27f8c3ef0aed02e605c83169faf134c2b84e7d888a4472689c1d5218d33b62ec908c992b17ac2974c518ea231363288bce97a31614327885a979f16142d04bc98e2e39f25d6c19b02692dee2c284ec8e3707442764289826a063c14444538bce114a359c30f0511114e317849506171584302428985c6448409a81512142067c00e80c707f612c467541c588b2114c06341358d660a2409a889111262e445db8151038a172c8a884aa838b0a2409a8bb702a22e440e28bcb05c642840cb830b02a20b8c16b82ed0baa224c187871b16f50c2e1448135176e2a0c5c881c5179617545e48ad50616453a359c289026a0714111c223179518b61ab83e8851318b43598a3b03aa0a242ea90b10a9e2782359c62d051217544bb86b28c5b2a144fb8bad0baa18b44c44bad838a2a1a5d5c5491d8e441a316c4d30c59133626684ea974f05fc7eb471b8be60fec3a48ceb1f0a3132316c54f20dd0a260e28135179607145e88a3d150e18b40ea8279051118b631681c5150e2eec0e28a3d03aa2f440a8902105132b6c13985e105122eb2316c1c5177607145a58bd109a62a1c51e88a305c6054438d82d71f9e428456d82ed061e083c5cb819716f60fec2558ceb095a111c225862d213a2f3a38dc1d519da09cc2f08c510d7a19242568469188d133638d84cc8d67405423a847720b915fe107822c838b1acc0e28ba70afd07160e28135176d2e9e09a81c50d6641b456a8bc915061784185c58504e604d41718151033a2f244488ba7225e11ac2de85c70b960b5c7e782ed06161d9c25b862907f61d7c6758743088e112c26c8537178d2e8668987348d6704d40e28b4517922e9c35990d105da1fa62c285df22051ace0e2813515aa2d145e4841b85ee161482d41c5838a106c2bfc6310b9e04d42bf8e108837106c5dc841b038a41b456c82e302a217840ce8a8504e6226c44f8bab225e11ac2e385cb05ae3f3c176830b0ece12dc1fd8ceb095a2f842238feb1fe21d7c8098bcc838b106c5dc81c508362eac0a88b4914762a140ea889b05c644bc2ef85cb1f9e0b5c10782ed032e08b482486b315b23e14187862b192a12b43f4471584f2428c66444ed8a9a17f467f441ba2aa106c8368a7d146a2e8456881d50bbe09cc144c4d308d6192438a86bd09da11ec144441ba2aa2e2c8aa90b721a20bb453e8a3521e207542c2841aa16f2d0c85b8a348837134c3af87630e2e1ad4395865109da08cc2b8841b0b4542de53e8ad122be42da878d0f11741457e17b8ad0a2a3054417183fd22a2442a8aac1510b9e04d417191610c6238448aa857f0b96067489082d71f9e4284176830b041e457a8b0c15105c645540e285cb22420b5c7e790a105da083c0cb818d22bf2dec1fd8ceb095a16143164d019a0232e28add09719fd404e26887428c5b455c809862c916722cc2b94fe58a9a168220dc08f06ae0fbc20d4c5198a23f9467451598bbe17845274d7b9af6455e26985729fbf16142b941c582a20b8c8aa85bd0b9642847e780150ece029c0e28fdf1fae0adc08e82ac838b05440e284a8a2ab05441718c4709563f7c88c5153839e27928a8c109013a05aa8a7c15105c606347eb512f82a20b8c2558c4707f63f7c25c510d83aa40068008cfea0a322142d24efb8b4a453418e4ccb90ae169220dc44f08352bd626c85e30b06220e0f685108fd30fec254425380d2094a140c1d304ff09cc57a4135a25e054413f82e30502))) (q (q (ReplayFast.packedGroup 6 0x78a3d5c0bf0b321eaa160c2c1102e0bdc3fd47ab804607f40468d5501161efc6ab85071169078e66f802303fa02fc045859b03c61eac3df850b101e0bfc41247bf9a9615bc6ab47ab9ab215bc6c741e3804607f40468d851a5e35545038291101d045e05e808b0112078c08b85bf0bd60c6208bcd2d1aa622340f185050f6a02f4046808b011214e4904852d0b920c6414687bf022e369424287ab0a9a21da08bc089022e15bc6d987571a79045e0458089022e34e23dfc7bf0a9a22b269ac0bf204534b604680890a7212ac2de85c7241214b2446c08d011214e44468d53095616f42e38d17a16a14b2446c88d03c602fc05e80210a72046c2f582a32045223628287b5011a00940088d351a5e10cc19f83f10dfa420c1be839307320dc469641e3906e14e40f185e7017e345c811475782de03ac24287570de23f1408841e38bce02fc05e80b5010e00440458023011214e43ec9087056e181c30c861b0c5e165c25c826f04aa078c4468d591aba18946af4ce18022008c0f2808b01120bd441d87e10f3e074c69b82c11a813176045808918b931ee045808905c20b6262ec2df05b1191e3ab864718b9045e07581171ab92236043808b049e22342a688ad0f960844410488d8f7e4154108879a906f338445847b58a721ed441b8d7318f622348ce8d53817e02f425d4d498582360a446c0bd011602242de85c70b9614cc6a480891a76022c6ad8d8305ba22326a4c29b063131ee044808d241d2236160882a906f02240458d5b011a366405f80bd0a72179c41b86070c5e165c25c8da30952223241bc087016a004404580230a7220dc3ec81e518f6346e137824e98f746146b348378bce14140458023011214e40fc85330b9231ec41b877698f7008c0fc8d53002235240458d5b040631ec849907298f7022c6ad81b1011234ec0438d1b017a08a463d874d057a41aa3dad20b0a7615143da520f8952223a446c56f111948366d185091aa5482e3dd8011004607ec6a982031a9307946a45209817e165a622c57918890a0e01580290505481e2bc84fa82ab00a423684ab02aa12928f1c6350bd20c5a892c54f23c5054e1708153043644920a9c02d02a6444a258c3fb09621292902c25701aa0292564c5d1195a2b246575203819e3042900c0cf196d47fe0738112836706b40d98284a3fb06b410081f2a13f176c84f8ce8a137262454181d113ed25de4bb909b146d47ee2d58284a3f317442e7856ca03b0544810469b8d363a1a274d01d09d147de1318cc2a3eb103c1b951f3882630728f8c5d10b9e25a28f7c17522f9469e06791a6a3db176c84651eb8bd60ac28add15b05913c6e0e990e49107178c4414f199e32100a718ceb11c620a4478d51e98d9a459a8f3c2ef0639479610d82daa3c7074c8634ca18af613f2225c44b1941332e66584ee9da7061c769489583da22528f0cd6d1d3e080473d51df884e10ac78251dd8056008c00e801505c644927d1c33b07e63e8c1ad51dba2f20d1400351d985fe09dc16151d78bb633ca8eac5790a05119e29d85870bba119a8e9c08b23454746789850b1d450d561fe8354955b2bcc17f8aac9d8706dc15181f89d7f10ec1c74bd59dd639b41018e98940f281c75f85071d85281e28585091ed127ae5038bd513ce14ec4f5498f93ce263c0ea897ca39f073c0e88a8c912322442d24a078aaa15242a089e493df27bc52981cf140d27be0e981d113dd43ce02490f297ab15342a28bd4a39b345c06351cb806a01c27fac0eb022115660758146891f123c2ec85590bde3fd488051b989ee46e231cc15b0c71098613086f8a3930f0486651c7867e10b41be51c5806201c20aac18702a90cc612d8330a2a300ac0149150a38701240f281df238315ec27d51bf81ba0f842328d1f08ba10e420f51bd89b6157427e41bf837e07e28ddc441069607a27fccff91a6137ce8a5859886670d4c25584a709fe0d146f9433186620cca8dcc05703cd46de0fb81dea36b186427e43538b8e129c25583531be5215e2cf885709d1425e38f8762860f34c484b8c52836b0afc0da8307038546ce02b9180912f103444b51b18c5e125430251af80d643c68788eeaa23b14342848f2ea0c705ec04480e120c541f60bd8154a06305fc81850558116021c12787909f5705dc23f917c9edb10cc7d54f1d884e12047d54e87885a0cfc1bd4e1582a2172c16b4c939e3a143478948a182a2226e17182d6858b09d4162489584ee0a4a448cc930be121467c3914f1fb11f9e03380650b9216ec15647af8b0e38ea0b1c1630f5d0b3e034806700ca17ac8ca85c90561058e0b1889b1141058e02c88510fce058c0348065001e0074167853d0ac222440f2854d03a6385483e8e868a7b136c03480672239058e0b180c30b31058e0b1805910a2226c45091af112a1514167805910a246bc44a858700d2019429e88910ac6391483e8f768a7b016442891af112a161c8018d3105da46c47b690550a7946c60338065056a0a9a8d7c06900ce15842984ea18aaa43da44dc5551135058e0b1806700d214c402c88510ac2228429c889ba1ea161444d4163816e09bc44a8ea1236222842eb8cf30ea219440b191aea36301a403282cf0b0e3c1483e8e269d43225405b826f00ce161c75051af8a8a01a48d78eff027e3b828d7c50d0b4114f62ee853ca35b) (ReplayFast.packedGroup 6 0x45e08b88470116022484381711055099e2be8f9282e322f405f808d010e022c044859705ea221c3eb888f10da12a42be84c50839045e08b8539111e02fc011919d0b2e16f42e381f90a5d045e00c80bf004a07a200cc117016a0bc418c83e3003209bc68240198582006418c80b504ce081c02d808d010e01f4008808b004602240ef81711cda39d47238e731b7a39a40fd829d053610b419f83a7019614147098e6f06fa05bc12e864a87c700642f485390c36415a160c019063214e416082b70bd202f430383150c361eaa160c3190f3e00642f480bf016a021c008808b0046022429c90870f360adc30386190c361c0417a826f0b2e07ec16082551c7e115200cc319017a14e41f1801909761e6c18b808b01120b7416c85bf0c36202a25dc01906321e5c3cf827705de12ec0e5879f16261e5225dc319017a0af418880190f3e1e5c17780b504de0b063e4905482e302d400880230581006600c80bd017e02d48e683190022008c18b817118f60b0613381df0b2905c618c80bd003202fc05a91cd0a7205c42568d530f9e151469a880f1ff620fa0b8c08d011212a418c8019017a02fc05a91cd040a0c5c04581711d26206c41a82ef100905c618c8019017a02fc05a91cd040a12ec66f8089062e05c402d808d010e01f41608e4f1c9a36e47058e4b085e0e9c065848504ba192c74342c199be0c6405e8317040a006405f80b5239a0b0470d8eb5090a21ba25dc0bd062e022c0448e951d720b0472843e3803202f405f80b5239a0c640468021011214e418b83e30e02181c3e7811b0976166c3d682051d5e38647548e491d4e3acc28387568e0314e405f8019016a021c01280110116022430c861b0c5e165c889826f04aa46bc3cf879b0fe61e421f1c5e71a690c6629c87d906321ddc73083e2863302f429c87d90116022462e912b0631165610282071cc50bce04380110116008c12787bf03c90bc63c782f10342228a178c539022e1f0c1788019017a02fc05a859485e3211c3c787c3117a045c102805b016a0234043807d0116008c04487a7210e20ac38082670fae08447478ed11d9e370476681fb074e10b419f80cb05e60bc428290848e0302d413782e90e011e9e3c780bd011602245f14701810e022c12a857b106d16568e682bb04de46ba15cc5d103c715ec7074117822e0ae40f187a7235614e43da80bf0b2a1c023b9c5790f751c0601181fb11321dcc3808d568f77334c1b1919e8f5709e48c347738a12141c74d47018a16368a15cc1170572078a192c08b011209e416d42b9816a14e413787d90f4d045e0f181170a7248244e041e38a72078c15c8ccd05721c0404580890a721dcc1f18c7b05b60c943d585bf1cb622ea3b9ccdd05711c0605a801100f609bc29c86fb0f4d0ae608b85390e021dcc15c87bb0f7e02f405a801100f60c5c011801103be07f405f86fb0b36204c45e87f70fae22ec3e181cf0b16399a3dfc087011615ec3f647bb817a0f8c18842b98ee61c0405e808b011214e418b83190f5616fc15c88ba8ee71c04011853903f202f404580890f7e0c62380c1170a721dcc3dd87fb1026211c3f0870110560bbc6b147018116022416c87010c421f123f0c8471026022c0118089117607f43f0882b05b20b8c3c747e18fc20bbc2858d508ff7045c3dd87730a721fec3fe87ab107d1ff601184db0bce41e23fdc1170f761fec3fe87ab817e166c01181fd0f5648323fec0bf0b36203c45a858505ee363a3fdc0bf0b2e38fa3f0c08b0112356c6a48d3a8f57142c3d547c5a0123eda3ddc7c50f751f26043808b18c91f163e285390fc21f2405a801100f6126c09d8fa68f9302fc043808b0c32186c31782550b2e1f243f9c2f50116221c44f47e18a721f843f9862f10391fce29c87e1016a004403d879b0936151430285e710491f1629c87e10ee61f1440b47e18116022416c8c7b0c42186c3f947c58ee61ff429c87e10f8a341c42147f3816a0044011807b0936077c63047e18ffa09dc05a8087011615ec12782550fc2072c180861b0f3e0a1489086bd0ba6179c36382ff112a20fa3ddc7730f76211a3b9c087011631743b9857b05ca09523ddc7c31026174429c831b0fe620ac17787ba8fe7006405e80bf016a473467b808b01120b7463d82bb0b9616fc8798bd48f770c6c00c80bd017e02d48e6853903c622ec15d91d083c702d400c80bd017e47342cb8530822f045c3dd81e28fdb0b8412a41e383c620da3dfc5bf18011c06045808905ba1c0484a41e3817e02f400c80b5002201ec8e6849b03c604ec3df41e38a7202d4008807b236234d40f147cf811a022461547bf8bce14e430681e28f77045c29c88370f6b17a405a801100f6126c8a241e3913214ec449411783c6045c05e85390f7e1ed445d88250fb20c5441f82f50022008c0fd87bb03ca35441018d468f6b1efc0f181170f6a14e428587cf0a7e1f0c05e80230fb20c540fd879b19c235423e7c0bd004622c441087d9062a20ec17a81fb1aa11efe0f181170f6a00440458023011209e416d81e70f7e142c3e787cb0fda07ec69f47cf8f6a142c008802303ce045c29f802303f61e543c881d51a7d1efe00880230116022413c82db03ce21ec05a88a90fe61f3c0ea82671a85078e08b87b50f56142c45a81e30b96467444441e3817a022c044831905ba)) (q (ReplayFast.packedGroup 6 0x1e8c07f916a8f9f109c3e744558bd60f1c02489c11b7a14b422a857d09c20dca3e7c37f0f9e12047bd4dbd9b7a163a6e0c04903c9163e024858e9b7b27041e388109b7306042674db797ca1e442804db5809e079210bc1b104b6085a60dc067005a07ec0fc846f18e914a622281fb1f3611bc294480b9016306c5ff4db381163ed252bc08114ad36ae23f8bec9b4b0b7c16a4da39e8e44747584c158f02305474346cd8d9a08326cec47d08fe38ca6cdc5bf0b9214ba6ccc0a10afa3f82552c1d30a9a2a926c8ca090a6d363e0a290d89b0b2bc418f4d5f87ae46fa6aec0d90601356e2eb85470be135662af8fb6977b0bd45de4d57899e12b47fd46538c3610ec3294bbd863e2ef43264d5583963eda6a8c00f0036018c6a84171879605c26a9c5ed0575352e03483eb10592c2e02b8b0a866f352c19b4d518216050a6a5c2f505fe240a5c2c0cb170935261c98072948f0bdc17a8a469a8f24b417a891e9a8b09d40e990009a83172413e91089a7f0bd47fc4d3d86a614023f6c0f90fd9312e0708c4a980317746004bc98a762f223fdc4330ff505561fe81549a2f153c78d4027804e345a683c5c71a0d1e0621687808f8b0ee43e24899856e2262405c427101534ee04391769a73032c8e248978872225a012c47d1ed9004601280109a6f18bc6f548ad82ce22b206bc0d723e534d6171918c9a5f09f48b14d2d8bce37ba68bc0131f7d341e236916c8023004489444af895e45f21b7c6b1219a1072069c0d306dd34160298fee97db05bc7fa47c5806a081c3e2486f8b7a2fb23dfc86f0f7e0e941ce83971b2521be4378d0507620ea46cd4d059eb20edc6c8486f90de3d6a67bcdab1e5133d62bc845706c61062670c4e50ac907d613181f496070fb458183ea950b23f45424cdf998e0b5266ec4db1a2d327e0fb81c89907161c8018e568c9f193c2f84c658b0e2c5a62ec57d187123f60cd88fc989710fc655486f90de3daa623c56121b530ae2ae87d8985316142c38bd8984f15e41fe8361083d119621f8464980313642c5851097ab0b8c0a880a69793134472b909719e12e862c28bc918c52c5e5d0859e90af161c42b46af89921aba58ac54515e92c4e2e786311c210cc60d8833089eb13d42b34af19fd20a4a572c2f71ff11d0e13b8742955b075438b8ff323f613aa552c27520292a761b191d494130d347e44a078c66384245dc58522ad0dee376865706f602bc03848b580a6013c0b546d38422446a2b9c5730da60b0a458c4fb09ba3f82456c0d31153013405248a3952a2a9244fcd611dca0eb476f45fd8a9a161c2fe8c269133126c2f4860a8d7f136c2af86be912b014c024814286430c84449d14d0b41223e04680672059223621c840d080922260468443193d20fe41f8dca910f1864310833490ef115c21048738b7a172c155486f8f7e0eb46ce44618afa118242bc53b09a2215a3e4c0670f9108ae1158409050921962bd85008d1f0b8c34748478b0a3cca14ac29508fe3faa421c21123b11a3e62390131da64462345c57d22bd199e20790c282bb10a406681470d1e1a2c0ae866707e20014049483f9daa08a473d483b80a2460206ac0d5046e09aa3e4c1b70f91132e1c986b087ab10e41ea84ca8d2b06fc80482568cbb08040d680350f8a076434a865c801747f401a800a906f109c1ca8ae48fe7038421f87f28f070d0c3c148358afa09aa415c0e320d1000e038800303e914a62928528904b0f2c58a482184f64274854481d88560994844481b84be45ea40bc70908a1204e0dc8235043d203e038800506f9202e1ca8bde900b36d47cf8db68ffb1a14875837e822b3f1c08a47fb890a0dfa3f9c3df22811fb60c4811a8fc30a842e6834901f611c23e7c33f06f9002e80f8072801300240058111204a07c23e5c06301b6031a3e4c34919051f1606780728f870f1c0254783878a1e0a3dfc7bf1b2a0e847af47bf872a0e6c6d347bb9bfa2d3a3dac7b515560bfc57847b585ee0bd454d47ad955a0bdc17a8a9c8f5727f44ff82ff14111e9e55482ff15dd1e7e2e8858e8f37059c3ca479780ae0dca3cac04d02151e3e02885d10f1d1e4602a810a8f1f0d148fa477783a6278a3b7c9e70eaf12344e9475599ea11dc6144701891a2d9a37dc6fb1d063ac41008d7c8df71bec10282031a891bee73282071a9d192e24c86048b2b0bd417b8a9885e3478417885951a8512ee17b9168863326044b989b285e3478410382031a990b062ef8c4a84db17a482b41e781b6012e025807a82e30f0427d40238b2e270200cc3190032008c43240bd891a21ca00cc19b003215543b740238032023404383e3004610748cf845706c6152444940238112023425585cb017a02d4008808b004618842bc857d1f9e05c40f382c119ca0694178826d062a0bd43e443e3811202342548087004a00443758b16863300642aa87ac85e300642a4883a858300642a4882082e300642a487ca822f009401084708033006408b88a28033006405f802503d202fc01280191f9214e437d81710bce045c05f80bd016a02340438021011214e424d86050c1612e430d84a902663f8c0d44171a412006429c8171017e009430d849b0ea905c62f380bf004a022c01180890f563f3c2e481f91bdd045e00c80bf004a045c7e4845303d1045e0d280bd0116022408b8be30f1d) (q (ReplayFast.packedGroup 6 0x74c429859b0a721e142f584db0a6e1604836864e8f0b1ebc00d82b71f7201643d087e30a2215ac2cdc05903a6214c0e787c70af6072c298806700ca32847db85c90b76215415885470bae42b2288c7af00361f8c15b8fb900b21e843c287ff10aa151c6ad85d70e961d447f9871f050a16ac3f3850f0b3614423f3c58b10b1166e02c88551f72030c032850d0fce212c2cd84851c891ffe02c85eb1f86449442947858a7214c43d7801b0fc60adc7dc80590ad617ac29e82850d8a1d4c83685f08a7b019c03282710b523df200dc01b00b220bc42e87a10ffe02dc03380630f0a14f413782f08a7b01643ff87e304e61e84298800f003a072c0f28ce90a7a1af442a86c7216d1e163f180590f42003c00e853910961e140e581e519d214f436188550d4a3e0a3c2c7af0c0601643d08531016e01a4033806504de200c0e988530a7a1e1442a480380ce019470990490522398a3c9c5830c9d0f6e1ed8e368e1b0ba4050857d04b10446174857b1f41006e00d819b02c503062428e20803720bc40180c1100e126c007801b021602dc13780590a62019c0888de303da38f43c94111901a019c03280630ed607b470b8d4d1d3a039c01984930e1a1c3c33d865b022220ce0558070901b01a403380650f0a1daa403c7af027e21fc05b806900ce01943e0826f0f0b07b470b8e9b09023a72060c807018202dc0d484530f09200e401880785761eba401c80708a620344018497105b02dc13780c300d201942c38599105920be6a987af82c61ebc24b8065105d1f9e286850b1b151ebe032806710660a9c17685310f5e3ee402c884b0fce30da419c7af1f72016429887ff0fce35d2417c19b1aa11f9e248848d10951ebe03380650f5e21bc3f3909921451ebe419882f0f5e14e429880591072400c7c348398b0a2162419d00f105f1ebc2b080c30b3202dc137882f11022032417c53101820c5c05b826f05ee3b72416ce271e0a120478647af905a030418b853100b220bc03480670ffe214c17b853d0f5e474442a482fa05601643ff88550a761eba416c72902c51ebe03380651c611e760348065107114c60b18833105a125c3ce87af108a030c03480651a1620bc29885050b0e166441ccf73090a390a298c5d5107a20e42c08530905f20b403185391a96115c417483980d2019441c8e41090a3dc241cc83d0be61d44328882d0abe39fc41c453180d2019c298853921ea16144204d1187b638d2685c79d0f5e21142ea85f30e923e1468547af905a030c034806700ca114c24a883d0b32161c4198f731c863b24242850b19051e7641680c300d201944198d11108a114c3ce883d0b3211f423f87ae9a2312344194d0ba20e21023cec82d08a620f464185450f3933ee02a911e985f39b43018e7898370d8c90340a781fe029a5f1c5451e1d28be2b1913d0ac618142dd84fe937f137c0db84fc92ef123451748e7808e01ea447c977213521de2b78ee290e742fc7e68bd690e30224695480b9b86033477247fd8ffa152447347fd91b2239c2a689c48ff7048c12c47e186e20db42bc8fb685430a8419487e08f9f01e46ae411582ee121408a87fa8c8f01fc0428dba8b1f1ff40884529a1d60092292c2e105a907ee19c81fa8803120423f8f0087b70f6c242847f1e9d0f6e7a884811ea9034e240880a80f332f4069807883f7018421a908481a706dc0fd804901a50cbe23e8e2a8653183c2e680e588de11b4016407980f206dc02481e509b6470a069c1b7208902f62be887680f306dc0fd81b707ba163c1b1807910e201240ef823b065e02f40bf819917c502f603183dd017a00642c7900900920d7c8b084010bd604ec155407987b60f74804858f00c606dc05e801900f210042f58049078e14a41af87a322c2077c07284f906c60ca429285050f3e04ec06982ab17c21f3c12a8225057a38747708e551dc6191c77447cf937e40c21edc3dd2012163c03181b707ae0f6c05e801900f210042f58049078e14a41af916103be186c17482e502761f3a436c48d13a11f3e1558be1099e1a760bf81a88a5306dc4e081e4895f3b842408e1c88ab109c21584251ed110061ee80bd003206dc024806303f2079408c87a2865f06dc031804903ca13cc34e83c70f3e01e480481fb01a705ec1b180d3138236f44478165207902f602481b703ca0cbc904835f065e40240db81fb0a4a02f420084af00921e7c03187a31c4a3b0c07d800722d50cbe0db832e880306dc88a832f83f206dc22a81fa817b06dc024806301b632f4804826b03ca1154122835f06c602f4194c401088a45ca05ec04907b612bc2949009036e07941b1835f197a115429288990f3e018c091832f034a0ca4092816510e645ac05e886c8a53049472044af836e07e409883db078e0f5c1c980490f3e06dc031828d095e381c7bf8f6f1a1612048ff81e50d0a13e41b190eb1d0e3de404691811a8214a44e081fa895f06dc0fd83db0726018c28284af084e306c34290eb0f9e1fec1bf84811f0203644444c1b88aa1494146813107b601243cf81b700c621840f28c1b23fe12046888dbd1cbd306e6178dbd1bb912be22a852502620f6c1e380490f3e06dc0318cfb1c0607941af84f906c636f472e840102de3d9c2128f71095e11fc6e54401811a11142008d41183512be2578dcba16a3dd26dec35f0112) (ReplayFast.packedGroup 6 0x17ac08c83610686003c7e082e90f9e1a1c0cc86351a1904662f6849d16ca09dc29c84db08ca15ec27d8ca103ba464c2f585d1003243fc016836d0f321f3c19481190d0e0acc3db86351f2a2562425c5551359119623282770af2154c5ac446584ee14e47db84db09f6015c2f581df1ffa212a0b8c27709b614e442984650af6215474b817108c631c44e048558a72214c74544658a7209dc42984651d2e03842314853887610fc4e044658a7211742bc8fb709b6481c02b81df00ca31c4232484b937e43fa422c61b19bd21061e387cf1f8120f62468b3c8233046415687cf0d0e20ee8978142907335740a1400f80ae136c2f585d1003214e4899836d189e12745b283431f821f3c3438c75122e003c14c8142905f30cc00e482d8cfe02ca03cc07907cd05260a482a890570c3c06348298972061c255475b84a236d412a4531891a26ea167c43b141109de2a48276830709e41848183204109de13b853103420b3a298c55513a626cc2aa848d0e8214c44d482ed003a27623a0c2f50a611c060fb91948b2f0bb400e45319fce310a253c3870b2d0b3e2aa89dc84ef155446841458ffa0b3c13b8145175a23c486588de859f0b3c3268751189a2502167c64d0e961c5c13b84a716b20b3c5bc44a7a1ee23f489289c284ef1ff432687510ca22f3c5be4145828a2c0455e882d16fd05160a2893d1a520514401882a828b20bc29887011052152413b8145091a175423b8d1d14d9051617f85d510b61d6c3a58749095a1b3c36390bb23b2051425384690e8613442698a851a2e2b343a0912c905314c42a4882f0e0209dc2ea882908ee347453747018a6220bc5258d17132914c64178ab905fe14c43808f890b0a21ca298c1990a6120be48c819b15f920b617f85e116da2e0c23582c909a61d0c3af482b9232241417f885b0e923e142ea82c9128120a655a8afb05fe176c2f787491f0a0b245b944bb89762a8425d82ff15cd207e0ab82b0901b068c0634807930607544ba435185d20d42298caff16fe2cb42988ab885070a0c50445c78b8e172c6c8480392860a862468938801f003c15047ff801e36ca3fac00f10e10ca6007832881cb003c07247ef801e34123f3c00f1a811f960078c4a8fc7003c44447d5801e20ea3e3c00f23651f06007882a8f7b003c6554153801e054a3dbc00f22d51ece0078c3e8f5f003c8e947a9801e468a3d2c00f20c5112e007844a8f47003c69a47a1801e3d723cec00f2301071600781c48f33003c8b04793801e442a3b5c00f18891b1600787a28c7f003c42f44b7801e12da316c00f0c7d166e0078be0818f003c063445b801e116a016c00f0059160e3958720859f318c67f835703960b3a29ecc5d175914c617791ec8a2345fc580445f8afa3eea0b4c05102d10d462be80a104ad0b3e45291ad0e1a038c7fb416385c6385480940c385c6316205bc893064501a610d80a100d20d1c1a88c0880d3003c1718d35005a0b4c8c84067853606fa032c1f71929018e7958ead0a1a3d0a02cc1ed0a8a19b2007c163034a003a00fc5830b4100761719058803715043b5400f8f5e01a4031801b056e0164167801f003a003c3e087b30f6e1594316845e803b1b1402c400f803a003c3d7801b003e079416782b7016e019c031826f0aca0bc200fc511059e030c02c8163092e16640348065003e1edc3d48edb0b0e1e7423e847f1c75007e288801f0ba614c48138cf28a2301643d7801b02c6125c16782b7116e21fc167882c803f0b3c3d7801b056e14c40338065003e22dc28886bd1fe63e1436e831d05da0ac413c90b11051144600f8511059e1ebc00d82b7116e14c4033806504e20ac41768ff88a2314c402c87af00360adc00f87f5059e22dc288806700ca0a1488081cb0faa15ec19186db1f0a14f415882ed1a6114f62e4853d0a01007e00f8539059e14c42cd90270be2176443c476b8bae1e4a2cdc5310a22409c6ad451182c6066c3b5401f803e0164034806302c6125c1f483630f49007e288801f0f5e006c15b8059153a21aa00fc059059e018c00f800f003a077c2cd84f315a61b1624b81628b3715ec00d85110f5e0adc02c84fb0a7b0d8c43545118036019c032851105da0ac413885c90a7a1e640e582850d8a1d4c6ad859a8f33019c03182f11942460a2cdc2cf016e019c03188790bb212342f9874b1fe60a1413781cb05e114f600d806700ca144417682b104e20b3c3f787e50a8e11ac0878a848a2314c416785110fde3f9c6ad45118a620c7436e8ff30a62006c05b806700c615541378d6d1d3e14f41008284859f016400d85eb059e157c7e142cf8f5e006c16782b70a62144445787b30aaa42342ec88748a2314443d7801b059e0adc298859b0fea074c18e86dd0f0b1c5c7f991fb1971166e0338063016e09bc00e800f03ca144417885390a621444167912519da1f92288c7af00360adc3e082cf0a921b242c287bc859f006c298806700ca0bb48f58279059e0bd43cc42cf80ce006c2f5806900ca0bb48f585c90a6e160416785390f5e0adc2cd87f50a221f922cdc067003601a403282ed23d6007400787af00b20b3c2af81e5016e09bc29c827904e20adc2988163092e166c0e982851ce6384c73c86c509021d4c326887e8b370bd440f45118bb2193a02cc7af00360adc02c806900ce3ee43d087e30a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c0cd86348a8f252c4658547129926a61028e9c855f15e415747b38f660ca24b9c08b010e02d468d493786c2065a499c54d1481160e3ed85831629245e0e2841c855f14041a482ae9213161c2d0459f8b3e23f622787a28f4f123458645958b2a1e9a0c2c2d5062e0b540c28fce8ca716145cf438f8ca60e3a47dc8fb05fe0bdc57448fb95260bd455148b79fee107a2c5cb930b162e5243fc58510fd228e45182ff152a2baa458d20504a122be55f82f71665224e31786089113183c311487f8b0e2f3228fc5dd18c90ed61da83aa880b183c30a800723b610121ddce2d1e2a0a4475543b58a3e0dc21d5c87f07560eec1d783b51b2521be8ba8c5f17ba21ba43fc3ab10fe0ec41d48da890ff365c1db8f6090ef00a41b84145828a27121d5c87710fe0eac1d68dac90ff369c1d98f7e90f33a1475d82011b192026404887e8a1721e46a745078a0e14242858f308a0f3a9c2838eb29103005c1c6487f9e56422c6bc48799d4e0e8475548779eca3d7c1dc8d94904b3a748178e78869b3afc1a6882490eb3b2c43b8eec90e73b8476f839b1ac1101621084048a3f0d0c399434d8a3e0d32438c03300622012437cc5f1b4121563408673072a19d241ec585162d200e67b88031d8235da404c8091aee0e746b94809874a4202401c809072a35c23e3c48d167d1e8e38b872b18c644e47eb47438e1a1ec4452868b0372022c02b83450f8e1e8c7d9410f821e1d0c5578119204e19323a1c10f0e8604644018bd08e87066c41e8743021e17b442a8ab71d2e006c56b4855821e04642fa87530dc60c8c554483d821e2b54528912513351d0e561810f8942043a385c86f11a9043e385810f12651c2e2ed81191c5e043c0cd8b48851f134c64b828f19fd17be68f8c0704b1043e08784a18bb60464717410f8bde043c08c85db0be21d4438f84a10e163b645e8470b9d2e249a2f7c10f023224bc2ed85f10e96325c23d904f11dd12864638b1512610d5e2508187206d043e0cd810e832f15e47d691d4821f20f42ed81190bda17bc3a58ff306ae1d0c24e810f142a298486b89b0821f2cf42ed85ef16562cd43a4870b0ea21c7c2f682e90142043c5a384db1ad221540b58197186a01ec8b748558206367c530474386ae04642ed883d0bde1d2459e846b166a3a5c5a384d920be29821abc1190bb620f42f7874b0e561c5c59e8b4508d6134c6318cff166a1d0c1ab81cb15de21545d6486f83a633a2435c4f711491fb6808870c8a2707b4532448792e60c640e889f0821f11ac2ed810e851f072c1ab8854821f136408783790a260a3c243476b8fce1daa032c4e300c9009e01480268fcf13743f346478102191a14fc29f0fd9011e80c801302b6185c308860f008a011c7f142958bbe0a52325c62f0c95217e2a6900290bb153464148598af222c2005c201001505760b9815c84bb062c8f141b584ba06d22a3c54721ed054e63d815290ab0d447f891ac909715e427e447389a6325c23986488a830bd46e344e18b0a16b2053c6150b9a44bc053435da29e0b2208cc1190aaa15242a089dc86ab13841c2835d08da0d5208cc555023215044258e971391212e42a8541833615023b4c6190c3609422a0c7690aaa150446947698232212c74b8768909715542a488d09007123448447698aaa232a2f9c5cb0b7e3e5c6cd4531829a00b2288c2f712fd0a861f583ed070a0dca08cc2a1023105162f681448543216426d82a10a72445c2a98ca10396003c2aa89950a621da2150c5530a2212345368511091a0a842a9800f08ee2acc13982871fe61b74278884a8a23445c42c82a10aa6144429c886b0bb61da468a85f30396040c3a9913b1f6e1b8c3108579224e2d5c593815123ce2bda288c5ed001e14e440188f1126e24142bc8d550ed10a8642e849110b214e4150886b0a22445c806885e8a23124435e90a5034217b475e8a21026a210c288486b801e452242fc48d09223edc2bc8b548543217424882a090bb217442c84db0ba214e42a9885f10d621bc27c8a6f0c1e09dc538486fa40e29aa435c1cb001e1da48a4485f801e072c88b87691209217642c85391f6e15e42a9893703422d6242cc5ed0ff9214e1748d0c8fcf0d8490347a981f60aaa27fc2b30551116e26d8fc1068643fa13bc6331f21052607284a4801f155427f845b0232003c13b8539092e214c3f385bb09ba13cc3d48ad30f9e21640a447e788b609dc42e85790fcd217622d811904ee14e427d83630fcd214e22d811904ee14e454e87e78a8227323d4c541091a275227fc45b0232003c13b80190a72172413d827d0fce1b142bd84ff23863ff424b8ad288b7217c007827710ba1ea427c853910a6125c1f680190326116a3d4c01910be09dc408885d0a7217ac420800f092e064c43589c10f520faa435c1a300320e1c063485f801e066c2a988c890bb09dc29c8fb70af2003c42dc19b1195212e2a9884a801f003c42a485985da3e242c2854113d121562aa854113bd04662a988fa801f09dc00781190a7205c62f58fc109b605c208cc01904ee003c08c836706be1e6474b84db0bd617440fb83291715046600782770232214e29c84db09fe17ac3e784659f8205c6253852e8233003c0b8853907ce09dc00c83871d2e1e844a3407980f213fa007c5ed093a2d9423282770a72136c650857b09f6) (ReplayFast.packedGroup 6 0xdaa3cec5d10a0218542e6477b8fba342440346d79d2e3c62202c51d19790f6e1ed8d108723263c1c891cf214e27ea161c2c30daa1d9487485728723279c8e78a4083f3005c06e81590c1e18443bd887b03f2005c06e860f0b8216e4014802b080a19fc36b8fd30f3a1ae429b88550ce60e641c84405802e03740594391872e16c41c8868683f3005c06e802b03f2183c30884050ef742cc3218c711cfa001a202c5c10b721a245608537069620b206ec6111a3e01ec05d80dd2016101239fc5ed126e006a0c5c18b096d181e317877a8b5b179c882454f8c124414422450f8bce181a160c1cf20f50a4e2a281ed23d2435a119c23316d2161c1198b6916d60a4c2a289ba852708cc5b484d90582168439b87390e561c8c3ed8c150a1d08ce1198af905262ca42a786310b9e16b462e8b54846729b41198b671376074c2a6827520022daa149c23316ce0a4c57c8a6d13761ade0e9919a85271adc55982930b0243f235bc6b705da26ec1198b67052616042a683208d6f09e41198b670b5a0a4c2c0852516d6083c45d872b0e6e3f944dd454f8466153a2d6c5ad1375189e0078d128b5b287c1198b670a9a08cc5b38a6d0526160422dcaad0b5908ce11985390aba2db422d8d330e71116e149858121f208ce11985eb09b61744427845b143e15ec650919309f607745aa89f306522d8a22dc233044e2d54181c5eb09b61f9c903836921fe46dc3f042338526160442688491566116c50f89bb14da073c86b86c30d7a0f343288f850466178431486270b460c0c0bc8429019a3e622f9c5550c9d116e55989bb08b615745b691d70e963fcc2f981cb19d229b22f9c45b0aba2db42bd8293003624e405090b9222a107222dc9bb0af62acc26d8ca109f6464c0e58a6d0be62db42f381f908b517ce2aa909e86bb074c11686b71fba1c6488085ab19710a4e14989ba856b212c00d4293856a1cfc5948b6b14da0a4c2c28b790b422db439b8c2b0e2e394c5b34293856a2dac53682930b0a2de42d08b6d0e6e179c38b8e5316ce136c53f429395660ad439f8b2914da07ac0df827316d616145bc82930b422db417682ff0e6e1ce457c87171fe61a8c6d28e5321ae08242e48b67143e072c48942b58e7e2ca45b58a6d0a7204642a68b6d16ce173c73082b50bce136c71f8ab30a5e0ddc13981eb037e161467e829305da0bfc57c85f31b490a4e2f0835d05251cfe5b58a6d16f22db42f3873f0a7215345b384db0a5e07ac5d38b9b15f2466c20481cb1942287a5d3ca6d156609cc2f082f71b092e6e5b5858516f22db439f854d16ce38fc1bb8cfd0bce173c18d82791412452c15b8eec8e7f179c2e7858514da0c6c2d087370e6a1cfc38b8f850dc6394c7c389f916ce2acc57c8e3f0aba184413c8a0922963c3a5bcc11921ed10260e79189081245925abc0b904dd153e5b689bb16ce153c32687510ca22d5c2c28b6a96af15542d04b4781b2301259fc1dd03b600b259ec79305b92cce2008efe8dd30e5433286e921060ce441b835b0a0a338218cc3650632298c0e78a169023210440849138aba3282403c913100d2cae043808d08392c5e5dd87c1176d21be1d58acb10dd2c562bc8dd2961b18cc620428385063f2257ec4250eb12bee0418dc4958b2b1417b8b3695d73c24200c4011c4611f470f43db9b3a0f6a122c24504d121de5d38fae8027004c43b48938bd2224a566cdcf1a320e846e844339d4e10cc75746c9801e1b2245ec08b170222f2303c55d0c0d01e685c8078957f086c13d4ab78af646823b5d193005a07743b544df8af6137c0ed8500956b183c22f47a98f521732557d1bb1d7e3ffc20c49f386c20da43cc497793d6159473d494984d21ff42b68e7a8307153446b41578612055c2f581829227074c0e889f28fbb2a140e987dc91fb139444748b7916e11723eeca8503aa25ea248c58517050dbe358836f083d121e246849113750d962728486817b1614542409f813e0d9405e459f8b0a167a3afc7210ebe1f72465c7c1021d027604e8db0876b347c1da48b18b0a0b2441e88fd0ebd1f060cc86c68d17190c3e091150d1522260158e008e1707844364371813e0dc2363c5490c9a31444898a850c9a1d2c7f9870a852b3e1436382948fbb395c23e8cf084f7138c13d47a18fba1e82420c3dd108101a60458068844b08944e4487b805607e2436c1990f4f21ec43687a690f7006c4a4486da24a232a3d3c01b0bda219c153d0f7150908965c8912514e9078e0ff82f0812f0b9c444401b92ee006c26d87a710ca15ec6ac886d03c604642e8809705d20a9c76c8a9510f63b1204bd13323420144112809711612a56246915492ef006c26d87a710ca15ec6ac81e30bd621b42e8861104f20b845fd8051202209623d3c977152604640cd81350f4d171e05d8c710b8d25de5498119033625da549c11921ee25322a3c585173505263ce81488037151c5ca801b172521ee2c2906e8a8f066c2a3415790f64084663815692ef2f445ca42a797a225320abc157054d21b60cc886c844b44cc1b68225068e31da436c1a5128d09ee13d8c9e8f4f21b43d3897714ea073c87241e383c6066408741e3920e251c08c85db0be21d2c7f988f304e6043c2e888cb128a440430781e311c129c62af913a94df098c1094187830e031a4ecccc721c5207e40f8fae93a7)) (q (ReplayFast.packedGroup 6 0x4040b18b9507de160a04dc027158605cc5c8821b0c1e007c4298ce51392173c06180e50d8a2d6404d8557002e0d1c1a48345029217dc2f385fb04ba12ac61a81fd1c610396072801e8187009c561801f0186039683a84ad0319030e01381731722086c00f8ce50d8a039404dc36d234a026c061814e81cb16fc2e5860f0b9e0d148099150804f05cc5c8821b003e33942e785e9004e2c1407285c904fa053c0e3819314e9071e307801f10a615ec38884fb0b16164c2b186010bfe2d6422e8f3d1e4e0ea47a1419399ca086c016860f003e214c17481490d8a0d0c2568b5908ba064c0e584f7218a1af47c28e5719ba2e4a0c9c57b09fa18042ff85ef1011053e174809b03ba2ada072c5cf0bd2009c10d82e901ca053c0e381930f65086e26f91930ac644ca0e3c1db03ba1eca072c5e905d2173c07281db116a0d4c19440e58b9e17a4013857b0c1e071c69e8bfb0ac6464c0728332838f0ba400a819381362ada013c2e902a209e47e7802706a6086c3d981dd19f621920b9c9c902e629d459a854d003e074c0c986b7160a0074176915b1729064e0e985a70b523404142417393922b0c0b98a74831b3fec59a417383a641ec59a410185fe0bdc57740fd803e2e2c51a8b4301ee0ba45db80fd02020bb417b8ad104f20b545dc820f11761cb438c8a7d1ca6275a080cbb90202313486f4101803e2e2c07b8bb70a9a275a07ecb43146a007c5c58b1105ea03dc5db82e9014215f45dc858501fa083c12b81cb09da275a07ec4d31af616a42b940e38d161c3481c87b0803f05cc00f80e312be1b1c4b289590c1e251c4b180fd125a117c472871b119d03f600f890d1f0e1d94371801f09e22432071c0fd128e15e42e8810112ca18c4708891f12b2183c1ba80e308be239400f890d12c6210c3688fdd21ae233a080c10102e716144b14101803e24342f085f3119d03f600f80fd021e259207ec92d003e243447c82f7128e15e483d8ff9039646f44b0401f803e259400790f712c5007e00f895f119e258c2c284ed03a623e200fc8cf12b2183c07e89470af20dd449687730202059400f896082cb15e42f485cf0c1e1c4474b84db06d227cc2e68329137e341a080c5cf12b2183c07e89470af2188c1ba892d0bd215742ff860112c23fe41768d4704f2153c66440fd81fa258408088cf003f1514442801f12c5040607e892d05ca0b7c071891f119e09d4472896122021b0c39286d312c503f607e892d05ca0b7c071891f11ca04044af8c2b12ca003c87281cf119d040648f827511ca189c4b287d90a7244344b140fd92c60404467861b0c42256407e88e511f20b8448f8275128e05542f5861f02ca257c74b84db0a1e46f42ae8d6921fe0a640ed8773065105960e9854d2001040646780fd11ca23e4170891f128e2594892800f12be258c74b8b650a8103f646780fd044e0c6c17585eb0c3604020a6caad2065040647c895f224a2594080853904d9040655686a10dba459c18e81eb05da42aa07ec227128e3a5c18189630a7215745b28bd112c9038e17388f88167179c3024099876e18da01dc5c101ee15ec01d87e7194213ec1b18099178a347c05940998c2e02640f3903a8133183c2e085b90b6220b41f78fd3081645c435c8681088a0e7c2968ac10d1100ee2bd8099007608d427b823b031a108201dc6110132349c07b86170c1e17142e085b90b8615ec113879d06c60d842f786390cde19c402f80e304b219ac33f803b08163bf439786810d1205cc53740e3846e02ca04cc5c11ad2185c30780f70af6026412b8c6f0712199c0b240998c2e15ec27b919f01fa026412a8c09084210e407180c6813303dc5e280990d2e4194003409981fa13dc2bd8419013203dc5e2919f02b617142e180c707f22cfc05981250262040207ec57b09ee03dc30780c501fa00a47f09171178a063420c40fd8af613dc8cf80f7167e053407e418d8d1a02ca0a6c4f7178a183c0bf817d000e22340a681930b72001c1a5860f0b8a0634155810f03f2158c5dd418d8c1e04fc09d87bf07ca2dba0a6c17f0c2e088419a40fd89ee185c2bd825508421a3421840f783320284174857b01ee2294595836101fa05ac3f68b3f029a3ecc80887b081fb15ec07b88a506c22cac083884a81ef066c3b98199109e21ec427819b0ee6464c3b5884f10aa06340cc80a105d215ec2e8810702d603dc0a680ff029e03f48d083151b3212d4003836309e616442e681c70bf220e242ac84f0336028417481c7122604c40b58773033202842bd87ed1abe0f5c59f814f10b1071e0cd877303320284174857b026605ac3f68b3f10aa053455381c70f61244e427891303361dcc05082e90ed6041c0b5814f01ee36640a183630939244e0cc819b0ee6213c43dc7ed10ab028417484f7167e463c6cc484f8336066405082e90ba200a43f3836109ba309c8d6886508721a3442a8591109e18d2435cd7f0122375a42ac6111fc604cc0ac484f8332158c745886b0fd9212e0cc8b3f0fd921264b6884f17860bb44258b2510922d4c00e82f715c5213e4248b53063a1b6c7c28bd9176a0b22426c84d02061b04867484d81420ba46c7816a90972a3c4248b5305ea0c748cd86dd0d9e2e9410781cb12da2e741a88a4304222f62162c2f5014227e436e8ff30d9e433c79f82c4909306644b648458816) (ReplayFast.packedGroup 6 0x353c0a380d71b7e001475380551d5a34e432a867b021603bc0788e191c9212045f64163800a3a9c0138ead028e030c1ce81730e0e19640b18ea9042a36fc69c82e4842b103c4544173800a3a9c0138ead073a109c10881731a9d084600f81a504f905ce067845082c7009c756839d21063a1c240809c800b009c7568343000a353c1e3811f1c3208940b18eab044208ca0b1c0051a9e0d0c3774005800a47247554005800a36fc09bc0271d5a0edc69c865f0e12032c076c451084a3aa404681631d3100160138ead028e030c85788a901ae103c7558ea9084a04dc6a780cf076e03b438387050cb21bd48e5807100ee39940028bc504760fcc878878310e904de02a80c3078e01ea076c14701ae3aac06188a9004e3ab406783b701d901367558eb108762692013c027009a0b9c09b8ea500aa0d0c54b91a50af20dba09bc01f05be0b9c01381371a9e05bc2128210809b030c00f814718fa31fc85788a90afa013475582d1048e3a62026c44f003e030c0a388a9215e009c0268215092e1ac2026c24b028e0134013834307861e447ff81730fc1092e0a3826c804f030c00f8147026e353c63f8ea705ce0bac755850b084e033c0b78ea50622009c22885050e0e19641358d39239636fc73290af082e13dc1258fa10ad10c460b78ea5019e051c0618c1d1b7e34e4177c8170cbd0bae264801e85cf125c00f416fa34e44443ac4147828e059c6df40ed881e03b422841478262051c752801f02be063c0d08e49013a05bc17384c509923abc7568dab0cfa40fc2ac42e79a9e032c02d807f1d560b9c75882ef05d6109c2128ea71d520f1435842ef9a9e032c3308c8e85d705bc33d80c90df2218464682fb051a0af41888ea285cf00c41dc82c2828f051c06582e58262353a16fc4c91d550b6621d90dc828f02740af8e4901d605bc01e80930cc203240a342c5898a3aba161cd390196299a155c0ef0f290a666a780751a7243c437d8bc51b7d09f60918e9884db2f1474c426b9a9e196469c80771b7e43c456f86fa84bb239c6a7417381ea03cc1a18c7d18fe05ca12bc0c304d63a62112c47f17823aba110c0c307520edc7528d4f00aa01ea108c6b11d5107f621e8462838f0e940ddc69b1a71064e2408232831b167475941738a2e0e320b2c1291c31058e21584291d66112c75740ed884a3aa2061c0df1d31027608e8e1880d3196469c4027884e033c228870721061964407401f803e009c11381350186296c013801f044e04d406180ed04e601a488089a680d303b40138069003e089c09a80c315de027435e8f8520e103b60768a5101da007c0138227026a2a640b1899b05ea229a0b1c0ed00d22aa207ec53b08b503b607680fd13ad05767fe8c1f08e103f60138227003e04d45dc8b11031a29f2076c0ed0a72007c0138227026a01a40618aef013a161405b40ed803e009c113813500d209a406189a7013a009c00f80fd044e04d46728b790b0a2c7c38d8b1902ca164c5f181728187009c034816313620bd418e86dd0dc21b6c35a86cf0e5619447c289e1042216148c590ef018608bc45985a301da05720b1c1630326009c17a88a71509064e01382110b0a0bd406185a92205058e01381930812058a0c9c06916910636204802682e7007c0138227026a2c6a0b1c06914c103f601389c901fa073c53a40fd94ea009c0348b351716007c07e8ac3029e466c582414f85c609e40a8801d1f9e0bb410790e681fb009c0348b3513922e2c00f90d71d8e41243618b0505da0f3417181510afe0b62071c329203609ea061c5850585027600f8027044e04d458e40698332007a013c01f0332007c013806901c602745cb8b8b0186053c3a48f8501fa00741768b950baa0b2207ec09d160a009c03480e3013a053c07e874a829f2e5c5c385f4820305ac1078c3081fb3fcc5cb8a75218a072c00d822481870274013810f172d0276013806901fa030c465801f16962b6c04e8adb16962eec00f8c5b150e040c71e40c3804e01a407e81011696053c58f80c3150d053e5a5801f05d20b145434101804e01a40a7810101c643dc5a4414f81c6007c13c86351f2a1a3c87b8bb88203009c03480fd0202296c89289a68203009c03480e3177903f600f80f717962d1407182230659038e00f8119172e03dc5e581190a9a278a061cb971776007c62d801d02060bb418f86dd1fe61ddc145409d963e2a1c177884c80d3009c51e801f026a283450a82f500d228143648585147501a6146810e804f009c50a89f7003e28a409a8a0d00d2072c47e8a370af246f469f8a388137180c77f4069803e04d48cd8a0c804f03f430785cf003e0ba401380f719ca02740a88c5b013617a413c87ed1f9e222460688b500d21fba04ec01f01fa009c67280a10fda03dc6068889029e00b402b80e30afa027407088b7072601240e580c3020221fc62382b70b0a2b62080c101056e21aa0a7c01f004e03dc67287ed1112072c06181b9037a06dc0dd87b12296438418a80e31a5a21fc072810195aa266c2768ad881cb17a486840c3803e009c3f6801f19ca0a3404d81cb018616542be80f701ca2d144d88b490a9a178445840e59d8e2a144c48b7b1505030e52d907b15dd026e07b82e902a21fb443b8889116a1e4a013c9c9003e05cc5c8857b004e2b0c04d8711172615140f6866d05da))) (q (q (ReplayFast.packedGroup 6 0x5dc1088d4f019e3acc02d80291d5202147488e6b04be42f437a83f480833acc01c84471d5e38640bb82111a9e00146f2803300b62fac751826522ba035411382131b7d00e6020812500823a9c6a78061074a00e2030c0051bca00cc066809300d200a47548ea7067e01840428c7d18fe06ec743837b1b7e43ac33b81610cbe392403a80e90c76041474c81cd235239940278248819b033402081250a1503367558041019a033c09b40cd80523aa40348ea71d0e43ac32f8041000a37944d08136812701a40208ea700523aa40028de5019a3aac0928d4f0a1600cc0678092819b01a402080291d523a9c0028de5024a353c0948ead038e03346df4069808205f475380691d5a11f475780ef02c63a9c0348ead008204946a783a500523aa4216809c81df3a9c0348ead08fa3abc02080291d5210b42628eab073a04dc04ec0051bca00cc06782ef00e101a609480419d4e38640208069090203ca034cea700523aa419f842d1c3202741c08c731d4e00a4754833f085a386404e838100d219f437a8d0307e501a60148ea91d4e386404e8e8707260cfc2168041000a37940738061010a030c8ff82cd17da47bc1468eaf1c923a8c1808e65007e01a41f986fd0c7a06bc6118e9080d3030c044859b005201a204ec0051bca039c0148ea9067e10b406186ed0de21bd47e283f323fe0b345f691ef051a3abc7248ea30112166c034cc231cd5010670c8ea700523aa40028de51a9e00cc0208069027a3a1a034c041000a37946a780331c32039c0148ea91d4e0cfc2168061010a0e4c28583a5074e3ab475887f31d661bac7578177059a190433e868503561bd487583f3070239ac2c68c8701963a6404e8dbe808301046a78e191d4e12142408eaf1d5a01a41c986eb0a1501a60028de5006600a47548ea700d23aac06780710caa1b943c040699d4e00a4754814708261e046df80690df901060028de51a9e386407380291d523a9c2168ea510fa03bc0208eaf0902060475684c10296058e2918eaa829700a40268ea8828f130406181fc808301045ef813d8de243ac7e2865f106645f2078c41508c231b2064c1af1035027611b821e811b20a4259402981e2030c09e8dbf005210e4206809c805300a475280f1011a030c75582111a9e016c06791a70caa03240a381631d4e110435883cf1d6204a470c80c70fc61fd40b6817f1d5e39246628ea30852295c17d814a82c703c40b280f1028e00a475282111a9e469c32a867b01860b340b14147800a37940738164827b00a4078813d028e0e4c358887c828f001407880291bca04f46a78ea500820b0a077c2cd090a1a148758bde8053051c6df802901e210e41e980ee828f0d14207805106e6051c0788c6b07b20f4c7558eb1088a06320a3c0f118d60f64061840f197e464c3ea8051014a3e740a39074819b035c066414781861f8a09bc1251a9d03d63758eae81e33ab400284771bc9033623c8ea481271a6c0384029800a3794049802901ce049470c40938126353c0028de50052039c70c8eab01220edc01cc1291d5900a675580291d5a04dc0a3803901e2353a049c22704ad00e607a80c30f863aac753842700523ab409b8147019a00146f280390126205c33441638fc63aba0a3c39d09963a9a09bc0291d5a03d475580051bca00e406181371a9e051c1c9804a828f00146f280391d563aa406680930cd21c242128450826f0edc161402981ea3aac06680051bca00e409e8d4f191e0b0c33283930a160ee432c867906863ac4037810500522c2c1c68fc9093a399474c855d03a645748a58bb7156a0daa07aceab1d4a2fbc6a780051bca11e4079c13d1d5903c60028de500720b0a077c40b0d5d027626484628053030c01487c300520d0c755809d1f92031407880ef1d6103c60148b0b068602742248eb31ffe030c63e8c7f1d3203c4079836b0036157432940f3906a0dba078cc8917f102767558d4f019e00146f2803307260f141e180711d62195433d809d01df0064061859d04a63aca04ecead000a37940c08eaf1f5605f470c402980523a9475584c11d5e10a40b7813d1a9d01368d3911115f900a675280279d5a001423c8de4800b02740778ea7000a3a940138ead028e007c63e8c7f026e00a407980f501e2392402681311a9e00dc0b18eab02e60a6432a867b1b560b120b9c43b079626920b1c1311a9e04dc0778ea7000a3a9463e8c7f02de10ac1a78eb2809b03d4079802901de3a9c0028ea5004e3ab463e8c7f07260ea41d7804c826f001475280271d5a030c09b83930762097209bc01f02c63abc2628eab0262353c09b879b1b7d058e0b18e49004e3ab46d58fc50cb60b940a38d390f2a36fa0b1c0051d4a058c75781311a9e05cc755842902dd05ce0778ea7018610ec3fa4163811203bc75380c3088e061a077c14701de36fc0b182ab1c31058e0b9801f004e3ab40028ea5072e0ddc240823308ae04c41f240ef82e6009c75680051d4a0e5c00f81631d56115c08e80ee82e7030c0a388a91b7e058c7558377003e047470c8173098a10ca0b9c147004e3ab40028ea5072e12045ef86f11f8a1c3c5f684931c921e9c0788be482c7009c75680051d4a0e5c21380cd02de11446a78707023e420c78e8e1881df064c70c400582c63aac0028ea7004e3ab41eb8d4f074a009c0b18eab07ae) (ReplayFast.packedGroup 6 0x15d439886d504ba0734118425d810a020c2ba87250ec61cc436a818f01020b1c838801f23561fe20cfc1c10f11056e0e0815b033e1e2404280830aea1c943b19071031e218c8d58800833f056c0e6883082b7063c0e0815b05c215f40a5418f83821e3203ec0a100fa05440cf8647031e0fec06342578c22173416b83ff01fe11c2118c815199e1f7a0adc15b0461094e27285ed0005092e2f0883c849343b412c4247805a1e4c8f2423b80ae01241f242378dd22ffa112c1b71b6908862428e38842b0f145e0421380be0982108c2ff00b107f63998fff075507e60d0801e83eb14d42d041cd834a007a0e3c1f922f106ee0dd81c18336007a0ddc48d16f225520c9d0531aed063666c8a84830f179c1854183801e17c20c0c8111ab105f602f8afa82e7138c380416f869611048b9875c82db174415740a78c42029a0b2c5d10f650526706814882c7007c0cd88c882c3183c0fc8406828b26e40a2816101ee23220b0c9c512ea046400f81611306271468980410ba215e431988c9012e26f20b0c9ad138a12844ca800f21ee270a0a2c04109ca27143fe81450c9a1d2c3a886511306189c4ba857d0b3e270a01dc6130075053e17191870a624282034c0690081052e7d0801e80d326542e88ab10af201a448280f71402073c0a58abd0aaa439400f8a071521052e318814a80d324144ca8ab1154203dc50081cf233601a4548414b81ee3e345008a9108122aea0a3c00f0c9904f68d5801e808324f45bb804103422cb2020c0411572106c5be4041827a24f4020801f0c5e173c13c861116e22d6c00e82670d6504f6020813d16fd010657f8b7d008208ca09ec00f0baa17c43a986e304f224f409e82ed06120c74596413d91422dc209cc20f013904de2f1858705ee401209ac1cf0d9a4402094cdf50c063812089cd610c0635b2082c1d3041a1e143504101980633e41cd8cee81eb2d7c57b8a1d081229aa079c7170ebd03c67fe84488167157405940ef892a007a076c453003d035613c881e819b3b6417a8a948187177488140af89ba1402055c5071b4502764159086812727bc4bf897103aa2672037c2a5038101a607b8bac80c315e430785d101ee04d413b8289021d01764ab83791285013617480a102020d42020c2f50fd100ce1e28ffe800709a40f0806900de010402680331a2639b415d828d12920e4c73d8977184a01742778e71193222fc665871d078a0f742ec842b0d4e39cc6a1898706fe033c10486f321d6098c80b865f00050176689805d09ae3e3c27585d90e3a1a9c35d8987041206c4116405d9cda0aec1468e7b00c2169c2ec84eb0e3a1c5c35387371cfe169402e809280c339b415d828d1cf617c432788910ea2018402e86a5012708344c3406f808201340198069218e01bc0f0804100d209a473c848d13e901be0348033009a01040f08489099a169c64c826908f639b409c8dde80d30104019804d21ee1f72030c5f10e961c5c7368e7b09de3e3c15d84d7051a01746a1814107a204ac73c8e730902384a02ec5050856033c60891a71ce61954290904303ea398a019c041009a0784134806100ba15942b6850500d20aec146806f0266049c09d8ddf1c26350c01985d90be21d4c37183230f8d00ce0738033072647fc7e2865b00e202ac0578cb50b1e0f2c739406f80820134030831906461b7436f90d30be216a42ec84771fe601ba034c26900d101be1438a7880d30784736888f03361c4a02ec269009a3bac15d828d03c239ec18c804106461b7c3708133024e04ec86986511be238946b685f1007e039c2ec81131f8a196c02e806f019e169202ec04d04d23bac0938e25057601040f08e7b063201a4282828d027635b419186df21a617c42ec81331be2039c0898683202e47f474f829b1de605d4830805d0dc2194451881cf016e16943f580cf103901a60f08e7b06461b7c86985f10bae28fc8a98a8880c3010402685f50ea61b8c0308323063101860f0826912920b9c73c404d80821ff400782bb04d215242aa89dd092e1d5c7734041809a0104499897c808309a40f083911cda0aec026804110cd01560c18968808301042a689b7233626ac5d688d6809b09a40f08391129225dc00f804d00aa27ec4be8a1b00b71e14819405584d239b415d828d0726141402a89b714d22ab402d86a10e6e410c10685a50caa033c8d389a120ed016e556835d0d422f9c1044055829a125c73c8e7b18d2319c3fb88ff08ee11d45408a771bbe39c445f835500aa041c1e28581104200b2026c1e1072209a473682bb14822a34020cb4f12d2466c591814f177d00e63db8f9680530064043808b199a20fc3eb40278b0e16144f440058422353c0208393000a37940198039004e3a941e08eab019e01c432f870901d9009e01380410422353c01c80291d520f241e18eab009a3a92020c0611d56010403480f480830184755805b00823a941088d4f01860ec48a08eac80d30184755803900b63f2400b82111a9e030c63e8c7f00d234e46df8e9901e246a2034c0291d5210bc0208ea50676195437283f080c300a475480411d4a08440268d4e80b7010475282111a9e00e40148ea90876013475540418422353c01c834323923f24755842300823ab41db809c808300e41a18fc9089204a401c84471d5e472475584231c32016c0208e9880b7)) (q (ReplayFast.packedGroup 6 0x8c74b80b501e20acc171892681e3051c3a58ff303960acc8628ae8818f031c05440b5815202d4063c01f092e17ac2bd8181044e051c3a58ff309b6067c0e5828504e2157c1c9800f0376031c0438dd8818f17ac26d819f03b6029c74b85d10652066c4a240b583760c6c2af800f04d2007c24b8f0a805709e4192815300560ca2054c00f054d029e0ee8d6900350226491840911ad01f603e821280f301f40fd400d80fa0032032c07d0c75012e03e8644805301f431e40238052136c2af804b2382019464e84fb0c32143c011800f00323a5c0448079070e401c29580a701520c34063819d129d02a6443912313b501e62af84db00f22702053c2451d963b8c776856f173d02262af817080cb136c2af804b09f618848e085eb0e2a0194151846480cb136c2af804b005217ac8e08279055a07dc0ef82e71129012e2af85eb04c60d7c011801906ce1e642f585d109b6157c02581730652003c135404b870e008c00c85eb0ba2136c1e18029108205641af83670f3231d405a87c9055241040c480c70073068c00f4029804600642af84db0ba217ac5388d590d7e0d7c30a87b700520f0c1e380b50d8a07dc864402980460064538835f0ba2136c35f87990abe09b40078e970bd605cc1948b8e8047157c74b84db0ba217ac025806502e64654011826d14e2356435f8ca106be1d9c01486c50f32029c0548dd511d5008e2af80650072022421f80228113136c2af8065232a1f3c797803907d602241f34065894e00e6025855f09b617ac4e0806500720f048e08bfd1dd500e62af838509b614bc74b900701e20f0c1e3803881e3157c74b84db238213ec3b386191702143c5cf403989b6157c2978cd50ba21bfc1f68367117a00e436280b581f620ea044c55f07a613e479d80891e6a111436b4089884e0e4c28291c7067e1bb437a83f08097012c2c090f48097136c0cf855f1d2e0e4c27285eb1e8e14bc4e087cf070e0e140258d7d1e7610ac0dd8f41078647047928767080600dc5c08fa31e69012e1e481bb1e8100862f5800f1f1609a4010855f1dd5008626d85eb00420ad47e080f10a5d008615285eb1f1609e430884db0ba234bc63a802100361cfc2bc819703e6012c583821523921ac40b680bb19d6131c20e404b84d23b846b083a507422fd2010c2a50bd63e2c1348279208213dc0108ee11dbe21cc1ca83970d1a04b4783402189ee3e2c13482790c22174450482cf01760c0444f40118bd63e2c13c91f90a4215b413482a502d615b42f58f8b023a146413c8539003615e40cb814f0112022c01080b500220b740258db705da0a8c0d98489028506ce2fa87530dc60f8c0b4414f8ada047400d819706d2146439f861104f217ac8fc85cd054a14840fb8539005a03fc3d48b47029d05a618e892a829f0c3c176801b06d215e42f58f8b04d207dc13c87670376053c85085f50e961d243958f85003e05a40e28917159a0fbc12e90ef11d105ae671816a823b15b414485eb1f1609a40d985eb1f16148477081eb0a720864176821d023a29a418e8efb0dbe0e84351820a843b1474776858513d9086628e85eb1dda1c541718182836709a429c81b3143625f413c85390bd609a465380030ba20aa4176831d0dbe1a8c10c81cb09ee0834035889f069a21ca10cc27904d2329c00185d112fa31d47e581f3032e28b20f9c5eb0b8e012a0d9ceeb0a3a3bb42c28a4482d7329c60f87cf0f9221ca08ec269023a073c0fb85211cda46e43e78872823b09a40b5811d0a0a150c2b58eea823b001413c88490bd6410408e82a882d70014001826904f20a3415e89b7039e155c7368eeb09ee15ac28285eb055205ac12d8be703621a6484882190b0a3bb485c828682d739b476590c1043a0b4c45a8934823b0bb414682bd063a1b7437086b51fe619440d9822d039e07cc34c904321221954114822f1d96023c16982cb11ae04740b5422984b608a410c8dc30b0a347c2d085a30f8a3582116c31d0dba3fcc0d986db1f0a1ad4146822d050a096c5f385a90d3242441648218854b0a94144ca73144a17ac7c5816304d2073c73682ab05121574598849106423bb4176840519910aae2f58f8b0c2209e426d85d10a720aac27d92070c32143c5b042ab8bd60d2400c853902c609a40e78e6d183e1f2487f42a58532058c2f58f8b028e2de43a887530d4a1b8c15282ed063a2cba152c00f0bd633240f5916714450a665bc8a84851309a477542878a3631c4180880284fb0d64535426d8a1e18648de409b81363c0a135ce97171d098e8d8801e82af0acc0cc815684c3126400f4113822635aa12fc2e31f41097676582291cd908c64d48f0a845709246e0419f962a006a0c7c5e92289060e2c2896e82b714fc3c3404d82060132042c5972205020e2a2913081032bd4390871f0e561d8c658407f890a08ca03ec22b010a056c08c807d03061ee203ec89d02b6067c18d810f0102020c0a3874b0d9e0b1c413807f0d6a08bc3e8878900fa222a042c15b033e0c6c08780851156051c3a5818f045721a4042c15b023202140c1cd330e5902160ad819f0636043c04280830aee169c8138182831f222c367815b031e01843c4418f950a333c413415b831e07040ad813d0ef1056e0e0877502b61dc43b6827300fe020c0e7822a833f07040e6877e82b7056c0cf80850106) (ReplayFast.packedGroup 6 0x25c0e581d3237a0102023c047038224fa034c1c111e1013e308825e808f02d4023804f0422058a027c04700d2020c04b804f14162c4c5728a10809f011c0418097011624641468083012e058c140805900820bb425d80f702c23eea023c0a900d2011c50588df144234fc0d08a10808f161c2828083012e173c02780cd05d2188c2c9868919ae011c15b80dc819b007c48291ab012d013e0278096815301a404180970b9e2c4c06a8a11009e30e203fc587019901a62ee809700fe161c05a80e301ca03f4034910304f2058c17687f10a8a1ce435180a922cd0396041809701c62c4c05a858700fe2a8413c81630fe21cdc39a86b51f0a423c698820f05da0b54171892481c702d403f80d502c6161c04b85fd0fe215140e780690e6e1ce439a8ff30d463e148b2828522ce34c4573827103d60bb483340d58b0e058c066c8850fe102d603f8097027a292a054c1eb01c901fe0b185dd03da161c3f885450e721cd436587231f0a220c28a8e570b5601fc14b4083810604f404b408381062a140418a4b039a020c20d8a5c810702a40208579039a2c9c31086190c2a02a40208d0d012e15e45af8585083601a40b180f504f2020c5ae82b70a1d02a605481cd0c4202d450881d5165e1614066910d19fe09c42d482750e32031c57340b5815203545118585016903560a680cd8a9a058a05ac163100e13b2054c57d16be161405487371fca058a054c7171ca6058a04bc0a90232025c02088cb028e1d2c38b872b016a063454285d518c609f4478828f0ef502d605480b5012f02a404b8b7916bd025e06680a9003e17442bc80d5023218cc04b90f716e5035608c864d16f2409c59740cd81522de44a040b5808244940a240a994e62d844a180a9160202d45988b7504662e0c2ef841b0b0a021455e40a9928602d459882f5109a02a451240c78e5a1d8445c88ba816b07e44a140a9914e0512053c50d1e51028e0d38195038a245c3f18c5680d301a452540619712028c5d7806101ee254a051c0a3109229ec89289d48117184404540a3827a2b3c0e68b41014641c45d940a3839a43ec5a0406194f607345a08a3300c22ebc051814c80c307345a08a33175201848d58acf13aa0b0453d40a38a9a2752030c84912a62e240dd85790ba2007c5d1860f00c209dc5878741168102760a387510ca2003c2d0408b85c2052a043c55d0bce192a027c62f003d008e2a2873a8043144c524401b846235aa008c6ab03ce140a000c5eb028e1d2c7f985d109b602a4000861104f2173401082270022006c0e5828b0206057454982e302a222d45ea40118bd600040108227016a008c1348579037618442e884db04f2173400885010e7e0da4027827b011611bc1948cd31656052404384bd1b91022e13c81470ea61b8c08b847101fe3f3c59e82e30199013e0008021044e17ac0278819043d013e045801100020084113802300c2031c00f4011804600040108227060600442bc86110ba2136c2f582790b9a3ff460f8ce309ee11c403080a30652013c20f83fb094608e430885eb013a421c14d85c68043029c0108b790fa5008605380230152008418185790bd600040dd86110ba2136c13c85cd028e1d2c395800f003e066c47180c7039613dc74485ab11d2028c194804f0842107c22c843907de128c09c8576814718442f5801503ee06e42e380a30842107c21c84a30139031e30885d109b617ac13c85cd08de15e4280836902ca07dc2e384c706de42743219115122d008605385eb000202d40a387530dc6284c470882f144d00462f68011004102d61598f8a814f17ac26d80a700020c942e88279018e0ca4170857b0c22051c3a986e3016a03dc00f8b0d01c6033419282e10c2209e42e682571f5e149406a80ff21aa1f2420f40e381ee09e430885d10b9a051c3a986e302da03fc7d880cd85da05a2063c1db157d02d62f584db014e000419285d104f2006c0ed832902ae006c2f584db014e000419285d104f2076c194857b128a184417085ed13a500060e080a9028e1d2c7f980010036072c862891a8003008c05481470ea61b8c2f680b500022d9424381cf20ba031c76c80cd0639031e01d82b88003051c00785790ea21944000878b108e2caa000c0b50396031c071857909b602d40e5850106d2174400780a904ea00044f981470e961b3c07d80f112a1000630780010076238c09a88cc81f715e426d80b5039614044f9801f015209d41b480230ba2051c3a586cf057203c4471893b091e2332078c5eb065207dc13d820f174a0bb427f40e3828e1d4c37180f10c1e038a078c9f91255038e2bc84db0a020da4011873f0ba21edc4f980a9028e1d2c2f586cf001e0ca40fb827b0b8e083c03d826f174a3cb417688c7025e2092063cb79124102d605481470e963fcc86285eb09b602d4053828504e2174406381db0efa0ca448e40c7816a136c05380a9028e1d2c7f990c50ba224740a3874b1fe643142f5872b050a16ac138877d065209ec490820f1fbd02d605481470e963fcc862828504e202d448e877d0af2136c28083690ba217ac07140b58152051c3a58ff3218a008c14285ab060615e43a886510e56003c27b8921226a1614227913f0ae1008e06380b509b6067c0118e97015203c4308827918ea0acc7fe8c1f08e203ec7ea8151124d03ee05484db033e)))) (q (q (q (ReplayFast.packedGroup 6 0x792042c0cd010a2d3a066c1a117950216066896917622f5c2ef841b0b0a021457040cd86361eec066831b0f760c72066cbd70db63e1416485df1761025e2be809681930c644c989b3130209fc4da402b8056007a026d0c5219e072c026402b833624a2005c00b0055031e005816e80df002c03740b580160a0a059c00b13a502c6005853c8153002c50340a380164542050c00b04cd02660058c38812f002c707409180160932047c00b1f790236005862280970cac025408b894a12fc0464083892a224a036c1c100d901e62a1804080e71534082405b83a6016a036c07312ba007c8d5890b00da0bdc47b8273003e12643179049063a3fec36f86e1095a1b2c32884cf1fb2113c2d28203119901de1ac804080e72de44ad406d839a24aa034c2e11a19019e0058c5c80ab0fac1f68b0307060dca01bc58519fe1c64063402f8a86154c424400b816604ec005401587520102005c02f00aa00e42e885cf00ce1414005801517d2324463c920120e6410c32a80770726236407a40158016187401c861f0ba200bc03981e10eb606ac00a825511123034033850500aa173c65b8be9192231e4652920101e233042b68393006e32b4564878f0f2e32cc0509137021643ac610865f134100de2828039006e01a46578427182101a61c9825b0ba2078411385050072173c28d8cc3085601c432a86a9208605f40e18be705fa0a3465483270575002e02a80390ba2002c0f081b921aa089c6098057196e2fa46078cad075a0242005c0670a0a00bc02a80390ba216cc2d785cf00e632dc5f48c6718f200d40d6800b0a6601a466082270ffa23643e2865d0caa139c8218cad03e20f0c05880991975002e01c8c67005e31e40d68be9006a01549008cb70b9e01cc03385050ba214e42b6806d0726089c293800b0cba195432b903520861a4c0f881d723ee09cc28d8caf182e20dc3a385e508d60d04274407380722fa4633820118f101b603385050ba2173c2b683930a7200bc02a803917d2319c63c92010016149c1c885db0caa193c8218fa880d3019c0178055007216cc2d7852f0a660bc406e85cf0ba21ff400180390c3a319c1c8870b0a92445420c808b078632ea033c0390ba2173c033402f807217442e7802f00cf15944f58cc0805f020c28280550072187c30e8cc1196e2fa4290851d019e32bc66183a1005e01a4607807304a206fc6528067053a32a461d826502ea01e403680cd195901ce01c80550a0a020c5f48cc10a4232bc28e8cc3196e01a4607802f18ce477c2e885cf072201cc9018cad0f1e32cc89b87670dda324484880c880e700e45f4803500aa32dc65783a10082033c282808f07b232b419c88370dda43ac373865f06b60744039408f80aa00e465b8be9195e0e84020850507ca1e3c6599137067e1bb405a86f51d420fca034c039198232dc0178c67074201042e8861f0b9e1874047825900060e444368b2b08420f64051801e805f00e42e885cf00d21e7c11281e1195a00bc6078227046d020e01c8be900aa32dc1dc80410a721674661852b07d604fc059406980ae1e7a02ac03917d203ec041806900aa00e465d8c67195a081c273808b8ba2173c3b7406981f6039404b83c101aa022c03480a900aa020c01c85d10b9e32bc6338207006a038c60c40698116035402a8083012e0f0401c85d10b9e115c2098069195e319c1038035183214ec111408b8072022c2058cb2811700e404580cd8f1e32ca045c0550072187c2e7861d04b203343d38c6714ee022c47540cd807232cc30f80cd0f4a33ea04bc097010503ee04185d10b9e1ff41e480830a7217442d985af0b9e42e429689ea81eb15b46604083810600e407a83df198103d68fc80dc8107039401c8ca50266020a05ac0350726141401c80750caa40d4821837d016a10d463c851d198501d61c9807481cb00e465d40b5835a3e92054c03900d222b4041c477184101a601c80cb181d015605a80a900d20bb404180b30b9e039415d819902320152072c5af0b6e1a7a054c0e50206020c29c80a9016600e42e8861f0c3a06dc0f0875b037e003c02a87a1027e10ec1f44069816600e40348fed195103c601c820517d101a601c8ca90106006429c85b30b5e01a43f2852e81cb02cc0998039184101a604185d100d1038e28289ea810702a401c808307963302041c08301bb00e4660408381520e4c2e885cf07be159406e85050ba2078466d80b30072187c30e8133010606dc3ad81bf051a18b43aa811501c5020e08680e1007216cc2d785b70c3e173c30e85b50a6e10fc3de82b1057606940c887af0972095444b84a50105038e687847718590376059803901ba048461d40dd8072308405980a907be049c23b8c4881ab00e45f440a9808247e405485d1087622247e440cd8ba20d142058372816b015c01c85d10c3e18740f0888918260dcc2098248816700e465240a9820202a45f88bf681530e641d38bf2812f17442e787fc807300e400f81a504dd01562e885cf00a9022e0ea91f0810717442e78b1680d3173c4f540478b0a2f4a020c1cd003e020c04b8041008e24940278ae6808f010404b804700d2007c04191ab0152058c027808b20f62412020c047012e179c034801f0c5e058c04584990c9602cc29c80412336351459740a980d2011c0b1808b15ce41ec548408b8106) (ReplayFast.packedGroup 6 0x73400e85390e52002c61a8c0b000a3b946f990e11e7a0c5c28483bb15ad002e7728001039a0074623849b0016063c0148c0b000a182c2df8f3b04d237cc11a90e11e7a0b6c18a85090f5a3c52014c001003a126c0058fa70c32182c2dd818f0f9a3cec6238e8109fa0094101815c804b277429d89de8017073406d8001004a0074623800b1dae331c00280290062164c79e403180020074623802680530734018400b8052002a018c19302463b92014c001004a3a0400e8563188e164c79e8047001b074c05e400b8002083c1138025003a311c24d800d000a002c30486190c3607344ec400b8002073400e8c4719a216f42df85e900160b6c4c88f14801b000400e849b004a3a040d785391e6e396402f80290caa1a440188d7707ba0f4403d8f211e52010c19c81d9066200342948466806300d403a4025800200742b18cdb111230340f08053048e00b40d581b91dae009401840298d52410c3a6821704960fda012c1cd000200742b18cdb181a2224029802d036e001402f81b91dae06ac0f08247044e126c79b8e5907ba0f447908f29067201ec01e802900ca1ab4376874d004a3c548cb8f38807b00f46e882431dc901ee07580e91c5a047c6fa4031839a089c00e8e591aee3b948708243062a374478a80cb00621d348a3807080a7000400e849b1e6e015c0298f2108f237d2028c01f0106000200ec00104c200040e6807b0bce16b430486190c36014468f801d0ff6073406dc2691dc9007600e81e080a3000403d86ff1e6e35dc0818f290a42001407e8f210f063cf42d6850516162a5c740819300a23ea46e890430caa2e1203dcf3702d601ec0b48d7680f701ec06d8ee480f705ac440807a82d73ca479b80f5020635dc0718f3b1e42301c772416981fa3ffc7904165800207341708793213206120b1c1cd000209a476f86031df104f609e800082bb07fc00241578bba177c03040898b960222056c7270db2410c32f81f1015a35220aac05d1135054e1018d8480c700140318f4508fe0cba067d1bb019d05463128ee8829f1204030414d829a053c6c180fd1e9d053e071810f1b1105367a58d8102063d220a5cd6f1e2e040c07e8f131ffe3c420a4c8c703a624ba0a3cd791e46043c7954001838200020a2c885121104e630186870b8215742b085e70cea04543408845000e413485c853681ff349470380ff1bfd04d60578d42825f02bc6b9404d9ffa0132096c53913d646c42f481218242267c2a68adc8243151429d899c823b01e404b899e82330e4c2284071872601c207dc39301f501061df8040822f0ef40204115873a0102087c39b008104161d0804082070e940204101875a010207fc3a7008103f61d8804081eb0e8c02040f18aa20102072c3b30081038e1cb804081670ebc02040af876e0102054c3790081025e2ab804080db12a40364089895601b2042c3fd00d901be24f806c80bb0544036402f8c1e01b2005c06f03fd000607a8085003e017400080ff005e3a5c020855709b60414080860f0112025c6b480e508360c8405782ed05ea17ac00580e28113007c02e800101fe00bc74b80410aae04142bc80f10b4202cc04488850152039202ec08516f6074407880ff003e15f4042854d0b0a01747f284570f461cda02ec0850b0a134c272856d00ba0fbc64d857081171cdc7f2405d8082153407f801f020215f404284e501fa026402e801708da12c4252808b09860ed420e405d8082139402e40fd80821534272815500bb03542278359174100be087857901fa15ac020802f0206164c557805d1eed043e081801f19ea0fbc04280fd021e151407a410f990a1f6a086c54b0081042e4da8a65169a2bcc6a28b50813b07f4020400395a6000a02ac2a100a902160e0809c80030004042408980020222082c00103050176000805c8207000442441018002257207fc001129d03f60008c2881f700042ad40f58002235a078c00111d50396000893481c7000449140b3800223fa057c00112290276000896e809b15e41b080ae808f161c023401d9a3e1aac115400f99d2431448040018002007a001c86f008100060d280030336043c0008b79228625aa001c00316f2003c4b3400383f217b40018299003a043c0a3874b0d9e3fcc026809d0bda00742be861105d202ca00ec0e300da175408781470ea61b8c08c908d13f20bb400e809c81c7003c59b409d801e2de4590400f9196051c3a58717013a003c07180e501e2007c27581cb03361e9a078c09d028e1d4c37184d316122cec4a6882f1719039604e886d013a003c0a3874b0e2e038c0e58cff161201b480e894c81c7027407180e5001e051c3a585d50e923e14395847305920afc45d40e5828e1d4c37189f91675038e04e81470e963fcc38b886d039643140c640d58afa10741b88418813b070446581470ea219443a5800f013a15f406a859f11a9035689280d481bb336c4b940d59196003c0a3874b150a02743a886510afa167a04ec2530f82051c3a48f850e961cac146831b013a035426985d50b0a2eac45d82c91fae12b40bc81b507de192423480ce81ab094c3e082b30fba139412987c103c2027400785ed1d0615942f58f8b12f62a1468b8a0e819f1294036409d813a094c3e0800f028e1d2c55680bc813b094c04e87c0819b122c020408580da02144b4408f811e)) (q (ReplayFast.packedGroup 6 0x1ec256885d034101167148c931e26053c78b4035806a035c0828091036a04bc1f083dd003e05cc03885b90b7e16ec022818f0afa064404f8421024a04c420c823f06ae07248cc80850059011600f817301ae04bc1f0800b07ba0f440488227008a202c1278db9099e03643ff80a500fa0494069407d8016035c08280050fc6115408c807d0e0502960d8818a80fb01f417c830502d10116068804503360292048c12f021e035c1f0804907ba01c42dc807b03ca06e40de88890122051c06e40d39e2e034c78940dd8b7a03740b2814a81a7373478880d31c51052e07a81ab1db9051e2be842081af07ec06b801f0306159c2bd81f081af07ec019800b030a07ec019800b1d7e051c00f815902e604bc2b3885301ae13dc27a81051f96096417080f5029500ce2278032820b07dc08981bf03fa04140b881c300e208943b441fd838a075c69d41f7822607fc0b880710c32186c34a414783ee051a0fdc17103f3043c0384115822a038c081800b1dbe0f5c6b0412f8306007a082c11303fd02760028eed0a1a3b82019c09d03f20414019812f1e5507e60fc8015015e35c20fccf23020235e2082c115020a35e20fbc1f71ae603f478f41f781c6040c6b841f382e6133a0f8c0d902e6060c0388b47060230f20f5c1f103d602bc08a8d8283e3361c7a681031ea507ae6c481051e9d044e0dd801e821f05cc00f409b83d607c4089810f013507c607180fd1acd07ae6b28ef502063be20a5c1a5029507360b98acb0716133a006c00d0266002a0a4c1cd0d3904e60e68148821707340854001839a04e400040c9839a032206ec1cd01b9013e0278000804307340104087810e0002089c1130001026e04d8000830f061c00041e78c9600020eec21b0001076e303800083af07348a541d5839a2b120e8c1cd115d07160e690e0838716b400041bb912600020dbc1cd06c906d60e68972836707343f641b1839a3f6a0d7c1cd114506ae0e688fa835330bc0004111822200020d3ca2f000106960e689908347073419b41a1839a1ed20cfc1cd0f5906760e687aa8333073418c4197839a37ca05cc1cd0171065622980008327073449341919f4200020c7cd37000106360e6874e831331840004185839a2a9a0c1c60d0001060615b800082fb126400041798c0a00020bac601000105ce317800082e3179c000416f839a264a0b6c1cd120505ae0e6893082d30734551415d839a26ca0a0c1cd135d04ae0e68a5e8253073459c4123839a2cda08fc1cd118d03fe0e6892e81f7073446e40f5839a0c4a077c1cd035103b60e6831681d7073453240e9839a2602072c1cd14c5036e0e68b4c8197157400040b38ac20002056c1cd13fd029e0e68a48811f07345554083839a26d203dc563000101d6301800080e31824000406f839a27c2032c1cd142d014e0e68a1280a30734579403d839a2d5a00bc1cd04d2078473b401181da0002006cded039a014c006803d0486201400b8871019601c4006803d0486201411386570cc61d12006cde100a237b400081cd002e00442b08563001a37cc0e980471c11014e0918d2480a300040e68ded002e00442b085631be60144704858713c901460008017002200f42b08129008611d442b4043839a27343f688d2807b07341348dec8023000400b801f2362125422985e91bda0734703801700160044870914b03fe048418b8b031bce37dc09582911bb5005e000803d1c0e04a40218dff0206349400b8c071bd9010e02880179bda00040e68dfb007a381c09480fd1a4a038c6ff8437002e452c7e4403d8016010c01e80519bda07348a58b06807b14e40058dff01fe03d401e40439bf603940598d25007b05047024011839a00f400884db024609a48a580ff160e470201ec1cd0002004426d85e70a0a1394703800b04d215ec650818110262b7c6928de910e200f46f382b7201100f610281b1015a03ea008c001039a00d4008914b01de2c0a01ac1cd024500460e68035002215ec1344035839a381c69280ff01ca37ec8a58aec805707340154029839a14444c0400d8002002c00f82b7001a000424c819b005200c60e688ee805300043178d56804b07345248ff914a900760e68a4714b1003600f819b11d9002e00081cd003a00942b0800b00623cf2005c0291d02002c0068001003a00942b18561006a011c79e40358002073400e80250ac200c66f98ee4801700740288001003a126c79b80250ac6158429c800b186a38b40188035033600f423f84811e723ca45ed83d1002e348c0a1403d839a055c015806105ee319201ac001003a126c79b800b186a38b401a8f290902274201ac001039a007424d800b186a00942b085631e6e38b4018853907a2050c4d8815f05ee147c4694031933a26644cf847f09022f22012c0010052007479d87290062126c623860b1f4e00942dd91b4806307340148e81040e3b940918d768053000400e8c47000200740148f3b0ac622240058cd1006230d42f4849b006a3ce45ed823b00de023a01ac001039a007424d8f3700523cec2b18889006a11f479481e922963b9201ac0611dca00040e6801d00523cec2b188891be632f48a58f3d000a07a40534031800200740148f3b0ac638b4444849b1e6e00d479c8bdb1e52120401840359c5a11fc018c59300c2161c79e40298002007429c88990002) (ReplayFast.packedGroup 6 0x178413986c1050a054c57289e4804b018c00c813d004a023c0ae805901b500960068071001a020c03c8a9d028100660068019027a0bb4012803500c600f403881a5011201e417381a706ce0d7c08f879302a901c604b8545153a04a201ec0a90a8a036a01ac025001a1534086853b0022020a012c00d027a0bdc01284e500c60482012c2f7001a006409e8025015200d4038801e806b04f40d282f705da0b9c0d3836706be1e4c0aa88c2804b0bdc006813d012e1514173810f030e048454e8ac6801b04f400f817303ce05c40068035004a00740228075007a04ac2fe806700dd00f6272813d03ce05c4022801d02fa05cc17b8a4d149e019c4f7803c80eb04f400f81e702e200340128045003a00d42df817d02e601d409e80a701ca06245428621010101d6006813d004a007c17b807514a5011652a82f701d5009601a800d003e05f40f38171027a009402c80eb00733fec77d844f008900d6006801f03ce05c409e897f01d22b944c6400d803e079c2df813d001a0bb401c81a502aa00d201ec03d1d1902a60ae82f7133902264cf82f7010500f662984d101e500e600f81e702e204f40ff801500720bc2006c0a9003e079c0b8813d0156003401e81e70b7205cc74280b501420222006c0ab003e05f40b9813d015a019c07a8f5708ee00346fc40ad803e02a40f385d302e204f40648027220502ae00f885b03ce05c405681b5015602e443c8ef303ae07143e540b9827a07fa055c1e702e204f401ec03d015502d62268ef2815b04f40f38171089a02ae00a81e28153007c0f385bb02e205f40b9813d194206242268579002a078c42d407582e605f40c48579027a066c483405d8af2017455780cd00e900de2ef8036814b2a247fc80e4814715ec0c8801e813f02844c24087803e021c563404b835a012a04ec98d010641fc4bc409b9512279406d82c1147d02560b9806681230284462407581523dc2036c13d02dd00ae054802a8083045c6458040805b015c6904005824e001200bd0290009005609d8004802705d4002400d82660012005c0750009000600280010026018c059813b01960dac005800d1f3e35940578ef6801b0014005806300ea02cc065800106d600e477c400b800a018c03a80b30276002c006810101290036002800b00c601d40098f9f1e0d002e03180b30026005423c800c8003001403180b30276002c2e185c50002031c416400b800a018c06581c1005a007c03a801302ea133c25680b3027605c40c080f5002e15f400584430136068c0f54017819602cc00b402d803e001403180b3002604ec065817500ea133c03384ad002f00b40f0844d002e04d40d44013800a018c06580750166038400982d902760dac3758127030202440a6806d00ee0752036c005030202740e84013800a018c059817502e2004c21d806d00ce060404dc0f5038e02d2036c00500c6328c059844f0276032c03a8539013607840368e7901fa350a04dc00500c6032c0f080b31946004c21d844f0a7201b45838e7080db41440cc4013800a018c05986eb00ea14e40938013194601b45998aeb08020302036c44f20a200aa009c0050136018c0ba80b302760004208808d0196004c07083d50dd60ba4033907d00d9026e002818100c602cc09d817500ea070404d806701ea068c0a6409b800a018c059813b00ea14e4651809a813b03347ad82211ec5000600280b300ea1a1c000867301c619d2048c17f01d9018e002813f02e2018a044c005027206040e9890f0836259a042c19320f623ca001c17d000500b60028181005901f605681cf02dd01c600281810a7204740b881e680c7043c0bc405d80f6306a02ac5870a8d00d646182f7023d0016002803382fa007a005c41901460352002c0330016007c22b885b0066002c00f8183000a01ec0f083e1037600d40fd81ff1f9500d6002844c806700142268033022a3b9a019c005001611340fd8ebf1dc1002e0fd8005089a3b9c00580350066007c0c18015168e00142268ede806b044c00f818300f600d4022c173095a133a01ac00503c21134736802d81263fec0cc40058226041406b8035000a30d402a8045018a075c08d80f91f5e00b47e590f100f63032022c03900ba015401a80d7020a07ec016804503d2166476e809d033d017602a8005186a0b8416b85bf03b6007a02ac005186a06c405c829f01ea18fc16d4005806a035c0fd8105000a0bb40d880b901ea1664170803d05e601540bf84b7028601740a4815f02ce041c0848255049e091c2bd888880bb05cc0c18067033601ec456824f0396234418388d280ab3b9c02281e9013a12bc0304005800a07ec2c9402d834a3b72002c03503f6001401681e9003e050c0cd8a18808b43c47e5807b111100b6002803501ae02fc05d80c503ae10ec1c1804501de050c0af8107021200b4123874303ba042401a80d700aa035c1e288a502950116223843b03e50016082800503f6011403e80850122031405d807d020a07ec06b8063000a011401a843d088601c4077815500ba0222038c2e102b205cc03885bf0a4a06440828005047a09047e5880b004e38740f78d7e812304140fd80d700c60b84887801f02e601c42df82d702f62032042c1511dd901f608281fb01ae018c0e281d701be12dc29285bf03f1018e0028045035e067c0d280ab00c6))) (q (q (ReplayFast.packedGroup 5 0x1c0378013003217f4072401980f6000a009c01301ca03a400180cb01d6025c41187390d46006c00c820a8037004c07280e90006032c07588230e721a8c00d8723012e08046008a84803703a400980e50006032c04b8209003304f40104013800603a404b8077000e06dc27787170e6e1c7435384e503c211340d4820d015e1692003c007000614e403d80cb01d6161c54284d90b421ce4391802b19e1001e07280e9150a001c078807718c61c5c2704007950a039407480030a72004c0598585003203ac2d0873710be1cac6988fd705da04ac1f780070afa023200cc2e90061002600280030a720062002c13d0036000c00280090a7200740a2899e803b000c00280090396032c04988c30366265a004c53904e6178417b831f1ff63fe46c286dd0dbe1b6c02f81ad1fe61b2c37b8f8519ce31547c3803f02ee039c2c48fa900961a6482180090d26195414a8483090a192426a833d03b2010411380b300f6026a002c005003641ec002801b000614e4012801d13150096002801b05ee000c29c8307131a02cc03b84ef15161c7200ec0cb026e263200dc1c1023d0016002813d12fd00660748001016e161c4c6400580da0014007c44d000600360059047051611dc23d8e79153e3be2002c003002614e4002800f001a00641708067132e272c4e789c704f200da00cc9a3005e0242007c02f013e2302006c013005e466c08f80a10281001600f80030026032c2bd80050132230408f88c511a6055c2c38eb6800b000c065807b01ee04442c98027209604f40b04003803e000c0b98019001a072c09e819b000a019c0428906800b079c2e981710b7a05f409e80f50036003c35e8f850c5634c42568061000a033c1ed401b827a066c0d1400383ce006400681cb027a000c0cd800f0346006a001c003033600340f38171027a0bb400c81cb003633a40b68ff91221006e2e981710d7a3fcc7c286dd0c520b2418e818c800700340f381711ffa000c86081df0032072c09e91dd002a006c08f907b1185006e006873d089a04f40f38171181605f400d84771fa10066006813d003e05f40f381710b7600641768029003a01142a28025005a3ff400181df2182477447a805d11e5000e0248057000500b6006801f00320bb409e801d004a079c2dc817300d100960f385bb0b7e05c40f088890a4a06e401691c30005006609e801f03ce05c400c9159017a440a00cc0e901d63fe402c80a6801b0064006854d021a14ec272801f032a04b4021809c80330064006802500c600d401e8097153a055c02a9102807b0064013905b001a04f408e8a9d132d00d603180250032003409e80a50242) (ReplayFast.packedGroup 4 0x2c4085401d8006004c00d8077016600340b5401b821e001c0098003002e0034552800101660144058816a80030004010401780020084001800d016604a2009c00d0002036a007c13d0035003609e8023003a00240098505011e07b40068611002e06840ff8c80801b043c00e80230026003400780a10245008e09e810f001a003c07b801910a6006e00b8160801f043c004800d001e0a3400d857b0132068c02c401b8026007407f400f803a04f40b6400d800e00140068007003604f4007829302d9003e00d8007039e003a00dc00d01f6003409e8ae511b500360038005027a043c0118025000e006c2c380c3001a073c4fe8f8d140500360128003089a00340034023804a001c00d85870bba004c09e89ef1d6e2a6c06182ed00460a1413881548047161c01186c2804b006c2c38007004a000c2268539027a01f40fa847b08ee058c27b81a8804b006c009813d011d006e2c38013000e09cc0f6885100360a4c032401b800e0a4c087800700b2161c13981ed10a20a340ce8f8d00a5004e2c380070012056c38b808a800f002400f813d000e000c00980cb001614e400d400780fe001a010c5670005007600185390289004e09e8013000e294c87e858700022a2200dc007008a00e452a4013800e02f44428fe4800f004c00880e901d6)) (q (ReplayFast.packedGroup 3 0x5aa002c00d0016000400180cb001e007c00281111295001600a82f700090056005813d0002003404340058002000c065800d0016001c09e8005063a1b747f98ac721ae28aa005c001027a007c00180cb001600342bc801b089a01340e6801d009e067c07a8014803b04f400080030196007400682f712210076000813d0006032c006831d0db63e14488907112d50056001800b1de23bbc08180151ac5006e00f8007027a000400180cb0016003401d809501ee028c0cf80f5063a01841c786df0db603347a786cb1f0a244462a84851fd5005e08781868027001c002810f000614e40098017001a006c03b80b3003a) (q (ReplayFast.packedGroup 2 0x4c06d813d000e2b7483d82730bc20bdc18e820115e1004e001800700b6004a002c0050002000c0098007001a122400b800f801200040018073178e04f456e8ffb095a063c5cc400580660012005c00300250016004800700e6000400180171ad6065c0238dae80070064000c0010006032c00680050382) (ReplayFast.packedGroup 0 0x5800100220034001800f000d000e03580010022000c002800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29333 : (runProg 6 (evenMask 217) (s29333,get4 s29333 0) p29333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h42 h46 h56 h63 h64 h76 h80 h84 h87 h90 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s29333 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4327 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,Z5210,Z973,Z973⟩,⟨Z1919,Z6020,Z1919,Z1919⟩,⟨Z3115,Z7154,Z3115,Z3115⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4622 u45 45) u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5395 u45 45) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6416,Z2198,Z2198⟩,⟨Z3427,(R Z7526 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z436,(R Z4952 u14 14),Z436,Z436⟩,⟨(R u63 Z1568 63),Z5530,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2611,Z6664,Z2611,Z2611⟩,⟨Z3670,(R Z7715 u24 24),Z3670,Z3670⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5075 u84 84) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1791,(R Z5698 u117 117),Z1791,Z1791⟩,⟨Z2825,Z6848,Z2825,Z2825⟩,⟨(R Z4074 u14 14),Z7849,(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5251 u48 48),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z1976 u110 110),(R Z6126 u24 24),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3208 126),(R Z7244 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z293,(R Z4666 u48 48),Z293,Z293⟩,⟨Z1381,Z5431,Z1381,Z1381⟩,⟨Z2336,Z6488,Z2336,Z2336⟩,⟨Z3509,(R Z7587 u24 24),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4975 u14 14) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z5573 u117 117),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2649,Z6740,Z2649,Z2649⟩,⟨Z3786,(R Z7743 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u80 Z800 80),(R Z5102 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1825,(R (R (R Z5789 u45 45) u48 48) u107 107),Z1825,Z1825⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),Z6867,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4454 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,Z5301,Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z6200,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3323,Z7288,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1461,(R (R Z5456 u38 38) u45 45),Z1461,Z1461⟩,⟨(R u80 Z2487 80),(R Z6526 u24 24),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3566,Z7615,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4998 u14 14) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1675 1),(R Z5620 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2671 56),Z6794,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3833,(R Z7764 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z851 65),(R Z5133 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1845,(R (R Z5828 u45 45) u117 117),Z1845,Z1845⟩,⟨(R u121 Z2958 121),(R Z6971 u24 24),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4524 u38 38) u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5345 u48 48) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),Z6276,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3372,Z7489,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4926 u14 14) u38 38),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1535 126),Z5497,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),Z6588,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R (R Z7690 u24 24) u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5037 u14 14) u48 48),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1744,(R Z5661 u38 38),Z1744,Z1744⟩,⟨Z2700,(R (R Z6829 u24 24) u28 28),Z2700,Z2700⟩,⟨Z3883,Z7810,Z3883,Z3883⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5174 u48 48) u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1863,Z5968,Z1863,Z1863⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7090,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4346,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z992 u24 24) u28 28),Z5222,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z1923 u117 117),Z6036,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3120,Z7166,Z3120,Z3120⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4632 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5403 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,⟨Z3443,Z7557,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4957 u14 14) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1580,(R (R Z5538 u38 38) u117 117),Z1580,Z1580⟩,⟨Z2620,Z6680,Z2620,Z2620⟩,⟨Z3696,(R Z7727 u24 24),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u107 107),(R (R Z5720 u38 38) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6852,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4414,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5261 u38 38) u48 48),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6142,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7248 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z298,Z4676,Z298,Z298⟩,⟨Z1389,(R Z5436 u48 48),Z1389,Z1389⟩,⟨(R Z2345 u110 110),(R Z6498 u24 24),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3517,(R Z7591 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4982 u14 14) u107 107),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5589 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2657,(R Z6753 u24 24),Z2657,Z2657⟩,⟨Z3800,(R Z7749 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u80 Z808 80),(R Z5109 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1829,(R (R Z5797 u48 48) u107 107),Z1829,Z1829⟩,⟨(R u57 Z2941 57),Z6876,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4477 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5314 u90 90),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6218,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3327,(R Z7322 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z334,(R (R Z4909 u14 14) u84 84),Z334,Z334⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5460 u38 38) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u80 Z2498 80),(R Z6538 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3574,Z7629,Z3574,Z3574⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z5006 u14 14) u38 38),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u65 Z1695 65),(R (R Z5634 u48 48) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2677 56),Z6799,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3858,Z7769,Z3858,Z3858⟩⟩,⟨⟨Z859,(R (R (R Z5141 u38 38) u48 48) u84 84),Z859,Z859⟩,⟨Z1849,(R (R Z5839 u48 48) u117 117),Z1849,Z1849⟩,⟨(R u121 Z2962 121),(R Z6988 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4228 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4539 u38 38) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5350 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2083,(R Z6360 u24 24),Z2083,Z2083⟩,⟨Z3380,(R Z7501 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4933 u14 14) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z5510 u38 38),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6602,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3635,(R (R Z7694 u24 24) u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z692 80),(R Z5045 u14 14),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1757,(R Z5675 u107 107),Z1757,Z1757⟩,⟨(R Z2716 u84 84),(R Z6834 u24 24),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z3931 u38 38),Z7822,(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1868,(R Z5986 u24 24),Z1868,Z1868⟩,⟨(R u121 Z3048 121),Z7113,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4288 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5235,Z1032,Z1032⟩,⟨Z1962,(R Z6060 u24 24),Z1962,Z1962⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7203,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4650 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨(R u42 Z2256 42),(R Z6450 u24 24),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3488,(R Z7568 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z515 u12 12),(R Z4961 u14 14),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1600 u87 87),(R (R Z5559 u45 45) u48 48),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2635,Z6696,Z2635,Z2635⟩,⟨Z3756,(R Z7733 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5088 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R Z1817 u107 107),(R (R Z5732 u38 38) u48 48),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2842 63),Z6856,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4427 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5279 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6168,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R Z7255 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4688,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1393,(R Z5443 u38 38),Z1393,Z1393⟩,⟨Z2429,(R Z6508 u24 24),Z2429,Z2429⟩,⟨Z3524,(R Z7595 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4986 u14 14),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1650,Z5596,Z1650,Z1650⟩,⟨Z2662,Z6759,Z2662,Z2662⟩,⟨Z3809,(R Z7753 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5120 u48 48) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R Z5805 u107 107),Z1833,Z1833⟩,⟨(R u121 Z2950 121),Z6881,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4164 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4486 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,(R (R Z5320 u48 48) u90 90),Z1124,Z1124⟩,⟨(R (R Z2052 u38 38) u48 48),Z6244,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3335,Z7329,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4915 u14 14) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,(R (R Z5481 u45 45) u48 48),Z1485,Z1485⟩,⟨(R u57 Z2509 57),(R Z6552 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7637 u24 24),Z3593,Z3593⟩⟩,⟨⟨Z635,(R (R (R Z5021 u14 14) u45 45) u107 107),Z635,Z635⟩,⟨(R u65 Z1703 65),(R Z5643 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2682,Z6809,Z2682,Z2682⟩,⟨Z3862,Z7779,Z3862,Z3862⟩⟩,⟨⟨Z877,(R (R (R Z5158 u48 48) u84 84) u107 107),Z877,Z877⟩,⟨Z1854,(R (R Z5848 u48 48) u117 117),Z1854,Z1854⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4594 u48 48) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1235,(R (R Z5356 u48 48) u90 90),Z1235,Z1235⟩,⟨(R (R Z2131 u106 106) u107 107),Z6380,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3386,(R Z7514 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4940 u14 14) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1555,Z5515,Z1555,Z1555⟩,⟨Z2590,Z6632,Z2590,Z2590⟩,⟨Z3647,(R Z7701 u24 24),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z719 7),(R Z5058 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u106 106),(R Z5681 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6840 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4055 u14 14),Z7828,(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩,⟨⟨Z940,(R Z5195 u90 90),Z940,Z940⟩,⟨(R (R Z1893 u38 38) u45 45),Z5996,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7126 u24 24),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4390 u45 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R Z5243 u117 117),Z1049,Z1049⟩,⟨(R Z1971 u110 110),Z6084,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z289,(R Z4656 u48 48),Z289,Z289⟩,⟨Z1369,(R Z5424 u48 48),Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z6468,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3500,(R (R Z7578 u24 24) u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z522 76),(R Z4967 u14 14),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5566 u48 48),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2643,(R Z6721 u28 28),Z2643,Z2643⟩,⟨Z3778,(R Z7738 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5093 u84 84) u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1821,(R Z5738 u38 38),Z1821,Z1821⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6863,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4446,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R Z5293 u48 48),Z1107,Z1107⟩,⟨(R u71 Z2007 71),Z6188,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3318,Z7268,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),Z4703,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u76 Z1439 76),Z5448,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6516 u24 24),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3531,Z7602,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4993 u14 14) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),(R Z5603 u38 38),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6767,Z2666,Z2666⟩,⟨Z3828,(R Z7760 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5127 u38 38) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,(R (R (R Z5819 u45 45) u48 48) u117 117),Z1837,Z1837⟩,⟨(R u121 Z2954 121),Z6919,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4498 u117 117),Z88,Z88⟩,⟨Z1128,(R Z5327 u90 90),Z1128,Z1128⟩,⟨Z2071,Z6260,Z2071,Z2071⟩,⟨Z3353,(R Z7357 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4921 u14 14) u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1497,(R (R Z5490 u48 48) u117 117),Z1497,Z1497⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z7650 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z649,(R (R (R Z5029 u14 14) u45 45) u48 48),Z649,Z649⟩,⟨(R u42 Z1726 42),(R (R Z5656 u38 38) u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2686,Z6820,Z2686,Z2686⟩,⟨Z3875,Z7798,Z3875,Z3875⟩⟩,⟨⟨Z887,(R (R Z5166 u45 45) u84 84),Z887,Z887⟩,⟨Z1858,(R Z5864 u117 117),Z1858,Z1858⟩,⟨(R u57 Z3021 57),Z7032,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4602 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 Z1274 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2151 42),(R Z6406 u24 24),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3415,(R Z7518 u24 24),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1563 63),(R Z5523 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2605,Z6646,Z2605,Z2605⟩,⟨Z3661,(R Z7708 u24 24),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z725 7),(R Z5068 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R (R Z5689 u48 48) u117 117),Z1773,Z1773⟩,⟨(R u126 Z2815 126),(R Z6844 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4063 u14 14),Z7835,(R Z4063 u14 14),(R Z4063 u14 14)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5204 u90 90) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1898,Z6004,Z1898,Z1898⟩,⟨Z3103,Z7143,Z3103,Z3103⟩,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4334 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,(R Z5211 u38 38),Z974,Z974⟩,⟨(R Z1920 u117 117),Z6022,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3117,Z7156,Z3117,Z3117⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4624 u45 45) u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1282 u90 90),(R (R Z5397 u48 48) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2202,Z6424,Z2202,Z2202⟩,⟨Z3428,(R Z7529 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z440,(R Z4953 u14 14),Z440,Z440⟩,⟨(R u63 Z1571 63),(R (R Z5534 u38 38) u45 45),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2612,Z6668,Z2612,Z2612⟩,⟨Z3689,(R Z7716 u24 24),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5076 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1792,(R Z5703 u117 117),Z1792,Z1792⟩,⟨(R u56 Z2826 56),Z6849,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4403,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),(R Z5254 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,(R Z6128 u24 24),Z1977,Z1977⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7245 u24 24),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z294,(R Z4668 u48 48),Z294,Z294⟩,⟨Z1384,(R Z5432 u38 38),Z1384,Z1384⟩,⟨Z2339,Z6492,Z2339,Z2339⟩,⟨Z3510,(R Z7588 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z576 76),(R Z4977 u14 14),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z5575,(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6741,Z2651,Z2651⟩,⟨Z3787,(R Z7744 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5104 u38 38) u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1826,(R (R Z5791 u45 45) u107 107),Z1826,Z1826⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z6868,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4456 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6208,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3324,Z7289,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4906 u14 14) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5457 u38 38) u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2488,(R Z6530 u24 24),Z2488,Z2488⟩,⟨Z3568,Z7622,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z596 76),(R Z5000 u14 14),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1689 65),(R (R Z5625 u45 45) u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2672 56),(R Z6795 u24 24),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3835,(R Z7765 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5134 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,(R Z5830 u45 45),Z1846,Z1846⟩,⟨(R u121 Z2959 121),(R (R Z6982 u24 24) u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4527 u38 38) u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5346 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),Z6284,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,(R Z7490 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4929 u14 14) u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1536 126),Z5501,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),Z6592,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R (R Z7691 u24 24) u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1750,(R (R Z5672 u45 45) u107 107),Z1750,Z1750⟩,⟨Z2706,(R Z6830 u24 24),Z2706,Z2706⟩,⟨Z3884,Z7812,Z3884,Z3884⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5176 u48 48) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,Z5976,Z1864,Z1864⟩,⟨(R u57 Z3033 57),(R Z7096 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4348,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z995 u24 24) u28 28),Z5223,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1951,Z6040,Z1951,Z1951⟩,⟨Z3121,Z7175,Z3121,Z3121⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4635 u45 45) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5404 u90 90) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2244 42),Z6440,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3446,Z7561,Z3446,Z3446⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4958 u14 14) u45 45),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1582,(R (R Z5551 u45 45) u107 107),Z1582,Z1582⟩,⟨Z2623,Z6684,Z2623,Z2623⟩,⟨Z3716,(R Z7728 u24 24),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5082 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1814,Z1814⟩,⟨(R u63 Z2836 63),Z6853,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4108 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4416,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5263 u38 38),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1987 7),Z6148,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7250 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4679 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1390,Z5437,Z1390,Z1390⟩,⟨(R Z2346 u110 110),(R Z6500 u24 24),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3519,(R Z7592 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4983 u14 14) u45 45),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1643,(R Z5591 u48 48),Z1643,Z1643⟩,⟨Z2658,(R Z6754 u28 28),Z2658,Z2658⟩,⟨Z3803,(R Z7750 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z811,(R Z5113 u84 84),Z811,Z811⟩,⟨Z1830,(R (R (R Z5798 u48 48) u107 107) u117 117),Z1830,Z1830⟩,⟨(R u57 Z2946 57),Z6878,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4478 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R Z5315 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z6224,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,Z7323,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1475,(R (R Z5473 u45 45) u107 107),Z1475,Z1475⟩,⟨(R u80 Z2499 80),(R Z6542 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3575,(R (R Z7633 u24 24) u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5007 u14 14) u38 38),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1698 65),(R Z5636 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),Z6806,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3859,Z7772,Z3859,Z3859⟩⟩,⟨⟨Z864,(R (R Z5142 u38 38) u84 84),Z864,Z864⟩,⟨Z1850,(R Z5841 u48 48),Z1850,Z1850⟩,⟨(R u121 Z2963 121),(R Z6990 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4232⟩⟩,⟨⟨⟨Z141,(R Z4546 u38 38),Z141,Z141⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5352 u38 38) u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6364 u28 28),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3382,Z7503,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R Z4935 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1547 u90 90),(R Z5512 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6614,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3642,(R (R Z7695 u24 24) u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5047 u14 14) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1759 u106 106),(R (R Z5676 u107 107) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6835 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R (R Z4050 u14 14) u84 84),Z7823,(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨Z917,(R Z5185 u84 84),Z917,Z917⟩,⟨Z1869,(R Z5988 u24 24),Z1869,Z1869⟩,⟨(R u121 Z3059 121),(R Z7121 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R Z5236 u38 38),Z1038,Z1038⟩,⟨Z1963,Z6068,Z1963,Z1963⟩,⟨(R u126 Z3195 126),(R Z7204 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4652 u48 48),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1363 u28 28),(R Z5420 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6452 u24 24),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3489,Z7569,Z3489,Z3489⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4962 u14 14) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5560 u45 45),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2637,Z6700,Z2637,Z2637⟩,⟨Z3757,(R Z7734 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5089 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1818,(R (R Z5733 u38 38) u48 48),Z1818,Z1818⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6858,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4434 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5280 u107 107),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6172,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3306 126),Z7258,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4695 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u76 Z1426 76),(R Z5445 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6510 u24 24),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3527,(R Z7596 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4987 u14 14) u117 117),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u80 Z1652 80),(R (R Z5599 u38 38) u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2663,Z6760,Z2663,Z2663⟩,⟨Z3823,(R Z7754 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z825 1),(R Z5121 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R (R Z5807 u107 107) u117 117),Z1834,Z1834⟩,⟨(R u121 Z2951 121),Z6882,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4490,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,(R Z5321 u90 90),Z1125,Z1125⟩,⟨Z2058,Z6248,Z2058,Z2058⟩,⟨Z3341,Z7330,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4916 u14 14) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1487,(R Z5483 u45 45),Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R Z6560 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z7639 u24 24),Z3594,Z3594⟩⟩,⟨⟨Z644,(R (R Z5024 u14 14) u107 107),Z644,Z644⟩,⟨(R u65 Z1704 65),Z5645,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2683 56),Z6811,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3864,Z7787,Z3864,Z3864⟩⟩,⟨⟨Z879,(R (R Z5159 u84 84) u107 107),Z879,Z879⟩,⟨Z1855,(R Z5853 u117 117),Z1855,Z1855⟩,⟨Z3018,(R Z6997 u28 28),Z3018,Z3018⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z4596 u48 48) u107 107),Z164,Z164⟩,⟨(R u57 Z1239 57),(R Z5361 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6392,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3388,(R Z7515 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1556,Z5516,Z1556,Z1556⟩,⟨Z2596,Z6636,Z2596,Z2596⟩,⟨Z3649,(R Z7703 u24 24),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),(R Z5060 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u106 106),(R (R Z5683 u45 45) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4056 u14 14),Z7829,(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩,⟨⟨Z941,(R Z5196 u90 90),Z941,Z941⟩,⟨(R Z1894 u38 38),Z5998,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7130 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4392 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,Z5245,Z1054,Z1054⟩,⟨(R Z1972 u110 110),Z6092,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3203 126),Z7218,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z290,(R (R Z4658 u48 48) u117 117),Z290,Z290⟩,⟨Z1372,Z5425,Z1372,Z1372⟩,⟨(R u76 Z2288 76),Z6472,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3501,(R Z7581 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4968 u14 14) u38 38),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,(R Z5567 u48 48),Z1606,Z1606⟩,⟨Z2645,Z6724,Z2645,Z2645⟩,⟨Z3780,(R Z7739 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5095 u48 48) u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1822,(R (R Z5743 u38 38) u117 117),Z1822,Z1822⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6864,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4448,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5294 u48 48) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6190 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3319,Z7277,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),Z4704,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5450 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6518 u24 24),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3534,Z7603,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4994 u14 14) u45 45),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5604 u38 38) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2667 56),Z6772,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3829,(R Z7761 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5129 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,(R (R Z5821 u45 45) u48 48),Z1838,Z1838⟩,⟨(R u121 Z2955 121),Z6926,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4500 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5333 u48 48) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,Z6264,Z2074,Z2074⟩,⟨Z3355,Z7367,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z366 71),(R Z4922 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1498,(R Z5492 u48 48),Z1498,Z1498⟩,⟨(R u121 Z2535 121),Z6576,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,Z7659,Z3614,Z3614⟩⟩,⟨⟨Z650,(R (R (R Z5032 u14 14) u45 45) u117 117),Z650,Z650⟩,⟨(R Z1735 u38 38),(R Z5657 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2690,Z6822,Z2690,Z2690⟩,⟨Z3880,Z7799,Z3880,Z3880⟩⟩,⟨⟨Z897,(R (R (R Z5168 u45 45) u84 84) u117 117),Z897,Z897⟩,⟨Z1859,Z5956,Z1859,Z1859⟩,⟨(R u57 Z3022 57),Z7048,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4603 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1276 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6408 u24 24),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3422,(R Z7520 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4946 u14 14) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1564,(R Z5524 u45 45),Z1564,Z1564⟩,⟨Z2607,Z6648,Z2607,Z2607⟩,⟨Z3663,(R Z7711 u24 24),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5069 u84 84) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1787,(R Z5691 u48 48),Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R Z6845 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4064 u14 14),Z7838,(R Z4064 u14 14),(R Z4064 u14 14)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5206 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1899,Z6008,Z1899,Z1899⟩,⟨Z3104,Z7147,Z3104,Z3104⟩,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4340 u45 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z980,(R Z5215 u48 48),Z980,Z980⟩,⟨(R Z1921 u117 117),Z6024,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3118,Z7163,Z3118,Z3118⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4630 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5399 u48 48) u90 90) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6428,Z2207,Z2207⟩,⟨Z3430,Z7537,Z3430,Z3430⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4954 u14 14),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u63 Z1572 63),(R (R Z5535 u38 38) u48 48),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2613,Z6672,Z2613,Z2613⟩,⟨Z3690,(R Z7717 u24 24),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1794,(R (R (R Z5717 u38 38) u45 45) u107 107),Z1794,Z1794⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6850,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4404,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5256,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1981 7),Z6136,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z3231 63),(R Z7246 u24 24),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z295,Z4674,Z295,Z295⟩,⟨Z1385,(R Z5434 u107 107),Z1385,Z1385⟩,⟨(R Z2342 u110 110),(R (R Z6494 u24 24) u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4979 u14 14),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1637,Z5579,Z1637,Z1637⟩,⟨Z2652,Z6743,Z2652,Z2652⟩,⟨Z3789,(R Z7746 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5107 u45 45) u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1827,(R (R (R Z5792 u45 45) u107 107) u117 117),Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),Z6871,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,(R (R Z4146 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R Z5308 u117 117),Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z6212,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,Z7292,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4907 u14 14) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5458 u38 38),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u80 Z2489 80),(R Z6532 u24 24),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3570,Z7623,Z3570,Z3570⟩⟩,⟨⟨Z599,(R (R (R Z5004 u14 14) u38 38) u45 45),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5632 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2673 56),(R Z6796 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3839,(R Z7767 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z854 65),(R Z5136 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1847,(R (R Z5833 u45 45) u117 117),Z1847,Z1847⟩,⟨(R u121 Z2960 121),(R Z6983 u24 24),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4204⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4528 u38 38) u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5347 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),Z6292,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3375,(R Z7491 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z387,(R (R Z4930 u14 14) u48 48),Z387,Z387⟩,⟨(R u126 Z1541 126),(R Z5504 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,Z6596,Z2560,Z2560⟩,⟨Z3620,(R (R Z7692 u24 24) u28 28),Z3620,Z3620⟩⟩,⟨⟨Z683,(R (R Z5040 u14 14) u48 48),Z683,Z683⟩,⟨Z1751,(R (R Z5673 u48 48) u107 107),Z1751,Z1751⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6831 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3886,Z7813,Z3886,Z3886⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5178 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1866,Z5980,Z1866,Z1866⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5228 u48 48),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1954,Z6052,Z1954,Z1954⟩,⟨Z3123,Z7179,Z3123,Z3123⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4636 u45 45) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R Z5406 u90 90),Z1341,Z1341⟩,⟨(R u42 Z2245 42),Z6444,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3447,Z7562,Z3447,Z3447⟩⟩,⟨⟨Z493,(R (R Z4959 u14 14) u48 48),Z493,Z493⟩,⟨Z1585,(R (R Z5552 u48 48) u107 107),Z1585,Z1585⟩,⟨Z2632,Z6688,Z2632,Z2632⟩,⟨Z3725,(R Z7729 u24 24),Z3725,Z3725⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5083 u84 84) u90 90),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1815 u107 107),(R (R (R Z5728 u38 38) u45 45) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2838,Z6854,Z2838,Z2838⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5266 u38 38),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6158,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7252 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4680 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1391,Z5438,Z1391,Z1391⟩,⟨Z2401,(R Z6502 u24 24),Z2401,Z2401⟩,⟨Z3521,(R Z7593 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4984 u14 14) u48 48),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u80 Z1646 80),Z5592,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2660,Z6756,Z2660,Z2660⟩,⟨Z3805,(R Z7751 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z814 1),(R Z5115 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R (R Z5800 u48 48) u107 107),Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6879,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4160 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4479 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R (R Z5316 u38 38) u90 90),Z1121,Z1121⟩,⟨Z2024,Z6232,Z2024,Z2024⟩,⟨Z3331,Z7325,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1476,(R (R Z5474 u48 48) u107 107),Z1476,Z1476⟩,⟨(R u80 Z2500 80),(R Z6548 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3589,(R Z7634 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z631,(R (R (R Z5008 u14 14) u38 38) u117 117),Z631,Z631⟩,⟨(R u65 Z1700 65),Z5638,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2679 56),(R Z6807 u24 24),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3860,Z7777,Z3860,Z3860⟩⟩,⟨⟨Z866,(R (R Z5143 u38 38) u84 84),Z866,Z866⟩,⟨Z1851,(R (R Z5843 u48 48) u117 117),Z1851,Z1851⟩,⟨(R u121 Z2964 121),(R Z6992 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4235⟩⟩,⟨⟨⟨Z160,(R Z4548 u38 38),Z160,Z160⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5354 u90 90) u107 107),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 Z2126 121),Z6368,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R (R Z7512 u24 24) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4937 u14 14) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1553,(R Z5513 u45 45),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),Z6620,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,(R (R Z7696 u24 24) u28 28),Z3644,Z3644⟩⟩,⟨⟨Z705,(R Z5049 u14 14),Z705,Z705⟩,⟨(R Z1760 u106 106),(R Z5678 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6837 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z4051 u14 14) u84 84),Z7824,(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨Z926,(R (R Z5188 u84 84) u117 117),Z926,Z926⟩,⟨Z1870,(R Z5990 u28 28),Z1870,Z1870⟩,⟨Z3071,(R Z7123 u24 24),Z3071,Z3071⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4371,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5240 u48 48),Z1044,Z1044⟩,⟨Z1966,Z6076,Z1966,Z1966⟩,⟨(R u126 Z3197 126),Z7213,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4654 u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1364 u28 28),(R Z5422 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z6456 u28 28),Z2285,Z2285⟩,⟨Z3495,Z7575,Z3495,Z3495⟩⟩,⟨⟨(R Z518 u12 12),(R Z4964 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5561 u45 45),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2638,Z6708,Z2638,Z2638⟩,⟨Z3775,(R Z7736 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u80 Z794 80),(R Z5090 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1819,(R (R (R Z5734 u38 38) u48 48) u117 117),Z1819,Z1819⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6859,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4440 u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5285 u45 45) u48 48),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6180,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7261,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4696 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1427,(R Z5446 u45 45),Z1427,Z1427⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6512 u24 24),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3528,Z7598,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4989 u14 14),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1654,(R (R Z5601 u38 38) u48 48),Z1654,Z1654⟩,⟨Z2664,Z6761,Z2664,Z2664⟩,⟨Z3826,(R Z7757 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u1 Z828 1),(R Z5122 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1835,(R Z5809 u107 107),Z1835,Z1835⟩,⟨(R u121 Z2952 121),(R Z6890 u24 24),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4494,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R Z5322 u90 90),Z1126,Z1126⟩,⟨Z2061,(R Z6252 u24 24),Z2061,Z2061⟩,⟨Z3351,(R (R Z7343 u24 24) u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1495,(R Z5488 u48 48),Z1495,Z1495⟩,⟨(R u57 Z2515 57),(R Z6564 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,(R Z7641 u24 24),Z3596,Z3596⟩⟩,⟨⟨Z646,(R (R (R Z5025 u14 14) u107 107) u117 117),Z646,Z646⟩,⟨Z1706,(R (R Z5654 u38 38) u107 107),Z1706,Z1706⟩,⟨(R u56 Z2684 56),Z6812,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3866,Z7791,Z3866,Z3866⟩⟩,⟨⟨Z882,(R (R Z5160 u84 84) u107 107),Z882,Z882⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6999 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4246⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4598 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u57 Z1242 57),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6400,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3390,(R Z7516 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1557 63),(R Z5517 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2598,Z6638,Z2598,Z2598⟩,⟨Z3651,(R Z7705 u24 24),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z722 7),(R Z5061 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u106 106),(R Z5685 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6842 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4059 u14 14) u90 90),Z7830,(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨Z943,(R (R Z5199 u90 90) u107 107),Z943,Z943⟩,⟨(R (R Z1895 u38 38) u45 45),Z6000,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7132 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4396 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u87 87),(R Z5247 u38 38),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1974 u110 110),Z6100,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3204 126),(R (R Z7238 u24 24) u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z291,(R (R Z4659 u48 48) u117 117),Z291,Z291⟩,⟨Z1375,Z5426,Z1375,Z1375⟩,⟨(R (R Z2289 u106 106) u107 107),Z6476,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3503,(R Z7584 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4971 u14 14) u45 45),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5568 u48 48) u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z6737 u24 24),Z2646,Z2646⟩,⟨Z3783,(R Z7740 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u80 Z798 80),(R Z5096 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1823,(R Z5745 u38 38),Z1823,Z1823⟩,⟨(R u56 Z2884 56),Z6865,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4450,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R Z5296 u48 48),Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R Z6192 u24 24),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3321,Z7283,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),(R Z4716 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨Z2485,(R Z6520 u24 24),Z2485,Z2485⟩,⟨Z3563,Z7604,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4996 u14 14),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u1 Z1669 1),(R (R Z5618 u48 48) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2668,Z6778,Z2668,Z2668⟩,⟨Z3830,(R Z7762 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5130 u45 45) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1839,(R (R Z5824 u45 45) u117 117),Z1839,Z1839⟩,⟨(R u121 Z2956 121),(R Z6948 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5340 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),Z6268,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3357,Z7381,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z367 71),(R Z4924 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1499,Z5494,Z1499,Z1499⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R (R Z7688 u24 24) u28 28),Z3615,Z3615⟩⟩,⟨⟨Z651,(R (R Z5034 u14 14) u45 45),Z651,Z651⟩,⟨Z1739,(R Z5658 u38 38),Z1739,Z1739⟩,⟨Z2694,Z6826,Z2694,Z2694⟩,⟨Z3881,Z7801,Z3881,Z3881⟩⟩,⟨⟨Z909,(R (R Z5172 u48 48) u84 84),Z909,Z909⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7066,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4608 u107 107) u117 117),Z194,Z194⟩,⟨(R u121 Z1277 121),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z6410 u28 28),Z2194,Z2194⟩,⟨Z3424,(R Z7523 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4948 u14 14) u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1565,(R Z5525 u48 48),Z1565,Z1565⟩,⟨Z2608,Z6652,Z2608,Z2608⟩,⟨Z3665,(R Z7713 u24 24),Z3665,Z3665⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5071 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1788,(R Z5694 u117 117),Z1788,Z1788⟩,⟨(R u126 Z2818 126),(R Z6846 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4068 u14 14),Z7843,(R Z4068 u14 14),(R Z4068 u14 14)⟩⟩,⟨⟨(R Z967 u84 84),Z5208,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z6012,Z1902,Z1902⟩,⟨Z3105,Z7148,Z3105,Z3105⟩,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4342 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,Z5216,Z986,Z986⟩,⟨(R Z1922 u117 117),Z6028,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3119,Z7165,Z3119,Z3119⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4631 u45 45),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5401 u48 48) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6432,Z2213,Z2213⟩,⟨Z3441,Z7550,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4955 u14 14) u38 38),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1574,(R Z5537 u38 38),Z1574,Z1574⟩,⟨Z2619,Z6676,Z2619,Z2619⟩,⟨Z3691,(R Z7723 u24 24),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R (R (R Z5718 u38 38) u48 48) u107 107),Z1797,Z1797⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6851,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4407 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5260 u38 38) u45 45),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7247 u24 24),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z296,Z4675,Z296,Z296⟩,⟨Z1388,(R Z5435 u45 45),Z1388,Z1388⟩,⟨(R Z2344 u110 110),(R (R Z6496 u24 24) u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3515,(R Z7590 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4980 u14 14) u38 38),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u80 Z1638 80),(R Z5587 u38 38),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2656,Z6744,Z2656,Z2656⟩,⟨Z3793,(R Z7747 u28 28),Z3793,Z3793⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5108 u48 48) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1828,(R (R Z5796 u48 48) u107 107),Z1828,Z1828⟩,⟨(R u57 Z2939 57),Z6874,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4148 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4464,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R Z5313 u90 90),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z6216,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,(R Z7309 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4908 u14 14) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5459 u38 38),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2497,(R Z6536 u28 28),Z2497,Z2497⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z5005 u14 14) u38 38) u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u65 Z1694 65),(R Z5633 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,Z6797,Z2675,Z2675⟩,⟨Z3854,(R Z7768 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,(R Z5838 u48 48),Z1848,Z1848⟩,⟨(R u121 Z2961 121),(R Z6985 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4535 u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5348 u90 90) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2082 u120 120),(R Z6358 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3376,Z7500,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z389 1),(R Z4931 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),Z5509,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2576,Z6600,Z2576,Z2576⟩,⟨Z3633,(R (R Z7693 u24 24) u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5043 u14 14) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1754,(R Z5674 u107 107),Z1754,Z1754⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6832 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3915,Z7821,Z3915,Z3915⟩⟩,⟨⟨(R Z915 u90 90),(R Z5181 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1867,Z5984,Z1867,Z1867⟩,⟨(R u121 Z3046 121),Z7102,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4286 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5231 u117 117),Z1023,Z1023⟩,⟨Z1957,(R Z6058 u24 24),Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7185,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z247,(R Z4644 u45 45),Z247,Z247⟩,⟨Z1355,(R Z5410 u90 90),Z1355,Z1355⟩,⟨Z2250,Z6448,Z2250,Z2250⟩,⟨Z3449,(R Z7567 u24 24),Z3449,Z3449⟩⟩,⟨⟨(R Z514 u12 12),(R Z4960 u14 14),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1591,(R Z5554 u107 107),Z1591,Z1591⟩,⟨Z2634,Z6690,Z2634,Z2634⟩,⟨Z3729,(R Z7732 u24 24),Z3729,Z3729⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5086 u84 84) u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1816 u107 107),(R (R Z5730 u38 38) u45 45),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2839 63),Z6855,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨Z35,(R Z4426 u38 38),Z35,Z35⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5278 u48 48) u107 107),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6164,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3302 126),(R Z7254 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4686,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1392,(R Z5439 u117 117),Z1392,Z1392⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6506 u24 24),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3522,(R Z7594 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z582 76),(R Z4985 u14 14),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u80 Z1649 80),(R Z5594 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2661,Z6758,Z2661,Z2661⟩,⟨Z3806,(R Z7752 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5116 u38 38) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,(R Z5802 u107 107),Z1832,Z1832⟩,⟨(R u121 Z2949 121),Z6880,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4480 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,(R (R Z5318 u90 90) u107 107),Z1123,Z1123⟩,⟨Z2030,Z6240,Z2030,Z2030⟩,⟨Z3333,Z7326,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,(R Z5476 u107 107),Z1484,Z1484⟩,⟨(R Z2501 u110 110),(R Z6550 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3591,(R Z7636 u24 24),Z3591,Z3591⟩⟩,⟨⟨Z632,(R (R Z5010 u14 14) u38 38),Z632,Z632⟩,⟨(R u65 Z1701 65),Z5641,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,(R Z6808 u28 28),Z2681,Z2681⟩,⟨Z3861,Z7778,Z3861,Z3861⟩⟩,⟨⟨Z875,(R (R (R Z5144 u38 38) u84 84) u117 117),Z875,Z875⟩,⟨Z1852,(R Z5845 u48 48),Z1852,Z1852⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6994 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4236⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4592 u45 45) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5355 u45 45) u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2128 121),Z6376,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z7513 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4939 u14 14) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1554,(R Z5514 u48 48),Z1554,Z1554⟩,⟨(R (R Z2586 u54 54) u58 58),Z6622,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,(R Z7698 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5052 u14 14) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,(R (R Z5680 u45 45) u48 48),Z1761,Z1761⟩,⟨Z2735,(R Z6839 u28 28),Z2735,Z2735⟩,⟨(R (R Z4052 u14 14) u84 84),Z7825,(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨Z938,(R Z5193 u90 90),Z938,Z938⟩,⟨Z1871,(R Z5992 u28 28),Z1871,Z1871⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7124 u24 24),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5241,Z1046,Z1046⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨(R u126 Z3199 126),(R Z7216 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z287,(R Z4655 u48 48),Z287,Z287⟩,⟨(R Z1365 u28 28),(R Z5423 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2286 76),Z6460,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3498,Z7576,Z3498,Z3498⟩⟩,⟨⟨Z519,(R Z4966 u14 14),Z519,Z519⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5562 u45 45) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2642,Z6712,Z2642,Z2642⟩,⟨Z3776,(R Z7737 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5091 u38 38) u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1820,(R (R Z5736 u38 38) u48 48),Z1820,Z1820⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6861,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4442 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R Z5292 u48 48),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6184,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,Z7262,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),Z4702,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u76 Z1430 76),(R Z5447 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2451 u127 127),(R Z6514 u24 24),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3530,Z7601,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4991 u14 14) u38 38),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,(R Z5602 u38 38),Z1659,Z1659⟩,⟨Z2665,Z6765,Z2665,Z2665⟩,⟨Z3827,(R Z7759 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z840 65),(R Z5125 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R (R Z5817 u45 45) u48 48),Z1836,Z1836⟩,⟨(R u121 Z2953 121),(R Z6891 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R (R Z5323 u90 90) u117 117),Z1127,Z1127⟩,⟨Z2067,(R Z6256 u28 28),Z2067,Z2067⟩,⟨Z3352,(R Z7355 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4919 u14 14) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1496,(R Z5489 u48 48),Z1496,Z1496⟩,⟨(R u57 Z2516 57),(R Z6568 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,(R Z7647 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z647,(R (R Z5027 u14 14) u107 107),Z647,Z647⟩,⟨Z1712,(R (R Z5655 u38 38) u45 45),Z1712,Z1712⟩,⟨(R u56 Z2685 56),Z6817,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3868,Z7792,Z3868,Z3868⟩⟩,⟨⟨Z885,(R (R (R Z5165 u45 45) u48 48) u84 84),Z885,Z885⟩,⟨Z1857,(R Z5858 u117 117),Z1857,Z1857⟩,⟨(R u57 Z3020 57),(R Z7000 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4248⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4600 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5371 u38 38) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6404,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3413,(R Z7517 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1560 63),(R Z5521 u38 38),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2602,Z6644,Z2602,Z2602⟩,⟨Z3654,(R Z7707 u24 24),Z3654,Z3654⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5066 u48 48) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5687 u48 48),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6843 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4060 u14 14) u90 90),Z7832,(R (R Z4060 u14 14) u90 90),(R (R Z4060 u14 14) u90 90)⟩⟩,⟨⟨Z958,(R (R Z5201 u48 48) u90 90),Z958,Z958⟩,⟨(R Z1897 u45 45),Z6002,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3102,Z7140,Z3102,Z3102⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4398,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5249 u107 107),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1975 u110 110),Z6120,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3206 126),(R Z7241 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z292,(R (R Z4660 u48 48) u117 117),Z292,Z292⟩,⟨Z1379,(R Z5427 u117 117),Z1379,Z1379⟩,⟨Z2334,Z6484,Z2334,Z2334⟩,⟨Z3505,(R Z7586 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4972 u14 14) u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5570 u48 48),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z6738 u28 28),Z2647,Z2647⟩,⟨Z3784,(R Z7741 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u80 Z799 80),(R Z5097 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1824,(R (R Z5748 u38 38) u117 117),Z1824,Z1824⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6866,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,Z5298,Z1110,Z1110⟩,⟨(R u71 Z2013 71),(R Z6196 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3322,Z7284,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4904 u14 14) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1458,(R (R Z5455 u38 38) u107 107),Z1458,Z1458⟩,⟨Z2486,(R Z6524 u24 24),Z2486,Z2486⟩,⟨Z3564,Z7612,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4997 u14 14),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u1 Z1672 1),(R Z5619 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,Z6793,Z2670,Z2670⟩,⟨Z3832,(R Z7763 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u65 Z849 65),(R Z5132 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1842,(R Z5826 u45 45),Z1842,Z1842⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4508,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5341 u38 38) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2078,Z6272,Z2078,Z2078⟩,⟨Z3359,Z7393,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4925 u14 14),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u126 Z1530 126),(R Z5495 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R (R Z7689 u24 24) u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5036 u14 14) u48 48),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1741,(R (R Z5659 u38 38) u117 117),Z1741,Z1741⟩,⟨Z2695,Z6828,Z2695,Z2695⟩,⟨Z3882,Z7808,Z3882,Z3882⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5173 u48 48) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1861,Z5964,Z1861,Z1861⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7084 u24 24),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5393 u45 45) u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z6412 u28 28),Z2196,Z2196⟩,⟨Z3425,(R Z7524 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4950 u14 14) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),Z5526,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2610,Z6656,Z2610,Z2610⟩,⟨Z3668,(R Z7714 u24 24),Z3668,Z3668⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5073 u84 84) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6847 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4071 u14 14),Z7844,(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5209,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1908,Z6016,Z1908,Z1908⟩,⟨Z3114,Z7153,Z3114,Z3114⟩,Z4322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29333 ok29333)
