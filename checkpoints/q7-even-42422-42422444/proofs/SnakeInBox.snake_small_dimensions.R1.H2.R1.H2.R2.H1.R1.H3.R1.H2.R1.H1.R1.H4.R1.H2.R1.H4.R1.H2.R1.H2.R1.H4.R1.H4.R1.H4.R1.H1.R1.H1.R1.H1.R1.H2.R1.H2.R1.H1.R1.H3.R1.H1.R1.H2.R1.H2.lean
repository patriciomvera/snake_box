import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35856 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424615) (lf 909828291207708714) (lf 155653)) (node (lf 1400875) (lf 8486421102795223040044) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 119860995244116) (lf 6376005711) (lf 6376005711)) (node (lf 892973) (lf 134705744511044) (lf 892973) (lf 892973))) (node (node (lf 6346382602072256233604) (lf 119856096297012) (lf 8781695128555888640080) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 1117004865827602484) (lf 3959873587) (lf 3959873587)) (node (lf 16577667271) (lf 134699301765128) (lf 16577667271) (lf 16577667271)) (node (lf 2007269) (lf 8560036922513145774088) (lf 2007269) (lf 2007269))) (node (node (lf 12416458901) (lf 126453166194790) (lf 12416458901) (lf 12416458901)) (node (lf 106115557105825) (lf 1035951066443415606) (lf 106115557105825) (lf 106115557105825)) (node (lf 1576312652513886286) (lf 1130534358689366042) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 8265096193911231774748) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745161) (lf 112163071557696) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029942616163) (lf 1130507971483648042) (lf 61029942616163) (lf 61029942616163)) (node (lf 3350935) (lf 855768596159643674) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3391859) (lf 1044931877553078320) (lf 872488965)) (node (lf 59926672416811) (lf 1026915280154820652) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 1008926170412744794) (lf 16040714439) (lf 16040714439)) (node (lf 1958094) (lf 1130531063375659082) (lf 1958094) (lf 1958094))) (node (node (lf 1187857) (lf 136348770959414) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 15033172020) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987481672) (lf 1130484879725854732) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 141303956185305) (lf 7305766411889671651336) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590831888008332066826) (lf 864776894657495068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 8486367067296275890234) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 1103500666699710496) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178773) (lf 8781343814799604269076) (lf 3178773) (lf 3178773))) (node (node (lf 87650737709102135901454371) (lf 8486529180390187106332) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1044953874766045320) (lf 1026926275271098432) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9076870068535266394310) (lf 1103490772168654896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 7969786161343779700768) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 3473789) (lf 1044943977549987910) (lf 73735)) (node (lf 130304007577741) (lf 7113982004) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 15033253984) (lf 123709085524113) (lf 123709085524113)) (node (lf 974947) (lf 1130534363923857512) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 12886040640) (lf 11879456905) (lf 11879456905)) (node (lf 12953559227) (lf 900825483422728246) (lf 12953559227) (lf 12953559227)) (node (lf 15101272265) (lf 1130525561656688652) (lf 15101272265) (lf 15101272265)) (node (lf 2105595) (lf 5903624713299868942348) (lf 2105595) (lf 2105595))) (node (node (lf 1279039888305586188) (lf 85769020948508) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1630279) (lf 112162668904506) (lf 1630279) (lf 1630279)) (node (lf 9445746396616225063072) (lf 1130512369127571492) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326241) (lf 7969786154746709934100) (lf 3326241) (lf 3326241))) (node (node (lf 55528894341157) (lf 1008900880973856812) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300482) (lf 119860189937736) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500738633) (lf 138001461477438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 828759099465662500) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1269899) (lf 85771235967004) (lf 7969903271426765963326) (lf 1269899)) (node (lf 4228243495) (lf 1035933474257109044) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 6493974564656153624584) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 14228217940) (lf 10537312389) (lf 10537312389)) (node (lf 12886466746) (lf 1026932871938015286) (lf 12886466746) (lf 12886466746)) (node (lf 9224371956933029609626) (lf 1103469879971020826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018049) (lf 6272586616372495335436) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228128799) (lf 8412580074508629049372) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 1008908578226700346) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162520101) (lf 134701315031078) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424565) (lf 7969714100451206758426) (lf 3424565) (lf 3424565))) (node (node (lf 15436406946) (lf 837764095804915756) (lf 15436406946) (lf 15436406946)) (node (lf 12249124497688531386380) (lf 8412724216084984234060) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 61030211084331) (lf 138001460527166) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211615) (lf 101166210383910) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 7969849217236121141290) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8265096202707324796972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 9150593983432754987092) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 1130514570432561222) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 425991) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 1117009263874179124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1827015) (lf 1130512367248523272) (lf 1827015) (lf 1827015)) (node (lf 8121147447) (lf 828759097586614280) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458889) (lf 136348770959466) (lf 12416458889) (lf 12416458889)) (node (lf 7121298999747529801888) (lf 125351439925302) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1576312102422429726) (lf 1130494776672829472) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 123705863938193) (lf 116558702215196) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107668906183) (lf 9150539929242110165056) (lf 128107668906183) (lf 128107668906183)) (node (lf 61029808365639) (lf 1130517867088445482) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506497) (lf 8781505947684724785178) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 8781695110963702595632) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 126455380754476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510223439) (lf 125358956118106) (lf 6510223439) (lf 6510223439)) (node (lf 7449944145) (lf 1130525566220091472) (lf 7449944145) (lf 7449944145))) (node (node (lf 5435957261) (lf 981886982677020730) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 15435874356) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777877) (lf 1130491476795719692) (lf 1777877) (lf 1777877)) (node (lf 9445854497302812360888) (lf 936823494653018120) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102265051635850) (lf 1026906483658752028) (lf 102265051635850) (lf 102265051635850)) (node (lf 15235375299) (lf 7822320309438543102010) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 1130534359092019232) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 7969714097152671875092) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 1035913683316555804) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 1116998268758081600) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870068535266164902) (lf 936845487771353136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293515) (lf 1044936279357980704) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4899086345) (lf 85771235328007) (lf 1044946176573243466) (lf 4899086345)) (node (lf 8707709976289488486564) (lf 900822184887795764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 126459138850916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007699) (lf 7969624018563054534664) (lf 1007699) (lf 1007699))) (node (node (lf 14027202705) (lf 13422362635) (lf 14027202705) (lf 14027202705)) (node (lf 12953559197) (lf 12885426230) (lf 12953559197) (lf 12953559197)) (node (lf 52232909905947) (lf 1130491477332590612) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105589) (lf 6493920523659648335884) (lf 2105589) (lf 2105589))) (node (node (lf 88521223348365) (lf 7379535384781250838556) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106405347334) (lf 8486457139288823463994) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7181492323) (lf 1130525563267301412) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 972878684514615316) (lf 3457321) (lf 3457321))) (node (node (lf 125355869642914) (lf 864785690750533676) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 125357748158536) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 860233) (lf 134703731900490) (lf 860233) (lf 860233)) (node (lf 3178841) (lf 8560081973902582349860) (lf 3178841) (lf 3178841)))) (node (node (node (lf 42334217805837) (lf 94567328546860) (lf 936857579513495620) (lf 42334217805837)) (node (lf 401453) (lf 954873077803057204) (lf 401453) (lf 401453)) (node (lf 12544308436063486623764) (lf 1130491476527284232) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403))) (node (node (lf 116558702747780) (lf 14630469643) (lf 116558702747780) (lf 116558702747780)) (node (lf 1581121) (lf 981901273039798326) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 1130496975293464602) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 7969687071156861091852) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 105563585773596) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745223) (lf 9150611983537613340730) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930162274341) (lf 1130514568285077542) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359031) (lf 7969741122048971030554) (lf 3359031) (lf 3359031))) (node (node (lf 2617548809) (lf 9150449846254446313516) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082829) (lf 1026932872340865100) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 1130522266477199422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 972878685722574886) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 972878686393663536) (lf 1138821)) (node (lf 837764100167843978) (lf 116559775957036) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 125358553464916) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 1130525565549002822) (lf 1957999) (lf 1957999))) (node (node (lf 385031) (lf 112155286749195) (lf 385031) (lf 385031)) (node (lf 34638307680295) (lf 1035947767908483124) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1103500665089097736) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 8560081958509419560968) (lf 2023655) (lf 2023655))) (node (node (lf 972878685320413320) (lf 16644137080) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9445602264933327044768) (lf 15435874358) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14967070927) (lf 134702523744288) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 1044912086343778316) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453062800) (lf 981870487788011548) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119311039013001) (lf 981890278997311552) (lf 119311039013001) (lf 119311039013001)) (node (lf 108203214755541699262988326) (lf 1130534359763107882) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 8560226083593100328986) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 972881985465417790) (lf 4630683653)) (node (lf 97318390292645) (lf 105557411676212) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223433) (lf 14630600794) (lf 6510223433) (lf 6510223433)) (node (lf 7315529777) (lf 1103503968992739416) (lf 7315529777) (lf 7315529777))) (node (node (lf 3288604689) (lf 1116994971498381370) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 864793387331960886) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 1103478675124649996) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 7674737322161552801800) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 864776894657511452) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 8486403096093294919738) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441489) (lf 1103478676735262756) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391773) (lf 6494001592850987663380) (lf 3391773) (lf 3391773))) (node (node (lf 12013887651) (lf 10469851164) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 918844282260521032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274597) (lf 972874284790382640) (lf 7047274597) (lf 7047274597)) (node (lf 3490125) (lf 999887084515262496) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13490069641) (lf 864776899690758172) (lf 1071971072872398928) (lf 13490069641)) (node (lf 8707709976289488437388) (lf 1026922976333217844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 15435907174) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 6124985639985762959368) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 112159515033676) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356244527) (lf 1008916274136809526) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696389844702937114) (lf 1103478675661520916) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007277) (lf 7305577262904345001996) (lf 2007277) (lf 2007277))) (node (node (lf 121506572181645) (lf 8264979100320919928860) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503794375) (lf 8265123232001670463546) (lf 15503794375) (lf 15503794375)) (node (lf 7181459491) (lf 1130496976098770982) (lf 7181459491) (lf 7181459491)) (node (lf 3244331) (lf 7674755343157132083220) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 1008900880973873196) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 136352864600136) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 134704671424600) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342681) (lf 1044936279626416164) (lf 3342681) (lf 3342681)))) (node (node (node (lf 81000834017453136398098442) (lf 94567328989228) (lf 999913472794427460) (lf 81000834017453136398098442)) (node (lf 106114751766673) (lf 1035937872303685684) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269854716114) (lf 1103473177297993736) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1728691) (lf 8781388844198808289288) (lf 1728691) (lf 1728691))) (node (node (lf 1777813) (lf 15033171979) (lf 1777813) (lf 1777813)) (node (lf 1441187619047604256) (lf 116555346772022) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305037) (lf 1130507970409906202) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 7969714092754625363980) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 8412616103305648078876) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 12483117114) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076771388835266596) (lf 1130522264866586662) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 7969759136447480545306) (lf 3359035) (lf 3359035))) (node (node (lf 7046750217) (lf 8265042159511796252716) (lf 7046750217) (lf 7046750217)) (node (lf 990906280989769868) (lf 126457528238156) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 109412288167125515646877738) (lf 134703462531140) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375461) (lf 8560145025396877279270) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 855780690787549232) (lf 1597579)) (node (lf 102266058326154) (lf 8412724198492798189612) (lf 102266058326154) (lf 102266058326154)) (node (lf 13893198023) (lf 14227947604) (lf 13893198023) (lf 13893198023)) (node (lf 13503516619794991923246) (lf 1130534361642156102) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 123154631229494) (lf 1187979) (lf 1187979)) (node (lf 1396180759832092722) (lf 1026943867054456884) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 66526963769417) (lf 1130531058946473992) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583256) (lf 936849886690279432) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50029725442067) (lf 774704904928591900) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033730115) (lf 7822284280641524072506) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1130512368859136032) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 828747003763834900) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 8486511165991677591580) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211819656) (lf 1008911876761583680) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407277777063) (lf 138001058758704) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 6494001599448057430048) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 118759604551748) (lf 11074084997)) (node (lf 130303739125901) (lf 119852807667764) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 9150612004428334268512) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657385143260282928) (lf 1130534362850115672) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10805715085) (lf 981890281211904064) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029082) (lf 1026922976333217846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 1130512367516958732) (lf 15101272277) (lf 15101272277)) (node (lf 2056411) (lf 8560226073697495678984) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 981870486713974812) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 8043699252721969889338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8302034753247350751392) (lf 138001058660388) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178785) (lf 7674611227969055965204) (lf 3178785) (lf 3178785))) (node (node (lf 29140078338083) (lf 900814488306352172) (lf 29140078338083) (lf 29140078338083)) (node (lf 113813212455107) (lf 954873079279550536) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047274569) (lf 1130531061630828592) (lf 7047274569) (lf 7047274569)) (node (lf 3260753) (lf 828753601907441700) (lf 3260753) (lf 3260753)))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 1044957171689521246) (lf 221195)) (node (lf 7449485359) (lf 954868679756480564) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 134701181263908) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 8559955857719852957704) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122309) (lf 1008922874092453972) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732417495893935505438) (lf 13422362678) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 1130525562193559572) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941693) (lf 8191020978444014092300) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615939724) (lf 102265050841116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 9150566947541339553850) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 134702523793446) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 8781587009179482718228) (lf 3457325) (lf 3457325))) (node (node (lf 6912663591) (lf 11543167020) (lf 6912663591) (lf 6912663591)) (node (lf 59928820162629) (lf 116561923440716) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 138003608961118) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473755) (lf 828759099599880230) (lf 3473755) (lf 3473755)))) (node (node (node (lf 112711552868493) (lf 9328574516) (lf 1071984262045827140) (lf 112711552868493)) (node (lf 12886352016) (lf 954875276826345524) (lf 12886352016) (lf 12886352016)) (node (lf 1098999269854716052) (lf 1130500272620437512) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 958565) (lf 7010510420318724866056) (lf 958565) (lf 958565))) (node (node (lf 1515657) (lf 125353654567012) (lf 1515657) (lf 1515657)) (node (lf 106115691323553) (lf 1026940568519524406) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832738461) (lf 1103496268250480666) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 828753600296828940) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516225564) (lf 8265060165114212745244) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57729259970569) (lf 109964048269376) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099005867797004452) (lf 1130531060959739942) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522875) (lf 936849887898239002) (lf 3522875) (lf 3522875))) (node (node (lf 7046832137) (lf 109962706092076) (lf 7046832137) (lf 7046832137)) (node (lf 1062970472298815628) (lf 8265123246295321624660) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7315742797) (lf 138002668585028) (lf 7315742797) (lf 7315742797)) (node (lf 3506533) (lf 8781695105466144456742) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 936849888971980842) (lf 548869)) (node (lf 58826892337187) (lf 918828889097732140) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449747535) (lf 8412724220483030745172) (lf 7449747535) (lf 7449747535)) (node (lf 7315693645) (lf 138004279394372) (lf 7315693645) (lf 7315693645))) (node (node (lf 7526974222789667537028) (lf 123154631229492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 13690830900) (lf 12550824099) (lf 12550824099)) (node (lf 1777863) (lf 137997836648456) (lf 1777863) (lf 1777863)) (node (lf 2007253) (lf 8781397851398063046664) (lf 2007253) (lf 2007253))) (node (node (lf 12416360585) (lf 1117019160754192486) (lf 12416360585) (lf 12416360585)) (node (lf 106115288670369) (lf 123152416636982) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393756454942) (lf 1103472079396962336) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227913) (lf 8560081960708442816524) (lf 3227913) (lf 3227913))) (node (node (lf 12953329821) (lf 8412670146501176623132) (lf 12953329821) (lf 12953329821)) (node (lf 119311039013063) (lf 8265096213702441074752) (lf 119311039013063) (lf 119311039013063)) (node (lf 61029942616135) (lf 138000118349866) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 7453340374375221149722) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 8781587024572645507120) (lf 1409359877)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 9150593986731289870426) (lf 16040845519) (lf 16040845519)) (node (lf 16040902862) (lf 1130534361910591562) (lf 16040902862) (lf 16040902862))) (node (node (lf 1140957193) (lf 442375) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 1035953265466703924) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1103466580496564236) (lf 15101272277) (lf 15101272277)) (node (lf 141303956185273) (lf 7969849198544423469064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897477251082) (lf 900805692213329948) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 864793390150582330) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 1103503965234642976) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195157) (lf 828750302298767380) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 1026906484061798428) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 125357211287616) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 1130512369932877872) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 8560081971703559094304) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3506557) (lf 1071965575314260038) (lf 319495)) (node (lf 103915460010125) (lf 136347495350324) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 136354475212896) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974931) (lf 5460866824533992112136) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 1008916274136809479) (lf 14026940553) (lf 14026940553)) (node (lf 12685107373) (lf 918839882200645686) (lf 12685107373) (lf 12685107373)) (node (lf 16711950553) (lf 1103512759985618956) (lf 16711950553) (lf 16711950553)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429))) (node (node (lf 88521223397525) (lf 1116978477548355612) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027628456416746422278) (lf 8043735281518988918842) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859683) (lf 1130514568150859812) (lf 1859683) (lf 1859683)) (node (lf 3424547) (lf 8560081965106489327636) (lf 3424547) (lf 3424547))) (node (node (lf 125905692565667) (lf 94565113954348) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 9150593976835685220424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032805) (lf 16443179076) (lf 8121032805) (lf 8121032805)) (node (lf 3473749) (lf 7453277329477995986980) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1400971) (lf 1116978478823964700) (lf 7969930293024530235454) (lf 1400971)) (node (lf 7449468967) (lf 1116998268757737524) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 1103463281693196296) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 7969714090555602108424) (lf 2023635) (lf 2023635))) (node (node (lf 14295474325) (lf 1008926172627337306) (lf 14295474325) (lf 14295474325)) (node (lf 12886466746) (lf 112157300195382) (lf 12886466746) (lf 12886466746)) (node (lf 9224362949183415074970) (lf 1130491477735243802) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248821441) (lf 828747003226963980) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375612447) (lf 8486367050803601473564) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 9150593969139103825978) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930430971973) (lf 137999849914406) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473717) (lf 8781370839695903424538) (lf 3473717) (lf 3473717))) (node (node (lf 1884327) (lf 102266124582956) (lf 1884327) (lf 1884327)) (node (lf 12249124496039062568972) (lf 1008918473831350348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 59930565173291) (lf 1130512370872401982) (lf 59930565173291) (lf 59930565173291)) (node (lf 3277151) (lf 891813892429758502) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 101166881472560) (lf 548883)) (node (lf 90068884532267570048622602) (lf 8412670155297269645356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 123159530176596) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 1103496271203270726) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 425995) (lf 253969) (lf 253969)) (node (lf 1387172460461703188) (lf 14227767348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023647) (lf 1130514566271811592) (lf 2023647) (lf 2023647)) (node (lf 7986798647) (lf 7010555456314998652936) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942537) (lf 868363) (lf 14563942537) (lf 14563942537)) (node (lf 9445602264933595545776) (lf 1117018059967332406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321435) (lf 1130496975696117792) (lf 15101321435) (lf 15101321435)) (node (lf 3195149) (lf 936849886958714892) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454621) (lf 8265123215508996046876) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125705) (lf 116561118134336) (lf 119310502125705) (lf 119310502125705)) (node (lf 65428391780423) (lf 1130522265135022122) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522881) (lf 7674755346455666966554) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 891817192172601406) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 1116987273641803820) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750395977) (lf 1035947768177016922) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449944113) (lf 1103509466014089296) (lf 7449944113) (lf 7449944113))) (node (node (lf 2214731785) (lf 1008908577555300359) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909018) (lf 136347495776308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272265) (lf 1130493675819008012) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812229816) (lf 972852292208853000) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119857237680266) (lf 1035913683047710748) (lf 119857237680266) (lf 119857237680266)) (node (lf 1017928978064261315) (lf 8043681238323460374586) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 141302345490593) (lf 1103473179177041956) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244315) (lf 8191075026037589147668) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 9150620974244193681436) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 12885770304) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 1130517867491098672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 7969849211738563002400) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205138888510980100) (lf 774704907143184412) (lf 972891881070067792) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 954865381221548084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 1117018059967381604) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007667) (lf 8559919828922833928200) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 13422911560) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 918844280247222326) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 828743704692031500) (lf 2105581) (lf 2105581))) (node (node (lf 103914654638221) (lf 7527109337371195686940) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736546106338197510) (lf 954865382698156090) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913024067) (lf 1103509463061299236) (lf 6913024067) (lf 6913024067)) (node (lf 3522857) (lf 1044936278552674324) (lf 3522857) (lf 3522857))) (node (node (lf 1026915284114751620) (lf 900814488306368556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 126457259802696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032777) (lf 138002266783818) (lf 8121032777) (lf 8121032777)) (node (lf 3211609) (lf 8781442902787499622436) (lf 3211609) (lf 3211609)))) (node (node (node (lf 80999653353768227677749252) (lf 94567328563244) (lf 972886377069330500) (lf 80999653353768227677749252)) (node (lf 4362477613) (lf 981894675969933364) (lf 4362477613) (lf 4362477613)) (node (lf 12544308434414017740820) (lf 1103472077786349576) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056371) (lf 828752500516749320) (lf 2056371) (lf 2056371))) (node (node (lf 1319061) (lf 14630871130) (lf 1319061) (lf 1319061)) (node (lf 35738356162593) (lf 1008922871206674486) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 1130500273828397082) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 8781343810401557757964) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 7822320292945868685340) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 125356808634426) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304280644) (lf 1103496269055787046) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 7010528444612839030810) (lf 3408183) (lf 3408183))) (node (node (lf 7046750245) (lf 105564659515436) (lf 7046750245) (lf 7046750245)) (node (lf 121510062301325) (lf 9150611993433217990732) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133265261609034) (lf 1130525565012131902) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440993) (lf 999900283486847014) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 999900284157935664) (lf 1335429)) (node (lf 94569476931722) (lf 8265123224305089069100) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448519) (lf 1035944469642133588) (lf 14027448519) (lf 14027448519)) (node (lf 7449960551) (lf 1103509465343000646) (lf 7449960551) (lf 7449960551))) (node (node (lf 385055) (lf 112159514787894) (lf 385055) (lf 385055)) (node (lf 65425170161703) (lf 119853881704500) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 1130522262853320712) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 8781442887394336833544) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 774704901438930972) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 868406) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123160269373646) (lf 138001058627616) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326221) (lf 8560262104693537964044) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 119859653066816) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608643271) (lf 101166881873968) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 8781587012478017601562) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 1044939579503476798) (lf 4630814725)) (node (lf 97318390292621) (lf 109955995058228) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 136354072559706) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7047094321) (lf 1130525566756962392) (lf 7047094321) (lf 7047094321))) (node (node (lf 5436088337) (lf 12482723851) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 900822184887795766) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777865) (lf 1130500272888872972) (lf 1777865) (lf 1777865)) (node (lf 1007723) (lf 7969885227341442498568) (lf 1007723) (lf 1007723))) (node (node (lf 18143888236565) (lf 900805692213346332) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 900822187169611834) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709622460577) (lf 792723702625468452) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440925) (lf 828753600833699860) (lf 3440925) (lf 3440925))) (node (node (lf 15235113123) (lf 136349911810076) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 9150503904843137646664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274569) (lf 1130525564072607792) (lf 7047274569) (lf 7047274569)) (node (lf 3178833) (lf 1044923081460056096) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960827576452) (lf 954848892238331932) (lf 999917876880851032) (lf 109960827576452)) (node (lf 3288719403) (lf 12482723892) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 136354877866086) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 6493920521460625080328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004465157) (lf 1117004867103031372) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738356244511) (lf 1035937872303685686) (lf 35738356244511) (lf 35738356244511)) (node (lf 12765696388194831515674) (lf 134702523645972) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2007261) (lf 7453151215494289850380) (lf 2007261) (lf 2007261))) (node (node (lf 6936696433977169445004) (lf 8412553052910864777244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503777987) (lf 8412697184591615311930) (lf 15503777987) (lf 15503777987)) (node (lf 15504023779) (lf 1103478676869480486) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 7969930269934786052116) (lf 3309867) (lf 3309867))) (node (node (lf 6912532515) (lf 1026915279751790636) (lf 6912532515) (lf 6912532515)) (node (lf 59928551710789) (lf 8265096220299510841420) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899593) (lf 118759604838488) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359067) (lf 1044925280483311652) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000834017453136196747268) (lf 1116987274916986924) (lf 1044949469739221060) (lf 81000834017453136196747268)) (node (lf 105564995944592) (lf 109958276907060) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002018649834406036) (lf 1130494775062216712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056518695862450) (lf 6272640657369000624136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1319049) (lf 15033524320) (lf 1319049) (lf 1319049)) (node (lf 175926222913568) (lf 1117009263874179126) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101304989) (lf 137999044608026) (lf 15101304989) (lf 15101304989)) (node (lf 3416479) (lf 7674584201973245181964) (lf 3416479) (lf 3416479))) (node (node (lf 53330676293649) (lf 8486403079600620503068) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120437257) (lf 136351925076026) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304034852) (lf 1130525563401519142) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391803) (lf 7674638252865355120666) (lf 3391803) (lf 3391803))) (node (node (lf 3288637449) (lf 8486403088396713525292) (lf 3288637449) (lf 3288637449)) (node (lf 1062963875027697804) (lf 1117004865827848268) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941613) (lf 138001997414468) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 936839987327434790) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 7305766433879904206896) (lf 1597603)) (node (lf 1417261) (lf 1008900881645305900) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 136353669906516) (lf 14966972619) (lf 14966972619)) (node (lf 16040902862) (lf 1130517869235929162) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 126453166161974) (lf 1695889) (lf 1695889)) (node (lf 1396180759362289702) (lf 1035951066443415604) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1549291054346960968) (lf 1103512759717183496) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1693419988130267224) (lf 972878683709308936) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644342851) (lf 8043645209526441345082) (lf 6644342851) (lf 6644342851)) (node (lf 53332689952801) (lf 1130514567882424352) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 7010456383720266088468) (lf 3260687) (lf 3260687))) (node (node (lf 3422871587) (lf 1008892085552283676) (lf 3422871587) (lf 3422871587)) (node (lf 1044949476249747592) (lf 9150593972437638709312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 135805324288199) (lf 1130507971886301232) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 828753601639006240) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 127555697705028) (lf 10000375941)) (node (lf 103915728511141) (lf 123151745204276) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556937) (lf 125359358771296) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657384043480219696) (lf 1103509466953613406) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11879456909) (lf 1008911878976176192) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150619963546) (lf 102261695397942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762026697) (lf 1130514566540247052) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056379) (lf 8560262102494514708488) (lf 2056379) (lf 2056379))) (node (node (lf 1279039888305635348) (lf 1008892084880850972) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681079912863791333380) (lf 8265060181606887161914) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191840) (lf 1103486373316771876) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211553) (lf 7969759133148945661972) (lf 3211553) (lf 3211553))) (node (node (lf 3557138469) (lf 918828887084269612) (lf 3557138469) (lf 3557138469)) (node (lf 120410416455883) (lf 9150539933640156676168) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032805) (lf 1103512762401538096) (lf 8121032805) (lf 8121032805)) (node (lf 3342673) (lf 8560036937906308562980) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 1008892087766876188) (lf 1071984267011932264) (lf 352267)) (node (lf 3154468903) (lf 981890277923356724) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 138001460928574) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 7305604282303086018568) (lf 2007251) (lf 2007251))) (node (node (lf 10182836931262867980292) (lf 116557561544788) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11732417495893667069982) (lf 954875276826345526) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410684874907) (lf 1103509461987557396) (lf 120410684874907) (lf 120410684874907)) (node (lf 1810621) (lf 8559955859918876213260) (lf 1810621) (lf 1810621))) (node (node (lf 8117414155484147122316) (lf 7379562406379015110684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 119859250413626) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 101166210834470) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 828750302701420570) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120685952352403462) (lf 7084387488397454164012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 8486484170782192386124) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355080093896) (lf 134705745166440) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490139) (lf 7010555472807673069606) (lf 3490139) (lf 3490139)))) (node (node (node (lf 95118293049477) (lf 105557411659787) (lf 7969930297422576746566) (lf 95118293049477)) (node (lf 1466419) (lf 1008918473160097844) (lf 1466419) (lf 1466419)) (node (lf 14564352199) (lf 134702523547656) (lf 14564352199) (lf 14564352199)) (node (lf 958549) (lf 7305658325498614562824) (lf 958549) (lf 958549))) (node (node (lf 1777801) (lf 1117018061242564708) (lf 1777801) (lf 1777801)) (node (lf 141300197744817) (lf 119853881704502) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 1130517866014703642) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 8560036924712169029644) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 8486421093999130017820) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333810761) (lf 8265060184905422045248) (lf 57730333810761) (lf 57730333810761)) (node (lf 1099008066820260004) (lf 1130534359494672422) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162431) (lf 972878684917268506) (lf 3162431) (lf 3162431))) (node (node (lf 1333122667527847972) (lf 7822338316140471222316) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1695823) (lf 8412697198885266473044) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 134704670638148) (lf 7315742765) (lf 7315742765)) (node (lf 3539301) (lf 7010555475006696325162) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155655) (lf 3539303) (lf 972878685991010346) (lf 155655)) (node (lf 58827831877675) (lf 9150503889449974857772) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 8486511196778003169364) (lf 5302214727) (lf 5302214727)) (node (lf 7315693613) (lf 134706147213380) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 9329000500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12483715234) (lf 1008922871206674484) (lf 12483715234) (lf 12483715234)) (node (lf 1827027) (lf 891787500862357512) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 7305676339897124077576) (lf 2023543) (lf 2023543))) (node (node (lf 14563844233) (lf 15435874315) (lf 14563844233) (lf 14563844233)) (node (lf 141300197695665) (lf 1117015860944044086) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 1130493677161185312) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260681) (lf 855785093665898508) (lf 3260681) (lf 3260681))) (node (node (lf 15100813469) (lf 8486457122796149047324) (lf 15100813469) (lf 15100813469)) (node (lf 128107132035271) (lf 8412670166292385923136) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029942616103) (lf 1130512369530224682) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 7969849208440028119066) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 8560262124484747264048) (lf 2483101701)) (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 123159932829786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040902862) (lf 972891876976427088) (lf 16040902862) (lf 16040902862))) (node (node (lf 2214731789) (lf 442379) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 1117018059967332404) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 1130488178260787212) (lf 14564368585) (lf 14564368585)) (node (lf 136904835801273) (lf 8560145008904202862600) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897410068490) (lf 981870486713958428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 9150449853951027707962) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401054597152) (lf 1130525562998865952) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227925) (lf 7010483405318030360596) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 9150611967044938924060) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 1035933474525855808) (lf 50033081294923) (lf 50033081294923)) (node (lf 8781695141208057757862) (lf 1130514568956166192) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195211) (lf 855785095008075808) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 3539325) (lf 936859785516154954) (lf 581639)) (node (lf 130303739076749) (lf 442420) (lf 130303739076749) (lf 130303739076749)) (node (lf 8265082710607389065360) (lf 1035953265735155812) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 6124949611188743929864) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 1008916274136809483) (lf 11879587985) (lf 11879587985)) (node (lf 12685107357) (lf 1008911876090232886) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 1130534357749841932) (lf 16711885001) (lf 16711885001)) (node (lf 2056413) (lf 6124985642184786214924) (lf 2056413) (lf 2056413))) (node (node (lf 88521223397517) (lf 10469425180) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217785703672605851654) (lf 8265096210403906191418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 1130517866685792292) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 855785094202769428) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565637) (lf 1116987273641361452) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 123158724870216) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121032777) (lf 134703463465030) (lf 8121032777) (lf 8121032777)) (node (lf 3490133) (lf 7674638258362913259556) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1663115) (lf 10469212171) (lf 8191327250706466537534) (lf 1663115)) (node (lf 7449600047) (lf 12885426228) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1130484879457419272) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 8560009900915381501960) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 119856096428122) (lf 14295408773) (lf 14295408773)) (node (lf 1573055) (lf 1117004865827602486) (lf 1573055) (lf 1573055)) (node (lf 9224371956382669815962) (lf 1130493676758532122) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303889002688) (lf 7010456379322219577356) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228112411) (lf 864776897476165660) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 123157785346106) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930430971941) (lf 1103490771497566246) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506485) (lf 7969732114849716273178) (lf 3506485) (lf 3506485))) (node (node (lf 15436406946) (lf 8412580083304722071596) (lf 15436406946) (lf 15436406946)) (node (lf 12249124497688531337228) (lf 9150593979034708475980) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 59930564976683) (lf 1130514569895690302) (lf 59930564976683) (lf 59930564976683)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 891813893100847152) (lf 548899)) (node (lf 90068884532267569981440010) (lf 954857686116761644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1026937270387376212) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 1130517868967493702) (lf 15906480301) (lf 15906480301))) (node (node (lf 385041) (lf 105562444922934) (lf 385041) (lf 385041)) (node (lf 11363716796102272647188) (lf 1008926169741606964) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023623) (lf 1103496267042521096) (lf 2023623) (lf 2023623)) (node (lf 16712130791) (lf 7453277314084833198088) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 1138794) (lf 14564139169) (lf 14564139169)) (node (lf 9445602264933595545760) (lf 15301640246) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025195727) (lf 1103478676466827296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 972878683977744396) (lf 3244301) (lf 3244301))) (node (node (lf 12953329809) (lf 8412697168098940895260) (lf 12953329809) (lf 12953329809)) (node (lf 128106595147913) (lf 8265123235300205346880) (lf 128106595147913) (lf 128106595147913)) (node (lf 61029808136231) (lf 1130525563669954602) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 7969903251635556663322) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 909831590682116158) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 11543593004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448841) (lf 126458467762266) (lf 5436448841) (lf 5436448841)) (node (lf 7449747505) (lf 1103512764549021776) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288473609) (lf 102261695397895) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 868404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711950553) (lf 1130494775330652172) (lf 16711950553) (lf 16711950553)) (node (lf 9187586568371679461560) (lf 999873890375729160) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 981886983818403978) (lf 1116978477548339228) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 46734412128323) (lf 8265042167208377647162) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961617) (lf 1130494776941264932) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277083) (lf 7674584206371291693076) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 126454307012636) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 136352327729216) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 972874284387729456) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 936836688792551456) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9731907717) (lf 85771235524636) (lf 999913478834339920) (lf 9731907717)) (node (lf 8707709976289488486540) (lf 981886979388424244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 15301689444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811091) (lf 5682263782215928414216) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1008918476045942860) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 954873077803057206) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002698) (lf 1103473178103300116) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105565) (lf 7010429357724455305228) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 7822257242551085383708) (lf 121506840682637) (lf 121506840682637)) (node (lf 13490512067) (lf 9150539925943575281722) (lf 13490512067) (lf 13490512067)) (node (lf 6913024035) (lf 1103512761596231716) (lf 6913024035) (lf 6913024035)) (node (lf 3162411) (lf 936830091722784788) (lf 3162411) (lf 3162411))) (node (node (lf 125355399856260) (lf 918828887084285996) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1117002666804592712) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 134704134553680) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227993) (lf 936849888569327652) (lf 3227993) (lf 3227993)))) (node (node (node (lf 81000833945388945089052676) (lf 837764092583575559) (lf 936859778536783940) (lf 81000833945388945089052676)) (node (lf 4362477585) (lf 1008916274136809524) (lf 4362477585) (lf 4362477585)) (node (lf 12544308436063486509076) (lf 1130493675550572552) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859795) (lf 7453223270889304653832) (lf 1859795) (lf 1859795))) (node (node (lf 1220745) (lf 123154631311456) (lf 1220745) (lf 1220745)) (node (lf 175926223028272) (lf 1026937269984591926) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853149) (lf 134702523695130) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 828750301761896460) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749213) (lf 8043681221830785957916) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729259986953) (lf 1035930175990972474) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304280612) (lf 1130517866820010022) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 7453250302382673575962) (lf 3424567) (lf 3424567))) (node (node (lf 3288653833) (lf 7527172396562072010796) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323533) (lf 125358016593996) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261609002) (lf 1130531062570352702) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490145) (lf 1044936279760633894) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1044936280431722544) (lf 1597573)) (node (lf 102266125508746) (lf 981879283881033772) (lf 102266125508746) (lf 102266125508746)) (node (lf 14966989007) (lf 126458065109076) (lf 14966989007) (lf 14966989007)) (node (lf 7449960495) (lf 1130531063107223622) (lf 7449960495) (lf 7449960495))) (node (node (lf 647199) (lf 116557561364534) (lf 647199) (lf 647199)) (node (lf 1396149973036711974) (lf 1117012562409111604) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 66526963769429) (lf 1130525561388253192) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 891813890416492552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 32437673631771) (lf 7084324429206577840156) (lf 32437673631771) (lf 32437673631771)) (node (lf 1597507) (lf 16643981366) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1130507970812559392) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 8781695091172493295628) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 119857237147676) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906121) (lf 8412724209487914467392) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805726957799) (lf 134702523875376) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342661) (lf 8781623041275036631066) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 111063023042628) (lf 9463472261)) (node (lf 95119232770189) (lf 112155286749236) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 8486529217773582450784) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657385143260479568) (lf 1103509466550960216) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5436219409) (lf 12483387450) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 981886979388424246) (lf 102816351084699) (lf 102816351084699)) (node (lf 2040025) (lf 134702523580428) (lf 2040025) (lf 2040025)) (node (lf 1007707) (lf 8781541966586139164680) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 918820090991263772) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 9150485882748046737466) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 1130500274499485732) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490077) (lf 7674593213570546450452) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 94561624293420) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 112163608428616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 860263) (lf 1103509463866605616) (lf 860263) (lf 860263)) (node (lf 3211601) (lf 8560262115688654241824) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 981870490002604060) (lf 1044953873154637912) (lf 1138699)) (node (lf 3288719399) (lf 900825483422728244) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 16643981418) (lf 1745107) (lf 1745107)) (node (lf 2023669) (lf 7674512142180183867400) (lf 2023669) (lf 2023669))) (node (node (lf 46731190509573) (lf 13690830859) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576148527) (lf 109958276907062) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 936830094608564244) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007229) (lf 7674512144379207122956) (lf 2007229) (lf 2007229))) (node (node (lf 8117288054694580748428) (lf 837755299711893532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 8486484160886587736122) (lf 15503843527) (lf 15503843527)) (node (lf 15369789635) (lf 792724802137096230) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 8191291198819703324692) (lf 3326251) (lf 3326251))) (node (node (lf 3691372583) (lf 94565113970732) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 954875278302806092) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093924) (lf 138003206307928) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391835) (lf 8781695104366632828964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 95118293082253) (lf 11543085067) (lf 999917870841004100) (lf 95118293082253)) (node (lf 12886352044) (lf 1117002666804314164) (lf 12886352044) (lf 12886352044)) (node (lf 1098997070630109332) (lf 1130496974085505032) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 6494001586253917896712) (lf 2007157) (lf 2007157))) (node (node (lf 1515681) (lf 125351439925255) (lf 1515681) (lf 1515681)) (node (lf 106115691421873) (lf 14227767350) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832804045) (lf 1130512368456482842) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808796176) (lf 9150485866255372320796) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745221) (lf 7527172407557188288576) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008067021611234) (lf 1103509463195516966) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3440955) (lf 7969786158045244817434) (lf 3440955) (lf 3440955))) (node (node (lf 7046832165) (lf 900814490588217388) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898132620) (lf 13691076684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893035) (lf 134704133701700) (lf 893035) (lf 893035)) (node (lf 3424613) (lf 7969930279830390702118) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 106663500660868) (lf 3539313) (lf 7969849220534656024624) (lf 106663500660868)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 8412724223781565628506) (lf 16040714443) (lf 16040714443)) (node (lf 1958118) (lf 1130522267282505802) (lf 1958118) (lf 1958118))) (node (node (lf 1695883) (lf 7113981963) (lf 1695883) (lf 1695883)) (node (lf 1396180759832092710) (lf 123152416636980) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1549304248486494280) (lf 1130534357481406472) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 141303956300009) (lf 1044936277747367944) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 50031738740763) (lf 85765531271196) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 8265006138411358617658) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 1103496268653133856) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293455) (lf 7453178241490100633620) (lf 3293455) (lf 3293455))) (node (node (lf 6644097059) (lf 9150593952646429409308) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874296258696) (lf 123158187999296) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108608413863) (lf 134701986119728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 8560036935707285307424) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 936857586492899398) (lf 11074117765)) (node (lf 97318390243469) (lf 125351036895284) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 1035951066711900256) (lf 114912724066449) (lf 114912724066449)) (node (lf 958563) (lf 1130534363252768862) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 1116998270033264704) (lf 14026940557) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 1116994970222805046) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 1130517865075179532) (lf 14564368585) (lf 14564368585)) (node (lf 1007725) (lf 8781695088973470040072) (lf 1007725) (lf 1007725))) (node (node (lf 1279039888305635340) (lf 1026906483658768412) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926681115941660810297348) (lf 8486421110491804434490) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005126304) (lf 134701180813348) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244321) (lf 828759098391920660) (lf 3244321) (lf 3244321))) (node (node (lf 6778363941) (lf 954857684640104492) (lf 6778363941) (lf 6778363941)) (node (lf 120410282221763) (lf 116561655005256) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047258185) (lf 1130534360165761072) (lf 7047258185) (lf 7047258185)) (node (lf 3375445) (lf 8781397866791225835556) (lf 3375445) (lf 3375445)))) (node (node (node (lf 614411) (lf 1026906486276390940) (lf 972881979022803006) (lf 614411)) (node (lf 4228243499) (lf 1008911876090232884) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 138002266234954) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 7969687068957837836296) (lf 2007219) (lf 2007219))) (node (node (lf 10182981046450943836164) (lf 1117009265149542484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732412989545260630046) (lf 981896874993221686) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029675210) (lf 1130531059751780372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445858999802391134396) (lf 8781316788803793485836) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 8117414157133615890572) (lf 8043645193033766928412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964805) (lf 8412724206189379584058) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 138001058676774) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7010483408616565243930) (lf 3375413) (lf 3375413))) (node (node (lf 1368226) (lf 7527109346167288709164) (lf 1368226) (lf 1368226)) (node (lf 59928551661581) (lf 981896876067078220) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355080077512) (lf 134706147819630) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539291) (lf 8560081975002093977638) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112710479093893) (lf 112159514787892) (lf 8781695125257353756746) (lf 112710479093893)) (node (lf 3691421747) (lf 1026932871938015284) (lf 3691421747) (lf 3691421747)) (node (lf 14967054535) (lf 138001058430984) (lf 14967054535) (lf 14967054535)) (node (lf 958517) (lf 7453232278088559411208) (lf 958517) (lf 958517))) (node (node (lf 1777849) (lf 15301640199) (lf 1777849) (lf 1777849)) (node (lf 141300197744801) (lf 14630469686) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690034767) (lf 1130525562596212762) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 7969759128750899150860) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225552) (lf 918820093004709916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852041) (lf 8486421113790339317824) (lf 48933703852041) (lf 48933703852041)) (node (lf 1099008067021611172) (lf 1130500274902138922) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3277119) (lf 1044936278955327514) (lf 3277119) (lf 3277119))) (node (node (lf 1333122667527847944) (lf 8265060173910305767468) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5436465227) (lf 8486484175180238897236) (lf 5436465227) (lf 5436465227)) (node (lf 893029) (lf 138003205521476) (lf 893029) (lf 893029)) (node (lf 3359079) (lf 8560081977201117233194) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548875) (lf 3359083) (lf 1044936280029069354) (lf 548875)) (node (lf 90067113590792198824411146) (lf 112161729380396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1008922871877861460) (lf 6375989323) (lf 6375989323)) (node (lf 7315497005) (lf 138004682096708) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980976582794) (lf 136348770959412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 29140480991253) (lf 1026937269984591924) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728711) (lf 1103490769484300296) (lf 1728711) (lf 1728711)) (node (lf 8121147495) (lf 7969759126551875895304) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139157) (lf 15436177510) (lf 14564139157) (lf 14564139157)) (node (lf 141300197630113) (lf 15033172022) (lf 141300197630113) (lf 141300197630113)) (node (lf 1576312652513787934) (lf 1103473178908606496) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3326217) (lf 101164465553420) (lf 3326217) (lf 3326217))) (node (node (lf 106113677893777) (lf 9150539909450900865052) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614601) (lf 954868681233039424) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273252903) (lf 1130514568553513002) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 8191210137324945391642) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 8781623053369664536624) (lf 4630585349)) (node (lf 11068262641749675245580) (lf 1035922479409578028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 1026940568922259546) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 1103503968455868496) (lf 7449976913) (lf 7449976913))) (node (node (lf 3288473613) (lf 1138742) (lf 3288473613) (lf 3288473613)) (node (lf 32439015923739) (lf 15301640244) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 1103469879031496716) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 891787497708224520) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073885339) (lf 1008892084880834588) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 105565599039546) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 1103509462792863776) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162395) (lf 7674566191972782178324) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 125354795368476) (lf 12013838499) (lf 12013838499)) (node (lf 58829174317131) (lf 126456722931776) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076843046387410583718) (lf 1103496269726875696) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244363) (lf 972878685319921696) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 3383707) (lf 972888582535184458) (lf 1122313)) (node (lf 6936768500368374268044) (lf 864793387331960884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 9150621013826612281444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007715) (lf 6493884492663606050824) (lf 1007715) (lf 1007715))) (node (node (lf 14027071633) (lf 1117002668079775816) (lf 14027071633) (lf 14027071633)) (node (lf 12953559213) (lf 1026926274868150326) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 1130488178797658132) (lf 1794139) (lf 1794139)) (node (lf 2056381) (lf 6272559594774731063308) (lf 2056381) (lf 2056381))) (node (node (lf 86322065875085) (lf 7084387479601361141788) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736542807803314182) (lf 8412670162993851039802) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7181475939) (lf 1103500666968145956) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 936849887495585812) (lf 3408169) (lf 3408169))) (node (node (lf 94569074278532) (lf 11543150636) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 9150611991234194735176) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991337) (lf 138001998348358) (lf 991337) (lf 991337)) (node (lf 3539285) (lf 7969786163542802956324) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1155085) (lf 10470121500) (lf 8560262132181328658494) (lf 1155085)) (node (lf 1450033) (lf 918844280247222324) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 1130488177992351752) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 6125057697579801018376) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670533) (lf 1117012563684425818) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564858) (lf 13690830902) (lf 1564858) (lf 1564858)) (node (lf 15101305051) (lf 1130494776270176282) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7453178237092054122508) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 9150449837458353291292) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 1026922976736215098) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139018789) (lf 1130512369261789222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 828753601236353050) (lf 3522869) (lf 3522869))) (node (node (lf 3288653861) (lf 864785693569187884) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323595) (lf 123158993305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076801067) (lf 1130517868430622782) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342687) (lf 936849888703545382) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 936849889374634032) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 9150539918246993887276) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 9150611997831264501844) (lf 7449862223) (lf 7449862223)) (node (lf 130307430383788) (lf 1130522267014070342) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 647185) (lf 112155286749191) (lf 647185) (lf 647185)) (node (lf 1387172460461588500) (lf 1026940568519524404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1108007568621060294) (lf 1130517864806744072) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2040055) (lf 7969786148149640167432) (lf 2040055) (lf 2040055))) (node (node (lf 14564139145) (lf 16643981323) (lf 14564139145) (lf 14564139145)) (node (lf 9445602264933595480224) (lf 126450951569462) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321423) (lf 1130500274231050272) (lf 15101321423) (lf 15101321423)) (node (lf 3260685) (lf 1044936278015803404) (lf 3260685) (lf 3260685))) (node (node (lf 15101075617) (lf 8486484144393913319452) (lf 15101075617) (lf 15101075617)) (node (lf 128107668971721) (lf 8412697187890150195264) (lf 128107668971721) (lf 128107668971721)) (node (lf 108203214782563847118798886) (lf 1130531061228175402) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 7969930273233320935450) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 936853188446388286) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 136350985551916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510223437) (lf 1117012562409242714) (lf 6510223437) (lf 6510223437)) (node (lf 7315726385) (lf 1130534362313244752) (lf 7315726385) (lf 7315726385))) (node (node (lf 5435957257) (lf 102263910383674) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 16643981364) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843417) (lf 1130496974353940492) (lf 1843417) (lf 1843417)) (node (lf 9445854496202495295672) (lf 1044909887320522760) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119859250946186) (lf 10469408796) (lf 119859250946186) (lf 119859250946186)) (node (lf 46734412161093) (lf 8412616119798322495546) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 1130496975964553252) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 7969732111551181389844) (lf 3375389) (lf 3375389))) (node (node (lf 15235080355) (lf 1116978477548781596) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 8486421118188385828936) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047274597) (lf 1103500667773452336) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 972865486348386336) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490004101) (lf 85771235541020) (lf 1044949475108126800) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 1008908577555300404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 136354743648356) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 5903624711100845686792) (lf 811059) (lf 811059))) (node (node (lf 46731190509587) (lf 112157300195339) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356244535) (lf 981894675969933366) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844703002650) (lf 1130496974890811412) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105533) (lf 666609715228344332) (lf 2105533) (lf 2105533))) (node (node (lf 103914386137229) (lf 8043618171436002656284) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893181639) (lf 116560715481146) (lf 13893181639) (lf 13893181639)) (node (lf 7181459523) (lf 1130534359360454692) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 7674737328758622568468) (lf 3195179) (lf 3195179))) (node (node (lf 125355869642884) (lf 954857684640120876) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 13422641224) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608659657) (lf 138002669437008) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277145) (lf 972878685588357156) (lf 3277145) (lf 3277145)))) (node (node (node (lf 81000834017446539126980612) (lf 94565113888779) (lf 972891874627551300) (lf 81000834017446539126980612)) (node (lf 532529) (lf 1026930672914726964) (lf 532529) (lf 532529)) (node (lf 121510599237781) (lf 747672312786239496) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859763) (lf 8560027915313891016712) (lf 1859763) (lf 1859763))) (node (node (lf 1515669) (lf 15033171975) (lf 1515669) (lf 1515669)) (node (lf 175926223028256) (lf 1035944469373550646) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305045) (lf 138001058578458) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 7010483400919983849484) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777233) (lf 8265042150715703230492) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852101) (lf 126456320278586) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678058756990325784612) (lf 1103500667102363686) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522871) (lf 7674611231267590848538) (lf 3522871) (lf 3522871))) (node (node (lf 7046832167) (lf 7822320301741961707564) (lf 7046832167) (lf 7046832167)) (node (lf 1062970472298815690) (lf 1035940071595622476) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 109412288176133265261412394) (lf 1130534361105285182) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1071957878195994672) (lf 1335435)) (node (lf 837764100167843978) (lf 119858310889516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040730831) (lf 1117009263874359380) (lf 16040730831) (lf 16040730831)) (node (lf 7449927727) (lf 1103512763877933126) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723245044590002182) (lf 119856096297014) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 14630469684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1103509461182251016) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583272) (lf 909828288926007304) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50029859676187) (lf 7822194192156302082076) (lf 50029859676187) (lf 50029859676187)) (node (lf 4765294659) (lf 7379562422871689527354) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1103490771094913056) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 5903651739295679725588) (lf 3211535) (lf 3211535))) (node (node (lf 6644080675) (lf 8412724189696705167388) (lf 6644080675) (lf 6644080675)) (node (lf 1044953874766045382) (lf 8486511185782886891584) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407277777095) (lf 101166881923120) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 6493992592248802672672) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 114361557975108) (lf 10000343173)) (node (lf 103915460059277) (lf 116553870131252) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 1026943867457142880) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657385143260479536) (lf 1103512765085892696) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 9731940489) (lf 954868683447631936) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029098) (lf 1008908577555300406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930389) (lf 1130507969470382092) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007675) (lf 7969930263337716285448) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 954848888547098652) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128261) (lf 109963645616186) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397716005191888) (lf 134702523777060) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 8560036929110215540756) (lf 3522845) (lf 3522845))) (node (node (lf 3557072931) (lf 864785690750517292) (lf 3557072931) (lf 3557072931)) (node (lf 99740291233317385788735498) (lf 8265096218100487585864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032807) (lf 1044931878828441648) (lf 8121032807) (lf 8121032807)) (node (lf 3244369) (lf 6494001601647080685604) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 1008892084880637959) (lf 1071975470918910040) (lf 106507)) (node (lf 4228259887) (lf 918839882200645684) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 137999045009434) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 7969660047360073564168) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 13691347020) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576148511) (lf 1117002666804314166) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066907) (lf 1130517865612050452) (lf 122610245066907) (lf 122610245066907)) (node (lf 1941725) (lf 7969660049559096819724) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615939732) (lf 9150422815860589019164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177416278210) (lf 981886980462428218) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15369789603) (lf 1130500274633703462) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 8560226080294565445652) (lf 3440941) (lf 3440941))) (node (node (lf 6912598055) (lf 1116987273641377836) (lf 6912598055) (lf 6912598055)) (node (lf 59928551710733) (lf 9150539935839179931724) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542600) (lf 134705074077790) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440987) (lf 828755801064947750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 112710479126669) (lf 11543863340) (lf 1044953867785797700) (lf 112710479126669)) (node (lf 11879678096) (lf 13422362676) (lf 11879678096) (lf 11879678096)) (node (lf 1098999269653364884) (lf 1103478674856214536) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991349) (lf 828753600028393480) (lf 991349) (lf 991349))) (node (node (lf 1777825) (lf 125351439925259) (lf 1777825) (lf 1777825)) (node (lf 106115691389105) (lf 1008926169741606966) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 1130514567479771162) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 6494001588452941152268) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884652048) (lf 109961632350236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 8265042170506912530496) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041039229092) (lf 1044926381270302758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 855785094605422618) (lf 3506491) (lf 3506491))) (node (node (lf 7046733833) (lf 9150485875051465343020) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097464460) (lf 136353133035596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315742821) (lf 114357464334404) (lf 7315742821) (lf 7315742821)) (node (lf 3457381) (lf 8560226090190170095654) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 8560145030894435418160) (lf 1089541)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 8486511200076538052698) (lf 14966972615) (lf 14966972615)) (node (lf 16040902862) (lf 1130525565817438282) (lf 16040902862) (lf 16040902862))) (node (node (lf 13825605770) (lf 9329000502) (lf 13825605770) (lf 13825605770)) (node (lf 16711688377) (lf 1117015860944044084) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248956297288) (lf 1103463281961631756) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 136905775456441) (lf 1071957875511640072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85231410240267290920763402) (lf 837755296490618908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 8412580091001303466042) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457315920) (lf 1130517866417356832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 7969687075554907602964) (lf 3326223) (lf 3326223))) (node (node (lf 6644129827) (lf 123155772080156) (lf 6644129827) (lf 6644129827)) (node (lf 8560262142083443769480) (lf 8486529200181396406336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407143297191) (lf 138000521003056) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 828759099197227040) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 972886383511928902) (lf 11074183301)) (node (lf 103915728511117) (lf 126450682740788) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556881) (lf 126458870415456) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007735) (lf 1103512766159634536) (lf 1007735) (lf 1007735))) (node (node (lf 10805715081) (lf 12885426187) (lf 10805715081) (lf 10805715081)) (node (lf 9224227823600260169882) (lf 12482723894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930377) (lf 1103500665357533196) (lf 136904298930377) (lf 136904298930377)) (node (lf 208915397509228) (lf 5682263784414951669772) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1279038238836817932) (lf 1035913683047727132) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115943860034904068) (lf 918836585679126586) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9445746397715736690848) (lf 1103490771363348516) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277089) (lf 7674638249566820237332) (lf 3277089) (lf 3277089))) (node (node (lf 6778429477) (lf 981879282806980652) (lf 6778429477) (lf 6778429477)) (node (lf 120410416439491) (lf 8265123239698251857992) (lf 120410416439491) (lf 120410416439491)) (node (lf 860261) (lf 134702926594110) (lf 860261) (lf 860261)) (node (lf 3391829) (lf 8560054952304818077732) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155211) (lf 85769020735499) (lf 7969885257028256448574) (lf 1155211)) (node (lf 7449468971) (lf 1026926274868150324) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 134705744666728) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 6125039683181291503624) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645553156100) (lf 14227767307) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12886466746) (lf 1008918473160097846) (lf 12886466746) (lf 12886466746)) (node (lf 9224371956933029675162) (lf 1130534358286712852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 6125012663782550487052) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846491) (lf 8265006121918684200988) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 8486511182484352008250) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930430972003) (lf 1130507971215212582) (lf 59930430972003) (lf 59930430972003)) (node (lf 3391797) (lf 7453205266386399789082) (lf 3391797) (lf 3391797))) (node (node (lf 15436406946) (lf 8043618180232095678508) (lf 15436406946) (lf 15436406946)) (node (lf 12249124497688531386436) (lf 119860458373196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030211084363) (lf 138004682702958) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162463) (lf 855785095410728998) (lf 3162463) (lf 3162463)))) (node (node (node (lf 112711552966797) (lf 116557561364532) (lf 8560262142076933308496) (lf 112711552966797)) (node (lf 3959857203) (lf 112157300195380) (lf 3959857203) (lf 3959857203)) (node (lf 1827033) (lf 1130507969201946632) (lf 1827033) (lf 1827033)) (node (lf 2040053) (lf 7969741112153366380552) (lf 2040053) (lf 2040053))) (node (node (lf 10805747849) (lf 15301640203) (lf 10805747849) (lf 10805747849)) (node (lf 106115557171377) (lf 1026943867054456886) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690034719) (lf 1130531060154433562) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178761) (lf 8560054939110678544396) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516209168) (lf 112160655638556) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729796874249) (lf 918839884214009920) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 138001058709546) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 1071957876719599642) (lf 3309887) (lf 3309887))) (node (node (lf 1333122667527831560) (lf 8412634126500250615852) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5436465223) (lf 981901274113589332) (lf 5436465223) (lf 5436465223)) (node (lf 893005) (lf 138003608223812) (lf 893005) (lf 893005)) (node (lf 3408231) (lf 855785095679164458) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p35856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae435d812d0de647948e991d519de1b1432b8669030626c40868aad08e647ae06b8c18a3d3197c33480f7091d479e407871aa3cb1bcc16691d323aa478e36386c123bf03bc075830c8df31be43e2444d889a1482379c6f3217d1f5625484728de71bcc5894783907a1f52379c2810d621e0c62a86770d121bcc55647838f062eac35d829f05ce37023c1c6b123be0a043c151e18d121a5c14b81ef05d9477e3588a4104fe1e0e15587718ee2211c3c191dd84de0bb288bd1170ee104b60c1812c905720b441551db8e3a025a8ecd12119e11efe41e87bea3af19f413f828aa3a70ba48e990bea3ab1aec59191d396260b3c5d551d18afe186a8e7c27f051147366f284091bdd472e03086bb042944c605c9130a393105c31047238e4620dc38051c799d217a467b51c588a2427a859d0b318cd470e2118620a383105c04f51bf816e460a664ccc9237e32840998ca4a37f04e409a8cc69993332467181371951468633e827f234146f6685815f224233a28d8c09722961d3a3a6c8350e99465e8d89197195d46ee206840908060fec8cd871f1976386c1c391b9806a448a8dbc6b91b0e43946c241db833216340ed51b5815a029c63051b383ce07b463651b1844a087c69751af8c5a347a8d6c73d0e07209438151ab8d72322c8728c88a35318b46b651a78d7210242068d6921ca359a8d2c10918e5468e05a8096a3430a2488482aaa33f211c3b8519d8b0a163470a519b8d72019487283c719720fa470651998cfa0a2488d8696a32f087465551959ad21634704470b906e1c2a8c9c6b919ce33dc2c690e519e9427e32986bf213e207a8c8ce0d091238a289cc56d0ca644e43f8518f8c2630c28c6c03d0101462e41b874ea313062c189518782be04d404b806d230b1c5441a8708a307017c01a8080a3031aec5b7517f8d8e1b14079917d81da055a8bdc6c70d8a00d401b815aa26f104489b471f8812103470446f18f42025c378871ea2f31c6404b51778c5a36228bac8250f3545ce02180451acd45c62c6916ea26f017c35c9136a2df0c741a5516d8d7210242068da521ca368a8b5d0e51c2145a667a90e519ed430e01c90c2a2cf18b46e7516580ca458e208809ea2c318b4647515f8c5a33ea8aec05900b633a2898c05f029244c28adc1bf138d44d604b91350dfd1cb6407872ca2b31aec0d58218a27f1aec89f5157828a450a8aac8370e5145460319150a2a709448a8c1a5043142de1e686b921ca0fa470c8e071c5e01141ff831706b6453471e841b0a26145485b514f906a1e5a8a6c3ff008a059c04b87190ddb1bb43cd8342a29720dc38b42f98d760be417151498e7205da8a3c0b102ea025c8a2d1350e71450e35d86b9228301840965133a26604d402f8cc4a27f0bdc171513d8e7644ee41b8722a273211c40f513787d20f1a867c065219d20260848c9c839f20f440441c98392004c0e75135906a1c52899c131026604d466f8cc5226300ec040512f8d72102c203912d9c324394711512b8d760b9a894c1a303b9206631b86f78dee2062893c6c30cce195c01c857aa24b005400d81c6a24702dc029483990721afa890c6bb0d721fae030812e8edf126421885c50fd51bf634184f508e11bee37d876e8de70aac3b887730dfa1bcc3ae88270ed60a2434b81eb052d44268848770835f1a0c25386aa835b06b40d78672a1df0b2427c90ee8df31be4418511f80ee0fe288ec11b0275446e414875f907a1d7a37ac82b0dea1e1c176510f8d7e148c887883aa23306a400e51178dfa1e0c177511585de0a64889c7830ed3211c3b4511183b23fd2887c83d0fd144360b882eea2171a0c22a84a909ee038c23947618ec20bbc37a8786a213211c3ae51078516434635f90d10ec11a6633b86989047208c32947c1905a1f023e9c7d3108e1cba882c7db0fde1dda881c7bd2203211c3e950ff8fa6211c41350fd8316150287dc6f50eda0a6287cc6bb05720aec1418212a1ef1ccc87ac82d0ec143ce27c807703120562878c1b3042543be0c3807702b143b616486dc8fd71a5428f844d905620b43f544438886026c22650eb834e069487150e9a1c6439e03181a5042514d61908534a1cb019420c832107951abe36f86ae857b1aec16182bca1c71aec15e50e18136144a86fc68f0d591dee41a877aa1bb0b1c36e50db8d220d5a2cdc3570b26166c33950d9813a007286bc5fd21ab19e42b990d38d7e1fd4868c82d107d06a60d381a90ce5433e20d83caa19b1a3c35350cb8846027a864c4f107e9431e34686ac8fbf20d43ef50c589e20fe2592c9e905862c92861c39300a5430620a844aa17f1aec5b850bd8182014a85dc0c521730c0c13c50b7868642d62198797106a1eca29ac06508320f0a297c5350a5e1b72859cc8b09963252856c413215942c629484150a2542be209838706ad42b61c3844aa1571afc176883b107a1e12854c4f905961b72853c4f90db9429635a83ab0bf2428e26690a18d7e1f4c84fc8471071427633b86970ada426e41487f3907a1fca84cc229212f1afc3ac881b10814256334865b0c1a13c436e50938d6a0eac26950918872110404f508f8cee172c24c869aa11b19dc3448698a117116400e50898c0209ac31d50878d6e0a0416782a883cb06ac0f250858bfe0f7a841c26b0c0208a234ac6770d292f96216843117c9) (ReplayFast.packedGroup 6 0x32aa94ece21225e01640b382cd2482010404b8719104a1e6c38a88350e12197c35c842521ca199c2d580650d76499c6a8858d16de046c9558d8925061044010925f00d948d603280590d721aec6c882150432086c00d81a50792353c1e690b7004a01bc66245e7899635a435d82a516e2179c2f08c5d0992059c358871b101e1df491a82dc884b109426586bb257a4b0c9478d870d760a9445a809f01924a72961ce210996388c95e8d8704be44bc0b380590082026c9618097015602b468d8da504f20c0c6e552c39c42132c95e8d870d764a3c38d880f0efa388c12f8167054a0b6417492bf1b4a0bac68d92c181ea372a95fc09b04f14aee71186670cbe1aec95d52bd89964a3295dc5ab232a2dba212c4cb1c421aec212928d1b0e4a3c70d8e230d760a9445a809f256e031495cc62d1b494ade70d86c50d821aec29e925d1a354a3e1738de4a51b1aec94744258996386c0578e211c4644bc0b3805900821aec04d842506824a346c3825f012e1c6c407877d256e0b9c93452b78996388c12f8e1b02ce0a9416c82e90c5a09e46d2528d813a132c35d928c9c434a7c71052b58e061d42710d1c91c421882958c3fd00820c7495852b380824ac61b383449c43388470f8e29254a38842108e1106ce0c7404e83fd015e016402081652542363412e92af812e1c64412879b068a4a8e2bf861ca5431aec9505299815a028c6594d6380821e6c1a283611ac607b46cf4e218c423884265841d253138868e48e20a53b36946c382cd0d8e1b0436186bb018e02f468d830f1976093494bc21f2489453636386c30d76018c10a8219013e069494e4e21a52e453412e929f0996059c02c80411c3602bc20080970e3220943cd92a30c4a15fc9568e09244a165c6b481f11c414ab620092ab80824aa61b38348a54701642658e1b015e059c0208401012e1c64412879b0e2e20dc3a78729013a026c2108e0906ce488410392a3023e4a9e0058342a44301040c9800d03320d149108d68a54704c436286c304364a8c1f78086a5471b1436186bb07ea32ec0348b40a29b132c948929b229a46da94bd29725464a968958deaa5471aec1528d8d00c64a868ac82191ae606940f48d48a52f4a5c2659299253f10743105299a256379294bc4cb0d760a9494b926700c6456410c81a525364a6294ec0bd04a14a6e35d80630432006c35c841d07954a669458d68a52f0a948a6529580ca027a949c0b9013d45368e484cb0d8a1ae436186bb2522019420e83c70796006c18a83f900ce4a4c8a682192505453602c80af06ce4532949c6bb04ae027c10c80bb1af94a4635d8d87251f018c946d159043235a40d2928b83d2350a944c53308954a1e66091371c514a1666291371c5d491e6f58de7196e132c92352839b1a32bc6c484cb226e361a940d2311bc949fe1528124a4fb386468c871f080604d48cd527b8006012a93cd13f1afd49de38d880f0fc61c5c41b87a51b0a46dc6858d8d07620f3428285150a3614646c48d8b0706111293ac6b90d76478e1528b5a999f1ae46858ccf1b1a14140b891e3172549ce15292718d764942937ce3d099644b2935d2011b0a4894935526da4da097412f8de3244a37ba936d2011b0236149129222a4d746dc2048d90a4cb488c932512d8d7244b2934c6b91bc637ac87284cb1bc9499e8db84cb1b1949966c0825f1bdd498e1e592571bc1498628d8504a4bf0f341e34ccf9a1604cc667525d8a362d9292dc12d238e34021dbc5e9076d496635c84cb1329488e12e9222a4af1c64412879b062a006c020836124420d1292ac7030f6d494e09a8948a4a317a45b843af84ba0a94005800d024a0ebc106524f8de20d22926c2a5164d1f5618a87d50685492e8728e1e8e3f1c7c70c84051c45492638a8096a48f44dc6f2524585d60a944ed5243a44e095c6c051698d72101c2059168a483490413182651abd49066bd82611bdd45ae8b58e1ea47f0bac5c9523d89962e4a91dc4cb0a1148e635c8d87099630b291bc0591ac632b4013813500d948d61498291213d48ce2f48b56a46317a461852198d7210242069218a45f35fc8fe8d38a45b17a46c04821907a2084329521b8d721aec90d82cf16b548ae35c8b92a45336448fe8d4ea44f09741298d9aa44b167c312522384ca3642910c57f03bd487e1748278a43b1664312512f881e44ba90dc6b915f9486668d90e51a31485e407877ca28b025c8a2817ca3a7101c04b5151a3a62c8a8a5c00f012e452c374471d8e3a081c3a9c7e50ea534d635d8d3522a235f290ad2151a0147f60d291fca42b0a946c84793904a1e4a909c1a5049948463c087a0a41f017c35d8233042948368c28096a41700f411a9209834a071a903c717012d48160118041015604cc025872301b5480e6be82a51b3548060319158a3ff331c17951fd8d76018c1188216a3f70104051806b009647e6381870ca3ef0a9410351f580b6081a8f3d1e7012d47ce124824f017609e23b9c83d0ee547c63c087128e231d4c3f28710a3df031413c518d80be02ec11e918ca3db060c0ab51e5831e1502663c82b0f0d1f561b08cf2825b1b1c096816b0d8a479489081571362331c32b8669155a035c3ea8c18a3ab1a5c3a4c6bf105220f441d46f38ec6206c3a4412d825a4484671412da3ca04b48908cc6825b1bcc48691d323aa)) (q (ReplayFast.packedGroup 6 0x361c93392c7a402010418e92c70753010435c851306860dac1b383a8a58f10546c492a586ce0d0a8a6d22904ca0594153928302324a948a652ad891238228a6c2a7229a4aa62448d66a29b018c36386c50d721b0436186bb042a08640d2825125aa107c289809f229a11f405c8540a54b09940b282d91ad207b46d242d980b20b642128d569a5b35c42938d6c884b018c35d8219034a07cc69642d9863a010404b8719104a1e6c212411980c601640208097054e1aec8fe920f042a086410d819302324a1c16c8e08a50f1b1435c86c1083e144c04f847d019232ae062854085b31c5c41b86e90e2a20d438480590082350465c802505b1046602c8041012e1c5c41b86e90e2a20d43848cab004a07a46b48cad063a0462655c717106e1ba438a88350e1201640208d4319560c740108119823201aa941c26500b2059402080970e3220943cd8d871aa2497c933c4891b09497e0209170a4530a9c8e18e2324524976244871ea45336440319159059a49040b280590082025c38c88250f3648a491ac4891c3148a635c831d24520dac1b38e391c5e10542938512a45301041a1521f9b22018c8ac8d7b03d248a2710ce211c120ff48e48e0c9c4310141ff8dffa392386a2c4c25704c2355a1d4cd890a4e362a153ce21054e0ea42c492a50efb37fc02c8165054a1df26ffc0a3015e4a1a3bece3d04be1ae48728e11081a019402080970e2a20d4384877d1b6618b4714913708221324660477d8d7243946ff8e3d1c22103412f8041012e1c64412879b246a1c6c407877d25a638a490f9247a53a4aca90fc0650d720c541e5809b243d48d671e8e11081a01046b9858d0691162615383a90b1236326ffc6b921ca38441b08dfe8b13019495043a99c420a9c71e8e1f075202ac05680a31a4a36cc66082f91bd6483c2c44d9f9ae638f4333865f0d7638446b1c5ab18b716345b643a9854e387c9528e21054e38f41d492010b1349cc6c643a99c420a9c71e840900b205940208265012e1c5c41b874f1ae60ea46c685e9054a066410643a9854e35cc7108e3d081201640b2804104ca025c1d481ed1b6510962c6834a8753018c38b88370dd21c5441a8709054e016402086bb241e085410c8cc10436064c01082d9a58a01ac1d481198232003a153ce21084a48d46b182d9054e028c057912b248d0a9e91a8e21084a358c16c8def04be0194897816700b2010435c80970e2a20d438482a72256366c3168de7255a491a264c21f24bd0a9e710912f00b2059c91a84251ac60b646f7825f0082025c38c88250f364b4c153858925a61ae487286c50d821aec5b8925d0977184c95542a7a5a601640b3825f0992046c15384bb0b13379c89f8dce8977010404b8715106a1ce435c90e5259e0d9c933858b0b12195c32f86b10d82184c3138bcf213e19dc33d8c5b18aa306489f84bb0d550b660b38059054a0b6405780650142027c20880ab1a3e1ae487280470d76012459b8399021a373a16cc25d04021ae48728065225e010436386c30d76025c38c871b104a203c3cd877d25064b1c16c92a925b644dc208824d078e027c4f1843d04d6367c59b83611b454b6e1378daaa5531aec5b886b921ca44bc02086130c5a4aa46d152c7a25e097402080970e36203c3be8dbd04de0b62956c21f0822497e92f92c4a50744bc02080970e36203c3be82d905d21b1c3618279017644a41278274a4cf010404b8719104a1e6c9564d63884a499c6b180ab015a028c0579247250648de96982f91a3d358e91a8e2124ce37bc12f86b9084a4394032912f02ce016402080970e2a1c6441a88250e124b1c96d92dd25a244dc20883c707960f3418a809f1ac6031c2c692371a114b76897805902ce37bc12f8041012e1c64412879b25ba163495652dda256357a96dcd6725ab07b46d152c79c4244bc91a92671bde197c35c842521ca199c2d586bb25a64b4496a92c6a4bb378c17c8d190a7a497296ac05902ce097c020809702364b5496b52d99bc60b8c17b8dc6a5ab1c5441a873925aa4b3e6f192cf05f2146c68c52d78d764b266af92c905c54b5638c88250f36163495552d380ca4b2a968c6bb05ce379a967c6bb1bc60b8c17c82e902f63462933ce210cbe1ae421290e50cce16ac91a816700b21aec15292c724cd4b3605d83f8a4cf499c05180af2509499e6bd825d0cbe1ae487286670b5644bc02080970e36203c3be9266a5971044961c0c9013d499e35d8b6f03b20b7291ac6bb246a499c90082e71b01499e9618e21246a37bc9338424a5930bdc6ae52678d72019435d821900360f241e58411042a197c87286670b56499a6f7d12b1bdd4b0e91a92bda2563602941d299226e36aa933c6c50d861aec1fc807f25924b0a92bcd7b03da36f291ac42500ca3884897816700b2010435c9283246a48049339223012e4af42088d8324ae0f2a90fd2012446487c16c52bda4023624897805902ce010491180970e3220943cd92ab253b15fc0f1528380ca028405680a3015e4a0c04f84111b56483c65e52359c420b34920865f0d72109487286670b560194897816700b2010435d80970e2a20d43849235253a085410c801b034a0f2495e92c982364b1e5b8861316dd4b16010806ea57b0f3410d8041012e1c5441a87090cbe199c2d58071257a01fc961c9b10c2626b295eccad03d2) (q (ReplayFast.packedGroup 6 0x16348c048af8d7222ba599cde70a4e37a2457cde72162345216cc11702320e94310913f1bdd045e1a086b9054e046428983a500b2010435d81171bfa22bc1d486211bde1c7c16c825f1956025c599928e99571aec0af82e71a292cce18e80410e3220943cd834306960d842bf81df002e027c0648df8915f1ae415381190a2637f41d286bb251e0e940208119054e1ae42898515022e0d9c3108def07fe109c02c86c50d821aec18e83430f2e1e6c41a88250f661c6421983d1075648dc04b811d115e2ccc04f84ab195548de900825f195e24341e0c0bb013d045e08c83a5054e016402086211bde10341e0925f1a5a1e6c4128719012e057c08b83a91a3648dc68a43a98d7242c417c8de6822f0e9408c86211bde103402c83c124be01041538d2d0f36209438c8097022e04740af8797106a1c2408986c70d8a1ae435d83a3255a42dc033802100da0eac1d4895521620562696c40d06821ae428980411a5a0c5418e92bd232a38741a452bd8d7249e603283caa4bf097c1318d511ada42fe03192c29a5b103435c851300820d0c1a5836b0b1a34b21e0c3a5023218846f7840d0d720a9c289851500b201041b390bf0782497c2c692791abe097c17c809702be342292fc04102320a9c35c85130a2a0e941a086211bde0d9c85f83c1081a197c33385ab00b2497c8c0527986821ae435d91950b1a01941e58d51003608621e0c40d06821ae438a8719106a20943d9879b08660d0c1a483cd062a0f048ca50bf86ce0e9408c86211bde103435c82a70a26145402c8041063a0d0c3cb879b106a20943d9871908660eac85f925f823a025c13192d682330e94153841f084637bc08c8c5d24be18b46d1525f8d760e94153841f25b204661d282a7082a4b441d282a7084637bc08c913fa2561bb63168d9a84170d9c020927882330e94153841b0232379489f8dca82334af492f83a5054e108c6f7811904be0d9c1fd809b00b2010418e85e90416077c0c9820d0dda1d42105c57f25621e6413b883704361d3c10552bd854e106c1d286bb251e0fec02c83a5054e108c6f7811904be010408e92b9812e1c64412879b06ce49e618e8342a4bf0e94153811908361aec92f92791bca0b8c17b8dcaa4f30a9c211865f083e199c2d583a51bde1aec2f48b6d0b1a4b2292fc3a5054e108c6f7811904be106c1fd805900821aec08e80970e3220943cd92d70b1a4ac49474119874a046416cd201257904661538423082a04641d28def0836107c1fd86670cbe16ac8de82d9023a46042c6862d1aad0b6692f82d92571497e12c82631aad46f68bb8d7c82330e9408c920124f2360208cc3a5054e108c6f7841b083e10541fd80590082199c32f85ab25be4b549708119241e36046a882f904c6497c8de86f082330e9465b811905f2057c65452e18d8a1b0c03383d107ea1aec5a052df874a0fec02c86bb023a046c96f914d0232483c6c082e305ee35fa08cc3a5054e108c6f7841b07f632bc08c8caca5bf0e9415384231bde106c1fd8d871ad204661318118a29b008418e83d100da1c34412879b2299317620a841f1c190e9615383a50156028c05792dd00be028404f82a70836317296ec6b9197a42c465452ad86821ae4333865f0d7618842d592852162346c6948d090bd2316a942ce1b1c5e17a41d452538d72343c8588daaa16f1ae470390b11a16483c6544e07997a483c6c44d639b22483c6624c5d874a02bc05180ad054e10549148e1b1b5632f490792731b110ea61a086670cbe1aec6b18d6c874b0ea415283a518ba381c85b519b8c4244b285bc2a70836188435c841b21ca0e8c08986c70d8a1aec89684032336383403390b124fa05644ac4e0798ba0a9c1d283a9054a097420683ff1c0e106c3104e0780ca1ae4153841b0a260f1c02c81130d8e1b1435d8e07216e4a147178361216210ec694815924a5317635c82a7074a106c289851500ca0f2c18a83c7079a43941d4825d02ca016402080970e2a1c6441a88250e121ecc3cd8c5d1be6009c6fe8da31bfe466c10f806e9bff0dcc2194dfd80ca1ae41e386c325a6027c05d90c498bb01048a6834306d60d846fe85271bf10e961538c5d1bfe4ab415383a918ba1ae41fd8513054a1aec20483fd074a0eb459f88af0c4238bc21f809ea59f0bac5914dff868210141ff8dff0e3d48868d6817c98bb0ea41538c5d244249cc956522198ba0a9c85186212469428e20f84231c3131761d4825d00b2059402080970e3220943cd8717106e0a9415384fb0d721ac4967927318ba48842898e1d21460d0a70ec36b06ce38742938e1aa1471d3c02c800d063e08342f090a2a4430ea412e805902ca010404b8717106e1d3c96792730e3220943cd82a5054e105470d83672442081c10d92b925b7026c13b52d5a32a4602967c2a7259e470c71152cf8752097402c81650082025c38c88250f361c5c41b874f0e520a9c1d7914d24b94a961b58e38a4bb010435c92290a260d0c1a5836b0afe189471785271c7148a620a84231c5d453602092a48753059415380590d721aec8a6806508360f2c00d83a904320e8c8db840d253e36421d4c6b9083601941e5801b0d76086435c841b00ca0f2c18a83a3008246dc1d4879b104a1c6404b929f2445453615391c324ba48a41328165054e016402080970e3220943cd914d2402) (ReplayFast.packedGroup 6 0x480402c80411c1e0a9c04b90b91a2a09746854e0f884e0004900811700b2010436286c102d614f415380971be6146c6f5825d1b1937ce35c8c24854f4a8c38c88250f361c5c41b872925624acc1538de480031aec173800099731ae490f40038a363092000c0010006379c06481170d7232e43108def1a5a378c8728d419bca027c472c6b900c648b44724d2d9bde48dc6af4cb98002000c6f38d5f022e1ae4333865f0826105c6f185ab243e37ba001c001022e000c1fd8cb90c4234b4244896d8d720fec289811702261b1c362871f1c1a01941e391372162149c21d81591be649f4707837712d934b61a0840d0e3e4b4c7174cb98d7231748978e3d081a1024925918e98bb0fec310400382ca000402c8041000631743109241012e1c64412879b230234b49548003000231740b280590082188492080970e3220943cd91811a5a1c5441a87390d72144c28a84fb232242c42448d1902ee07a409881351a82463465c51818d72144c0208e2f246a149c952918098bb045c35c86670cbe105420f8423245231749188d6ca49f032485fc8eb013d000e0b280590082000400186212482025c38d880f0fc6045c35c86bb23c6493c71490bf1b19493e0b2922f822e142208cc13524b1000e00081170d721aec0019241023247c42098d6d16b60a946c491fd03d2351208cc16500b2010404b871b101e1f8c08b86670cbe0d042d59291022e1ae408c921f8b1a30b208cc1170d721aec8f1921e8007059400080590082107420b84211c3635b4706831d04c2025c38c88250f364a8c1a540018f42000c6af8001022e48bc3108def023248de35c86670cbe0d04918c58d0b5630b2917c11700b2107c211841b1bc637bc6f2858d063a4ac495691b78f32466e41b87a48007000c3d0c3fb07fe100c1fe919a800700040018621248212243d050a380c6027a3d0c6b90c4201640b28041012e1c64412879b04161c5c41b87a50e9e1ca438a88350f66144c28a8d671c3211fc707837d08660f343d08e091bc301941e347a1822e016491b83d1076e32e49078d84841701041b391808007059400080590082107c211841b2482025c38c88250f36000c6b3820b1ad1000e02c81650082025c38b88370f4a1c5441a87090836107c04e81170d761e841b390a31c12493c1da83b10bd2000c92947a180b2059402080970e2e20dc3d2874f0e52108c20f841b022e1e84704924f246e0ec23d0c05902ca010404b8719104a1e6c38b88370e52045c3d082a5254e04923d0c05902ca010404b8719104a1e6c90f92830b1a47f4958928a8003045c02c80410d721e849188e33000237ac6f1816721ca379431092411bde025c38b88370f4a37849564e338d7210041fe916a8003059491887a1022e016402086b90c42490404b871b101e1f8c8c780011ae623ac282851b1a12360e062809e80031ae4872805902ca010404b81170d7600041be8d8323c61c6c40787e30e2e20dc3d28165022e01649504d8380b2059402080970e36203c3f18717106e1ca408b800b024a0a940f48509245e03f471940018e2e20dc3948715106a1bfc0b2811700b2010493d8d83054a0494000804a9b071ae4872871b101e1f8c38b88370f4a059408b8059251e14146c1928d085e0ec26c1d1b707620f3c6c1518f8d72199c32f8e190b56463c61652318f42045c02c80410d7202741fd925f1bd6378c0b390e5084237949208def012e1c5438b8835106e1c243d292ad00064b249188d80a5931aec9078215196e086c1e8806ea55b0edc1d88d8107a2483c65b4de18d7243946f283191bc14a8621386c50d721b0c947850508560ec45ef91b7241e0fd2947ce1f1b1a0ec490783d11981497e3d08041022e497c1fd805902ca490404b91f10e36203c3f1928f06fa05941fd8509090638ca948c5091ae54a3e93d86b921ca1c6c40787e30e2e20dc3d281170d764a3c90f82a5069e2caa947c16507f6027408b80590a124a8470f83b71b1949ee38a88350dfe010493d51f1822e1ae435d8d6716b60a948f8525f82ca0fec04e80590d7610742108e091ace098404b87150e2e20d441b87090e521d3c3d2924f0762000c1d792539b0a483c10a8cb9043601ba927c3cf1be548de0b28059075e47c66c281e923fa35023d0c05900820ffc1b387a10c42490491b8deb02ce47c291bc7a10c4249041b383ff00b201040b291f1812e1c64412879b230146566a8920f195946061a0834306920c5418e92bd232a388a3d0c36707fe016402087a11bd6357c0b391811bde49042c6924ea3030ffc08b8059008210746f2831d23024a8c95851818f321e6c41b88250f4a1c641d8809707a2096c89fccb7241e36023d0c3ff00b201040b287a12482025c38c88250f361c5441a86ff06ce0ffc6fcc0411bf11e8620e8165013a0d9c1ff805900821aec1d2809704ba09849488d51063a483c10a8343195a086c3d083d123e24b121d2c0410e2e1c6441b88250e521e6c1a182a782ca045c02c800b063a04941529290822f0a9c1d28117014202ac05680a3015e22bc92992dd05f2017c68f8b33882a027a16cc73902f9045e8958117054e0e9408cc4891bc5045e15386b90232144c1d280590082045c16c86211bde44ac2068d9b166622bc12c836b02be025c38a8719106a209437f879b1bf3012c00183429bd3)))) (q (q (ReplayFast.packedGroup 6 0x1c2408b86b9084a379c6f7918f1bca019489b8411099232da212c123024b045c93a41238012045437680590082082c00082a72402490c04b871b101e1f8c6c08123022e499c284923282470a9c90081151b12360400486ed00b2010410580012486025c38d880f0fc61c5c41b87a5022e1b1c35c86c1243648ac18790b10a121df2004c1150dda0164020820b00020a9c9009243012e1c5c41b874f0e5210940048de7082e18942cc81f91bd9002608a811700b21ae435d82a5115204940918009019604c4103821b043e08748e48cd7197a3514310803f01360202212d2011b12105c312859903f2363a153c425022a1bb402c8041054e490404b871b101e1f8c08b87a125524a423d0c1ed0415109610584250f420a940f68d5e8f43045c35c86bb16b5109610587a1084a35423d0c2a70cbe199c1a085ab022e1ae490f800124ad1bb60b2815f115e42e2153d1c9054d0e961e68446854f082c08a81ed1ad9082e895800100b201046cd8165041636f413280970e36203c3f182a71b46366c0b28117091214246d942a78002082c08b8e0f24020e92105c115000247246d541158f4244ac08a862d04161bb4900926500b2010408a8dfd02ca025c38b88370e9e1ca408982a68ddb0454316820b022a0be60f68d7a854f364490a8d34822b000410581151b36368c6de84891b66059402c804104ca48b2105c6bb05ce045408b86b90d76082c900862108424602105c1150416188421081ed1acd082e0008da30842188208ad12b00020a9c08b811524020e9471982a7022a480408b800105f1045600082a7022a016402092410416025c0b286ed1bdd082e38c88250f36082a707c3410cbe199c2d586b91aae487c6de42a78c4204560008117022a4804153912b074a383c719c1651bf9383e08b8001022a4804153912b05f30e9493280590082025c38b88370e521d3c17c8d35054a37f63168dee9a6b045c02c8125001209a410343a58d721aec9018b5a85f335f43168d90854f1aec21183a50d760b9c20e800100b20104153841d022a48041b382f8822b1aec17381150002045c1d481ed24ea357a1d4d2751b3504560008115075218b492b4caba37a36421d4cd5703d234d208ac6bb084604541d2c2e721710456895841d000204546af81ed1b3504561b3800100b201042c48114854f489c153809685f3000402c80411afa360412b8115874a025a000c1170d720004900811507f60be4655926b0c4244bc6fe8def0812493c1d44dfda25e045c35c86bb24660a944b688a9250d32ae17c83fb0682101420583a925a6188438f43a98d7238a470d8dfd0a250be61fd86b907fe100c1fe8e33225a144c9128dfd1c11045608a8e0f02ca32ac17c83a92171383e35d82e71c1e04540009201022e48a43108d4124ea48ba6a0cde71bde03249698d40a45f1ae49278d88a453387493a914d9bce104c6f14e1d9b12104c6c24e0f8d760b9c08a80012402045c02c80410d72383c3109265012e1c5c38c8837104a1e943cd914d245249f43be85131bfa48c470e831d231e4972914c059008200049008e0f0c4249949164e0f822a000490080590082383c9179265012e48a46f384151bd548a638b88370f4a045491780012402045c02c924b0efa105420d9229231e386a917c423082e38a2707c1150002480408b8e0f24ca48ba8a6cd811bce37bc969918f1bc9383e35c86bb082e379c8f18d88822b045c02c86b90d76383c91a816519560be406290b9013e122402f80651152378c65b8de5022a453291ad12b2469238e28d88e2a46b383c00081170d72498c9298621246a37bc6f58de321ca4a1c4728de4a46b480408b86b90d7648cc28992351bfa499c1528b57115217a49438e08a4671ae435d8e111b1a38f487282a52466387a929c0590082383c000926324da025c90081170d72494c93d925ea4c7383c0009201022e016402086b906ce498c3109265012e1c5c41b87a524fa36046f78deb231e144c6fe8de4a4fb1c64412879b0e2e20dc3d287290002480408b805900821ae43be85131bfa0d0c918800b24fd1df608b80591c7a36343be918f1c3d498e70780012402045c02c80410d72494c93280970e2e20dc3d2927b1b0237bc8c78de500ca498a93dce0f022e1ae493d80c5217d49ee38d880f0fc6000490081170d721aec5ad8505054a146c68552538c42383e35d82e71c1d463e18e83b69c1f463c70781652172107c6f14e0fa31e00049008e0f022e1ae4929925f9b02378c6f790e52501494e00092011c1e499402c8041012e1c6c40787e3231e045c35c86bb0a12478c923cd8d083e36128c7ce0f0002045c02c804106ce491c0b290b91bde106c6f2831d255a1e9c412879b231d491e00092011c1e499408b80590082025c9178717106e1e949238deb1bde106c6f2831d2559491e00092011c1e499402c8041012e1c64412879b0e2e20dc394922f022e492c15281250016491a925d2011b1a106c918c719104a1e6c90092c71b0d48be02c8041245b025c38d880f0fc648ba8c7c1e30afe0d22707c0012402045c35c86bb0846108485c8e0f2303378c8f18d84a17305940b38dea9c1f016402090b9012e383c8c0825d1b81460600092011c1e35fa6f9c4270d8a1b040b5851b0a7a37ca85cce0f083a0d9c1d28dc09c1f1074211809b0002) (ReplayFast.packedGroup 6 0x3b466f47458e8a0d04209877d1bca387c15292b68efb1b04362853d0efa37ac9398e3c8efb1ae4265922924ea34546f7851b0bd230823a2c7451bca0a9495d47458e8a37ac71e82a50bd2367a3a2c4cb24ea10942f48dee8de30e4c2eb912700a51ac600086b90cce197c35d8c7318fe322c64e82a50bd22d5c85984890b56316c64441258c42049400086b101e6319a358c423024a000496086b10ddb03cc64a46b1824a0a9c07984cb00021ae435d91e318fd049609286208977197c33483cb81f6123a153c00118ea03cc153434b9b0e36442048d5100861c6438d8825101e1e6c3f183cb069636321e5cd871b22102491d8ce8878f199c32f8d850b5612ec91c42a79b0e0a9c6c884091aa2010c0008c75018233a4149915d0d8e1b1435c86670cbe342c1e383cb012e02940598caf1b12017c01a845307260e1c2d1919d24723634289843b22fa020a229c03521790f2e6c884091aa2010c38c88250f360f2c1a5c4891b0a0c7425d834a87971c6c40787e30e2e20dc3948d910812000463a80c11aa236342658ccf024248dc0059276878f342c6c38d910812354402182930cce197c1e380970166362470e8415082612ec6c685ab24710f1e6c884091aa2010c0008c750e3220943cd83c71b1a491c20a831d097636241a2836301f6362a1e3c71b101e1f8c204923a854f000463a80f3239236240008c75018233a46c386c50d721b0468581252386027c29e8d8d0996238a149c29304ba096c6af42938efa3602092c125257d0a462658dd8824b1b0421184210d8e0c3432f866901fa123a024c4cb24c1000689580010092476208bc3fb080a48946f140498092000435c812505264804097929f022e058408a841b0a2644846758d0119c614a48af41178d7243940008117000201048908ceb22ba3404056840d012e1c64412879b05221f5495e429180023404675841122bd0496092829105270124890800119d607b46734291a402448437841db9b4a35f42f48dbc824b0494310412fa44e490c6be4125809244840008423022a105c376842107f601046758cf719f633d412b805d2571012600091d900921b1435c86c3025e049490091210f421bc42138065078e4b3404f412580021ae435d81db054e0194872812483b70124920812f0002010435c86bb054e0e8c03283c707960f3400d8315224233cc6808ce72326009c1b0840d06961e5c3cc879f106a20dc3f2878f0dd21d1419d83390432000409685f70a8e315c02086b122ba33a40cc81db001e07c40f482930522114c89c46f18002496a097c12f0de2012490091210f4300040968cfb1a024b4c8e346f1825e000415392d30de10a9e0249121000204b46808ce70f42471a097c049000204bc1538115103a480491187a4903b000409782a7022a012492087a4854f027494382a68f4b448405783fb013a000409680410d721aec67a8d0121ca471c67b91fd241e085402e8ce5194a086c04b802507a24614037412f8092448409744bb9b2216346a8412f815e0fec000812d00823404132812f240245748e3841b022a025c38c88250f3612ea097c0011a0204b467387a5238e106c09747a580021e868fe81e919c904be0008d0119ce16341a0865f0cce16ac13280af07f6010408a8905012e1c64412879b2555012600086b90d7601243f58cf0809318848e48001025e0124378d12119f504be210809d054d045e8908cf48093000420e86f12242045c9008001084604541fd91c90dda33a412e8048822f107404e812f022d1bc68908cf6825f027435c86bb025e1bc23bec2611aa11bc60008423022a0fec8e486ed19ce098402444c98992027a376c0010156028c0578d1f197a455c67d44c9817603140ae43a9a29e1bfa153c0010d721aec092c12f19e9045e00086b90d7604bc67b411582d2448467e4049a5460026020805d0de24ac2000d12b000202b408b81150752016408b8001011e045400481251bde02bc6a0914d015a028c15392d31bca463c3d388250f360c740208049068510966af8def0d72199c32f85ab1bc6163461543b7903a1e343c582f2824b049408ac117000202b405180af00120a9c1db92991afa017c8ac8d571c1e368c00080ad022e1ae402481f1022a2f021dbc117000202b405180af054e02ac85b913f076e4804685922f082647a21dbc001014646540048d63022e028435c90bf022e000405680a3015e002415386670cbe104c2d58cb923e10a9e35c86bb1b56379c8f18e06801347240044115870a36e2004c001015e028c0508cbd00be027c2118421000202bc05591e91a3d000689581170d721aec00091e3001100361758b1a80130024006912f022a1ae48e68def1bd64394206896c8417087c4ef4123a43648aa000c009022a000408b86c70d721b04006912f0246082c153840d08120be4858896d061e48648728de5076b0bac91542f98d7245aa153cd9100c6456417c420b801244bc08a86b91c5e38a4206840912da439470d4123a2da36f2006cc5d001344ac10581150002045c02c80410d721bb415392012486025c38b88370e521d3c3d280090246109493a8de71bde378c8728de511ca17a41db83b5001600341e68121041204c410d821f196e02f404344258246002408a86ed00b201041058001054e480492180970e2e20dc3d28715106a)) (q (ReplayFast.packedGroup 6 0x4a5c65644bb822a000425d8c8b10da2d560848dca90db361c1528da50d8e1b041878d1b05d61aec59344bb822a12ec62b886d16aa30ae35c90b1099604246ec486d8d7242c408a8001216603d459c471d854a04542c4816500b21b1c35c86c30d7609341058c2b043e029c4ef886d13c2132c1d68d73012e066438e420b80021ae435d90b30416318262ec6b921622db60008c7916da36ca16cc7150a2620d428a82d898af470c091417b8086059402c86c70d8a1b0c35d824d02b205ec152819918ba315c6328ca9043e029c4f08207075a46c2632cc65054a1b1c36281590d760bac4a380ed1991319600086bb18d24a5c6304c5d854a1aec6878cb3026a25620bdc16500b21ae46be8caf1a1604d405382eb02f625944ae873f075a479a62dc71b012d048e36086c7022a0c3c0068123099603e46ec41238d821b1c18781229153132c091481d8d8e1b1436186bb049a056440e82a51152315c2658d25252e330262bc6b90d762c6c4ef82eb043e32a2454c6b90d76343c6598db3026a132c4a7481d8d7235f46578d0b1b1a04d417584cb12b9003600086b90d7631d463c8c6921660a9400644bb822a22a425d881d021235724eecb6d1ae5207625d8d51054a04546ab86c70d8a1ae436086bb061e34241758b1b099620746b944bb822a22a425d91c3016925b61fe91a288a70eac4ee40b5808616240b2845312da0a940cc8b6d1c520ff405f80591b6602d404b8717106e1ca43a782070436460c898813119b2032c08f496d96da3632229c6c70d8a1ae436186bb049a0fd422982a5185625b46d58e29043e132c4ef4c2b99822db62658b5582122ce636386c10616048a4b6c6b90d760f444ee8b39043e132c6d944538d7232bc6c68d890996114a25dc1151152162436386c50d721b0418784bb103a25b259ec4af0a8125b6021816500b22394152819912f61c5c41b874f040e086c4b6497b92f236ac68f8e290162474a4bcc3fd012e02d40598d0e92db02dc8bf918291cb1b04362853d0d7235f46858d8d1b12238e17588af8996146c5c644bb8d821b1c08a830f0d8a1ae436183f502b2207436386c3049a1b1435c86c10d7614f445782a50976132c4a78b3916a22c6c4ef806902e232a2457c6c10d8a14f46be8caf1a1636346c483d105d6146c5bd48a98b12059402c800118e6323c63a8c79008602d41fe82a50332025c38b88370e521d3c103821b043e08746308c6d00be00f445491310172319404080cb0262047a454c2a50d8a1ae43608425103b108c3eac51308fe15023d2c3ef01091e862f491508f2f000436386c521663254634927518ea483c0ac8119823231822f3c4c10a8112ee35d8cc11a4a38a409a83d11295109636086c50a7a000435c86bb216632546478c69078f146c5a843698206055a08ec3c71b19045608a800118ce03e46774115822a1aec08e8063043200041b48c7f1bde030404f842506821e5c8a686291bd910961b48d5f022a37bc6f1858d0cbe199c2d5800118fe0474100913f1bca018c90786c70d8a1b0c25d86f107ea379c07680f307a2056c664897a86d3016408a86bb023a018c10a821b241e47f40b284250e3e179c1b4479f8c262c4a3cbc0c100261d161c6805286d300041b48c8a8e3f0324209809e8bcf047403186bb0432109400980c1013e0d3c0294369800232742048c7300860da2212c16500b2197c08a86670b561c7c8b986bb023a018c10a821b241e47f410086c70d8a1b0c2f386f107ea109406080f9013e03b407d80f30a1e056c6648ddf0e8a46546b88d6d1a1214744bc83d11b951d166e38d131b9e37542c6851d13311bc60648b328bcf045425d865f0cce16ac00086b918e6327464490b3243d045600086210846108408a84bb18cd045631084210846000408a84bb18fd045602c81152392047403186bb042a086c90791fd22e6470c71084bb0849114e1e88bde884b00046458369800231cc6478c6d18c2098401583d101520496906806e823b199c32f86bb024a045492d8165217237946af8d811bde12242f485ab1bc610942c6811d16d904561b48cf1238604521b4d1c321710be60008c7f06821ae493485e7070e014c01b803522f633244c842a7a4e635ea149c03500a50496153812524b61ac407982a7024a496c3a2836909120d0435882930d720be46f28d1524d237bc2f485e7070e45fc2298991026a32da2f3cdeb1a2a1b1435c86c10a7a379c28d8c2085f312241a0925b22ba0a9437892731ad2346c17c8043225e49d495b85e7070e025c22980a519751bc6244834124de49d21b4c6b101e6197c33385ab0d621b1c36286bb06d237946af8de31bde34b42c685e916da046c8be89a886d3197c33385ab054a0da46b48e091bd2388a1b4c2a50cbe199c2d580c10d8a1ae436086bb0f2e144c23f85410de20da42f48b6d233a359c2c18d7886d3197c33385ab0d721aec6bd8e191c7239041b4858716aa2db459883ab08762cf23cbc2a50d76494471e877d899649d23a2c125054e1d1407986b08e8b0a9c09286b10e8a03e46e547458cbe0494333915d054e1ac43a284890b56105427d82930d761df46af8de31bde16342f4842516da046c8bf89a88efb0a943be928523211df6152917324e60fec04d8d7b1a52066405980970e2e20dc394874f040e086c899811f0196) (q (ReplayFast.packedGroup 6 0xc106829181821b1c360827901f20c32106d201000232749398c748007470c0014119880a0ff47064003816a4804000865f0cd2000c63f8de51b0237ac06084cb023237bc2f482f9079504666f58d15239237cc6f34115812e1c6c40787e30a05000e05a92010006387c6c382a5022a4adc05a92011b0e346c0008c8b0d8e1b143618119225232ec0ac824f1a8604d4111891a822b0004645865f0cd204b41e54003816a04543cb80c1217248048ae86c70d8644a40018119049e09da08cc0c10cce197c01a805307260e1c2d081e2800708340018d2501660ff408c420d9c521df46c441198d821b1429e92230d7604640018e3d1b1a0a942f48195115a46c410640038d821b1429e86b909961df40018d0a822b02d490091c9022a030413c812d0d8e1b04186865f0cd2043c24742158d821b1429e86bb008a36147088e0d1a320a9428d88aa825b108491241198d721aec6978d491a0a0a9426583c6822b000463a82a5084902d608a80b519de00040848c66822b02d46738cf7022a33c42c48ceb0d8e1b041878ce3023204b41488d0122be33aa096ccf119ce04b410a83ad0769085605881610086017404b8719104a1e6c10a91c919f5085621186330c3633fc2bf859722de33d208cc115016a33c4673858919d6338c0588cf700ba05840218cfd22d2025c38a88350e720bac0008c670232472492d8d0100c608543158cfe8523000463380c303ce07bc67290c319fd046667e8ce3016233ec28d817c816b02d408c8dc104ab00040848c7e823302d408a8de500b234540af8119239a0a446e08d9b1a2a02c46af804304aa025c38b88370e9e37bc0008c7f02f6030c1c9834b00a636040088214869709540008c7f0d8e1b140cc85e90412086c10f8cb706d2460a148cdef1b36085e3158dec842b030c36386c30d760e4c8618053002600d4128821682f737bc6cd862d1bcd04666af91c30231047601c80528233472468a815f00b2366c058804304aa37ac20380970e36203c3f184cb24c2379a05ac291022a1ae408c80b5216205ec08e9167022a0a4408c86b9016a42c410a4207a162081a08ec11d1b310a9e35d82a50f4105ee0bd8dde842b05ec08e8109040f00048b041db883e16aa05ac119258202d408c800111521bb2091c00118ea42cc93a40b58232045400086c70d820c2c05a8109191502d636081150d8e0c2c08c8291000202d48d2817b023a010c0918109241646ca091c409023a16240b28059021200048598c95236a025c38d880f0fc6142208ec001021231e205ac6c1022a1b1c1858119000202d44ee8c72816b0a4408c817b0232102409180b900be0a4408a86b90d76027c08e86b1054a17a405a8c2b16ad04760008c75023a104c05a41238086045408c8123052216240b280590e3a32bc053834b012d05ee00088088247000463c8d5718ba02d208cc6c10d8e045418782910b12059402c80010d7204646458d691b4a388c68d804305d602c443681231c3e05ec03382150a260a9c39f880f0e3646ec04b417b9a361b1c3628cbb02b2238a091cd1b02ca016435c86bb225e025c5c98b270e2a046c41a873902e9046608a82910246076c08c817b040e344c00080f918d1081e2c4816500b21ae417580b1040e35ec8d387a50a260a9c39f880f0e36025c24491728f4b35ec20a91a8840f02c4175816500b21ae402182070812025c38a88350e7208541538512842b018c35d8415042a08d431681e71a890a9e28a817c840f018c35d8215046a079c6a741198d821b1c08a830f0522046415387a5040e22a46b947a58d821b1c18788a91a49081e05b80350d821b1c18787a502ca016405880430b12102404b8719104a1e6c36086c7061e22a43ea8c65040d1f56204804322e238423d2ce3d09960ed2153c0010d7231a4859923e82331b04363830f0d8a056415386c70d8a056408c8d250996496459c810319910a9e17588a911c63302103c6c10d8e0c3c362853d040e46bc694420785d6081c454862d1c51081e35c8e2f115e38f208cc00118d2046464a41db800231e407c8d9882f7018c36386c30d76454c10a41238d821b1c08a830f052216240b2805903b6048c25d817b00be02dc04f8415083e45cc3ea82a5195225b438b88370e9e081c0cc82a6840f02dc01a805f0d8a1b0c103821b0f491f568bb8d9082f7045414886c10d8e0c3c0ed86c50d861aec126815916aa315c09186c10d8e045418785890d721f5420a85130a2a05ea3eac11505221b04363830f03b61b140ac8b5502461ae43ea819900860a942c4816500b2107c5b688370e2e25e4654d2851c192db615280590e9e49cc103821f19892d566858caf05d6238e09a89688977000435d8c9d18ea31a42f482a5259d076e35d81db24062dc2148c00111c60a445aa8c8a85231b0c36381150976018c35d82150432069412888e30172027c2118b6d195204241488b3899531aec0318219034a32a2471c4bb0d76018c10c81a5022a238c6b48da503ce350a471c11509761b0c36380630d76085410c81a504a200044718423013e02dc6548c7891c71b04363830f0d8a1ae46528ca9016e027c20b853d195a35b468488e31ae532b60f380f91a7132a600091b318e5329600086c50d721b0463c8d0f1b6602dc265809f082e14f40018daa98cb0e1c0294c579a12) (ReplayFast.packedGroup 6 0x91612282430db9054605e815107d6020a41ac5970c4520b637783cd067520963d091489047119406e481fa1d6071a40ec13101d1206e151811e90230c5c1a2480f87da0212406c78b0d7d092e210809e848f092c36c824690131ecc219471180d61c4410448078d7e1e2c177480382ce1e82400c7690eb91ff6376879b0a3d1fde1c6811c8feb1e4437647ef88a20cbc23347ed8d4a176a092c05702491f9e05291868013101400447e580b647da3f1c0af1bfd1f6e06592048fab015c8fd47d18cfe43323e7c67f21bd1f361ff92b28f8b015c96247bb8d6e4682025c041009517be35985ee8be31acc2f845ed8d6617b22f5c6b30bd5134635a84d0899b1ad4266456f8cf215ba2b8c6790ae1047e02c811e80df015c037407380ae01ca104c05b0411048602c8120868f01141a34345808a0d12035c05700d50ece02e83b2868701141a14349808a0d221d8c05d076101b602b806c80e3015c03847b1885e4212146c67d05190a2e33e828a851f19f4147446d8cf611b2235c67b08d511a633d8468851319f414446978cee1a5a154c6b70551134e35a84d2899f1ad426742ad8d6e0ab2155c6b705551a6e33b869a88cf19ec23345738cf215ca2b5c6790ad515b633c856c840f19fc10347af905a208a0d0c82d03411eae41688008edb20b43b647a5905a1fd2375c83d0dd51cc641e87308d63209435847a3904a1f32392c8250e491e8641a92488d5b20d4356478d906a1e8a3c5c78d0f151de63c687788ecf1e343b3475b8f1a1d6a3a5c78d0e951cde3c687368f371fbc3f647978fde1f6a3cac7ef0f891e463f787b08e6b1fbc39a4781903620323bfc81b10051df640d87ae8eb3206c3fb4653908e194a3a7c847100d1d0e42387fc8e7f1e043f347298f021f42393c7810f751c763c087948e371f944084719901e1f8a38bc80f0f9d1c56407873e8d5f20dc35746ef906e1e4235fc8450d7d1bb642186be8dd720ec35f46e990821afa373c83f0d7d194e40f865283431d0c0d0400f8dde003a358c6eb001d1abe374800e8d5b1b9c007421782be085a355c67d239d06be34781ae8d53018c87846a78cfe1aba30dc67f218d162606190ac878701941e1408980be0222042c05f010915de3408576878b01941e243c980ca0f2210cc0630431084603182108427018c10942b98d760ae22bec67f0d4d11ce341847289bf1ae426f44e18d721382271c6b909c5137635c84dc8107017c041408180be0202043c05f010d15d634085748af71a042be45798d0215e2297c6810af511e6341847888eb1a0c23a44718d0611c223bc68308ed139633f86a8897719fc35644538cfe1aaa15fc6bb057d0aee35d82ba856f1aec15b412b80c204aa094c0610251109635c84e487970e8c08c43c7800246aa1dac03921790ebe06190c2875b000464e43698002324a1a5c001191d0c460008c8a8613000464442f98002320a16cc00118e50a4e0008c6c8523000464c42558c121b7210bc059019604cc08f42158dca1b72106c7630417206c3ac415587da14ba0a9c1550db6054a103c4b1219905ee289845b09c504be3f2877e825b0c443678308823344ac00141178f021eaa05ac8350e4d025e02b80a7044a00ac0354049800231f2001d1210005003606082788007000c67b80b52402496c0968cf5063a10146788ce904ba0004633915d2392025c67d8cff06ca0034671810919dd0036022816101664aba001c00d1b82003412a8002801b000c079800d054a045c00180b52402012408c4123a2520922024c049016904660008c790d72327410381228093480408c80b900be000463c86c70d721b0c35d81dd034631b4124821d0092277a08cc00118f2322c36386c50d721b0c35d824d18c2082c10f90b113c2277c1fa8452822f000c07980c504f200041818c7c812f166430e4049a19642ca006c0b5000600049008c75021235fa001c0b52402457400086c70d86000c0068c7f1bca366c6c080491bde17a404b80c3022e014c01b8039006a45ec12491971992246208bcdef1b36000463f8393042d025e0068de5016a48048ae800302f601268e481171a2a057c6cd80b1240204bc0968de3008a025c38d880f0fc6379c3108423009237aa006c6c10d8e000c18780b524021aec0068da51a36361c175924c801b02d400186c10d8e0c3c0068119042a0a44152820d05260034152820d0186480436386c50cae199c3618053072615d4153824922fa460a153c1a303990a4e36392010d86093415280c30cae199c02983930aea0a4c93886c70d86093435d8dbd1a52465c92242938346072a148c0c30d821b1c1879201025e35f46c88d0b05d60a441c38293054e342a148d2011afa342c17582911b1a1054058840902ca457435c8d85008a0b6404b42a78d8e1b140ac88e3195d0a4635c923c842b02d400186c10d8e0c3c006811924021b04363830f195603e41538dde8233472408c420d8d8a1ae436186bb006e00d48bd8cc907ee253c4aa83ab1295046605a812d00061b04363830f001a0594900812f22ba188404e809b084620744728215194a00d44bd87170e3220dc41287290e9e1e6c1d7861d240204b410a857f0b3204641ac8052823304641a28e0d0c663852006d201000231e400691c30975000e0018001052231fa001c00300020a446454003816a))))) (q (q (q (ReplayFast.packedGroup 6 0xb5e43e880d116a0b5c23c80f50ac237f407a84791bc6213624a88e08ac3213c42d8853092a158416688e68ac31a241408dee85af21f423c880d116a0b5c42788bb0236217216bc2e908f2017c030887f01f2158408d885d109a2364441849701ae3afc72688011e2e0084051804b05ae4882426c11b0d1211e442688e0916f1d9c6ea485d80be018445b8f1e909b125467588dc8ac31a2414086770d6e216c429884d08a2125484688290ebe208437586ab0a8617cc2b081b50a5e217243fcc79059a37f443f8dff8236017c0308f5b1dc604e478c4dfd80c2216c46c88830236035c78c4c798d120a046fe8c7910b537f61408db30d12214c24a8def85321a646f5c6fb10650c4e1da83129b671a241408c7982360aac87d877491bb017c0308451092a11a445bcf6102723ba244fc831211922662fd889e912b09fc883489381d603bc406889710aa36cc45c488580ca0184440c45b09c521fe429849511cd21f64068011129603a2434c021009647e43e2480d916a017c0308deb11ba20346f7887d10d21b3436788b690fb203433b910b116a027402f8061059a0b7c164818318f237cc0a98159019a13b443e88951132224c44b8451092a11a43ca8dfd113d21f633b880110fe21f4441888108a212542348795110a37f635b85f90dd9200634482810516200414c486990d20b240c1830c9bdf017c03086d70db222de0ac80eb02b521a603280030cee442c35b805f00c6239c43482cb049a093c6f98267036a37bc45b8f05205a36fc36e82ed09f21e14855875f07ae1aac43e48bb912a125444c48b7916e125445d4df380be0184279818502b121a645388c10d120a0402f806300c20b3c4698fff1e0a0a640b5876b0eda054c3af8787019a0bb4145821f10d137be6f78495116e0b3c44a4def91760b3c44c48e780c601847bd9005054a40c2469c68905020b3c88a480d91ba37ac45a880d0d9e0b2c16482df11a5237602f806101ea03bc0a948d380c637b445088bd10e60b3c7ff8205121120366f5910b116a1adc032805f00c2239c0b5818301d603d416f815b0d9a13e46f688d31142237445e867b059e3c1481682ef07ae2032473cdeb221604c402f806102a6056406680ef01da1b3427c84ed1bda234c47388dd110e1144032805f00c6475c3b2879508d60cbc19b890907563c2474b9001040a1f526f6c68f08a537ae02f806101e203dc0a94de9813209da672cce50dcd379e68584669bcb1b6c1894de380be01846d54ddf8fe61bac323856c9bb31a3c25a86e108a5375641986969b973c6c09c8ee49b8f04cc09a8ecc9b8304dc7784db99eee3c1409b8f449b67017c6dc8db31b7b3c1409a8fa49b7301847bb8db3859e22d26d5cf491ef604dc7864da5836206cc3394da38d9e1b2436082831b3f19cc0d990e29b37068c0ef4d99819211226c8c58d0691363e02e84070f4136360fc8fec9b17362c28b851d1f61362e83a851b1f5d362615981289b0f40e41b9904a9b0b104c2234d398bfa34e26c0c33321a935fe22884ce9afb151c2b84d7ba146027c03090e29af31d248464d7384d642aa6b8c6371adb1bdc4174729893e0a763948706852b0a54322829c9ad3132c1d84d678bd20eca6b1c79b0dd9208e01888229abf119424d472386ee1194025872301b9355e1f68448811314bc304860b011135461298195043a082268fc4191a3d353e1208d49817602126a2d0f50f0d350e27c807f02b9350618986f10a8134e62a2856c9a6b1b8436e4d2f89de11c2696c5d3040d34a622b8470896f12dc6844d25817a112268fc32106ad346e33e86e89a331ba437b863a9a2b02f40424d138afa19842bb4d0f84fa1d9c1444d0b8f2a1bb2684c4e908ae11ca682c7bf0fe615ac326846699ff1154251847299fb049c0ad45ef8bf620e43a785ee99f7115423a4cf38dd21e042f84cf18eea43d48eb4cef89da049c26f4ceb8f2a20c434c4ce58f8211a2671c8290d31337e41584690c861a6266cc42f0bfe0f82073c0e708ed333e2ab85550039332624a8469019a05741fc816b084e1492662c1271983116c26f4cbd85861b7265dccc705dd32e60718472996f09ac1154cb381ae04fa657c7810dd132b6083815699571afc31f8698995320e413f919f055932963a48694993b1df43ec4c9984fe0ab264ac05d00b63222649c7490d31323e02c8057191705c409e4c898a8e17c2641c45109a531fe15982e698fb017c9494c7989f243bc164809f00be056263ac4eb09c531ce0ba884100d531b68628de098d300fc0e64c67818e2cca632c13900d5318605383d5005a01ba62ec4f302b9315e0138361068a0ea40254c2b806a020a5b6c4170c3d2d5e288845b09b92d5630683f69673026c310453f898214e629f86cd0a71277e035884102ed277622d84e70a1613724bdc0a9005a0f6c03747ed871e1fb24bcc0c904ed0c9627b86dc860f0c94191867286030bdc48d414d829a09e418383010db925b6209835692971154238480f8482203a48dc0c904f1239620087a085ff0bfc36e48e3a3f201b2457d11305d922b638a817491570a940b2811e91531294436c4550df9211e28e8432908b0c5c1a1484382ee01b4420c70b0e7520fe392870c8e2300840518710855309fc154483d87b601b241dc2890ebe1e1417648378a3a05da1f5c4130889) (ReplayFast.packedGroup 6 0x42fe2a385f70ad93a462a985769d033a4474050bd8bba176c2a9852ea173136428947e780b21f9a2d4c75f051d16962d486610b4942de27a8478907f04e441f50b388aa13d423b50b18c1a01fc1fc50ad863a0ec2853c829210b1d7c1445075837e1aaa41fc06d107e03727c6c2c51f1940b6013804b06761bbc38050018dfe453c1a14fff8c161b727d8c4670bfa342a41dc27d10753ebe3af8fa58f0a3e8e13782f298af0c5c62b4f9d9a723e6646b82889f2b1bbc19c4f8f8c4216a2748c1e71d21350e1658d429f1b13b409381569cc31d7c1454e5f9cbe07bc7304f8983e207e47cc4f4389da1b72729cf431ca607c47984f878bbe475a7c1c1ed03d23f027bfc60b0af53dde2a985a69ee307b48064df98e0a1e741b38df89edb059488a4f6ba2260bba7b1c31706ba0d0a3d3c7930f4d3d7e86c83569ebb10841ab4f459f4607b47ce4f3b81361892792c259014e45e226bc4d70fd53c8e0d681dc9e4302040428f1d858a429a78dc45d065219ca78cc4d90a692d5e27583bb16ad3c5e65d869a9e0b107419483c49dfb1e043ec4eef83be005c04f47d38fa604f2775c6bb05821b72772c6870d2938be3018e2e9d2f1b8c86e4e4d8c9e0a32720c3331c7b151c2b54e398c8619143e34e3389e614f2717c3310b8215aa714c5bb1c521d642b686410c9e1a5c88d828c9c531d8c417828d0c8a1a5a231c64d08c615c2711c8150c75388636c86d702b2055c01d80849bc7154c6f147f58dd21df41f247b18fea1ec270fc6130a9217aa70ec2cb0c1a01fc12648bb8cfa22ea70dce771fc20d847f14e199fae3f942f48fee9c2b1e9440b4e118b6a240a707c6e1040d38362a983510b4d38260da8e078cfa37ba6ffc6e109c937f6066828c9bdf1b9c87a82888a4713ec2914deba00e3c3c10f90149bc7173c2ba4dd58d16152484f4dcb8a8a19e484f4dc7896237b26dec01703b936e66b185209b6712b46f64cff8876150266fc79508cd31e627c83f491db3c8c78c81351d9523ae0b5813a91cf0a2c3b388330d312386066885491bb017c031824d048e182c42748d78eb21d8a469c27d05152176164805f00c2217244cc1bb04fa226414448cb89de33fa44dc6890d0e226a45dd0d10d5522e6414875f0d5522663b3883310c5225e34488678cee219a449c82b10c521f62a3856c90d70194173800290cf1d24431c5c70d2d2176279818b02b1215633b84950dda1b9c3ca8cde90a716fc2b644cd87561332425c45108d120361d585f08f8f11a414585df8ece1f1a268c01105bf005c0e34221901a088426882df05ce177c6ec886300be01844258f7701d636f22efc29f0bbe218a16fc4d10442203445a82df10a6177c43348539222027404c84b51bda1b3436f88850a260644310885310ce046c475485380ca018c0308f6b1f063e147c38f5d1f1214642f488ec8bbf03d4077885489a322d42ef822110a6134425a891090a71b8448844d184421342426c6e90dee18d240cc8190dd1134648882d7853e37b2110c80d116a0b5c110886709a2214c16685df10ba213242dc6e90eb215aa429c6770d6e21ac486887d0d7e1de4156820510ed213603280610236216a2f0c7810bd9177e42988a689a3017c16b86d70db6018c12688b5101a219c33b86b7013a0194030862111262134475890d112e22642ef8f6d0bc21bb43cb84d11906238427784f511e6366428b8f8a9133018444c8f2101de3dfa44cc06100be3bac09c8f6301ea3dfa44bc05f00c2226444b8f951dd603c407b8f2102723d8a44cc06500be01847c68ee701e203dc78e81391ebd225e33b85df8d6e177c2f486bf0ef221f4156484d80c6019404e862100be018422d89dd09d610944268d9908fe3e347748f711f2a3e3c2f483d111a1224e45a880d05ae088443382cd00ca018408d889310ba216e475884d10b6116c23f8424909b01944ee84e9109a23ca449c2d70dae018c02f86db111b0934441c09904f1213e00880170399088640688b50442213c34482810b8e0a64428cdeb0d2d088611082d705ce214243fc6e90dee18e243cc5f50bfe2342438c6b70dd521ae2fa860110e12146428885d8db61b348ef485190aa03d4425c05f00c236e22f1c5fd0bea23e2110c2d7101a22d416f8221109e223433b86b700be01842f186eb0f0a0bbc0b5885501de36f47bb45e38db61b5c02f8063113221ac126824f04ce06d417687850ebe1aac43c422185ae1b6c36b8677101a22d435b805f00c60a0434485e310a20a643b5876d0ee61bac3c3908705da099c110824d1095178e16f880d116a0264032805f1b66178c4ee819110aa03bc6de80611eed215602f806110aa21fa2f1c8930bc50b5e4068867116a0b5c07880fd10ba03dc6ff487d850209fc43c42d785ae2172430c6891bdd217644288ea90b7017c03182a51dfa04dc79d48559b8e3c9409b8eee8bc722d44068855112e1a24140805f05be22e416788d30532371c15587730ed50b5e43e8479101a22d416b82df114e178c429c2cf1181178e2f1811b00be018478d8ee50272234c46045e38d120a0433b86b710a6214422882cf05321dac3b988210dd6421c2f1886085af21f423c880d116a0b5c371818f0a8214ec27d88670236217442d88e090ff372c7ae485b823619dc35b8451092e133c3cb88cb0876235c2b0c5ff0dd9)) (q (ReplayFast.packedGroup 6 0xf8e35983e2a4ef1d0c4135269892249a293ac8d7051d49a622d9268a4e719bc8745271836a15da3e8c4b50fa1379e33d8de6a14f429c846526f80ee06040ac48eb8e6a23aa936c28f05161944322846b0ace1a5a935c16b05e549a63488351091d39062e08e40a4cf125491e52658382498e13e8288a25f119467b43e3866a17e433d86ed0dce3e243c887a507c6088c897519189da0b148c850f1a1e21afa930d2571875497e0e0828e93ff17dc4ff49bb8bf617e44dd525d859a43e292dcd0f0d7d496692c86050c06280a92cca210c0e2fa24ffc5fb0bf227fa92bc49524a7035c9005251807a020a927c171100d4936923828ca497099c1245249892a480229ec4110a79480671c9200a48f194423552458d662a0c52285f91af1446e88d8694a48710441e252418eca1d9c3ca86bf0c9211aa91fcfad08d548f633e8c929a17342c236523b864210641e252398d66151c2fb9237a1a615b2853c27d214d32f635d8cbca407026c9015235a3ae0a2c13e8ab8a46716a434c523180ca422c238522fa4f210441fc50ffa1fe134a073c4f501cd34d61638d34a45b19dc33c8aa4a45742f42bd5229819a475a913c49523e317f48f84cc9892a332434d4ee59dca2aa2449c89310154896066828aa44710c42e48634a44309f4146521f887a027a90dc16b05dd486633f86df0db9485633685a0a3ff47fc34c520f822605ac0ac4c898bee3222664c4f9105220c43df879b1991483634885aaa3ef1acc2a48687104247da905c68f091d481635b88958cfa2252901c219003649e2900c69920e320a43af87bf20e147f60da852ea3f7031c22551f9a14e1a6a8fbc8290d2d47c62dd8f2aa3d320a434d51e78dd61b9c41490f5033a1a5a8e7c5cd0aa6473a8f1c0d7051d43ee2e690faa3bf342c23551d9839e205431a51d38d1e12c424751cf8d1a16828e6d0f5051d16a62d48828a38f035c8e3510388a2320c8818466a38f05c48dec8d32377351417951b58922123a663c2f3198e1a5a6c3cd871d3546ce00a81cc9a6b19fc69a51099932442435551b18c263052691c5f51a4546be2188bcea35732ec84651a9838a14ba8d3d0f50515469633b867b1511468e32782aca34343d44694cf38d6633ca8cec493092a25d28cbc493092a2f1a8cac26f1a31464e4148694a30b19e47c4517782e204ea691c4311a31348669085170a3a348a7c4c6b30bee3e22838c4691f5b19441454ca98d6e32a27c4c54719e5312e2fe8c4a9e571d2434d4d8b89223e2428b851d1b1611947954f899f1241c428c8fac9c631a245224d219a42146c718516b8926125453a4f9d8d662ab27c4c4651eaa146479345af8b5e3e72790c6bb1e41277e05289de908702944214df9815e37e27a2cf891e893c9602b8f249c5317f47145167815605da4a5c4a912950026057800890a717f442946a98cde1aa2897c5f722ed444e02f916a81bb032c06e50b18056444a720c5f71c81355e05e8d569b2310346c8483d815220f26c2c0c91b0931960148c648fcb09743f247d580421f5270fc4ed232508b6274822c9afb0ff48b34d39805244ba680c4f9216133de2fb8d7c99eb17d470f4ce98b5e34e2662c4ed1989203e05e880e8e8b03043a247c581461f12673c0590d72017467b90e519ea016c674920119ce4a6c68086670cbe46126d9c6df1b65376614f8dd882a300ec0a8486b8d7621aa746ce8d010a004c1095193824e13828c8c12709be463e33890e2a30f12944a54fc380b2016c64c4e8d8136084c00d83c49cdb3a3473681ed1f853a360f381e91d1946162c685ab120908ae115888a992b10bc28f422b8456242a437c4af031e14ea2f7c18b1c6508b60939168845717cc116822b0bde325443748cfa202134a437c8750c1623fa2f7c5f30d6619f4657422b8d6619f402e805b0bde017402b805b212e08ac31686e90efa0f82116c22d0c1223523abd097045508b647f85f3045a21bc3069185119d08b62f9805b00ae0704116875721ea1d6c33e82890c961afa437c5f310de461664a854710161e94429c1bf10a51aa615c82bf05861aa2003c0070685460e2fe856aa30319bc2d3517f8c7635b434d4347862e0d1a30fc41d0c3d45f601f80e8a2f7412482d85e9200d45de19a8d7ca2e717d42ff85fd17d145263008a0c9b8345246e08f6088e713bc23951718192031429c516f9796184c5e7516d8b92171c5e3516b816e432a891c0350726448a615c0b71855072e0d281caa2d3115c26f455b8ab600728b3c319079e0ec28b0c2e705ca0b04871515f8b2e3d728aec1ab042542e620d90b883bf1a442d041ad835a077a8acc6030ad5427e13e909ea2af13e40ae5153828a04aa8a8c45108cd210e01488429ac7358c292453189b204aa296c52d0a6145360e3852e8a6314c436e4c73814a31ca8a4c13902663ba289fc2f30a4a1e6c3c45139998e1a6a899c26b05e537c61bc8df0a26317f435f512f8272029403640dd805204dc06e512d8e4a1caa421c139108520fe01480a5107d449e3368476a22b115423b5113844a01ba87dc5530ae90c16417869a85ff0c1417f46f98df21a6a878c767051d43ae34b911b0515437e46b8572a1bb0d9c83750d586c60d7475450cd88aa34ba863c8b711a50c461e58310a18b07a47e650c386b217720cec6450515066e0ce819b0ca5) (q (ReplayFast.packedGroup 6 0x333a03bc12700c213e4304852f038e44a400d922f00ee051c04f91a701020d5490640818b5a176c21a860909f20fbc85c822d262a0bf4885886101022a2c6c58aa0810342e41d182cd024e044c8da80811b1617d4621930d0d2e20a44138783039e1da464192f505322bda430c3a3024e044c885886115162abc7728829152e1e0c6414861a1720e8c1668127022619f48da808110c24af46198451119d218634d88290f06320c57e827d10c1469e30491a7253e0fba98ac6e504594c4e3378557257545ae8b58a75153e124c544516ba62645ac24c8a68a62729b424b8a84a6232bac24b8ad0a60f0184983530f80c2005c95d530d8d121a1c5885023885e10c45334a938cee1baa548c6b50d662a4a4dfc9bf1526296c5358a9104d610c43099022994b1a24652530b885e18d2922c67724893cae33b8f2aa613181c53f530785720aec0319302a60b018403182baa6070a0c00e530180c2017c0ad51078cfa441a97fc6b31ae54bf61358a2aa5f71ad43598c2e95f71ad43598afa995720cc65552f98c96191491e522fa45e0fda97bc8392202424a97ac64f04fa17ac3098b008ffb10bc3fe52a38bea4a8a979c64309a53eb67d684cea57b17d495e4a05a5e617e42fd8a04a5e728ac3038bf2a5e3173425d42138bea084a977c60113a94b9e25e8478a543038c95052c9892211e2939c1bb051148562ba92730af5469e20b861d195e112a587c4f701cf1154964408181ce331450880810bf6039c359867d074643948d386e90f0233d45878c14a34f020407390e50bf61acc33e83a318361ba43c08cf5182a2bd4344929f242932be3048de2845b1a043048f1c833b32bc67a40e7845a43940ce80e7045a13dc1628a2f13b209f434492e70c12469c2978575036a16b434b88290ebe0a34976c0cd2165039e04085fb0d6619f437486bf0f021d9c11684f7074633d407392e787920c9c071847681cf0b1435d8609234e14bc0da92630d022c4422a869101ce4b92959c20125654b960d481c6a34f19b48d352698226134a587d29f239d0bc6166816b05e102065168081236a4b9c60c92cf0cfa4b9462681c1161e1b9c323864b1362035c146924d8ec633a63ac8852961f43d43d287c119d24bb406b828d249a194413e833308d22c3c9348ad4a5db498c4a052eb8d6a30c2974c0cd02d6055a973ccc525cb46d49678a2d0cfa313461881c10d6a1b9c87a92e4a3db03348f652e5a4c62c4a971c4c50c354b860dd9262a5bf1a2491e528f8d6a4a3a96ec6eb25b31e1417952d78c2218da969c26b0c7146d68da808118824b4c96b8dd918a94b5e60c8a2d13622eac13580d702e246f458952d398324a6e92b89b0a46716b42bc51b5998a020491991b50792439494d8c54a36b310416286810d76182427c86dd254646d295ec601145546d68da86e118a946d6872867d07461b9487d8c19186228b45d58c510d6a20e43759101102a320c08991b523a62f3c8d785b3211148ce0408c4124664a8e3008a2ca46719f460c8c31092a1ad48a68c92a4174abc0ab51b58cda19c419390e907923c86304852e81030204714c4e90d0b115c25484708103020487284552465084e2ff86011405067622a920a810302040ce90e51c5245cc1e4801b064e084c160867d1e4213dc09590e30cca45348da8684a29b1a24589419d9c5245cc1e4819d00360c9c1098f210db649f2790c47708e203342488da29c5313d433e845508ee11c406684911c521ad46d191f10c022882714ca15184e07047144685a54630c2040c0810d0a0f2400d8015064e0ca48a686d71e411a1630484f50582115423b8471019a124434291a78c1219bc2ab8329257649e420892bd0255020604083c900360c9c194821325a63c8623b8471019a124434285f31b47469c31f864b11cd1a1629786850ae9020630484f5010249e4193832908ee11c42978575019a1244342c1b50b5a16a2040c60909ea10441fc83b901361a0c032845508ee11c4066803b09221a147908081028e368c00e5085a13a20a43279084a5ab19147cc52d38db613dc93e45a98b521a6a919d20b18a948c60e0925a833b49641e48327002a006c27b923108ee1244066819d0d6a18fc50a9233184d4b460b88520a59f28b43028c4ca59b19f4399873721ea1afc325828aa417129c90552c9894e11c2467c6b31072233c61952c784fa2c52962c1c125594b0635986e6a57b13d41fc814708ed4aee10990e2a34f19dc8d352b98cee324a919c1c124654ade7f381ed1d31329633b8ca4a5670b3415d419d8cee1b9c87a847108ee1244066819d2479331e0b88cc6a56306f491c509ba1361a52694c4e91a514abe06688d2a34f48f43738645234d1a1633086850a5e1a640da85a8a55b19f492d52a98cfa304493f8a10a54f19942d352a58bf61baa37ac6f50d2d485634886e71056324c34b84910b5a4854247526b84ce49aa951c6b5192538f60df883a99bf38f43fcccdf0ff14a661939298a23f13e488f50d3a1a638f2950c18302b9215606b8854a5370c9c3479299896a123a943c767250d4a5e249833308cd3c7635d8f1ca52717ec37652918d0e48f2947c4511bcd338e13e882119c54a360de909ca51743d4943c64505114a163cc8f62a50701a40a05281892a2bfa93fc1c1247149f6095927b85ca0aea644c2011911) (ReplayFast.packedGroup 6 0xae254ac077152a17342e985ad040617d4359867d0dd6205455589f9195628a2555c6b30cfa1bac40a8aab16f22e9c655c61324452aae13590890c6e10c48b74a9580ee09d42e985ad040619f4555821308862a548d78bab145a09ac6d44aab80ee09d42e982030cfa442c11686a10d4630646558aab0c02279c4fa849304de4042655cbab145a2f3c13584931b612aae2e985ad152b1bac40a8a2d235e42245d54a41821a32b2101c0771bb2080a4fdc58f10271d0c4094203858a080c989867d00ee27ec8da8b9d17ce310450f86b30dd61afc3c288150ece09ac5208b0714eb09f493182f3051606d40b580cd0aee1b5c0ab4a418b5a174c844842d178927ee101867d00ee310435985f50dd620545ce8a1f07ea09ac2d685cd0c6e23863098c3e87eb18241629214840701dc6ec8127262a044c33e910b040646d4376879718820fd460547afa1f61b2c10343f597ce4c5c6124203824e4c5433e80770f5e31042fa86eb0d7e1bb440a875b0f2e049c46784f90c12044c0308b9d143e30941358ccf19060e8c10186130bd230fc84185cd24e1080e30086090c7218dc21385ad07ea15dc03381b5045d01de0dc8aaf0406442c162802f024e01dc0dc91a509da331427d8f9d04262a2c4708f9d1516270e24a8db891df0b140ac805f1145080e55081b980ee00bc66284fb0372310c3a4867d04260b1409384ed0dda1e445fb842f221e05ac0ac845b00ce138c1d183e0837300bc1018cc509f601dc0dc82c5024e19f410984ed221623bc24a89c30d6636e4470c16b11c2055a4e1c495058a049c276914d162609f48f688e691df19f45ec8c190d661b9c87a842f221e2bd40b5920a83730b14017812700ee084c33e931318821acc37586e7105243d4583827d0d1206e434b46ad836a15e2101c67d040623bc35648f384fa0bcc974910691df01dc0178cc50e921a0416286bb09da1b9436e812709f628145fb842f221e05ac710809911470b9487c47498d663152356c2031885113620d83c484070b140178127262613b403b910b198a13ec22682130d5a0b3410182130cfa284460c92ff17151ab616281270576018c87c444d858a049c33e91b511e62e746208a1f0d6609ac92e90aa8407125433e92f9240232ac066876702ae05ac2268202866f1acc375402f805e0cdc55741df8aa6077a19bc077005e442c5508aad15161254922402f80ee1d240178337186515461a8839e8a9f09f48834337a5f60cdc2a88c550922114433e8a050dda1e5c162931902262fdc85292c709f6153c58a4551866e19f497d8a050dda1e542288469019a1e5c1628c552632044c477827b17ee429427d8b150966153e6ea854f18a50cde8858c1a805f01dc0178c25066e084c24a867d25d61b9c41590f50aa219143438c2d0aa6080a2a8d2eb24790cde8858c00805f01dc3a4802f13f5066e356878f067500be0cd802e84071a6c0dcd233051106862a985788337125422886b50cfa0b1409882a314821bb441c86e725be4a3c4e187950f2e0cdc1968469019a034453a811300b223bc13d89d911462c4c85284fb09fe047c259872b0a9e1ac498681b90aa2080c0cd81a094eb11448498b1294831ad48fe49c3892a1ad496f8ae691df0b144e141df86a2077a2a7d3130b9e0d4434885a7091e45748c7402f988246d435a8a410cfa1ad4376879708a2424c02c86e721ea20e43b48131054623bc583827d0d120a6c1449107033600bc2a74a418cfa46d437390f513fa4b8456f49fba21627ec35a867d14222bd444fc27d0dce43d493947afa216302a2a7c6b5214a1ebc84981670a9e032c984474980ee362c4dd910b22d64bd43a48a8114ea2a2454a8aab08a20eac99247499b1601dc88592f5137645ac54891a50e92227c6bc8a38913f26ec54891a5211a227c6bc8a32913f1144197932522a20eac3ca889f14814c862289321264942364dd8d7914691d266c58077221626ec8b58a91234a1d248468a36a5eb45ac53d8a6d14762a7c54292f51519362e03b8d8aa64f124c992c32f0856119c1ef877d0f8548ce0da9232a63f1acc96f51fd8be64c9c34491fca5eb0cbc675c68919d5362e8858d8b25ea4c945028c3317ee2f44249931ea64b084c9925327a64e181c2fc89d4a3fb114433e827d0d3220a43af88210512150c8fe532795c617ec4e65325892a4bac96f8afd092a4b7c9478ae7065e2b6297ad10b1b1646d497a4ceb99d6454297ad2f518854c2608f872d001d362e60589fb1836362c97592df15e927ee4fd86070bf228324fdcbd50bf627ea850d0a11afd270e98990e9257614bc00986d7263526ee4dd930913854c8e6418a8326430eac556531f865e4a3a98ed10b15154c6e0ab815b0172021298ccc8317ee0eac62a531788a2424a98ac6b50d663082975c6b325d54bd65e28c252292125c9474c9399561d9c144864b0c8a324a8dad1b50bf217ec4fe51b597c6181c50d51a78c960a228a4cbe7065e2f125ffc6b50d662ffa772c5750af6155c0e34077858a01dc98984f90c1214bc40f807d007e056a03bc609024e233c03b8081810215d2467c4f90c12005403e922e80ef01dc04088ce86ab0d546058d8b89322ef2582c5f52291233e30482c50a5e48240e38283056d2186582849315ad0d5624a849717890bf613e8689052d01de03b808180c2)))) (q (q (ReplayFast.packedGroup 6 0x4aec271851100360f149378d7a994b3e6467b4a9da21605cc0178d631f122a749758ca5145a427e58992c51559329697584950cee151c84f85c324fe3294522509f942e114484f4a9d953a434e162930f21dd427e33b89c7170227627c4c5f7259d358e0b9802f18322a2c2e192a89a8b170c9464a9d82e619dc54e92eb244e19dc5088c191516170c93f4a9d82e619dc0178a9d092a351451692cf1ac62ab26a2c173153a1254162812721c6080427686770d6617dc3738f890f820e8c2718e1f089e13ec84f4a9d858a049c87182011716284460c8a9d151607046a2417382e600bc8698c4ea1df049c95d8127003613b4662845b0a22138c04f90ef0789434e0b98a2f02e628ac846c6790e921afc3b38aaf24ca2c52515c6050bee28aa844c6790c0a070492f912f192537f633c90aa9a8b16ec6a290829b73125433c8c930dd64a3c2b391e89ac707046494d0fa20235fa674c78d0e110c163ac830499c709f48e24b818d12338a587ccf708ca0a3a54ec6050bee283247ec5df08d505ce47e8173005e30ea47ecdd9110a05cc47e8a1b153a4c540e08605255a2c0a47ec17311fa27042a385f70d6619e467448fd837a19e42df923880fb01f48ab41739bb205ca479c1c122b521fe089815687c7129c23c43e18ba2081a0b9c02f058a2214975817307c62e8c614810d17da3134553867d0dd21df441c91010dd620543c283ab144a1a3c217826b21120f8425a910b0b5a019c608857d05e64c5c366920e8eaf19ec6dc43e3805e05cc442875710fe19e408692eb07c6281c51683ab0f620cd45878a1087c719e408692eb04d60f8c5fa842f0b7e34621f1c67925d6043437487590a8e214c54183ab07c62c3c545487f805e22140b98679021a4bac6878a168eaf2e044f58b9317560eac1f18b0f171518562178d6282e737f401784f91c2a0f3444292eb174630a488582c5054631345128aa7182209ac33e82030dd61e5c3c281731afe044c4798b0c82e719f4375878504061e5c3ca845104d623fc47e84ff09fa21fc30a82f302e61464903846922aa1c2c10b8d39190617a43ab487f8dd61e14135887f0a360bca772c26f1dc9409e25884ba9dcb16fc31b4dfd8cf200bc70a888525d63b946fe8a2d138e151c674cce90dd137f6885867909f23854975826b204e1afc41c875b0ece440484690d30382420c11792630402019c6fe811319062c4c4ffc3a304d619e435f875b045e019c84185e913fe21fa6fec2c521c6056c13d8dfca1a719e455685bf256142365458c190b7e4aa2813c67925d6343e54b81c10d7e343c57e4ee58cf227ac5d58a650b7e49fa70ac5f5259d37be1378431076d367e2a385ec995b06fc6564d459a8a21f2442c2c5024e13b444288a29b171aec6cf92ba9af31acc8694d458eb61fea3abc26b0ead32b693188d710f932ae35a86b31429224e44982ee991309f454ac1c114ff3e6443e43b7876e18ea53cce150c7529ce35a86b3184d27fe21383f08bc31ba42a385e091273514145481f8a921a2c309858f83b2163a21ac435243d1f0e0e08dee87bf0eac1ef478195aa27d49188a728d5b0ccc94746a187560cd48a891030f86044c3c08c8921c50fd62178d18821b27fc92c40778cf248e2017c02f021a4c72017c10d154200bc093810d00ee207c11686e107ea173435085d30d59207e0178077058a049c98984ed198a207c6ec807684071acc94940818d0e224c67a402f805e043454b402f840629e44678609005e0b142e98081242929e6017810d22162a2c10185d304264bac08682c50cf620e48809323040e044c3659214937f106c6f04203840600ba477c4111bc11ebe89d87988407043488582030dc208b45458aa104262a5c53b87af1505080e47785cd021a442c101822d0d4226fc5504a7584d620624dfca8b0d5b09d430e8aad138e29dc5328aa9092609ac3099026840723bc2e685ad021a442c5508443042609d430e89bf0d5a295c53c8a7f0cf6080a477cd8b11dd21fe135887e91df23bc0868a8291df04348858aa1152e1ab654583cd13761ebc3568a728f5f124c99046ad875611449938a7683731994272410d8372376408645818d1a139614f8dfe84071acc3758815040610bc8ca4203840627b46558a00840709ac84486370862184c5d7410d80ee0b1454a820309da049c5558665242a1b2c47784e5021a15f2101d2eb152a080c33e80772216160453a908d04261afc3b386ad15fa4b8450b46ad8aa64bac10987af0cfa1afc3b386ad07561ec42bc81b524c62b641978af48d5b19f435f876715ce1ab49314a758b024bac54a82030cfa442c77282130dd620e440a874f1af2457433e82130dda1e5c35f87670dd61e141628451195a2fc45148ba716224c5c1358113262629d2656c67d10721d3c8c7827d1959463e41c874f1baa32b66568ae6a2bb2f7c6168a17172610bc30992d29dcb233c3048a951dc943e630490a5999e15d22c0d2eb152a080c33e8581211a084c35f8767145a4b84589509f88d24ba46dc508d8aa6388630485748b03442c975867d1b16084c375881518322eac5168bf518a230c4589826b085e1a2c228863b0c72160484f4d8b8c12233c04083f4903f2aac338866509c6106c1e280152636207c29786cb11de12d408084529af32f646008c15195b0eac67a4aab85ca) (ReplayFast.packedGroup 6 0x9c02551e9807244628ddd1bb23ad342e33d8d0a9bbf19e46ef51c584e2027a8d7c4ad0af9469606b91d6a31f130c22950f7a1ee475a239c4b908e532ee65d869697e717d42ff8bf2a2bb0864127515784620bdc15d512f80be01941fb5109858a0b949834085816e0212566c2c903163172430cacd10c1440e1e48002a1df155c0e1857695af2b5c5d64229840a08a286fc50b1981401e7e88f0f0446401a869c21d05d9433e35b86b316e1428635a86b716b52dfe30385fb16fd427e030806321c54236367815ca1130b3c522501f8dba44840ac417b82f6138241ec02d10792ca65948b2d092e2d12594c49516513fc61e48f838aaa14ba77ec1d9180908262f48208959b4c4424c8acc8ec31d841444ea59d3640440f68fe89c6719f48d24e2f828a051c0884e1f883e0d5a56bcb73059e2c52566cacd15a2125456b4df38046012a6c0c607045d358e0dd9108979b2f347358f831f7133fe0dd81fa965312645944cf783761aaa1b2c36506fe3a5250ec9f1092a27ba4fbc9f7143a124c5074ca98cee47da55bc45b156d2f366548bcc888b10542224ce3a03e3a940f68ff099bf10ac2924cc59fd23f3c0f48e9a995307cc0f38e7699133a7480a81ed1fd931e63f5815a985f0d546174c6d80fe31e2579c67d195121864308af2985f2f4460d84931885305e0c28538979b3f647c18e88975313cc90c4b3d8302027a587c87d1fb207c47444acf89f22d5255bc4ed09b927fe22e832a939f09fc13e8ab6914701d40ac48858bfe346243ec1ef03f239da3c0c5ff10cd1ab6137881885e3080c178802f09e61244371818b0a82217421b453fa19231b41dc90ce85e3442c3568e1505e21e0451686790d66151c50889c713b2285c3448ce285e31ab41018e15110a0bc4975909e85e314fc17885bb092e29dc6448ad88a7f0b140178df3030a10ec29f84fb110a0bc443e8113114521f6359867921422bf443e8a9685e316ec178487d8b763222356ce150d5a423451746ada21621f470a8203145a00bc36f84910d1e15f435685ad139e19e458789f8939f26f44e7827d13fd0a1e143846a90fb442c01786df1c2a080c24884ab0d1e4bac2be86ad0b5a2b3c43e8aad179e07046c0487d892200bc36f868f0afa16b43568b3d038221f43fd8767051e119470f4b3d8cf229dc587c3331af12b3e2d682f11831168e34885a2953b437c1444a898a8e38ba101d10b040528ae20e929484071e0410192eb1ac51e06255802e8d431acc60c45e7866a179a101c2030d4228ac32e802f09e60b1435d87810c1e1b745448c1b18664a3c19a8bf6951300bc371867109e60b1409384e300ca228a3c0c02f09564bec515865d0cf213cc16286bb0f0230cc228928f0dda0ccc3ca879708d203340c2815722ae044c2678c8309f60e8c54486cb07de10ec5e84a8989e61b741f68e328f034bec5158a0f15124b1457946a1805e13cc16286bb2432183c01782c509e61aec90c85f309561a8497586ad0f023062350c02f095a12ac16284f30d7648642f986df0cca15f42d6827b0d5a27fc54e86a108a2422466f833313f11a863508a16953b2a5c2288cdf066629da4ffc5ad151606fc53f4781986211443c046ad89e6061458746a1838227fc0e086b3255a2b3a178ca8b19122bd2101c679005e080c17884ab0d5a4bec3508bf3185e0cd48a887c1021a1b9a350c20305e21ab401784ab058a1a82356c20305e2306a255c50b19890bc601784f3058a1aec3079218840700bc54e8a2b0406434c2558c17185e0bc421d86ad179912ae10190d3145600bc60d82f1087630cc2288cff17a10bc601786e3031613cc59e42038e9228ac33c802f09e633dc60d8203175230bc22886e70dd620e494787c10f0a44041998469179a0334255843b1dfa4bf41784efd88a213cc08984cf190613ec1d18539028a0fc2101cc1b1dfa11441014efd99ee30ca70fc6791af11e0633c8de706661e02652c4f30dbe12b40c28540953b00bc36f84ad0d760b142798db3243206142a083ed01de455a4ffc33319491a8661986a117ed080e5178bad0e9228ac33c802f09e609ac54e8c3304061bac3ca87970f0a11a406682f10226134c4ff81c1155d35160b592dc99ff0ccc2de8cde997317442be4b0f8dbe12fc67f4a9d858a4c3c017812721e6027c1dd850d1c3d179e1998bb2887f10ec2f342f1858a0ae41788156886f10fc21b809e8f873bf4849402f8f8600bc61d8173805e1f0c626910b02e61f0c0178b0f153a19dc5538a250376324a587c5fb14492a7624a8c108f8743bc6208a9d0ce22c3c27b8cb90f852c3e6a287c321de2c3c8778a1e961f17dc3598b0f258a2baa877ca9d0ce243bc27b91031973124465c50efa1de05cc88184951831440e8778173220628b40e090a71625440e55690efa21635140b987c3092a28442fb86b3258a2bd23e1cd4502e62a7413d87c321de27623e1c5f70d661f0a6a2c9c7148a05cc3448d44a1df17dc98f50898d6609ec3e14f99892a2a2a3e1c6790f852a768858a9c9f131acc97b4d7ba5aa15b22adc6910ce615662ac855a953b2a7462081731af62a747c44b0f8bee1acc33c81c10dce43d43d28b0e9f1317dc35986791816287c37390f50f4a42226bdca9d154135162a385f71a89358e33c91f0860b0c142b64cf7858a049c22d8cc509da)) (q (ReplayFast.packedGroup 6 0x74424a89b283a3035c0e8867f1365074624880cd04fa19fc08882a105d24cbc06c80d70d02196432a86d50d92196c24b868910a20a6414d82cd03a207641878d271a06266471381c91a770d44906932d23892ee61cf874526522ee2693c6c90daa19fc150830f265e1b4c2a086f10a75340e6358d03241e34ea5dcc67f1772125458a4c5f8c9e0a225dcc0cd0922044406b867f05420ba499780d90da61b24583853b09124ccc9a38d27192e384c055836b009646b40bf47bb837e1eea1cfc39f0d062bd21cfc68315160e7c46cc67f0d06306a1cfc27d092203343a2932f0cfe04441509329268638ec46c86810cb2195436a86c90d06196c24c86890d2e20a441788270ebe1bdc3b4829b05320744166830f24c6123c62f92d7238a105421185f5241a2ee42ea839ea5af06ec34086832689317e36486d5061e099c0e886590caa317c77e92d70b553bf6340867f0ba9317e33a8c5f0dd5236634086590caa1b54364867f0d06196c46c8c0918062a1424782a115d609f4344885105360a640e88efd059a48341878423238a4cec5044e3ba6864ca434184891c76302a402c6fb100938ee340867f1a4238ec9a48d269c773484340867f0a3238ec9a4c3850bb94d0e24886c90da614ec28a86810cfe12249a185dd0e8a4ca46938c971c26008c055836b25f34be4025534389224cbc999519d8156012a3a2c74508ca03e46e14e278cfe1a0c8b580d7233a267424b8e268e8b4d349a4874526864ca428e80f91bb637341c993478d0219fc2ee4745a69a4d2c994934726a61a0401c81cd034a07241d7874526a14d4e3408039039a06940e486d50da246e41da824ca6a30d6407c8dc31b9a371428e83ff09363d8c9a7d14f0f914d3607c8d108e8b1b54368838d0e8a46e4126534b81f234da9a4c4910da61b242a093290d0219fc9a485dd268d4d269948393268f03e46ed5345837e282a9a1c6810d06300c0df8a84a68306fc99fc5fd0ae61fec3b391a721ad35ee2fe8d7aa67b0ea4937533b8c0a464a99cc18b0a75389e5db80d712dd34862488d211c4e347299bd14f0f1d389e28c851d1c4d4cc61c28e00934b1a0433f933113494cd6340867f154a035c4d25197815e47b26bcc5f71af12aae0958aaa99771a2465d4c678caa196c633809e987319fc341916b0d0227dc0e08c0f232e30e2999c6d30d9242442a053318d021a0c4c18495132d4cbe32e86d5213e0882994c5bf26514cb6211848e89931b4c36a84c8a653172424893290b5a033436986810cb2195436a867f0cb6171c5528bc711f6035c4d2932d091e4cac2d085a7084636f49978b3d02b94cbe05e80b7073d4cb61a8932b8d0219fc62353298d0219fc34185bf0b8e303a92cc03124b133fe13f82050559168e2d1920d06a217722c7c68b0b1d1bce3798cfe8e871d0c3ae5279859e421c176820124950c9634182cb0649135619384d524f1464e0e08d7a9a0b34148c943c987560f248365327841e0af27eec1bf1af53eee35a86e69d03108c6c14a7994f215ca737cfbb1d0239ba7ddcfbb03da07a47e44fbb9f7607cc7ee5325808202b41298c5aa6471b5c36c8158a6431a0c35c84e90db94c6e36b86db04991e9e18c83b30f4e0cea042c0350109426e077847899d712546754e419c82125c84d4f5b8d12218a771d31b1eb63b8a98fc6090af54c7636a86d302ad4c6e09c8ee29dbf04e40998edea05740ac2c38fde852f1a2c0ec8296a6334c647e8901503ce3fb298cd31903ea07ac7ec53199f8207bc7dc4ce18a6e031c29d4ca78cf61baa651cca719c204e46514ca7826e04cc6534f1f802a014a776ced71e3e04d47944ee39dda04cc771531386ba11944b54f5b826e3d6a623c5c7188d4c460dd81bd154935b66b6863aa5cb00e49724c478b7e16d46234841814a04e469c884102fd36f66de809e9df707b477d530f804a012a984c02100d54c1e1648158a5ff131c09552fd9b4a08428a2c25722894be697c8704a5f709843d052f98e2e126a97bc02100954bd614082aaa5d31c7438952d5807207340e392d38c1615d2967c6df0a8120de0598836a58f154c2e68576835706ac0ee52c5a57e188a423c363108d147e20784030a3d4216021829a9af742143208d7aa10b421434b4b818cfa2e028fec6df23f9409e3479026a56319b426f84e306521132954c4c1182d47668ec85ea9a4b0fa469244bf8dbe12fc2be5105a20a133a2f0c6790bc14a4e2c685852081319e6338413091d458e03080c722c54a3618c8033001d1a9e353844aa4ff102c7b1527181862cca937c405063a0d0a92fc0cb02be048292ec51902c6459a391c0230e45496618b835d248b119419c52398722030c2938444a46702f420883e9010600541e1510f885e443a913d2270f0945a62749168a41f05849075231837e16ba3d8c5ff0f6129062768127058a2902916c2cf2429489e3b99214a447035c469521fa55e11d290ac27f0555483e0558175235a012a6b6cd6d0d2d482e25e8d289d2b39dc2c68e94852f0a041678296a40f449c2974df987fe37e28fec68f235d2b3e03f8ace9b3f17dc6cf45ef8dc617ba8fbc60d235142c605390b09b0b0e146c24c65814a319286fc4e721bd43be30590eea3c319f49164dd58d6637527b6c67723c10fce0af8f6c829b02f40a643f187e61b5c1f851ed86e6) (q (ReplayFast.packedGroup 6 0x12ea435c8a70b5a1a3425dc4b5221615f425d86cd0d9e21ac98048a79bb21a34032806300c216b425a857d0d9a1b3c4408887a4fa088243bc1f103f23cc2435c05f00220184074810102b11aa6160909e8b4b183485445859c2206e41a885c9118d08163008d7283730814488809d013236f40dc8011002e0b9411089a504e6071c2c141b9844216b4031806111f606e48b0458383e207e40fb8fb689cb1adc0b892dc857b45d493742a58c1244ba102c5ad0b4a08146f48205054a018c03085ad09ca08844d282bd05ee160c3328dff120513964418204854b02640088053054a09e215fc75f24c50a962d68e0f1c2108162d68205054a0264008805305ca383c48842a5854a081403180610b5a0b948b085830cca139448142a5840a005c2d681dd00c6018453c9160840b23642d68901040a1614152822100c6018415d86a90db221aa152c8d912121acc45e88a100c6005c03085ad1206078443b82a511620afc15d89a5110e19bc36c88730aee17ec0da925a854b0a9416785871cf121de642858718dd161646c820510ee241c2c1c09d0c4a005c0f085830b0921de04e8621239d0a9603180611d0a0a9472d45838b0e160a435d1291d21081643588c10b5a22d410280990022081c029420580be018c36586cf049a229c43b890d059e09ac10248b58b5a22d403180610576269436c86cf153d230648088c0953f0264008801700a613140e38d1290d7240443588bc920323ec110486b91421a042d682e910d622c4167890090d7027404c8dbd10d6018c03082bf134a0a84338866525ca4c62480c2e9013a02646de85ad0b4a240c150902a8b4b026404e8dbd0c421692102c2051ff5236648088d894f319948c046a980c6018415f86a9254d240604e80991b7a2a7c2d68a79120112fe04e806500c21a3c25f857d0d9a05ea54fc68d120316d44834583813a188c00b81e100ca39f40318a9f1d06160c4804a9f9ce617a47414a79813a3e3a50cc13502ed23ee031806111f52696031806105860aea47dc2c1057523662df88fa854b0a9475045859d6a161473d48b789ea449c79048518d6617e437548058bee32b23edc45f025231d23a2c5c11c8117662e18fdc8b23182c8d444c9849e10a605d8082873f155c0e18f20867b1acc2fa92b882e7325c0b98e2a831b08cc8df417386ce384a0aec0af015a369a06fc6810cfe17746ed40dd82ba4ca407a8ddb073e057407a80f318f6008c9948ddb092203746e680af00961bfc382914f0e2e037c232849b0a2e375c0b9818189120e620b9c6810cfe1764244857f068e371206fc15d01ea370a06ec15d01ba0634248932f18cd0376997815d01ea03cc63d93291bb603740b9839f0302373405780df1b8506060ae81810922319a06fc13102ba03d40798c7b00464ca424887230096002c06587010e0a33b4377913b0e2e38bc19c833d01be127465a860323261f521cfc6810cfe430a0b9c15d01ea0e7a06ec15d01ea03cc63d802302e6064405080b9018e32d46e6837d00961bfc3808705229e44ec38b80dd073f11946e140dd82ba03d40798c7b06fa037424d8ced0a2e04ac6eb84d9091237249378dc482e71a04341839f18224ca40b9839f085235ec1cf88d888531a0434181bf18210e7e0b9815d030a1a0406b839f075306fc4d3439f82ba06140b980d708ca4ca4340933f134d074634488b724c505ce0ae80f50d06370c2328a8a82bb4ca4248839f08ca057499781d082bb0e7c0b9815d099219fc341916b036a119424880cd0e8a044499486550daa1b4432d82a1265e0ea4998848f082a47141248251017a428a1d4c491019a1d14997867f02220a841cf817302ba1324341916b08ca0ea464081f3069e47146ce43a9873e05cc1d4849515410ea6248867f02e61a0c8b58745019a4cbc088839f02ba13241ac81b508ca2a7c64081e903e610a428e8d0703c615fc1d444298cfe0a8436a86d11a3a369c6b587db05ee06ac67c8c39049d0ea628e80af0852345c98783a906911326340867f0992125455281bd138913263408a99037a27020aec39f08ca1a040ae84c8852b17f41378a7882bb0e7c232849126524cbc0ae81d1a6664d1c700415d8e8a05cc1cf81d102ba04c424880cd265e19fc08882a108ca195436a86c90da2196c2478295194604ac28891c5061e31fc126429582621a046408d3d231a00f450c415d88ca19fc0ae8927092a24b20aec0cd0da61b545dc815c83a305cc24880cd0e8a0e7c99484650cfe1a0c8b5933103a228ec54f86890d022a641a0932f02220a8436a86c9069e0d448e28a9b061e07642a282cd0b22201414a41d1891234820b9c39f08ca1244066874526521b4c36a81d102ba21440b989a5177301ec3408d3d190208f450cc1cd1b3a068c0f68d60934b1a04264c1c91a7905ce248931d0daa1b4c0ae932f0cfe044415086810caa1b2432d89a5061e30e450c8bb9091e132428881730fd52ee62448bb898731b4c32a865d0daa196c8e28233056e1fac28884dd0832123a4d2c67f134a0a825dcc681143212546909331187128660df81bb1431269617b81b50daa1b4463f8249005e0b9a428d32f0da61b242a0853b017a143c04f41d1977212443a2932f073e035c99481d1134a125c428933312ed214606b8850934b06fc99a4851837e26920e8c67f01ae) (ReplayFast.packedGroup 6 0x2db619a915892f3191c84e48fb8d9a0fe2472c2cb02ad23160df924d051115be46b856e8f5317f42ec47538d122bf238dc06504f3106c04f421d84f23c0c77a821d1dfd18662fe8c3a890b33b41b98eb2844f089c1f3c20d05110d16305852e860718346364301880205a43d042db85920c3a13cc2791ffa088c7e44279844a087c7df42778d9a42320ebc3e91a2a005492141d5816623920bac3191acd04be28d85068013002476281e30d2209da004c009025e031476082791da2122476c816301923b5420084831dae147467c8e4306fa45c40ba80a10082075c16d835115a223140ea42db960224140eac1d50f41075e004812f018a3b040648ed504f23b442418ed709123b640ba80a119f2390c020857f12f23b4c0eb8d8e84f305d48a78009025e032476a8cf91c860d9c1ff8d9124de0d2476e8ed30afe187a13bc175229e002409780c91daa33e47218ca1193e078c2bf8f23090e3b446ff92aa82eb1bfc004812f01923b540508cf91ca2390a097cec902ea04bc76441759d8a33e40f68e42801305d47628cf91c8607b40044175801204be67c8e4303e6341a004cec91cb23b6c004812f1d8a16740f1412f825e3b2c7648279013e088417b88fa825f05d4763819904b633e47218ecb025e3b546908ec9001201041fd841908423b4c76e848500b6476c3a9827682eb33e472181e916d904be76482791cb23b6c0048413070a05d476e90a31d8e097c7238d85079a04bc18083e71da63b3c20485e906320ecc3d4871b0c3100260978e591942327c7688303001205d476e82791cbe3b3c18b8cf91c863b3c0138359081a0d14908870705b5122e2238e470896183474b4009860600248518ec680133b440978cf91c863b546818ed31a263b1412d848b0011344e1818dbc9a074a54181ced1025e0fec1818d268c4706ac894824e860733e46898e428603328464f82ff1d9504be097827885b74674181412fa53a3b1472c8edb1cce3b5409782db1da2351c763805b04b6340c76783891dae0d6467c8e430c460c026a3c34f21450b6e94e8ec50afe0b6a097d29d1d8a15fc0978ed105b7163430e8edc825f39642bf929d1d8a399c76a8d1f1cca107c09784211db904be76c8ed307fa017469082e919f2390c02082631a8e3b340b491db025e076416d4e659cca027a733c57f1db605d476e858d1da2104c38f83851ccb00641ab4e5999f2390c0f881f71a0e3b12707c0c31c1d2db67648e411d8509de13b821b041120461ff835b102105d65b680c31c8605d47648edb082e48740f68ec496db3b6c0ba8ec9082e2db476281ed1cb2390a5b6c5991ddd05d676d84171942327c0648b6d02ea397e2238e471d96032448d82ff0c1a09da0bac5991d8a33e472183591d9e009c76590bb1d8202ac8ce817503d23b0a723c44709e2112a181c3031d81363e0b18d8e9b930bac0be49799a3e390c28b84011a423b3c8f686230dfe1c1c3ef87270a061f8c26383cd0a69188e1ac85171a42059c0b18ebf1d8201848f687070e4e397c20c8d831d920d4420c862d0c463b72180c0410a2e100469087a10f661f8c72f83cd0a6a131c08a417586023b341308e471d8e06647238ec706023b3438287150dfe1d3448d897921760ba410d8ec123ea1f940b082a31d7e37240ba4d279a4e3b0272dc433079a396c29a4e5f9a42109c7698c7507fa10ca72dc4c70a0539660f381ef1d860ebc76d4e53815a012a104c25f041139468f68ece9a4302bc0598d209c970d6c4224e47846225e2722cda5043134867608d211c85344e0558d129c8308c413b4e3b81924702717c3fd1c4f0c641d94e1187fe1edc8ba8f629c1f0e1c78f90ae9bff032476a83ff0802340c7684dc9826204a26e0c16104ae1e826b9c05b04ba45e26a3c2f71d95349e8f7830386063b2a690c1091d95347620683489a0f44a476144d588361352681c4891db1122e76584859a06057c0b18ebf1db212142458ca1193e341c7918ec49a2f0a8c8fa4d0789123b4407c8e4300c2341c76e8b392195341e206858d1a0e344e62b8ece9a0f02ac681c0f51d8133e607c8eca99db33b486e8eaa99db0d6c1b08eb691db3b8c4764cd383762a9a665cba716de0b3c5884cb5961a2e8c1678b6a994728bc50f84951421322624a8a5d092a035c4af4c859712259c06b8a6298eb31d47a883d51da931d61ed83cf1da5318e0768c631ba10a9e34082a698df351c06e8cca90d3028c4344c67807603a2631c0dd19a530e606e8e3497733244587c0dd18c52a7e0f28d9b049d29e61f4923a934b26947e88fed03d23a724d2c9a503e207ac73549a59f7207dc73b49119222269472381ef1c8926960f881f91ded24467818efb1c9524365878c88920f3d1472f8e64920707ac0f88e7082f7144c0bd809e90ef394c43b8e5903da3cda43bc87703de39422c1ce6f120e160c4818e6f120e160c734490995ea2d3c1678b8a920f39bc0fa81f703d639d2481c1ef1ccd240606b9247220d23662fc8f88918f05c488e41b98b8e06e2460c2c700c2455c11048bd897a33ea45ac6030bf223e2458c42f0a49229e06b91068b0b18242c248879b823bb2435c6d7230d161627a912e897719dc96e41b9837216120bdc6b9013a0194030817a837306e400c801100c6005c2d6886b1ebe12c410386c10d9e1b8425f88870d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2405a811f085710ac4b448958596086c7d3813502be277c00f802901d23d22449c3d107fa049209dc13b0e661cbc87a91011f5921567c3884a8d0b035c9668e6e833b067425786cf0db6067486f850b13ba14dc8b1853a877b033488a419d833a0b1c16182cb1126116c36d8a6f09be13ec34289cf1c661b641de8aa1125e29945298a8b02e21adc4e143bd877a267c5b2889518150ef666086b716da1bac3c28855077a2e2a5bbc1f50d2d2db64ac89890d6e125493388bb1e564a4432181b50b5a26b46f38e910ace3b725abc267048d2d062548d0894df0b2c1618128939f26cc5578b731836225635b8894920302940374523859e4bd2215c2cf1289067616582c3033a04a486f419d85860b2c0ce8893058e10ac52982c705860b2c449819d08561b6c0738b4f08562c9c36d842b12b2116c48080d7259a192c5a08b65051605c48bb87651d9e0504089879b07b6148c26f490181ae4b3433e86bf0dda229c3b3879504fa273c147890115ce45dc0da833502263c0c91a442b8d9e1b6c21547e996f60cbc5bb442b81ce29bc49786b708562a2c33d87c3154110ae52b8a5d14b219ec37487590856295469683e1040e297c53085ad16d910ae65387e90cf60cbc21584931a16149409c87f494df039c5374b2392b6124c4af4a6f8cfa1adc3e88a6f117620e43b48969075225142e68a7f852e26b2537c27f0cfa1adc45386bf220e1e2c72683bd9df62424177419d8d9e1f4416382c30596224c25a8b230db606742e68eed0b5a0ef45328aa114fe29bc77f8dee94ff19e452987c3125d0ef62d683bc8eaf09fc0df8a7e877b19f486783bd0eae30ec6268bc904de348a3abd0cf1b090ef66c28ba2833b1b3c36d8eed16462d5c1de868f08b60d5c771848f09f604a444090cf033a29945c58cad12d10676867819d14ee24bc5458aa1092605c43ab419d874619f4867819d1df62424403419d8cfa433c65689b1033a26b2656c67d01ae1bb488387950ca209fc2348b3709262d9244ac0d711292c8e36d86cf1dda081c2d68d2d164632b433e90cf04de3d147af8d8516d53d7e137827f1ebe269c1d48a7e9ebf19f42728d8518753d164d88c4109ca2dc2656caa70cf209bc529892f09ca2a82591ca65040e16b46968ac9219e2e8c65681bf11762c8a79bc5f517a93cc64d88c4124ae306278fcaa124a6302a78ecbe712fe495c5ec4f038db61b64958852e9d9309bc2188ec89dff2a64494817114bd3bee605817113113bde06b899e9c5343dc7374cc192b22d3c92b8b7296c317d45b04893858e224c2fa8baa91270b0c1658e290db6330428585f511253bd62fa8aac9ddf17d44a04eed8a1633025a5c95501ae2d2a449caad188226c45b88b13183209f40b880d7059e224a775c5f518991a1636d86849dc7426c0d7426184c209747eb4cc18252330276ecc1124c2269a5a3ca51168e2d744a9925716d13486072801c9433057c50c47db804e34821dec3bd0fb508a62fd82289db7016c99242f18aba0bc2101c55d04053b660f68d8c9daf10148564e2f879e38ba760c4bd1d813b56064844a9d0b1b8c7424e4b87fe392a1e0c05f07813b4e05192f69a4b10446924ecd8266497a00cc0191d9932860a48ca094ff17dc53f4c938cfa324a6dcc6b51b713b4619092989d9f19ec9204a958bf62a52766c011221110fe278843e9d6307240e681a526353a9e01f91189433029450c4ced843e4c2217dc06121210bd617a82fb0db912162428ced06d64352242c4851d4e0ddc1b78eb09d4f41a41be8ea6890b12148354ecb87263402682c335092a341210ac6b909da0852764c171227d3b1e13384270c753b16017860d1e39066e2a2854d03353b0e2ae85d49d83039423a4ebf8bfe4c2a75ac553238616826a0c6e309e60b246a04d719ae21a5a759c4f321f921fe066887e9d430d443488455091d3a1627993389d0712e486647ef892e1fba73ec60d197939ee30086e69ceb1a047ff4485890a41ea739c5d125c511b606b846c9cdf035c09d456d8ada235c1464e6b9866046c4d94e6998a6184c62a4e6789d618241de83f68897105c2254e4d9716035c4b44e438bfa25826ffc069212e08ba40fc5b5103d0a3613f828c9b7b06fc93a88528f8709bc27245eb87561f0c2f546158bfe18525b6c54516d9339633d8ce4938f36f47218dff1422271c4fc85d31449271e24889c705af1b8416b49c784ea16b472689c69ccb1a2472fc67723a939662178884876f05c41db4e519a321bac28e92d89c9b15740df8e4d039234ca726c1bf0bfa19ec37486e721ae1d6487a84651c9a214a721ce431bfd36160df8d849c8f1adc14088209c8709bc6ec89ea8f571eac2c74dff8a2a328a6dec49314210a1e3df867d050e20826c8c02d06724ba40364d858cfa1ba435f87590ece36120e0c60503821fcc3af8d8598be15b26b4c4b51bd92a7613f8a9c9a471acc6914175881205d26b3c6e31dd5351e205851906864d3c24d408f8f321c041a1808f0095349e20385190a0534861bb925d235a4672689c837227a208a391c0cb0e45341e2038d6882af056401d81568ad71b9c323856a9a0715d42aa922e99f3180c2fc8c4c994302e464fc03b010515be0df856f051d15e666785788bc317dc2f04c6d8cfa42aa481c9031ff23f540f48ebc9207240c74181f71f79) (ReplayFast.packedGroup 6 0x5c42e391391f4505be36d82c705860b2c0b2819d00520334248847902de2d145a1894d02e21ad40cd826f0975066e16182cb019a1b6c2488479005205bc52585f5169505be24a895101ae293a067c6db019a445406782c3059608ea0b2c0cd128e291c06b91151631033e34486770052067416582c70d6e0a040b281fd191205bc1ac91f125721a6419e85ff1052209c3df8769047e421406780d701aa296c43d8a5f14ae11448a88caf1c8e0c6c0cd8a6082df0b1c165802902ca07f4644819d05021a2433b8699067a20a441388310ee61efc3b4879b210a08fc06780d701aa297452d887b14aa046c22891510ede10c497a82ad1c8e0c6c27e84ff0a4a0b540cf816f229508fe16582c712c907f60ce82c70596059435b80cd0db607f488a823683fb1b6c1638677092211e40fe88291eb507f637585f5170d05961408689059e059433b86b70dd60a6437d876d10661e1c155869682cb0b3c14086890ed60a62014c19d05960b0c163821b005208fc0fe81650abe194c36786db0922428406688cb1c661dc42878689059e0a0417086d90e9626544e1898908a2119406c91411f020fcc3bc854102d632ec1778761100e16b43c281b5050e15942a18577134d1de628a8427087625fc2ff880713be1fd23a5c0cd1196143c16782810e961dac3c288291ed9143e16784910db61b3c4978a971516046c28792f509f61dcc29d878524351dc606688cb155e306c06b89b28ca7059411f855f059e0a040fe819d0596194c557828b0eba467c73592f48ca7059411f855f033a0b0c85082cb0cee194c3b882cf125e2a5c08d92f50ef21dcc35f878505551dc634482cf0d2e20a43b992f5125e046c54b4653859e20022afc16505861b6c0fe877116e61a242af8a5304fa43ac8c385c5166d157e0b282c3059607f43b88b73033a1b64719868921422d6c5298959169e09f4469845121d6229c3ae86530b5a157c2a1857516d51dc616182cb019a232c11d416585860b1c165819d0052059455f42ab8c5e0bb20b2c6cf0db612440b241fd805212440ce82cb05860b1c36d86cf03fa2afc0b2cafd128a291408d816523ae0aac3b288eb0a75059606688cb02c90aae27d8a4504fe251457e811b23ae1d74880919f099e0aac22890cd121107f611f819d059607f41678a63125e2a5c08d877125e9298e16791fd14c609bc41d82ed07521e1c2e6876d14fd298e167874b0f0a47723a5c2810ebe1dcc14592f5019a046c4658a6283fb47f42d6823f0052067416186cf2142294c33e8b271a5a173459b8b6f03b209bc0fe85f516e107f635f8d190e960df40fe4b2796d619f40df926321ea256c3734b25977a25dc53b88ab178129be2fa8c1894c7300406b8a96939f17fc4bf49c39312125c4bb495384022d5a4a4c9491a5a1c644a94969802a03a24adc5fd16d508fe11f802909224332473c2c714c922562e68887970a1c662fe8d84847f0b1c5c580290e32124436d86cf0a7608fc16382c30596067401487191726124436d86cf0a7605ac10d8895110e239c5928a63190a447439990f52349239e24b8b1714aa22ae08d80d71c51225616180290e32124436d86cf19c214dc21c8221013d221e4b3849712b51c660ce82c309f60b2c16387188a1f046c228850e8e332b244b48b2714ca2e4c5c58e4d08a2046c26791a10fad143e88292f482772ac49118a46805312bc36d86cf00521504161819d05960b1c09d823f81ea36ca11dca5312b2035c5a74165948a251406b8af482771b3c17084af0db615040b5853709f6450409d8b27157e294c5b9895904fa46ac34488e7019a08ea09dc16b095e059409d82cf235639ac7c2413b82d612bc57e8a45128a046c7c28f7b0276040411dc0d7119624220b2c4af02ca04044658237972629945c58e4d10a905967bd90310856046c5c94029858606741659141095e00a47bd82c3033a0b2c8a08029095e059411f8ee904763d940158515058e086c1708f8501ea3d840b089df01de221a0b2c4af05860674165914100523dd47bd816501f239720b2c1f303da3d948948f68805312bc36d86cf005214ec0b280f520220b1c48d416585860b1c17184af0db61b3c014853b0a2a0674165850f246608dc38c80f501e6411c12b81651d360104056905300b2132c20381148e334194830900902ce132c20385030e323b6c0798ea28a1f1b3c25786db005214ec28780f52061143e36784af0db600a429d8113033a0b2c16182c70a1e225407590531b56132c215894e912b143c36784af0db600a46709165208d143e36784af0db600a408fc0f50a7500a62578029023e3c342578e830a52047c16586cf112a319c088411f8a2a12bc28785290052047c45580ef0012090c11f8f2f03e63d02455c2cb05860b1c011848904420b844e18133015622ac39e873b0e06455402582170856417c1b0905c93873bc405e809e9157057c0999166823f047c25785290052270c06582c3058e1cec8aa89cf026603e41708e491d4608dc4558e86823f145425785290052270c4e7815f026605dc05880f9023d273e07c8e62912b30ac21f91b8823f392411f8e8e805314a474184af0a2a0b2c16182c70436225408f813502be277c0148021138703bc07c8e56823f019c2948113095e0b847d5816501de221c79480cb005203e473180a300d6)) (q (ReplayFast.packedGroup 6 0x4fc014819d05861b6c16983e10fa216b42e682d516a22bdc60e82cf05a10b560b882d516a62be413791c723760ef45fd42d58cfa05c42fe87c31bde2caa169c6cf149a2a3435b87d1147217341678a8f0bfa19e4927413f858e0674165813f12ba249405389930586253c36787d11272173416782d1131907f61378431227d04fe36782c705860b2c01480a7027e07f44a889271276267416787d10b9a265c168c26f1c7907f636782c705860b2c053813f0d6a07f4496891f123a1f4416785cd125209bc2fe8dfc83fb0b2c05381fd12860b2c05386cf058e0b0c09f8957059e19f435a826f21560ab62fa89ae83fb1b3c16382cb014e04fc1f087d10b5a17340fe42878e3224f20fec67d059607f44b8826f1a46268a0fec6b50e3104fe35a892112ce1f442d685cd027b390c6c2896081ab1a2487540a7827e035409e827f0d6e029c014819d23ae1d74880919f03fa0a1c15690eb0c861d4c08d91071932134c2f28c40855b171409f4287a3ae1d9c419908e83fb00a4165899f01aa029c09e91d70ece20cc847813f8db6252c06a80a7027a07f48eb87650e6a04fc0ce8287118e0ab2143c0a701aa04fc1659249027a09fc35b910723ae1d9c419896b0bfa260c14384bb13090ab69248c00850317f45c241fd858e04fc06a813d04fe1adc05386db220e07f422a918709521bf42ff8b7483fb49245c5413f83fa00a406a813d014e06748eb8767106604fc140811b177e0a1c25d8c1e85030354053813d23ae1d9c41981fd00520b2c4b782870976266209fc02905960a0409f899e85030354053813d04fe06743a985c721d504fe06a80a7027a475c3ae827f0eca1cd488081fd0d6e00a436d9107027e019c5e2918705020f5c6418c0a85030354053813d23ae1d7413f91010052067416586db230e3c7436d86d91a062d542d683a325e643aa0fec029187617f406a813d014e481209ec1fd08aa03541618029027a06745a886b5014e1b6c8c38b2d0b8a090c2ff8b3b09521bf2121c67723cd07f606a82c3005204f40ce8b510d6a029c33b86d9168a480459481fd0b5a090c5ae85fd23cd090e16185cf16be1a1c5b0886683fb2d8433b86eb0dce20a487a87c1051e49b40da857b16b904f60fe82cb058605bc05380d5027a12544a6824316921a1c2db826f198d090e161816f014e0354165802903fa04f45948693050e1ea45a3413d85960b0c900894d02e204f20fec16f0586035405382c724922c6209ec13d05e647fc3c286451cc104f66d1862f02e2368c34d88310f3607f206ac2c314a600a40ce8693014e19dc36c86b7027a2a340b78a8501aa1ef44138839109645ac2fe8a991bc6090a06ac19d00520b1c06a813d14ba2a3408d919f0a4628ea121c4bb153505be36d894a827b067454b82c7014e035409e817111cd04f688e87350f12299484482ee81ab0b2c49740cf817e0472053c0cf048e067454b8a8b019e0b2c49780290d26091c06780a722d605bc35b86db0db2046c06a8a6d0b963cac34d88290f7e1e0c8a88c8307a60ccc1d18a7b15320fdc121922a81ab05bc08d80290d26091c06780a722d60b1c35b86db0db2171c795869b10521cc43df878322a2320c1e983a314ca2a0c645806707ed029e1238029019e029c7cc8aa0814f091c01480cf0596029c78f8926814f033c0ce8a97058e033c532816f019e091c54582cb043624bc44480d5023605c4140869b1e2e20a4418883305a20b4c39887830f361e2c09e8c830a4a0bcc05388928503033c2e185b7154e0a1c55442478db60ef2067c0cd0db6445406782cb058e3932067c16f019a19dc014819d0db6091c973828101ae0b5415680cf0476046c2ec8bfa819f0a0406680cf048e1b6c97380d705aa0fce2fe8aec855b1adc1568c0285ab0a0406b86db019a091c973816f0cee0b54438882909fe1b64123816f0d6e067436d80cd25ce0b5445d81b506360a0433b88711052035c272823b02362ff43438b7685ab0a0401486db019a091c973816f019e0b540da86ab0ebe1e141f944ff80520a1c60284bb8d0e16dc34b43f381ae2bac19ec1711f450b5636c824705aa0c6e2e78e9085ab0a0406b80cd048e1b6c97382d50bea16dc60942d58db64b9c01485f505aa1e1c41586970d0e304a16acfa30bea05c460342ad8b861c62155cfcf2022079c7f44281819a00a416586db0502124423c899f092a2622140c2cb048e0a0434d86990d0e26b414385c3134d0a1e36c8de285030b2c0b7819d132a09fc06688290ebe1aac0da82cb00521b6c36c911513120ea415685ad0af5091e0b7827f019a00a40ce82cb0db644541238281050e035c4bb899508a20aac4d385cb055b11448fc81b5068a154c7988ca913590aae2e086f9252d0a662a98344850f1b6c0669115059626240ce86db019a4454600824702de0a040b8819d05961b6c066911502360a1c2e28b24850f05c413f869b23f220a441981b50e621dcc3c58c8b055a0bcc0338952850300a41658ef700521b6c06691151815091e34980290db6033488a8c2e847f489c177423b8d6e139445d86bf15e6099c0da87370402091c0338c8a83fb18c4292419b8bea3caa0b7c0cd0db644541618a5305860b2c0b7819d0336035c4a786b50b8e3cac0cfc5f512a9066e16182cb0db60b1c0b2816f05860b2c4a68029168a) (q (ReplayFast.packedGroup 6 0x4ec0fe82c302e205940b78faf02d905be09d81711f5e07f4161816f0236029c09e816501ae234c55e416f83fa059406b8461027605c405382cb033a04f433e82c31cde1ccc397873721ea1f04880919f02da1ad435f8cc1051a091c64c416da34a2d620b2c16f014e306c09ec13b03fa0b0c36d86cf0436039c09e816502da067c5a786cf058e0b0c0fe813b0db6039c09e816502da086c0cf81710236242411f419f82e222ac06b845102e21ad433e819f0eca1d9c39a87950d7e0504425846b0922124c1ee8ded10d203d407780f91c9d067e06b817111a60a3c0df92351a5a129c559416d82ca1ad409d82cb0d9e0b0c09f81fd0fa216b40cf816d126634b4143416d8d6a08dc0b68948846f25cc69687191341067e09d82cb0db60b0c09f80e7046e067c3c2894504de0bb41678958833f059422883590d9e1f4435a82cb058604fc0fe867d0dd6175c0cf875f0cfa09fc35581b5068a150c4108eef0d1617d44d44237930a25340b6893682cb04ec0ce82cb058604fc0b2894f131e24e40b6c2cf052e1db43c391dc82cb04f436d82c3027e039c09d819d02ca2d0c5fe817107ae2ba20b2c13d027605c40ce82c303fa035c0b2826f2375059655a826f238d04f60ce802905961b6c161813f01ce04ec0fe821b027a307c5a8898b17f246943ae8769052e2bda09ec6db01ce2d9435a813d1302266422881651276475c3ae8769052d059642c885704fe19f406c80d112761a2c16782970ed61db43af877310421e1c93190870a9a152c2a486b10ea23544176413d823604f46028aeb245a1dd43b68296827b046c22880d7115646940b6875d0eca440439a87951906133c659846b080e0f5401689010a0e1f7c384413b83fa04fc0538029033a0b2c16182c70db61b3c36c813b163a2e344af8b9b172e046c0738b8301ae04f45ca8d2d234a035c228875d0eca440439a8795190632cc23583a300ce0fdc3f4413d8a8a06fc2d885fd0ad904ee09d819d058e2e4a09dc2c7014e04ec09e816f171104f609d82c70db6039c5c5413b88a21ad401482c7059607f409f82c30d9e04ec248849302ca1a3c2be85ad047608dc5918d2d027908ee5908b171a5a2ac458f827d0d1608ea11bc11b1156469428c8d0f0eb9059605382c7175904ee16382cb033a0b0c36d813b08c208da09dc94702ca04ec177c5df109507f616381fd14c908ee2fe8dca83fb1b6c16182cb027e08ec0738029033a0b1c1f186cf03fa1ad435b8a4c83fb09bc25d81fd0f0a0bcc1768171059e28ea0fec77307e607f45468a3b0236148a0fec26f02e20bcc3c3876d09ca34b417781fd09262a2a272ca3d052e2a8a177ca6b02360bba25dc26f149e292c0b882f30f0a329c2fe8a511a5a2924253c49303f90fce33c85fd10e10f8e16182cb123e04fc495826f123a0f8616788af052d0f5e1678f6b052d0bbe4918171149212ec52a42d58cf235e2169c4a710d908ee0538aae827f029c11d8aaf058e029c11d813f17590b46254886c827f05bc09f424788a2212c6bf8c8308d6124c27e85e507a615a401987a6827f091c01480a7033a08ec09f82c30db20b445b18b59169a05c47d284510d6a19f43af87bf0dd60a3c425846b092615a459a8de316d10b468eb87650e6a0a0408d8c32850345dc6214247814e08ec09f80d7048e306a11dc13f0d2200a416386db0d9e0b4435a82ef07c20b4c248857d0b5a173414082d5019a035c1f1823b0e32300a11dc6db058e00a409f82d105de0f8436782d309220a0416a80cd07c6035c348857d0b9a046c33e823b0bfa304216ac11b05a90a0634884910afa17342d6811b04fe1ad41eb91d70eba1d948808735223a0a0438c8b9485031ad428c91071afe039c14043d7819a035c1f1888685a70f84177813f05a21ad416386db0d9e0b4c1eb80cd01ae0f8c3e885ad11290f5e42a83d717150b4e168813f07c2046c177802905a60b5616a90f722ed0b5636787d102361ad42e6867d23ae1d7487a919f0a460b5457f42d385a204fc1f0811b05de00a436d86cf019a035c1f182d30fa22bac2e682cf0f76300a169c6db019a0f8c177813f01ae0b441f0811b0cfa05c427285cd04760b4c1f944e58d9e1f421f0c2ef027e0b4401482c3058e1b3c36c84e50a1e0f8435a87d10b5a173427f43e18d6a1f441f085ad0b9a05c40fe8719165d143e35a83e1162e43ec58f85bd0e31139617782d10d6a1a4416182c70d9e12442be85ad0b9a139438c8b1e89cb1b3c34884910afa17342d682ef05a21ad401482c309ca13fe38c8b5c89cb1b3c34884910afa17342d682ef05a20b0c35a867d04de256c72842ef827e0b4435a869100520b0c16386cf05de293c52384e5092215f42d685cd14a209bc33c85fd1ca11396523817107c207f452442ef85a204fc08d86cf07c200a416382ef14da29540b884bb85a628ca177c2d1027e00a416386cf05de12ec2728a5e89770b1c014813f05a20bbc36784bb153213962e687d089770b1c1658029027e1b3c168811b05de3b2434884910afa173477f82d314790bbe36d82ef09762a8433c85fd0f8512ee52e849301ce2962177ca650d9e1b6c17783d7894e3b8a177c6790d6a3b24542845106663ec216ac5fd0dcd0b4e16791170a450b460ce82c3058e1b3c1688b1b14b61adc3e885ad0b9a1c645c742d18d9e) (ReplayFast.packedGroup 6 0x2eaa28fc42f0bfe3afc4588c950c76147c12c8163228d212e24a84511702150c29747e9909603343f44ab5a37239da4eec1b503a1262e2e7898a83af12bc4ee850b03ae305a290c60b00521482559c02118e52ac62fa8a92842b182c014868104291eee30586810f752a8e36d86d9240d0e7e2c2839f08b10a0e1618282953b1acc9524a9b8bea397a141c283041e2a6609590e2951f182485e931e951b0b2c03f8cc8950b232c53fd2af155929ae066824294bb17dc52e4a6385aa2c3252ec6b31cbd296e35985f71cc926ae2e386b30bea399237ac5c70dea4b844d54a21a5c228824c2c985181929666068a57837e498a52ac677066f17d419b4a538cee1b9a528c1b5019a22da37ac68924c61bd40f382fc949f47bc34c498d8b9e26323ddc6e50f750c963728324949b171c0cdc6b30335292e3598e64936f06fc0de89b690b3216434c4a039436337c501474ba4ca1d2a3fac5c71842309c3fa8bdc8bf717ec2fc89cc949301d404f48518cfa21423ddc6bb0f751fd624a87f4900713e44014187858e061a08fc4ad023d291e0518cec92f318fc4bc412f880204ba423c0b3108d077e2e781de8c87173c3214a378dc63aca3d3c4ed0f4d289e2aa8e2089ff016427f4a1d8d8e1b1435d86b9006a00dc63c48718cfa21c22b5c6790ad50f2626383c894131b7c8d74a018bea47622f5c5f90bd5178635985e092f31af44bc49f782c6349a4f0c0b11b8107560b181d4825f058c09744bf8d7212fa423c3ff108d270e02e928c91771adc45d423f847e27da4dec68f1da11d2e3a58b66935f17f42fa8b0893570b3c4f0423f943a08fc24c8a0893430d4c2d5499d9cca2bfa290c6e5264110ae2768f8d0f4e05ac03d852109f610aa4ccc64303ba068c0d0499393261a441a88eb52551130611e8d48887f130437191e4831f1b8c0c7843e932f28ec24a8a36932747240ef498fa536310249ecaff15da28f492b893c931b43bc4c5c1dd0c8526163018bd492e31acc4ad86a11f3a488c4d844cd88a213324b7d23b073925ae60a8495187d259e580849515dd258649a85f91281257e583849515e9181630289d30bee2752302c5fb0c0a2c224aec03f0039256e3598b128c871a4470646078c0e27b42fc89f48c0f17ec3038bb086cb0d9474c836d2079119e233864292b317d430089f488cf192423349558d6e1acc4f04953859639d24a8d1291eed253e2ff8f36929b18042ff8a00929313cc37190ec928f182c74b49438bea180451349378bea17fc5f749338d663142496c015224a182c0dc85ad2149064604d8190925748a45b5492989ce1b72457c6b7115d249e16492a0924b12947504923894a11d2490c6830d72115c339491f8052093a22cc4f508e213d422c8d2108f1240612483e3049923ae3038dfe91cf17fc7dd48c79ba648f245cc6b3189922be3598b6688bb11742ad48ab88a223f48eb454189e21502451c2cb112b01fc27c815891272f243d48a7685b71b8c0c582da90b7062c42e8d411d091fa627c87e88b3719e442d4307860e166a3e9c0cd19f5134e3e984d29113033496447f18fe21d3c6cf4887910e22241e883cf1e0d222681a83db1e11221e785904507aa40da43dc7eb260d1f460da87d090b33b1c6804857a4c6234c0da80cd0fa3350c935869889730b2c3e840e381c612e42b640878176021a42ac1cf0ffd204e37390f524c6234c0da80cd0d32350c1338d44900739f41784077836a01da38cc5bf0e310bb6176820104ce3872400c7bd1e55190e6f3864325711fd619a86310c82190c3fc91588ac715a42b191f88fd30b2c03f8acf02b60e8c93447d18c1a01fc12747c3892a3caa3dec6b3179d1eee1628f428bcf2eec2f38bc68f4f0b1467e47798b6a07646bb442ba32233bc107842a8eeb0acc8a04771a07e3fa42c690568edf180c7dd476d8dc60b248c4417f8c1a0f120bcc6891ad9022e0bf808b02f11dae483813912211d861ff8342864b182c192474b859e434c84346fd8c262ab237cc7f30ebe317c42940d584fa035234cc2cb00fe183412846538596182c5d446318c063412317c5f50c2618d20c3c1871145179633982b525f9177e6d48d188b833f043528fc68b6f3b3c145864b0ca2477a2d8c81f102618da2b6c4f708f1159624a89bc8abf00dc029454d80c2027a2a5c5231bb5151678781391f51148e2df916c8a1f0034128450787b600b41ad831710224cdc19d44ff80ae017477342978a360a5a27ec2c3056d13961e683c4899f11946a344bb9a4211d2253c6b90ce610ae22f801c87e700e40e6411f89ce1b7c6d9850b023d0f8e01e81cc87bb1adc5b943d78cfa035c87842c18ba6409a158c41d07890ab602c8802852f0ff40598d8f10110a361588128850f10ac4ac428191721a52123c2c1056d08fe24b849513e108ee61d8237837a456a0fec4e70a1a13820cfc05b04a645e20cec9c7141105be76b91b724dd05b603f860d245d05960df85bf153904fe2ff8838827b044c11f413b897a42da053c5bf1b0900a616586db014e04f4014813b1296261a09dc13d0052029c165813b033a264c22881fd0586255c13f813f135619f44d78dd5128504ee09e8029014e0b2c15640298052029c0ce813d027607f4161816516c61b6c0b6894b181105b6611811b01ae46943b2873505010596053819d027a)))) (q (q (ReplayFast.packedGroup 6 0x3e0078b13001e05042e3826d001e1acc2fa81410b8e119c069839f07b2173c4c9426d8bea1acc13644679e562bd424b8ad887b317d435985c7261a397a1cfc00f02821acc2e389af14c63cac5228af508ca090a136ce5f0c8a251452288a715e9050674180d28237161445b8f2101ca333a069c1410236034c00785c70d661a4c0cd8861195e259c3438a9a8283046c00786b30b8e05041ec89970bee36120a0c11b01a6003c35985c70cee1a6c41488330ebe1bac3c585f30bee18145638aff147a24f45768a8d2402194406687d10511046e16880d3873e1acc00780d3149a11ac2fc800f0cee1ba437b869310c2171c72f868712ce077c30886371d7e09bc56240d38b8e003c88586b301a617ec795849102361f4c33b86ed0e6a090c51d8a35123a119c4da40d38b8e003c1cf80d30282124467d41418d6603342fa8e5f04861a1c51d8a3f09322634519411b8d662b145618a31093217e41218ac1019a22f2069c21b0b8e003c88586b31e561a6c2fc8961105220c44198ac315be22444478a350e621e6c3c5817125a24434179852509f610040b4825704da316c18092170e12050406981251916044c8b48add02360b720a0c69b10521cc42d490b1028111ae56d849515bd119e0b8928287b34a04576439f801e0e7c35985c707b2119c795893d1b0a265a233c00f0d660e7c2e38f2b08ce1acc5228ad908aa090c066892288cf1acc33b839f0dd21d6424c899d15122b7a1ecc00f073e1acc2e3910b07a7257c795439f8bee17e4570400f93562ab42e381d1037626ac556827d0b8e1a2400790eb019a0f4c1cf891901ae11aa1e9c9ab155a003c1cf86890b8e0f4c34b8829104e1d7c3b486f50d12171c13e90eb019a06147c692eb254639921e9c9e70d1222621cfc39f1356003c55686890b8e1a5c414875f104e1da437a92e113cd0e7e4d5800f073e2ab434485c70d2e20ac13e90eb019a20a43af9263036a00bc1ec88310f360f4c97085f31436246492b8171141a22dc21586070932280a1e9c9ab001e0f4a1ecc67713ce2e644b29257170e22dc5bf8fbb16822e421cfc689073e171c34b88290ebe003c4d58aad04fa43ac06683d908ce12ac4d1922311963032255c27d0b8e1a2487580cd0d2e20a43af933b1232488c235c8cb1419119e233827d0b8e1a2487580cd0d2e20a43af882b030a3e3451085c70cee4cec1788a15021a3eea1ecc9ab001e0e7c556846704fa171c34490eb019a1a5c414875f07b200bc23589a3244642cc606446b8b8e4cec50d891924ae42cc50644678d12171c34b88290ebe209c3b486f487b326ac0078aad073e04341ec83d3805e0f4a1ecc10d0b8e0744344869710661e2c41487730ebe1d2c2e389551cc90e7e4d58ba11356003c4f385c726762ab2196c063042f017c446400f842e003c4d586890b8e2ab413e832d073e43ac8f589b0873f09f434485c7073e12448758a51214d0cb64d58aad04fa003c10b86890b8e1a5c87588290ebe0cb41ec80d714b10f664d186890b8e1a5c414875f14ae2ab2196c6890b8e2ab413e92ed21d5085e4d5800f042e1a242e3869710521d7c55683d90bfe1a242e3869710521d7c1964217842e1a242e3869710521d7c4d58a84842f085c4d5800f0d12171c34b88290ebe2ab423385ff07b1119e34485c70d2e20a43af89ab155a085610a88d2842f003c34485c70d2e20a43af821706590f664be922317a9085e1ec860b0d12085c2e3869710521d7c4d58aad11a603340e881b5001e20c43cd86930856148473286b50f7a4c545ee899102e2126466f442b897a14bc336847487b3003c4d5917307a71a242e3869710521d7c55688d3019a065c196c9711cc9085e10b800f1356259434485c7155a09f487580cd01ae232c5c3421793562e6400789650d12171c556827d24ae43ac5c38215819a065e2548cfa81a31934235400f93561a242e388b10d2e20a4419875f0f16003c42b8aac801f26ac5fa85ff0b8e003c73292eb0956433a007c9ab11621a242e3869710521d7c53f88330f161dcc16586932216003c30580d117c62f5424a8aad03a2065c0da86bd24f2212c59f87bb17b9065e4688abe81a317fc068800f0b8e1a4c732821526290346885868901a2125434485c70d2e20a43df89ab0d262ab496f8467065e1ef425982a1118d03462e388ae801f442c4d588b10d12171c34b88290ebe29fc0078bd501a22ab42f98be3092a23445f486890b8e1a5c419878b10621e6c4148773059609f40e88563036a33ac93c8a7281a326ac0078be322162f5424a86890b8e1a5c414875f14fe2ba2007d10b13561a242e3869710521fcc415800f186e301c30183350ad5003e45889ab0c621a242e3869710521d7c53f910b130a2ab430188f511ee125445a86bd0be61a242e3869710661e2c418879b10521e0c3b9875f0596074446980d101b206d493c8b6708561fd42288ceb17020cb41ec83d3032e003c2928c830e5a085a318d10b0d12171c3188495115f1a8472f463193561a242e3869710521d7c53f88310f36236c31888f9115e48f455648dba2161a242e3869710521d7c53f8aad11b62afe3448abe95d32ab45f188d117d21a242e3869710621e6c96f8db90d6e29ce3fa842b167d22be457842b14e52afe2e3869710621e6c91e90cf25d610ac62048b19356) (ReplayFast.packedGroup 6 0x3c0e7886310520bf44a483450a86154c28f86890cee125498a88570a49073e0eb83450aa6150c2e386890d2a20bc3bf8829039e05e4305806905964bac25e894f0bda1a1c100924b1ae112f62e386890d2a20a433b842b04fa075c1a285431042154c0bc8451097a2f743fa8bda8a4b30843fa8c1e8a3f253c5ff8866897b1a243c042fd8cce0d120bcc1d700d21a242e386770d2e20ac0bc90cf0dce17d42ff8bf4853317fc59f41d783ae0a648508213112d075e21586891132075c349842b0532328c109895525bd075e034842b0d12171c34b88290ebe003c46980cd03ae2b3214cc42b0d122264034802f001e12f42488a37084e1aec340894905323a144df885d042610ac34485c70d2e209c3b48a171ada099c16d82cd05fa49c47368a07075628b225ec68100d2003c01786bb12920a64109842b0b8e234465592de853300bc0c584f30592049c99181571a9e34543b68a41146d05e6276812725620d12043d10b00d1020606b8e3920e21a52034c06902f2021c57a895b028202042e38a4501ae090a040c95b0282171c33b8941123a24d404089130dce397c0dd928a8103003c34082c70c1622b449c83ab0532020449f408782f2050403485c70d2619dc0438aeb15e22b6c21786b3109a09b4795861103be21820a0c5f50281021e04381790b8e12f451d8f9d0f8512f606b925704861acc581408782f2003c2e38693128224d449d85f5092a10bc34d852522fe20bc163860b04ce1bdc043862f063624fa0bcc0690b8e19dc3448697105605e44a786a10dcd05e62e386890d2e20a43af842b2446273c21585c70d121a5c414875f2446003c0bc86e3105609f4340867724e612f448c82c70c1619347dd8990897b171c52541798b8e1a240348179129e22ba0bcc5c70d121a5c414875f0856488c4e7842b0b8e1a2434b88290ebe488c4bf842b0b8e1a2434b88290ebe488c13e88270ed24214418879b105e1bdc415800f05d219dc960899b10be05e2215caad0bea171c3448f9d1cbd06ce06b88fd244505e624a851e80d301a40078179097a171c74180690bbe160c2488d290a922bec109874b10d614bc215866f0aaa155c0d982211a411d2e2e38a6b1545152651d8a35147e2ab42a48a388bbf1a2425e84911a52171c34b88290ebe1d2c2ef86890d2e20a43af92e1042632ac72f474b8d12124469485c7155a2a4454d45df868a19b490f44bd80d2003c25e8179858e182c1a2866d0aaa155c0bc419b83362ab20bccec1111a05e225ec5c700d2084c47b895f097a34a46558f2a8b07173c0d04525842619dc34d88290a4a257c4ea8851139914964da8a9d155905e625e84ba80d301a430586932455021e1288249237206ac85e858280d33a0c40085df04ce171c33b806909321ef40438acb0a4a2212043c4990f7a1d2c73240699d06110c40085df010e099c2e381791196274456f893b15a206ec21680691de5232e24886890d2e20a43af92e1236a25920bcc8cb125228ec4b081789003171c7418213127a12a440048d18d12446c97045df9d06171c25482130bbe2004468896592ca12643de8e65139525964e88689218e399406686b51a12284a468ce830886171c13481bb1a663f1446884991cca1492468cd3311a2399456848d19a6610b446848018886257c4b2880108623894795496593a227c44fe92df085a38922efc4430b8e19dc49e88cb12c2177c13489b9093227024b0c42d204629b24afc1bb192524f62e388f7937623da494c5ff14f5248e305825091f329dc2168a8291ef3e7479548f59c62397a46dce6515e923467328ade919729ec24c8a66918f2f142168be68e9717fc300874b13d922de0f291f2916b086426445ed8d0e253c2f68af10b1e304a458c7f513b122b6371864c914f17d497744db9236136c1814891886a0fe2447c5bf217d223603184c8909709bc42547d38c021f4a3f8c7f1217d2156365852e898300f426045498a92215242bc451104109b6795826d1cbd215630983ab085e2802419c3ab1065212e13489e8906733d442a881e8feb3d6c93b881e876f09bc1db47d384d235c20b6c4f902d91f463008a748f7710dc86445e78bea312a198c3310bcd1dae5078bd700d2261a31bc6410c6d1d2e24c89fc83672a640d9812b25751cc630085fd14451cb62468398832306448fd432b8cc6198419546f58d723d0a231c6e91a16379c3ac8462894f005400d8065094e3782343d1b118311326264824886630cc43438c0e8d7b39945864687865e0ccc5f5433186620ccc5eb456397ca158a326c6b9125118de33c92368c63184c6244607a61a1a5a302cc03065e2f822fdc33106662f4a235c6c50d721b0c23580028ad717742b545a9915a1c3a292c5251595161e078848e8ad7148c14844ab80d236021bdc56b09560e041ba837b1d5116163b5887688bb117400e456b895615ac1bb836f1d7115ae757837d20e512ae255856b06e20dcc75d456b9d6e0de483f4563976610bc5e14525885e2b42290d04f20760f6c78744aba0ee41bc1bf8eaa84473ee477c82231fad11ae1fc8de086cf008c0108008869702ac0be430ba2560c2a184c34b05f20d6c184436586ca3a74827836720810f668218fef0b0e416a189c0ff062507fe3a381fe873f1ae42768e7484db1a1c4b541418bfe2b8a069c6011cbd)) (q (ReplayFast.packedGroup 6 0x14f40de810103821b0402482cb112a018403f8681038a1fd47338acf1e360ad43f541c580920b2c44a8061038a233c6678344838b1a641658049112a070436081bd0d02049c26d8e44838319841a280490596225403087f5144e1a740de88090dc904062318e1c809334040de84f9054a01243fa8a4e809306140de807f09f20b2c3408a270aaa399c567834508220ebc024825503821b92024c6bb18f2040402441c18ba647ec68041bd83060da41658d01159e104427c860b037a0a7c69a86e1238a0c2a0dec07f03820da43fa8e67038a070c1de8acf1a021044340860b078e06f48e290a31c390f1e56782cb112a340420885db238a3874890848b24060ad422e41c186d2182c0e08ccf0a5d0ef62c8836980ca2b3a176c20f05e10aa633e86b70bfe04fc40386bf233e05ac1b4413d827a03348eb875d0ebe467c3c282ed055104f627c807f0596350c0ad816b02790eb633d85b686d31d9c1de40d18f2a0342188c6810a5e1b0c33943098b32366a17ccce900d90a461489311037e2712148d3111445000e00a846b00921aec001885f075a005423586b90cce197c18883cb21ca0f1c2d5830905f20d7c1ae82910fda0da242fc01b03b90eb600a846b0036077435d83ad00070b9c59c8a2b00050eb6333865f075a26848b7446b8d7646e4029809b01860b9c23548578d262a3c03448518dbe463a410c68d25e1202621b8d0090031afc9438e5e8ffb17348fe46f38b6a09a40ec86f325c108a613482288fa7171c3e9422983760836114820d19ed1fe6137826913c91fd60e281c300391f661b3804a850b069c1424287850e1f5e67187d703f207c47ed47d79d1607bc73c47d5817249423e1c04500ba10148bc47bb87b60d6c386879322ea0c5c408833b0afe3b0a3d4c6cb11f51e962d690268f0326dc52f81bb13c917ae50581bb150d0f7e2a385f5212617ac3eb87d90f4a1df48c1862907bd1dce33e90f08e87207c3a188d28edb0f6c85a88108e9712d43e7474587fa0f3c3f1469583de3a3a143c585050d11d684584748c071b2c351857a8bdf1b346f244238e3e16aa0edc42303b5177e7f1840b1fd5176620d85128b23289c2c845bb8596183403f84f9203d16a6056902c8b2343bc00e81c5263d15c63058557038614ba2b5c66d0b22422a251c4a310d9046e08d80688a7f213431a86470c7e27ea29ec4f90c12407a12ac4f904a9147e4d38aa701ae3042231c91b1a0110d633c843483fb139c286853d03f907061648183038110d623186470c921fe42b8435597ee0cd460d430d9b4a1322182c06300be093217ac75f0ee60ef2101c107001d06f621e911e820f16ec083418f85ce0c32083c2432216090c0c185d9037a1834121807f09f24c1c10186670cb2041c63f82f51c39041e12185d9037a01fc27c930700c2063c349855d020e0d5421a8d0085ff170c7534203848617640de807f09f24c1c306855d040631fc25c82e70b86049c91742038486176427c81bd00fe1834983806104360f3416482e902621a4c2ae8203025a188c17f85a30baa3ea4787903302c202942d4807085ff38ec94f8302840703bc6a141079a8601fc10d82e90262041c2ee8ecb06b20c141b482030a3e183427c82ff1c3a1a640d28c688a3f3a6c3ea8f0c860b0e3c680420399221f5465f4107820e41547d490331e1e04140b08c7300423a72083c103020e3ed48338f131d76058455941bd831e080c2ae8e150d260c140de88290a3e328a0dec55d0fe606f485f43058a8e08dc18242038d2a2ab20e0c0e100f9063e121885d0bb21a4c2ae818f00fe18340e08203086e14fa101c18b09f201fc983860d10ba13643dd41c18316350c37185ef1d0a10ec08285dd0ad616940838dda831f1764121855d031e124451b843b1126125c545933b1421063e121818f0d3620a43af81c10406278c47986aa831f17642ae8e31155a2a2c3a2818e8bb3180c2a481b50bfa38c484e85471559170e00d91b2877b475c43f9214831f063c44942438486003a1d4c3bd01a9090e2dd83a90e9617dc35988f50b8613d42fb824287531d2c2ec874b0d6617dc2f6876d0e96177c4a285470d1217dc2ae83a92139177e2e18a5b0bbd1db63a58e3114b917662fb85d88e971ea455645ed9cbe17b47954695a67628b2326c919010228322efcaf50bbe063c56c46378f1a20222e1c55d0b76170c301c549036a35ea2e1c5c30a9206d4301852488cf119c8ae42438d663cac44482428ad3035c1478569247d18be26385348c0717f4301460598560e62121c2430c7e192c87546038bfe29f22fdc5ff0ff9173e2e789508bcb472c2f243c9879a0f220b2c5fd02c917b634489968bbf125c04045498b8e15243d4806917da33e445c86bc8acb45cc72f454980d22a9c2e18f9d150601a4553860311e90c3e173830e8a4b25e431b8e5e821b0434375451f8d2e4cec71841bd847606f40df8564897b17ec30244bb8dc621ba1cfc2cb073d119e01d88b48857115425484ba87a7393453242fd89ee249a14cc42d17e1073e7f88002810f062c279887a80d301a488580870282073c2e3895b07a5073e034800f0d0213cc14c860b039d0a66109808712b6171c72f84670b064c320ebc5f5053105e60bc8696839f0bf474b4179a5d620ac5294087810e10ac13e868900d21a040eb860b02f2) (q (ReplayFast.packedGroup 6 0xac2037c5e51fad001e7f080071df202ec7ec811504ad001e03c80990136001c7cd8d831fb20c1c73b80c900de21a2003cfe1060e39dc14b8fe9004203248ce87070e4e1c0438580971fce1474003883d0e8a0a92183c2971fd2001c06480971fce028405b80bf1df23e6c28e8fe107b60c1c09881351ece0f1c0958fe5098e0ff431b8d7c860f02dc77c80971fce3f841ed82971fd202fc7cd851d0192028441e870f0e261c543938433012a20da158c0b71df202fc7cd80a100da0ac40988135098e0c060958f66859f1c348ba8e4a856302840368ed705490a5e23f800684af02dc73b8fe301920284013804b0dfe025c7f381d5a29e392a003c0971fce026c6ac8d5d1fd6001c28d85171f363fa40628fd900e23f8c0ea8389090211ec18341d5812e3f9c3198fec80e3025c7f38feb085e026c04b8fe70a363e6c63e8ef9018a3f64037809b012e3f9c28d8f9b18fa3be405f8e770f8a1c348ba8e4b1fc101be10d82250771001e7f5806f1fc6001c77c80711f36024e05f8e77018a3f6404b8fe708020324050807908661ed45e6870b0f8a086c10f834480f3025c1268fe680e3015c02280971fce100406480a100e207541e540718126025c7f38401052e39dc0608fd904ae094c7ef8fd700f21ed438580971fce028412690b11f720694873821904360acc204807080f3032404b8fe70142026c6ac84330c660f341e88fed00f23f9214bc0971fce100406480a104aa1edc1b4425581921c0c76940939fde09547ec80c1018a011404980971fce100406480a10c2e1db47f040939cee3e6c02b80971fce03240ea86ff1da5001e0378fe31fd6025c7f380bb1fb2001c1888fe5063a02e47cd80bb1fb202dc73b8045012e3f9c7f580c90c223f840138745079e1edc3da829710fa07cc3c9919b04a60cec3f88e2e800f02ec7ec80971fce100406480a10136356400384330c6618b41e68fed1fde01e678282b10c3e1654253400781723e6c02280971fce100406487b70f6645d403c800703a901e605d8fd9016e39dc04b8fe7013609647f78079078a0c548e887cc80f302ec7ec82531fae02dc03c406f80de0c0203cc07921ce2f32037c06f0e1a1c0c08a8fd901820fe473b406f9fd601bc1678fe5064202640498e77018202fc7ec8f9b04b2094c7f78fd705620f348588d391f723ccc0d2895c81270b3c7f28093012e3f9c20080c901420fe437f87070fbe1c9c72d4409826a3d9a1fcc0c91da50b3e04b8fe7080203241fc87b70f6a1c0c3c9919b0e1610247ec80bb01820b3c77c4409812e3f9c12b825904a63f7c7eb84091df23f846be883d098e132c09887751ecd102605b8e771b1a032404b8fe70b5a3f8401383cf063238bc19d81f30fe10fe606480971fce028421983cf1fc101be03783019df202ec7ec8115812e3f9c31686331fde3fb42cb8f3a80df015c04b8fe71fd61004050809b013204547cd80bf1b0639dc02083f9055a0c047b38fdf1cee00847ec80c9012e3f9c0508ed30e021c2c126806e87f3032404b8fe701420f2e3d98369886609361ed8fe0822b3fac0b18057012e3f9c20080c901420da43d081150f66131c21983cd07a209321b4c16b0192025c0208e7700a2230c2418538862318b47f742a5878e3f92064c0971fce03247f6837f1cee03043198fd8849b14d47f240c98192026c41a8fef049a3f8212ac0970c5a3f9a126c0971fce0dcc73b80c10c5a3f62064c097017b3f9c7f1835b1fc1025e05080bd01863be473b8021012e012c70d824d1fde03247ec80c31cee02f477c80971db20084050804b04aa3a941ac8597096a176a04bc24d1fde030c73b809b012e386c7f08379106a3fb212ac3771fc1025e1528fe90e021c2c37f914f018639dc05e8ef90042031c7cd80c91fb2028418883691fc63f8493f8feb078e01ac04b8254878f04c409a85311ecd0ef643490b104360ee610f83451f710da6152824d1fde030c064832106d2457c486436981860e1421e896e86233f94380870b017a3be40648fd906223f82152c4830549095652382551f710d168738fd6854b3f8c152830b88fe177a152c6ff229e21147f0424d818639dc05e8ef9004202841528e1b00960a947f1840d06163fac0648fd904b2030c73b8041017a3be402b80c71f36028437f824d0f42057c7b342a5854a3fa4185847d1fd50c461348c608617031c7cd8163017a3be40618e77081e03247ec82a51fd201047928703059e120c70d42cf9da639da152cfe101923f6412c80c31cee010405e8ef90042015c0638f9b01420ddc8ce86ff054a3fac20781630f410a9605080c9018602f477c80c71f363f8473b802106ee46745e687010e163f641268f67026a291c03582559fae086c873424d8e021c2c37f8fe101923f640618e77008202f477c802100ae031c7cd80a1049a27847ef806f07aa3f9426c85310fd604c4523824f85663f5a037c06f00da087c0988d891fad093604c840d08123f8c7f28f1909b210dc87041c588fe3faa0e0ccdd19b61b720dec2cf027904660e482751f910406346857c81131aec044810103860862080c66b0cce197c33483108113199c8fb86c70092182c0808089049d040636386c50c1644bc080824d16aa4b2c1fc410182021b1430583ef00f244bc04f83b90fe9040689b811880931a04165807f0092) (ReplayFast.packedGroup 6 0x3a0c0768e7706ee12241ab859322fa152427880eb0a76215444940e9812a3f8c04b802d00760c8c69789688193001c016803b0876327c77c87050e2a14540758f9b14320bec7b340c5805a3b4c05b40bb804e467204ac03b1d0600b404a80b798ce3be204ac0b7007602ec7f3843b012e3fa47f0835d01da025473b8fe50146101462b857f026902de04b8fe9005a001c64f8ef9018a02dc7f240c5800e00b464f8ef9012b025c7f48fe106ba00b40768e771da61bfc8a7927f1fd614c404a40bb812e3fa47f0835d005a00ec28a83ff02fa02a4708843280e3025c7f4837d1da61c1c39387050e2a1c0438580a3005a00ec28a843308020ff47f58fe50a6201941de8f671fb228640388f9a812f12bc01d402d9fc2025c7f3802d1df205247cd81471ece057c01d8515026202cc0bb873d0e06465c08a40979fc200b477c81491f36051c7b3815f029e00ec0988515000e35646ae80ed1cee009c05581770e7a1c0c025835906ee386c7f48413088e0fb4296402d9fc200b405180a5012e39da016c0e9005a045404acf67007614541bb8ed30e0a1c5450c8124805b04c40a18f9b005a3f8c1ae81cb079a0f6c1ea8fe71fca03b473b87db1fd61364477402d82863e6c01681310076145404a83cd00da1c3c38a817702c606c204ac1431f36018401681310076145400380bb00da1c24387878d0e2a05dc04a81631fd6107c78c90a321963f9470c8e2681770f6c1ea8fe71fca104c09880071e32050c7f58f9b0fb60324223403b825e0d640c08fe10076031409880bb079a0fa477c81cb805a0454078ced30146238a05dc181017600ea062c03b0302001c06283e9193d031608a81810076104409780c522fa0d6477c800708920f3443490a3044500ee01d80e981e23fa201dc0e900763be20d8c4891fd503a60748fed037203b4248812f073a39dc7f08fe5063206041ac80a307aa21a4816821b0aba159c7dc803f03963f5c10f871f1fb103a60768e771fca06040978359070a3f8c0d8803b83023f8400380ed1cee017c01d813102923e6c3ed8b331fd500ee01d80c501d1075673b8ed3121a26948c68ef88363026477c41819fc206c47f48fe703023fac28b840101d63e6c0768e77232e1f6c38381310e4e05f43f14181836204bc0768180836312cc097417d800e0f341ed8c9f1df104be078817d025e17742918fec825f03140be8fe922d60334062817d1fd2356c0d8812f0c0208fa097c21b0be605f4097855d1fc23fa473b8377245617fc4348ef900be08f43fa8fd9062a16a20d8c54f10c105f60be8fe1000e43047f3812f052d05f6349800702fa157c73b417d9fd23fac7f0802706ee049428c8729233904d68b7861d1fdd04be003855e822b03b473b40c581da39dc2548fe9018a3f9c1be81151fc611842448feb0a2e126c07587c91f361f7c097411589523fa40628fe7022a1474092c0eb1f3504562548fe9018a3f9c1b18461093603b438b8df91ced03fe8cb83cf06323e5438040c585a2110c0628fe506b23f8418c8461230e054477c802d07aa0ce43c7871d229e1c1c9378ed31fc603261c38e76818b0b4405dc0070822112205cd34f093902de0768e7701430dac04cc31d080a4004769409781fe3e6a049c84f05fd01e60ea878e80e3100c2008fef1d023faa037c3db1b21001e0388ef9016e39dc05d8fd9022a3fac0378f9b012e3f9c05080791fae001c11a8bcc80f3058c28d84011db61c54137817c800f01c477c80b71cee010405d8fd9022a3fac0378f9b02c6025c7f3851b0802001c33786650ce202846ac81b1042217941578f671fbe0164175914480e304547f5806f1f36058c04b8fe70a36100406480a100f210cc3dc871502ee01bc7cd8071026204d4180406f822a3fac003809b18fa031477c8fd901263ccc04c872b0172086c10f806f1fae3d9c0b381b1042204dc065881a81730264386809b18fa3be404b8fe712f63f8204cc09b18fa3be405f82551ced024e04d8c7d1df202fc73b8021000e199433880c9012e3f9c04c8d591aba024c05c81a71d4e0c540e681c70aba086c7f083db12f64ba419d40b9817e03145e64093818a02fc1264071898e01c40498f6701723be409a81371f363ccc05f80c5024a093601f8bcc824b131c03880931ece02e477c81371e6604548b4881c81730454263809322d23d9c038813101723e6c0998c671e65024e0388131012e3f9c08a8feb0802001c14681291fbe0ad40b48fd701263be405b80bb017239dc7ec8f9b1db6146c17587150695024e003807102620a347ef8129056a3f5c08a8feb02d2025c7f384010142024c7ec80c11cee010412a8d728127001c038813102520ad47eb828d1fbe098408a8feb02d2025c7f380a1043e024c73b80bf1f36146c1838dc88127025c7f381151fd610040508041004209340924071812e3f9c08a8feb0126145c03882b19fd20a962418fe281270a947cd82b11df204540498fea854b025c7f381151fd6100405082a4860f04547f58163012e3f9c28d84010e721f7c28242b1812e3f9c08a8feb0802028405c8f9b054b146c0b185030e7e1d040bb406f800e19bc33286711ab2086c10f806e822b025c7f38fe1022a0a5e73b91970dfe453c7258256822b045412bc4891fc504567f080b71df200b404b8fe707b6392c3cc919b0e16))))) (q (q (q (ReplayFast.packedGroup 6 0x3be4937808f0f3a1bbc7f0871724b211941e6849d24a2152201dc529088900d67f08061006a01bc77c80831fce146c0028fe500762ad2030c083006a3f9c28d80b3000a3f94203802d1e660d640308fe31fc200c418c83cf007610cc73b87b707161e4c9228fe880c30d647f080051fca0c7404180351fce146c0598407079e10cc3db91750ec100d60418163000a3f940168f331fc200c40308071006a0d641c883831cee3f8c055804b0e061f0a01ac07101223f8c01a80fb1c3502462418070806b01840418163000a3f9401a82bd0f8502361ea884280e301840028fe51fc2020c203816300ba00b47998fe908ca025c73b80711ece02342638091025615b405a835d1fc616247f48fe1000a3f940168f3308ca020c0388f6701220174203816300c2025c73b808d098e04ac3f5856d016a0dd47f682c502d6448c62e40b581063fa428c8bb71b66216c0078bba812300147f2805d1fc2020c203816300c2025c73b802d1e66119418c8359070e351c7f1408d9fc2020c7f4802d1e66119428c808d0f9202441ac849a81233fa404687c9005a3ccc0028fe501063f8420384650a320c6400389f709361f841ae919b1fc60ec420983a4811b00147f280830fbe27da038c0cb0266132c411912d1d990186046802d1e663f8401880051fca018473b807109063f8c70d80c480e305ac016811080c300147f28fe10632020c0168f3300c20d641c383911fc6133c7f44061810613ec002802d1e6601840658f67016a1fac55b812880c302dc7ec83b51f7202440468fe10106058c0028fe5005a3ccc00380711fae097c0ca8fef1386470476a871500c2017c28a8edf02ed01c605b8fd91fc2020c0168f3300c61c7c7f180b900e203ec7f440b9805a3ccc0988139031a3be205bc00704a609647eb8fef00c6470205ac061000e027c20b8fef04ca097c1278fde81073fac0028fe50106101412b409780820ddc05591350175020e0e2816b005a04440168f33038a3fa47f084651fd600147f2800701063fbc88990cb1df201841ea883f012b032c7b34083805a3ccc7f080311fd6001c041841521463f5c0b580051fca097c04a86f100c2017c7b3815311da3be442483d50fcd02560028fe51fae17a47f080071fb202541c983af1f7235443aa8117074a05d204acfd90c563fb2041c06f1df207147f48fe71fd600147f2802d1e66020c7f18fe1079e03a41e792588107001c02f8079883e027a037c02d1e6604e40374035814a02ac55a8ef8800b001477c8035022900160028065000e027a002c00507d23f9c01a8f9b016600b4799841b07763fac04181630a3605dc098813306010016002847f006a3e6c05b8fe701663f847f581630a36020c0bb8131185639dc8cb80790dfd020e03c8738806b001400380351df2020c20883e90a661122041cfe71fc2001403c86ff232e042c73b40799fc200148a78e4b054900d6002810b00ce00b479980071cee028c01a81371ece01e420c854c80f339dc7f08005005a3f8c70d87d90dfe453c1858844806b39dc0168f331fc200c4002800700de104429980351c3603c41e68448806b120c002cfe1006a04c403c8321083202e40028f67026a3fac0b3802d1e66032c04b8ef91fd2208c39080b50242131c1e183e91fce344c0974035812e3be405c8035026a3fac0028f671fd200b4799800701060fa47f38fe106de145c232849b005a3ccc06587cb2276208c099812e80f3025c77c80b9006a3fa40168f33000e3f8c04a8083079a0fa47f380791fc1025609a8feb1fd23f8c0168f33000a3d9c0658131012902e609a8feb012e3be47f483a31cee032409280ad1fce3f641f48a7909823f8c1b5802d1e6615247f08465017249fa0a1c0f31ced04d6003871a80f301e492c400580ca001c00282791fd503a63c987b7108d001605b8fe7012e3be47f48135028605147cd8fe10166145c0b181770e7a1e8c392873900ca0e8c0168f33000e0dbc411800501d2027a0a1c135012e3be41d180b71fce04947f4851709f600b47998c2b1fc242dc232898101e614e209ac0971df20e8c05b8fe7024a3fa428b8401005a3ccc0988c2b079a3f84018846506de04d421987b70f261e8c19f8243094104d605b8fe707460494059812f81e63e6a092ce77015e032204bc097022b3e6c0168f33027202dc0374097874603cc08a8feb1cee3fa404b8f67024a01bc0988530824b14a485c4097814600b47998137012d045673b80a301933fa47f2802d1e6639dc01180c91fce0df428b804b0e0a1c5c6af8fe081d31f7c8a784010a2e3f9420c841d1fc63fbc3148d1d0b161d8424f86170d2e140418f82ad21fd03267f48e77000e10440648449082200b47998023000e0f341f48ef91fc20ddc07881370a9a3d9a064ce770a2a3fa40168f3300463f841bb846525f1031699e804a80df3f9c7f0806f06b60dbc158406f9fce3f840168f3300163fa415282cf1079002e41e870d0e4a02a42328823001601ba05bc00722c9025e3918fe0812b3f84038d27f0f5e208a01dd19724aa1d12016c03b005a3f8404a8fe702fa3a0c0768e7700e202da04ac03b012a3a0c7f080971fd203b473b83770189025604a8fe308263f8404b8fe9007614543828717019203a40768e7706ee127c08a85c71fd904567f080971fd200b401d80951fc6) (ReplayFast.packedGroup 6 0x3ac01185c7012a21e444d8178812b15242e387f525d64c342b2402398a6025421585711cd217546238022812b025445040eb831e129416b80eb013a0d441a688bd0052040c17b83a102ee17542b8842a831f115476088a9221610a48c386d70052188c075809d06a2129445e920b03fe1b34007818f01de371a0c7c2a118a6221c04a8ae481d702741a78e831152366204ec1f71152129445e920b03fe461c36684551d063b048858029025603bc0758d991236027420a818f0b0e0cac0ea41f7894a07dc45e41ff91de14d40fbc0ed0731076e1008c4f18aa39a42f041d5803a4c0c99341cb8d8a461a0e2c46700260c320dbc0e5032d06c62aa89fe835b00e41cc41a18bce2fcc02492bc832b1eec4bd418d83460f8a0c0c04325f505f613e868b0ed20a6a0bbd305044105d616c8a1d08d5059e13484aa82bf26b406b8c1482af02742ac81da82ab431474c414f866a4cfa0a6c68d1971052e0da80c880c717d42da806281a3035c0df828f0ade03443b24149837622ea0a3c60100e105163de8718828713cc4a9413b85de234a063c92d0b8500ee063803a827344bc448413582060c4a099c601196d04be2e7858282530a7c261885a824b17340d040038d72000c88141238bf2048633b8800822f0e8c3d841158cfa39ec0dd91cc822317d444b40918f7e1e0c048410d8bf22032080c67d102503fe6de86470e3103de2da901481e33d1c3528f5281d3325c06dce1306c23802064cf2100d103161e68548800f174c00340bd89de039a05dc5cd020102e635f8d190f16109c179816b259d02de2788e7c816b076431a853f102e18f43d540b38356048a00bc017002223740e340ab81ae0eb2053c23719a62892050c6dd0cba0ada04cc681128d02560ec8004812311443f4408f8f3e2c42042ce9f03da405a041ce951d3d01c633e889e80df17f40df80a70c9616ba031c61304de16c2030c1bf04de17f46ef81fe80a301bc031806100a217f4292406f846e018e028806123c2018c03785dd00e20a843fc81c904ea3f047cf878105e61e143c3875f10561a5c3228085019a020a042cd9703923f042488f3d010a08ec24a85eb02760432042c1c9030a0212041c28b154d01c603785dd06b217543fc827500e20a8404140858a9242dc28f40838afe07247e08e89004a46740f486ff000a453c2cc859d202e3474806407180de17741ac85d50afe1fe40e4827507260e341508fc12016403c80680330a0e204418b8f010f3220b4042406f8ff2018413a82a12029018e3fc806104ea0a8480a901109661772030c5c700a309d442581c905220a847e040458bea180450d402d93324c7c03480071cd200b4028861d008901467bf802d25b618940f18902808b01140288ebd03e63f52028c1f903ea39c2022d0291d2607dc7e5402d800e00b498f8069008a018c02f80510c16247a028c1b900be018c6f4821d10e50116027802d0af100d60148922805b44a432180350c3a00b201ac039002e018c16f80290c16085c96a866f0d520882016d1290c8600e40038ccf21f24b4c2ba86d7230e01141c39129036a014407c802d006901460288439013d011602884b3072e0d3c04f40358426314c554896b192500b6030929307b1008e7fc90791e2a41f40ec83d515c9001e25887cf01f2001c258839c800f12c43e782070d9a1b04365868f0dc21a4c3408359069e0d341a88489000e12fc22d84dd035a03d407780f90af61a043fa81a904ea071c00f803d078a0f3443b85851222241c69c80f10e1a1e8c0118e7f0d2a3aea011c49d093e119428c8eac800f008c00382070d960d441a686c10d1e1a0424387eb035a00b433782850aed00b610384b10d1e0b3436087cf0d0219cc11086cf0d9a1b04370868101ea333c0ab860301de47a43fa803d04ea0a1a011c4b1040e1b2c1a686cf0dc21f3c8fe86030aea19bc84f8aab0fea00ba003c351069a081c25880070dc21f3c3018d9b044203e43fa82750fad001e10386e105c100167f080711fd201bc1ac802d1e66018473b8023008a00d47cd80051fca35646ae846501fe3f9c20983851fda07dc7dc80070e023b4c0ea8ef9121a052c0a684c102aa355a003c02d1e6601c47f4846500c239dc0028fe506320114037802306b203fc7f383851fda07dc7dc80351f36001c377913b06720f341ea8ef924a204c40a28095104501c60378045000e0e0c1c48fe71fda06e4314824b1fdd01be0308e77008a00d47cd80071fc201bc1bb837300e23fa2037c045090601ba038cfe708264a22037cfe1008a00d47cd80051fca00b479980071fd233ec232848d00de0f341ea8ef900e20f3c1f58fe680e30f34428818517761f542a4406f805a3ccc7f08fe908ca01840028fe500de3fac20383191cee008c01a8f9b06721e3c38e878d0e0e0ec46838ed3098e3d9c8a98ef880df12240224061806a04ba022c0351f3603cc01a8f9b1fc639dc022836b01ee3fa2022c02d1e66008c0378061026200147f28fe3063a011401a8f9b00ba35646ae809924de023c77c9211227605143838f671be6032c05686af01b63f640db814d1f7200f4407406f817a00d47cd8fe700de02bc0a1406f800a3f947f1926f24221c1c01a8f9b005a3ccc6f9814280c300d47cd80051fca3f8c18e802d1e66001c0798e7701ee008c7f480a106d6)) (q (ReplayFast.packedGroup 6 0xf9c8414013809a30cc01d8bc10026001c614404d952e01342e38078809b01340dd8a1680f3013450b87530d2e20a43af882b0c0219dc144864b0dcd01362e380131852013460080790092265406b80d515f901e60098c2900d206d45ef92eb024630c2026c03b00462f0201dc03b009a30cc2e5869b10521fcc03c8c29152e06fc85f8c3080f3013461985cb00761a6c414875f15fa01e40da9263152d01e657e804d1866172c01d869b10521d7c0348a9725c2046c50b8c01009202044ca404d896a013403e86df017601e203ec2d7172601342e4826f00762a5c03e90250b9a01e203ec04d184a10c42e482d70076246c712907f0e32173461440738bae1d2a026c079185a013461284c305ae2bf40398b92809b30b42dc803b0862013450b860104d218ec40a8dd9096a09d46d88dad0dd501362188c2d0076376425a8b9304de013457e81e3222101365c9851500760d64221891b009226540c881711f4100ee0268c33092e126401d8c00809b013403cc0131851013624882d717262bf40268c010926309436f80bb185a01ce0318c30809b124416b8b9322160b4c4ca8bdf0b9217fc21683b700773a0c6124013952e1c64323864b1189004619083290b55002e00580c3209e02fc06091b9009a03ec82a80ed1f52147480a8f0f1e9600442a28c650e1e1c54137808a80234054787821b044a37ac9048fd08017014c01b903b1e96002c82c80112082027418b846506ba351c0798fa88023002c82c8053006e007c08e91b901f6004c0988010802703cc81d8f4b20aa11947878fa90a8a058c28c884313be02341e68521018a086c824853508261a9c5a0876a8023002c029811d003e00448dc8073013a3c3c82c8b3d1f52058c28c89df2146401a005c03b023a46e40298011006e01e40098f4b20763f446ed800b209e024c82a810b2472149c13b815309f201f476286d90fd613641fb4093892211941ae856d14d206ec0df89ef1efe2f2203ccf4b20763c3c0988545026e042c7be9055025614c4263904907aa01e4820835d02dd004e009803b89124102009c053006e3d2c81d801f0022004c8dc8f0f062e002c827803b1f5202940498f7d025614c42639049080a0f5417c83b0812746e478780530026004481d80371e96002c827803b1f52024c08e80cb013a1244232835d0d4e20fc06289748077042c01d905508b24c4a049c41f082a4104005904e80e7014c01b91b900e603cc0a940738262014c01b8f4b207604747e8801f0022004c8dc8f0f01264104005904f1666104482c904907aa02a43868d3900e642c47d4821b202a060c13940a9a2ea49fc04e400ba076014c01b8f4b23723c3c1ad800b013b03ec82a409380aa0fec81d8f0f0832108420f8413209241648278521063202a441e87090f1a0ecc8bd8219056640cc0b481810356001202ec09307e5016e2df8bc880b322ec438884d102a07d431c405780fe2b3202ac05500ae0ba4007405780aa015c02c86970b8e015202cc0550d12229202bc8bf00aa041c47f888b00b220a402b88290ebe015444e814b24c5016602a882900ae20bc3bf85430aa622742e3890501c2163a02bc6b30bea2a4c02ac0eb117e015c02a887480af015c0dd888a80af222c33e826b00ae016c113864b0265015604e805500b2017402b88e910ca02f446f8c830fba1cdc0c740bd921e054405e88f082a3015443280eb013a016402e805711d222fc4458c8f02e21ccc26990f508a2237c10a88a4813b222c0d8890f01d622fc04e86df11e2323c0b887350f123e8a04ec09d11660b0c07588bf0362243c33f805902a223c4647817102f208ac39988df197a43d43e080d70d0a13ac91f856911aa0cbc47f8d2d1191054604e88b30586243c02a815102d906c602a886482f308ac990409d80aa21944878179036223c425b80cd013906c602c805711be07143bb8735031f32cc445417982f2323c397919f038905e607588be82ef19e4898416d89ce08ac90c4055921e05dc0b68055005d05b602a88751166016402d8d6311150386309890a80ab01540708acf0bb201540708acf137a05b2070c18f00ab06c4165805500b2015c02d84ed02f2049c3d384ff02b23b841078b3d01c20efc86c409d813a222a0bcc1790092017402d88ff230a242a0bcc17911e107167e1888a836301fc0d8818f80b201740c788f0836306c427688f1038a01fc0e5842f11a9072e165867f00b2017402d8f8b1ede08e4119929f0dea3dcc7c9862b1ef21a8c7c841c59a4a22020d8c1b111e2049c03f8178836323c403f805900ba063e02b88d5221623a446f8cd9193a320a0bcc8d51216017402b8cd90f5a1d3c8cf85ff00b2016c2f891a3116505de0bc82cb031e05da0bcc179031f44846734179911605dc162887500b2016c6b188b28267015c02d81330c02425a0bbc22b175105468a18ce681d73764487409d99e23f0a04ac3530bb5024e90982508047072c25288a900521154341910b1d82461c45e920b0dae07fc0118305012a10ac2b88283013a003c04984c9038a1a3c34881da81273ac40498c2b02a21cb204ec6cd0dae00a404e8eb10faa0c3a04ec02904a2328418740958dae00a41a681b10b8609440a88604804702741a8834f069a115476088a9221610a425288bd241607fc8c386d70052188c0c782d70c4a) (q (ReplayFast.packedGroup 6 0x1b5436881a3032100ce0798033004a05cc340817902de072407980330afe009406d8599030205b470541818c5a07cc6a6417981e600cc012859d0b3e38ac3168e3e82df03cc019802502de05ce64b8599193618b4646416f81e600cc012816f1c16384c2cc862d1c2d05be019802502de166406dc17301b505be10d80f30afe0094340816d02de381440887990e1625ec0f98cc3031a35320b7c62d01e505b6040815d1c5a05e46fa40f38066009404086d50da236d46d3859d1b4203cc0b681ab049105b60408025006636d42ce8da11b4e03cc6988681014d03ce04086810cfe0a9c0c681c91b3a007c658821b032900ce040803318ee00946d3837f007616b43148dbb0b3e0e6a019c5ad004a00cc31586331c5a167c705836d01b70e6c01d4033804a18cc646402581e6009406d85ad073a0d4401940f38302009206dc0250d0219fc259852281671a0432c86550cfe16846234033a6560096059808101b600941c7818e804b195432d8025082606c2012c16f016602040128033010234c40f68d2a806707cc0f48d52804b02cc06d816f006605b401281ab06b2020436a86d10492070437f819b06b2467404086d30d0219fc36881f31a1a31f407982908383453c0e083591a7e0d1c69e41c1a29e0d6404081f31b420d1c6ce403381b602cc0e0816f070a00ca0e0c0db073a15fc77e41b1882a123a0b7cbb901de31ea06dc6810cfe036c2ee8c9702de38d206dc03b0d0219fc0d885dd0906036a0d8c6810cfe177464b419b8102394c698416d82da066c340867f2691066e64b8e3506a205be0b7803a81bb03740e040338066352a0c7cc9702ce36d20b6c0811dfa36d464b80b302cf07cc6a54033810207cc6da4025804a32040198c6a81d302040f881ef18ed02ce05986810cfe311c05980e906a216b40c740b381d2059c36986d50d921b44059838502da03bc0e0416d81d202cc1c28383187102ce074816702da02cc07e839c832324040e4418f8cb2195489485a68167059c07786810392020436a86d1031e33440f680b31999063e074838f0d02072404086d50da202cc06e8d6f03da36ba0b6c0e902ce325c1c78c9101de2c3a074c03b268e03a49a3803b0302325c0b7848302d90606340867f0a45059e6e180810d0219fc6ca8c7b02ce376c2ee85d5070a15fc6e2818103da00120c0c0811b2a02b41848ddd02f3103462b4167810207e46ca40db808e059c06d416f87020ddc700416d9bf60de471a4025804e009469e40e981d2059e0b38df1190d059e1af836d190104e619a843481e704e42a440a1896603e4631408181421a0404081070b8e2a9c58689dd01424cbc0b680f30102041c3408b0d1eb620a43af91c5154e1a0c6089223134e196433f8549097206ac2d18167083a0c0a040c16d265e1a0433f8aaf189e16fc0df816f1bb634dc2ee9129014203cc32c86550cb602020b7c67f0d02313c55781bf0b7e02840b682710cba0bdc0b78e41048e2dcc3ab8c5482df1a0433f8d4b0bba12cc0778c6e82db028433f816d02de2abc58a8a2f04fa16fc54a8c5482df1a040e4867f052231643988675154a288c44f8b0a82db1a0408385c7161a029c0e88aa681430b9495f80f30cfe0a846df86d30d02196436a86570d921b440078ad7014206ac31085a282cf196432a8e3b084503ce340867f0baa19fc3408c4701e619fc30e8e691c7d054e3098c4c82a318c462240f38b8e187471f80f318a21a04101863081e7184c34082031899016e279805a807729dc01d80f302a21ef48fe8bcb0b9a1c645e4403b82a2376401d8b7882873e8c3c58176807729dc5e2816712ee05b40a18ad904fa054c01d81510f7a3824963416d8bfa17fc4ac8bc900922ed20b3c1670bea2f3a0b3c67d0f7a1bac3c2833c82a703cc5e541458b6a1ab2079ca77179e17d456c87bd1a361dfc40f405b8d7603ca01dca7700b62de436b86d90d8605145e486cb1cea27e40dd8ad90dae1b64361814517921b2c73a89f904d618245da8bcf0cfa1ef410688eb24c62cdc4bb90f50076239c03cc1270025016e03c860b1792016c0a28aac80f3016c2f987bd00f22b5403889f480f32ab402dc05b00f216fc0b3407980b60a8c36c86d70d961b0c5e48e7502a5016e0b781790b6a2cc40b680790c16016a0b6c60900b501e64f98ad314e24b843b1820b02a20b5c5d7807902da25ca0bcc16f02a216b42c0416f82de182436c86cb0d861b5c73a815105ae17cc3de8a7713f22ed433e826907ea12b45e2416f979229dc4028ad882db12b401741698eb2346a0b3c75714ed054e5e78a77166e08a44fc415197a22f3c2e387bd0bea397c3448ad8828705145e4407d81321b8c1cf814305b6130403e414f85322f2a0a5c99b24462c0a0a4c5c7092a495c0cd4133836a1bac77a86ab03ad048e2ff910e808b011424a8b04823b3bd42fa81bb0c99002e005836482373bd485388a681e70b1490c40eb8c02052204ec85311ae0272070d1070ca2339206ac3b50af5026627880890131031638c8a8a812f048431f864b2331015602a80968183015441240bf80aa1ac205ec6331b9902a6134826f13d501662ff867d085e016204ec719037e469a01dc27d04d620ec959803a812715ac238408d89ce142c25d4081896634ea03ec60b0112073a03cc1bb02cd01360df814e8077) (ReplayFast.packedGroup 6 0x28ba040c00b155d01a63048f8280bb054c0a8404584de2b22007d1b9076a0172005c00f0016008c022930d010e003c00588a900d206d41098098808b021c007800b11520234034400f810e003c022808101221acc2e3808b1dea17b2045c087008a0204048860b011606d42e385f5012d0246305808b036a171c8a68aad0d2e20a43af809703a20a3c578814101ae01244a0408b863603ca040c087008a003c04580810aa60242040c0f3155a06d42e38081012d022e3598087008a154c00785c70bea022c048c0c9011b262c0d1864281171a4c6178f2a808b003c2e38045219e022c046894304d90236045808d001e021c2e38677009202443038829066e26a40a48c3c8117023402290cf001e021c2e3808b0092024430388291562263c556408ba61a030c0458a2c8187433c98685c701a5023602280870b8e181c41490cf0cee1d7c0464045a61a021c2e380450186012403481b5013205040e88ef48187171c007860710521d7c0488677066e2ab494d814a808b003c2e38607105200bc2e3867701861bac022811d0101030e3af80c28117022c45840998b8e397c04b8f9c81232bd42e38607105e1dfc413876910524c3452a80911826193c0ec829a811b04cc034400f811a128c043800f2546023433b809910521d7c37580c38c961acc51692731f3902662e386070d2e1a6c657863f01f5003e04680870132003a046c0c3011a003a061c08700d206d497580e30bfe030c44b8a44818717fc06140e395ce04445fa40c38b8e0482045c6130fa5021e1018c4d040605a2040c045023501f60ec8c1480af0cbc01d402b8252038c0bc807d010200ac02b8330805701f40bc86e30252062c279851504360b2409882e90a4617747d98e03011603f439d870b010e2b3478880a500d600ac0108fd3026a3aba043ce032372030c1208eaf1fa607cc810407d8dc613cc305839f0216021c173807c82f313cc21f84390882217404f4173830a228a0b7cf8d002505b633e883882d3171c2fa86b30d79005e0b48017189d05a63598c1b0cf601244d985f5155e1afc3b392231629005e55785f70d6605a40df801682cf00a4049411f823e004a0aec485073200ea05bc6b3016d009601285ba825b00944a4412b804a200a093c0251cf9042e0128d66820f00942d24105804a47a2081c0251b1503f60128e96819f009479140c3804a091204ac0250351024e01286dc80bf2abc13f8b72802f223c62a400b801603cc00b83b50072015c00781c7058e237402f8103021e11d202fc0392116033c1da85ef0126041423b400b81e6005c1da80392216015c349803b0036155c0d281a70386171423580cf00a6026c061809508ae13a449090db0952017c23c810300150256007812b22c203e4096401785a23a0c00780170d26110c01d84a906f602542424017888606dc07980570d2600ec22a84a906f611c436286db002e017e01284d1038e176c0d3855a802f34a424285350fea017c00b88c11b0e221c24c88cc81f700ec24b8b0511b503ce42b805681232bc460986870b1d01fe275801280af003c02b80f30d26148c0838b0d014e074202bc0f3020e00ec02b807f0a9206d4048849915fe171c0e840918a9206d408390a7161901fe03f810700ae03cc01d809109ea2c342e583a88123041c76e407f80ae03cc083803b161a30ec24c908f10521d7c07d807f05fa060c6088d4311460244066801323ae049c5b540fb807630ec84788310f3620a43df875f0b961264344854917da06d466f8281244205ac5b580cd22163e3460887ef00250206012818b0dc616ea02bc0810b8e1b8c079810700762c34344869710521d7c07d8bed016624ac02b40fb820e2c3434485c70d2e20a43df8c4d0bea13cc0c5885d0dc60b1c2168d6d04ce0b6c16682f516d603ec0098127030e07f404f40fb8fde038c60840818dc60b1c07981070b8e2c3413e868903a243ac0da80cd0a3e02042a440f3820e2a9a074c5fd01bf16fc050826f1c4503762d9803a80c316fc03040db885a00ea05ec333007502de2fa80e08167009405b40a1837e1be2040d09508e5009605086810cfe4d1c29180e9004a040c04086d30daa1b2436880dc81031a0433f80810bba0204012839501f23742040c0bd010203cc05980df1c6d02ce0128391017a036c05e8025071602ca079c02501f61a0433f85231c69037e6d7862b1c69036e0408e3f1b6a18b471540bd817a03e401240bd817a02860508024817b02f401286d30d021a0c368803b01be376c0798dcd01fa37142cb80db1b86347c6e8847d07de042c6eb84bd0a36344207ecdcd00760d6c6e140f38186112a06fc03b004a370c1ba80fb1ba102f60798dcd017a00ec06f83711b85037e06f80bd804a02f46ed839518c6009205ec0811b2a02f4079c02501d20e4c6ed81b9212103a6340867f0bba19fc340854a81b700941c68dc300670dbc01d402581b600cc01286810cfe03cc0ae8c7118f603a464b85dd01fa0d4464340fd868203f41cc415d8d0219fc0fc81ed1ad635d42ee857f1ac2465c37f914f10220d446b240f381021a0401980db004a19fc6d38c771aa605740748db50bba36742bf808106a236841ff8c5681b7009433f8681188e175471580811b6a18b430e8e3e80670204340867f0066175462381e5192e36d40b380810d02)))) (q (q (ReplayFast.packedGroup 6 0x665228aa910662a0a008d175033d002e0118081002200b4005805f00f50046151800b00f201ea005c019002203f400c80110296002c015867d005e22ec0fe804901e603ec085808b038a0164308809100a2077c035407b805e052c07191068033006404380eb01f901b633e86bf0ece1aac956806c801700bc00580f3005a020433d80910d661afc3b38099234a03f2016c02d003101b60b086e904161dcc84c822f01b20974052806d05ba1dec384400b8016004400c400b8102002c33e820d010d002e088814101fa0204005807b011a04f4090408d8596002c154407b859606f4154810a80d71adc41c919f0dce1f04374877d002e073c02b86150bf6342c23687b107ca379c0b180a509f603641d183a70a12113c3f081b10e16044c67f806a802706dc226801280a3024419b87ff103e05a2016c02301e600b4017c5f5012100b609a80110102026406b802c8033020403d802f0cfa024400c80510c121b5c36586b3004612bc0c280f3021614ec09f84fb034e4404266407b810e02040118135022a01e610380f28047008c0cb40759e163de409b8f46805b153c0454023929613dc077846f09ea0654277802300ea03b4221815d25fe18bc24481fe80473a0c016869106a204bc22a802d0d2222f4072892501da008c0e4807502b60a4c03c802d124a071c0ca9186805b01d40b488bd019a008c4549187032a00b433e807b051e234c0dd80c8805b04cc016811b0b6a1bf405a407b8d6a01d401188a90266434203cc0cf02ad01d607386cd035e03bc0cb405f8186035c069402d823a2a8200bc057002d002e0cd86d700a213e407e810b010200b4005818d21ea41d2016c4f9021617fc27984f701e6066c36b805100be19ec08884f902161ad40bc81b500ea00b40e281c080eb03cc6178057251d01960e580db0c750146040805103760192028c0650c02014435a8081255a022a00cc011005e006403a80110c1d006635d812d003101d63658011012d01a6892806880cb0044043405180f2004416280510cda19bc330810280a3066c0288191036d014602880650d7604b4162819b0126004403a80130a5605640a882c51d1a43cc851407580a2019400882c50ce2068487190e925760f14176852f001501960cd81ab00e90146008802e803300440284017839e4a3a008c01700560b9400b8e8300f613f410080110016005c015806500f204a40a480910226006433c88d90a8e19e467983a3021610dc181407b80ca01e40a4801100ca01e4005807b012219e42fb8fba80f700440408065056a09ec03c8113001619e487a8091051223640da84b90215019600b84f30022002c1628065011a0aec15c8201010209ec048854702e601ec40590f5030a4894472408d802e00ac172407b821a042a032c01709e6019403ac1910025019600b82c509e601940ac81890119019600b802b003213cc03d807500ca004c0d081d4811b005c015801900cb06ac04f4017802e042c07d8011001619e4032808d033604d40c8910b036e054c08b408d802e03ec048810b0756004400586b5021619e43d8910b02a5019603c8113002e004400580912216042c079815303f1005e88580170121004635d808d0c16012404880810d6619f4008806502d60c9407d810b01e605b41d587b10e9e015c67a8de302d105ae04886b300ca0124046810b010219f4376879702d6044c98b8e8301e505ae04680650122004435980810cfa1afc3c581111f4605ac7dd90f509e62394957808a82a30b1493d40658022006416286bb00f2066c0328e750dca06ac2958a4902b10046015801100f2066c0328187035205ea0a4c45101e500468858011009200ac0a480910c16378c107816882931a440b481490c3a084a008c571009200ac10a821102d205442218091021603cc02b81dd00210856108898d02d1084e22181510afe176c06e908084230244024820f821620cc04541c5885e03ea008c3ab079241b40e2841d002107fe221815103fe41120e0c5ad232901960cd80790382004c032866d064e182c3fa852e838301e40cd81c0841b052c08881410409081e04080d70131080e785900f044a3f320ffd04d09963de20fec00b037e02020fcc45107bd012e1ac804a82470d6409141f786b20d0a0f9c359069100ee1bb803a83d30de401d41db886200ea0ebc35d007507461ba803a839f124c01d41cb8b9200ea0e3c4c70a2507162638de08387131c3f5401389be004a0e0c4e1002506de27180128363109400941ab8a1a004a0d4c5110025069e28580128343117c009419b89da004a0cac4e90025064622d8012831f1ae4009418d8cf21dba0c5c5fd1dc90476217811c830716f401d418194c22e7c59087571749038e13f827d01c505e670380808017002c62740178016005a02fc00b00bd05a60058c5282b7002c148415380160d520a8c00b0ac5052e00583dc8293002c734414180162b5a09ac00b0e9104ce0058a048253002c2f3412380161272090c00b15c904760058a808237002c521411180162eb2085c00b17ed03f60058b7281f7002c62140f38016306a071c00b1579034e0058b4c8193002c4eb40c38016255a04cc00b1365025e00582f1045a313a048c00b18a9019e2b087910596044c0ad88e500ce05ac66c84cb0245023600581a08117002c58a40878016) (q (ReplayFast.packedGroup 6 0x170400540e38ca6002a06ec2c1001503660178cb481ab00bc66540d39412002a067c02f1211032e01792c4819300bc48d40c7a04e002a061d0fb001502fe6e3800a816f186c00540b58afa002a058c6a3001502b636f800a814b1a3c00540a38d1a002a04fc02f1261026e0178962813300bc5614097805e2e2a04ac02f16f5024e0178b7c812300bc48a4075805e0b82039c02f14c901762e6800a80a71744005404f805e2722025c02f04e9010e2e9800a807f1a94005403d88a6002a01dc02f13d500e601789e6806f00bc5624031805e2b22013c02f174500860178baa803f00bc5d34015805e276a008c02f16410036262800a80130024077800e8013002c0078027001a1a942e985d1004200540188f3f00123d44008801f1caa170c0e681ad083200a40f68f3503ca05fc480401f8016004400a8027001a174c1f94011801600247a880311e7e0054013800d001e03c434f8cd7012a068c0d28f351e72010c00f8e55071a042426a8f4f1e9a3c9c7aa927f0162058c2058010803f00540d18f35006207b479f400980623cfc00a80371caa00240d181ed1e6900260058027001a174c00a80371caa00c479f80ad0746008410d81cd003e00f47a6800918ea1f143868703009500de0058015004e00342e98039039a002c013800d071a3d3c202803723160054010821b0ba2064c0d28f39041218747ac40378016009c006838d1e9e3d3494280f0806300bc0188015004208f4004802706ce028c025802f0016009c00685d3002a170c2e892c51eb2366c79a802104623ce40cc823d00124afc10d86ff0e021d3438582090f8a13947a840159e5a00dc79f800d0b5a008c66a803b037e0054545403b805e002c013800d0ba24b147ac85d300b900de0058f2d004e00342e881e703c63cd2010c02f0016009c00685d304ea3cfc0e48f2d005e09bc3c0400d805e002c7ab80371e7e4afc0068f550372335c34791fd038e06440678f3503e207ac72a8f2d018e0412006c00b1eae009c01b8f3f0042003401d8f270a3212c47a9403b805e00dc8f78f3e801b16fc005802f23fa12c42da8c35001a154201bc1ef03ea3cd48948f2c804f002c00780271eae03c47a6803b01f23952018c00d1ca9009e0078f4d03d2074472a810f1ea5001e003800a8043002c003802f00420354305827480433d5c72a81e91e99006e652800a803301644c140158bfa18ec6538814802747f4005400f8016003c00a85d30ba2004c7e6801920a2006c0df805c8037002c00c9051001e00542e886fd15510066005800f002a174430e40158016409c00740138016003c739800b0026003c00a904f0ba6072410d84b10032413400d903d035a474c20581cd0322064c0d281a30386400c00282a304b647d43a8917503ee07cc18e858d208a187c828401b8016003c3478015209e174c6e7838d206e3a6400d81cd090e025200dc00b004e003c258904b007a00fc7858f4701461194025829d02450066005800f096236cc34785d3002642e482284890392086c009800f1b9e40f40d68405063a07340fb8193034a068c04a87992006001426b918b04b6345a00ac00b0f4a003a009c00b0e96002c00785d3002a3f34053802f002a3f34009800503ce0554006900e8027002c00a800f1ce6004c014801c8027002c00a8fcd001e174c2628e730d961b5c30684530c3a198c82881e100ba006c0df801300322ab200ec02f116d0056005800f0ba6213c2e181c9002a075400e8193034a068c8018021005e002c00785d3109e170c00a801d0346001402181a52006064c0e481d504363de41c69037207a0c5c0278031017e1d443f282e1205d00c60188036809f032c01bc0ed1e8d0086017821b001e3de474c92b7201e08f41718f0b205e028c01087e5256a012a00ac00b001e13148258f79009e00f401f8e99206e3c2c03a8f4701461c8a007c00b096a002c01780150d1a208422986cb0d9e00dc8dc800f0a1e002c0178015104200dc34684530d961b3c0078fcd2372214430d904b04ea08ec10181cf00460672007c00f039100de01b904a802b412c00a80379d3200ec81b4015806e024400a800b1ad21b2c04d83571f0601ca01bc00b0122347c011904b1b6635a43a586cb0d9a1fdc1f791b91e76221c8288687039e23845f140158122008c8258053206e005401b8f5d1e8e41442328686812340f482581d7206d023601781c9014e02a413a8fc6811712d40054087895a002a040c02300f7002c0198aa11816020404391490092182450f90fb187e037403d802f173a19f43e886131881021e01780330102302c5ce8aa10cfa021c22188c717ce37dc015408780f600bc5ce8049143e09ac1e68087026219f435f82050f1644cc0dd806c810f18042ff8a1f00922f9a040cc0b154230ec03cc0bd03064d02019caa1133e008c02c80d70066186461d80bd075900ce06b8079010206d4019408187ae01ee3598c408067002c33e8125188230fc35986130bea02dc06e83ad0066213203cc5f51881017e2ff80648057072c2ff802a80b3017c6088a8b15ea002c0178007171629bc02c8c0b00d61ff435a807d182a05f40b640598396016202fc05f181601ac35a80c480d7047c005405f805e2e2c0b886a1028501660ed83b680a336cc005402f9bb2002a016ce890076402a015c0db2329) (ReplayFast.packedGroup 6 0x4405e8053002a04ac02d4015804600340138097002202f40298009003a026c06b80fe8023008c002801d004e06fc00685ad0bfa005c04b800902ca15cc3fd8767002a014c008812b23c6026a00ac01d004e005c2fe800d0b5a06fc2b987fb0ece00d400a8023037e025c52b828f019a035c6a1809e802b008c0028035004e17f400685ad003a06fc2b987fb0ece1d6c0b28017079a025c02581c9051e035c010801502560242010c023001a025c134822f01ca3e5c0e78840802f008c013800d0b5a025c00b80bd2682007200bc023001a16b404b8009003a014c0268092801300cc01e8027000a00e40108049000e00244a98003a256000a004c023000e00cc01c80210092002404c80970bfe13cc0cd8017006d0026011800d007e012400380970afe07640f1817501c6011422180091fea11947f94021804600c4019801d01d61d0c0104031806600c2021c5ff0077015c0554033806600ec4a2803b0066018c4d8403b800a007401c803b000e15fc165804903c6010c0ec817501c639d40cd86b5000e0764006803f0cfa00ac0118443010203f45ec81cf1fe9010e00e867d04de00342d6804f162500ce002801d007200ec003800d0b5a04c433e826f00861e1440a833d00be013c58983e117ea00cc0598b70809f17d402840438046001402c80d70cfa1d7c3df833724460a2c8eb923f0ca2015c2348ae3039e2aec0598b02807700f40438b0c807301ac011803b00860074033809101ae013c3a1803880cf27640318a2c80770014025803d0afe007433e80a900ce001c03589d9007607641f089e3045a078c5038d55005501ae00e80a9001a16b433e86f30c0201445894067944a1bcc5864005800a003201ec06f003b003400e8aa700e601745548a4500c62ab200ec00d007a014c55485fd003a16b433c8aad00a31acc3098818807b008c01e80bd151500f600685ad05aa2ab2017c053001900761378072801f003c035400d804600345228a8b00e619ec1378aad1f3a17d40318aa90146034c550801d154e16fc028802f066e4b7472c881502e22a0c42c892e805f0034556801d154e16fc03b401d801a01cc5568a4500c62aa40458084801b00f400e802f001a019c02590ef03ba01c43bc893280e301c4017406784de020c6db403d801a1acc010402f801a004e3598647013a3132006c023005e003438c8c10801b1c640068013005e00740a38c3b004e289413792ad238e45cc04789a6801b004c017807d007a00d400e867d014e06fc61d802704de471c4d3808f22e62fb441c8c6d0a9e00ac88080d9019a003407c816f0d9a31340339316811f00bc013801d1dd6040203ec02f003a01f40df8027010f018c626407d83b216d413e82bf0e8e07ec1379231004d01460548050805f004c0418007005d01ee0118102805f0294017801d011601c487781e100f6182c05a86cf01ce164203dc02300f603f4221907f1fee073c03e40718c16030a017c01d011600bc038808581761b2c0614071810a4a8c03840858b6a28a2017c013009602a40459025000e008c00e807b0046073c0a38a10803b256c00e85f51625007601880130e322c34583802f0cfa00742a98b11011e051200ec01d0107001c0e5401d806239648ca8ae7003a076a028c0a701e5011e07086490c961f1a022c1db01b60252002c0b1000900fe01f80048087016448b403581ea0012007c6b5001e00d405e867b02ee072c2fe86fb21ae166c320864f148a021c14d81e70172346427888f8806b2a9c007c00f006a015c06b84610d6a010c2a792230c022fb4512875f0f0a02b42788127008a4772021c00f161900d606b8451015a0eb40d988ab0bfe2b8455c86010166274a007c0d7001d00b635a806a803b010c710400581160012007c0bd0bfa0eb2002c02d006a0424078804b001e008c05f80c701ba00a436585ad008e001400e8aa9182a31240df80ff08ca4cfa00ec1d90039011e1e08a9e803b29140378b0c801f00b407880fb003a4b0c007401d806a00b408480cb20ae374c025821b084e18a431390550086008c05f80510d9600740028263007a184c3b881d3010a0e342178cc51d3606d4118823d200a3c343d4871117b20f5c541403d95521c646244035805a014404080c9020900b601680a301da02dc029803d015a0204011803504de009c04b80bd039e40e201ac02d016e014c051803d015a008c04080ed2022365c0e780c4805b00d400f804704de4044041900d1a3e00b48dc8e0f07e2053c007408383ae402a023c0ef0b5a00d4554801f0086312413785fd1b2e361201ac1e3000a076401a802f01ed00d600281d90106011c01a8043148a2c340308030806b175c8dc810d055616b40118051006a01ec08580a903b6271c3008d931a3104361d7800f00a203f2041c61d1d4a243400281d9010600bc0168043070a003c02880850a2e12248094085954201bc61d4083800a0214041858d1ee1042e02580a91b2d042602980b6803b1b3c0468d9b003904160ed800e820701644c440fd83b60202067c0ad12da387c29b40c5818a3042022c0cf017a0362017c02f0089016e01781808017016c00540fb805e220a05dc0bb001503e60a6800a815300bc05440b98172002a079c02f023103c601792be81df1f3c00540ed9042002a075c02f07a5039e017832c81cb))) (q (ReplayFast.packedGroup 4 0x64009800f001a017400e80091452008c01681148037003401f901d2036075c80c4019802613c400780890052009a00ac00f001a017400480168027003c006805d007e007433e8009003e005c588808104de073c0ed91c7135a004c00c8bf1088638940154013801e003402e80090102076c00b81cf003e09bc01f80d500ea40740649062801f007400980250036005401a800f02620074008867d04de00ac01881c90096029c5128f970c0201b41024031819a350c5f64025803600d4007801d002219f40158115144a00945f6401b8e32007200ac00f003a004400a85fd01be109c0ed801b0061001600280f88047008c0af40318046302a012c0050049009e0028e74804300140834019800a08b200bc023182900560118c10801f005c0118019001e00744d3804317d9003e00a89a70046004400a80190042073c0078c3a8043008c0088015003200840b8801d01ae011c006803f004e023400280d70276063c02385f300fe059a013c0050bc6003401a803f15fe10dc2a040218046004400e801901ae011c13791bd135d00560028023002a003401f8011003a00d42a08427020606fc00685ad017a0a5200ac00d0b5a007400881bf002a008c60581db01d1005e03d80790039005605e933e8023008c002800d0b5a009c00b80970012) (q (ReplayFast.packedGroup 3 0x17f404681bf004204e45f8400f800e3122005c00718920014003801d037e005c0088041001a16b413785fd0142037c3a38785102a02bc0fd91dd1f46062c13181610a3a100c02a80d10181001604580070022000c0038005003a00240308c48800f001c001c00f001a0174004801f001e003402e8009001624dc004800b001e003402e8003002600640718015003a2fc401d89ac8033006c005800f001a0174004894d003228a200dc00f001a01740048b108033003c00e800b04de003402e800925c22fc43b186f700c9002e007826f0026003402e803f001218242788019009601a406780250016035403a801a804b) (ReplayFast.packedGroup 1 0x600bc004801d0016003c00b8001004617f40234001800e0074005800f002e0014000800d007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35856 : (runProg 6 (evenMask 217) (s35856,get4 s35856 0) p35856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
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
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h75 h76 h84 h87 h90 h98 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u73 := (R u107 (R u76 (R u75 Z523 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z526 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z529 75) 76) 107)
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s35856 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R Z7646 u28 28),(R u1 Z5 1)⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5767 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6622 u98 98),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z294,(R Z4284 u90 90),Z7848,Z294⟩,⟨(R u57 Z1248 57),(R Z5371 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2223 107),(R Z5998 u98 98),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6816,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4696 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1646,(R Z5489 u91 91),Z1646,Z1646⟩,⟨(R (R Z2422 u43 43) u63 63),Z6292,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z795 76),Z5014,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1838,(R (R Z5607 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2614,Z6460,Z2614,Z2614⟩,⟨Z3613,(R Z7362 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R Z7710 u98 98),(R u1 Z36 1)⟩,⟨Z1080,(R Z5299 u117 117),Z1080,Z1080⟩,⟨(R u71 Z2022 71),(R Z5819 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6668,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4364 u91 91),Z334,Z334⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2268 u12 12),Z6032,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3114,Z6849,Z3114,Z3114⟩⟩,⟨⟨Z621,(R Z4939 u90 90),Z621,Z621⟩,⟨(R u65 Z1698 65),Z5516,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6334,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3412,Z7067,Z3412,Z3412⟩⟩,⟨⟨Z833,Z5042,Z833,Z833⟩,⟨(R Z1870 u98 98),(R Z5639 u117 117),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2660,Z6506,Z2660,Z2660⟩,⟨Z3651,Z7440,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R Z7752 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1118,Z1118⟩,⟨Z2074,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2074,Z2074⟩,⟨(R u57 Z2939 57),Z6712,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4468 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1530 126),(R Z5431 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u76 Z2286 76),Z6092,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3195 126),Z6886,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4962 u91 91) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1765,(R (R Z5541 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2506,Z6376,Z2506,Z2506⟩,⟨Z3475,Z7124,Z3475,Z3475⟩⟩,⟨⟨Z882,(R Z5201 u90 90),Z882,Z882⟩,⟨(R Z1918 u117 117),(R (R Z5686 u63 63) u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2680,(R Z6536 u28 28),Z2680,Z2680⟩,⟨Z3710,(R Z7512 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4108 u117 117),Z7783,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5347 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z6782,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4588 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R Z5458 u91 91),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2345,Z6234,Z2345,Z2345⟩,⟨(R u126 Z3303 126),Z6920,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4985,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,(R Z5568 u117 117),Z1822,Z1822⟩,⟨Z2567,(R Z6418 u98 98),Z2567,Z2567⟩,⟨Z3566,Z7303,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5231 u117 117),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1948 u46 46),Z5732,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2723,(R Z6572 u98 98),Z2723,Z2723⟩,⟨Z3752,(R (R Z7589 u28 28) u98 98),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,Z7656,(R u1 Z15 1)⟩,⟨Z1046,Z5270,Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z5772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),Z6632,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,(R (R (R Z4309 u63 63) u90 90) u127 127),Z298,Z298⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5380 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6004,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u57 Z3022 57),(R Z6829 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4716 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1653,(R (R Z5495 u91 91) u117 117),Z1653,Z1653⟩,⟨(R (R Z2427 u43 43) u63 63),Z6300,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z799,(R (R Z5020 u63 63) u127 127),Z799,Z799⟩,⟨Z1852,Z5615,Z1852,Z1852⟩,⟨Z2625,Z6476,Z2625,Z2625⟩,⟨Z3618,Z7369,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,Z7732,(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R (R Z5306 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2038 56),(R (R Z5827 u63 63) u127 127),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2884 56),Z6680,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4392,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6044,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3119,(R Z6858 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R (R Z646 u73 73) u79 79),(R Z4946 u90 90),(R (R Z646 u73 73) u79 79),(R (R Z646 u73 73) u79 79)⟩,⟨(R u65 Z1704 65),Z5522,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,Z6348,Z2489,Z2489⟩,⟨Z3443,Z7078,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),(R Z5047 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,(R Z5648 u117 117),Z1876,Z1876⟩,⟨Z2664,Z6515,Z2664,Z2664⟩,⟨Z3668,(R Z7451 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3898,(R Z7757 u28 28),(R u20 Z160 20)⟩,⟨Z1124,(R Z5328 u90 90),Z1124,Z1124⟩,⟨(R Z2080 u120 120),(R (R Z5856 u63 63) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2943 57),Z6727,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4511 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2308,Z6112,Z2308,Z2308⟩,⟨(R u126 Z3200 126),Z6890,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z689,Z4967,Z689,Z689⟩,⟨(R Z1790 u43 43),Z5546,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2518 57),Z6392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,(R Z7133 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5209 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R (R Z5697 u63 63) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6546 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3725,Z7520,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z267,(R Z4192 u90 90),(R Z7798 u98 98),Z267⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5353 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2159 u46 46),Z5972,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2959 121),Z6795,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z491 u73 73) u90 90),(R (R Z4647 u63 63) u127 127),(R (R Z491 u73 73) u90 90),(R (R Z491 u73 73) u90 90)⟩,⟨Z1606,(R Z5465 u91 91),Z1606,Z1606⟩,⟨(R u126 Z2380 126),Z6248,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,Z6928,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4990 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1826,Z5575,Z1826,Z1826⟩,⟨Z2579,Z6428,Z2579,Z2579⟩,⟨Z3572,Z7328,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z973 20),Z5245,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1954,(R Z5739 u117 117),Z1954,Z1954⟩,⟨Z2735,Z6588,Z2735,Z2735⟩,⟨Z3759,(R Z7593 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R Z7693 u28 28),(R u65 Z20 65)⟩,⟨(R Z1070 u87 87),(R (R Z5276 u63 63) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u71 Z2007 71),(R (R Z5778 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,Z6644,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z312 7),(R Z4327 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1352,(R Z5392 u90 90),Z1352,Z1352⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6837,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4732 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1657,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1657,Z1657⟩,⟨(R u107 Z2438 107),(R Z6310 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3378,(R Z7014 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z808 u79 79),(R Z5032 u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1862,(R Z5628 u117 117),Z1862,Z1862⟩,⟨Z2637,Z6492,Z2637,Z2637⟩,⟨Z3633,Z7390,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7737 u28 28),(R u1 Z44 1)⟩,⟨Z1103,(R (R Z5314 u90 90) u91 91),Z1103,Z1103⟩,⟨(R u56 Z2047 56),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2894 56),Z6690,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4416,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1485,(R Z5418 u91 91),Z1485,Z1485⟩,⟨(R u107 Z2276 107),Z6058,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3124,Z6864,Z3124,Z3124⟩⟩,⟨⟨Z652,(R Z4953 u91 91),Z652,Z652⟩,⟨Z1724,Z5527,Z1724,Z1724⟩,⟨Z2497,Z6358,Z2497,Z2497⟩,⟨Z3452,Z7096,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5659 u117 117),Z1893,Z1893⟩,⟨(R u20 Z2670 20),Z6519,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3677,(R Z7465 u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4072,(R Z7762 u28 28),(R u76 Z185 76)⟩,⟨Z1128,(R Z5334 u90 90),Z1128,Z1128⟩,⟨(R u57 Z2089 57),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6735,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z450,(R Z4540 u117 117),Z450,Z450⟩,⟨Z1555,(R Z5447 u91 91),Z1555,Z1555⟩,⟨(R Z2319 u46 46),Z6126,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3204 126),Z6894,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z696,Z4972,Z696,Z696⟩,⟨(R u107 Z1799 107),Z5559,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2525 57),Z6404,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3521,Z7158,Z3521,Z3521⟩⟩,⟨⟨Z917,(R Z5215 u91 91),Z917,Z917⟩,⟨Z1928,(R (R Z5707 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2700,(R Z6554 u28 28),Z2700,Z2700⟩,⟨Z3732,(R Z7529 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z271,(R Z4240 u117 117),(R Z7809 u98 98),Z271⟩,⟨Z1222,(R Z5358 u90 90),Z1222,Z1222⟩,⟨(R Z2183 u98 98),Z5978,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z2963 121),Z6805,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R (R Z4671 u63 63) u127 127),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5469 u91 91) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z6260,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3328,Z6942,Z3328,Z3328⟩⟩,⟨⟨Z774,Z4996,Z774,Z774⟩,⟨Z1830,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1830,Z1830⟩,⟨Z2585,Z6436,Z2585,Z2585⟩,⟨Z3589,Z7339,Z3589,Z3589⟩⟩,⟨⟨(R u20 Z980 20),Z5251,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1972 u98 98),(R (R Z5746 u63 63) u127 127),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2744,(R Z6602 u98 98),Z2744,Z2744⟩,⟨Z3775,Z7603,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7697 u98 98),(R u65 Z30 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5292,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2016 71),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2851 u63 63),Z6652,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4344 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5397 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2259,Z6024,Z2259,Z2259⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6843 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z606,(R Z4933 u117 117),Z606,Z606⟩,⟨(R u1 Z1666 1),Z5511,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6324,Z2461,Z2461⟩,⟨Z3385,(R Z7058 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),Z5037,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u98 98),(R Z5634 u117 117),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2646,(R Z6496 u28 28),Z2646,Z2646⟩,⟨Z3644,Z7412,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R (R Z7744 u28 28) u98 98),(R u65 Z64 65)⟩,⟨Z1112,(R (R Z5319 u90 90) u91 91),Z1112,Z1112⟩,⟨Z2061,Z5841,Z2061,Z2061⟩,⟨(R (R u56 Z2902 56) u64 64),Z6700,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4440,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1496,(R Z5425 u91 91),Z1496,Z1496⟩,⟨(R u76 Z2281 76),Z6076,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6876,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z663,(R Z4958 u91 91),Z663,Z663⟩,⟨Z1734,Z5534,Z1734,Z1734⟩,⟨Z2502,(R Z6364 u28 28),Z2502,Z2502⟩,⟨Z3469,Z7113,Z3469,Z3469⟩⟩,⟨⟨Z869,(R Z5196 u90 90),Z869,Z869⟩,⟨Z1898,(R Z5668 u117 117),Z1898,Z1898⟩,⟨(R u20 Z2676 20),Z6528,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3692,(R Z7491 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R Z7766 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5342 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z5899,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),Z6746,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z460,Z4564,Z460,Z460⟩,⟨(R Z1577 u63 63),(R (R (R Z5453 u63 63) u91 91) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2336,Z6160,Z2336,Z2336⟩,⟨(R u126 Z3208 126),Z6898,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z702,(R (R Z4978 u63 63) u127 127),Z702,Z702⟩,⟨Z1818,Z5564,Z1818,Z1818⟩,⟨(R u121 Z2547 121),(R Z6410 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z7166,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1936,(R (R Z5716 u63 63) u127 127),Z1936,Z1936⟩,⟨(R Z2716 u84 84),(R Z6560 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3738,(R Z7578 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4256 u90 90) u91 91),(R Z7817 u98 98),Z289⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5363 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2188 u98 98),Z5988,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6809,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4680 u117 117),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1640,(R Z5482 u91 91),Z1640,Z1640⟩,⟨(R u126 Z2394 126),Z6274,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,(R Z6961 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z781 u12 12),Z5005,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1834,(R (R Z5597 u63 63) u127 127),Z1834,Z1834⟩,⟨(R Z2610 u98 98),Z6444,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3596,(R Z7357 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z5257 u63 63) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1976 u98 98),Z5761,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u62 Z2780 62),(R Z6612 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3782,Z7632,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R Z7647 u28 28),(R u1 Z7 1)⟩,⟨Z1030,(R Z5264 u117 117),Z1030,Z1030⟩,⟨(R u7 Z1987 7),Z5768,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2789 62),(R Z6624 u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z295,(R Z4288 u90 90),Z295,Z295⟩,⟨(R u121 Z1279 121),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u75 Z2224 75) 107),(R Z6000 u98 98),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6817,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4704,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1649,(R (R Z5490 u91 91) u117 117),Z1649,Z1649⟩,⟨(R Z2423 u43 43),Z6294,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3353,Z6990,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z796 76),Z5015,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1849,Z5610,Z1849,Z1849⟩,⟨Z2619,(R Z6464 u98 98),Z2619,Z2619⟩,⟨Z3614,Z7364,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,Z7726,(R u1 Z37 1)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5821,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6672,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4365 u63 63) u91 91) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,(R Z5403 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z6038,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3115,Z6852,Z3115,Z3115⟩⟩,⟨⟨Z623,(R Z4940 u90 90),Z623,Z623⟩,⟨(R u65 Z1700 65),(R Z5517 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6338,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3413,(R Z7072 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z5043 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5642 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2661,Z6508,Z2661,Z2661⟩,⟨Z3661,Z7442,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z5325 u90 90) u91 91),Z1119,Z1119⟩,⟨(R Z2077 u120 120),(R (R Z5852 u63 63) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2940 57),Z6713,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4485,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1535 126),(R Z5432 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u76 Z2287 76),Z6098,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3197 126),Z6887,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z679,(R Z4964 u91 91),Z679,Z679⟩,⟨(R Z1787 u43 43),Z5543,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2507,Z6380,Z2507,Z2507⟩,⟨Z3481,Z7126,Z3481,Z3481⟩⟩,⟨⟨Z897,(R (R Z5204 u90 90) u117 117),Z897,Z897⟩,⟨Z1919,Z5691,Z1919,Z1919⟩,⟨(R u20 Z2681 20),(R (R Z6538 u28 28) u98 98),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3712,Z7516,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,Z7787,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5350 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z5958,Z2145,Z2145⟩,⟨(R u121 Z2956 121),Z6789,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4624,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5460 u91 91) u117 117),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2346,Z6236,Z2346,Z2346⟩,⟨(R u126 Z3306 126),(R Z6922 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4986,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,Z5570,Z1823,Z1823⟩,⟨Z2572,(R Z6420 u98 98),Z2572,Z2572⟩,⟨Z3568,Z7306,Z3568,Z3568⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R Z5234 u63 63) u127 127),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R Z1949 u46 46),(R Z5734 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2726,Z6576,Z2726,Z2726⟩,⟨Z3754,(R Z7590 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R (R Z7689 u28 28) u98 98),(R u1 Z16 1)⟩,⟨Z1047,Z5271,Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),Z6634,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6008,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u57 Z3033 57),Z6830,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1654,(R Z5497 u91 91),Z1654,Z1654⟩,⟨(R u107 Z2428 107),Z6304,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3373,(R Z6996 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z800,Z5029,Z800,Z800⟩,⟨Z1853,(R (R Z5616 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2630,Z6480,Z2630,Z2630⟩,⟨Z3619,Z7383,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7734 u28 28),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R Z5308 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2041,(R Z5828 u117 117),Z2041,Z2041⟩,⟨(R u56 Z2885 56),Z6682,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4393,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1470 u30 30),(R (R Z5413 u90 90) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2273 107),Z6048,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3120,(R Z6859 u98 98),Z3120,Z3120⟩⟩,⟨⟨(R (R Z647 u73 73) u79 79),(R Z4947 u90 90),(R (R Z647 u73 73) u79 79),(R (R Z647 u73 73) u79 79)⟩,⟨(R Z1706 u98 98),Z5524,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2490,Z6350,Z2490,Z2490⟩,⟨Z3445,Z7079,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z5049,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨Z2665,Z6516,Z2665,Z2665⟩,⟨Z3670,Z7457,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4056,(R Z7759 u28 28),(R Z163 u12 12)⟩,⟨Z1125,(R Z5330 u90 90),Z1125,Z1125⟩,⟨(R Z2081 u120 120),(R Z5858 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2944 57),Z6729,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4512 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),(R Z5443 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨(R u126 Z3201 126),(R Z6891 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z692,Z4968,Z692,Z692⟩,⟨(R Z1791 u43 43),(R Z5547 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2521 57),Z6394,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3515,(R Z7135 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z913 u84 84),(R Z5210 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R (R Z5701 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u20 Z2686 20),(R Z6548 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3726,Z7521,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z268,(R Z4196 u91 91),(R Z7799 u98 98),Z268⟩,⟨(R u56 Z1197 56),(R Z5355 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2161 u46 46),Z5974,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2960 121),(R Z6796 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R (R Z4648 u63 63) u127 127),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨Z1614,(R Z5466 u91 91),Z1614,Z1614⟩,⟨(R u126 Z2382 126),Z6252,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3321,Z6931,Z3321,Z3321⟩⟩,⟨⟨Z758,Z4992,Z758,Z758⟩,⟨Z1827,(R (R Z5576 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2581,Z6430,Z2581,Z2581⟩,⟨Z3574,Z7334,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z5246 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1965,Z5741,Z1965,Z1965⟩,⟨Z2740,Z6592,Z2740,Z2740⟩,⟨Z3760,(R Z7594 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R Z7694 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5285,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2010 71),(R Z5779 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 Z2826 56),Z6646,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4328 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1359,(R (R Z5393 u90 90) u117 117),Z1359,Z1359⟩,⟨Z2253,Z6016,Z2253,Z2253⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨Z599,(R Z4922 u91 91),Z599,Z599⟩,⟨Z1658,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1658,Z1658⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6312 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3380,Z7032,Z3380,Z3380⟩⟩,⟨⟨Z811,Z5034,Z811,Z811⟩,⟨Z1863,(R (R Z5631 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2642,(R Z6493 u28 28),Z2642,Z2642⟩,⟨Z3635,Z7391,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7739 u28 28),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z5315 u90 90) u91 91),Z1105,Z1105⟩,⟨Z2052,(R (R Z5837 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u56 Z2897 56),Z6692,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4419 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,(R Z5419 u91 91),Z1487,Z1487⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6060,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6865,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z653,(R Z4954 u91 91),Z653,Z653⟩,⟨Z1726,(R Z5528 u117 117),Z1726,Z1726⟩,⟨Z2498,Z6359,Z2498,Z2498⟩,⟨Z3454,(R Z7097 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5056 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨(R u56 Z2672 56),Z6524,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3689,(R Z7466 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4084,(R Z7763 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R (R Z5868 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),Z6737,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z457,Z4548,Z457,Z457⟩,⟨Z1556,(R Z5449 u91 91),Z1556,Z1556⟩,⟨(R Z2320 u46 46),(R Z6130 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3205 126),Z6895,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z699,Z4973,Z699,Z699⟩,⟨(R u107 Z1805 107),Z5560,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2535 121),Z6406,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z7163,Z3524,Z3524⟩⟩,⟨⟨(R u20 Z921 20),(R Z5216 u91 91),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1930,Z5710,Z1930,Z1930⟩,⟨Z2706,(R Z6555 u28 28),Z2706,Z2706⟩,⟨Z3733,(R Z7544 u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z272,Z4248,(R Z7810 u98 98),Z272⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5359 u90 90) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2185,Z5980,Z2185,Z2185⟩,⟨(R u121 Z2964 121),Z6806,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R (R Z4672 u63 63) u127 127),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5471 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),(R Z6264 u98 98),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3331,Z6954,Z3331,Z3331⟩⟩,⟨⟨Z778,Z4997,Z778,Z778⟩,⟨Z1831,(R (R Z5586 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2586,Z6440,Z2586,Z2586⟩,⟨Z3591,Z7348,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z982 20),Z5253,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1973 u98 98),(R Z5748 u117 117),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2772,(R Z6604 u98 98),Z2772,Z2772⟩,⟨Z3776,(R Z7607 u98 98),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,Z7698,(R u65 Z33 65)⟩,⟨Z1076,(R Z5294 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z5788 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6656,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4352 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5398 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6026,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6844 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4936 u63 63) u127 127),Z609,Z609⟩,⟨(R u1 Z1669 1),Z5513,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2463,Z6328,Z2463,Z2463⟩,⟨Z3386,Z7059,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z825 1),(R Z5038 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1867 u98 98),Z5636,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2647,Z6500,Z2647,Z2647⟩,⟨Z3645,(R Z7413 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7746 u28 28) u98 98),(R u65 Z66 65)⟩,⟨Z1113,(R (R Z5320 u90 90) u91 91),Z1113,Z1113⟩,⟨Z2067,(R (R Z5842 u63 63) u127 127),Z2067,Z2067⟩,⟨(R (R u56 Z2904 56) u64 64),Z6702,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4444,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1497,(R (R Z5427 u91 91) u117 117),Z1497,Z1497⟩,⟨Z2282,Z6080,Z2282,Z2282⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6879,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4959 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨Z2503,Z6366,Z2503,Z2503⟩,⟨Z3470,Z7114,Z3470,Z3470⟩⟩,⟨⟨(R u20 Z875 20),(R Z5197 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1899,Z5670,Z1899,Z1899⟩,⟨(R u56 Z2677 56),Z6530,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3696,Z7499,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R Z7768 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5344 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5918,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2952 121),Z6772,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4576 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1578 u63 63),(R Z5454 u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2339,Z6162,Z2339,Z2339⟩,⟨(R u126 Z3209 126),Z6899,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z703,Z4979,Z703,Z703⟩,⟨Z1819,(R (R Z5565 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u121 Z2548 121),(R Z6411 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,(R Z7297 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z943,Z5222,Z943,Z943⟩,⟨Z1937,Z5727,Z1937,Z1937⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6562 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3739,Z7579,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z290,(R Z4263 u90 90),Z7823,Z290⟩,⟨Z1235,(R Z5366 u90 90),Z1235,Z1235⟩,⟨(R u107 Z2217 107),(R Z5990 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6811,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),Z4688,(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1641,(R (R Z5484 u91 91) u117 117),Z1641,Z1641⟩,⟨Z2401,Z6276,Z2401,Z2401⟩,⟨Z3339,Z6969,Z3339,Z3339⟩⟩,⟨⟨Z782,Z5007,Z782,Z782⟩,⟨Z1835,Z5601,Z1835,Z1835⟩,⟨(R Z2611 u98 98),Z6448,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3606,(R Z7358 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5258,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1977,Z5762,Z1977,Z1977⟩,⟨(R u62 Z2781 62),(R Z6614 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3783,Z7634,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3792,(R Z7648 u28 28),(R u1 Z9 1)⟩,⟨Z1032,Z5266,Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5769,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2790 62),(R Z6626 u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,(R (R Z4300 u90 90) u117 117),Z296,Z296⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5375 u90 90),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6001,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3018,Z6822,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4707 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1650,(R Z5492 u91 91),Z1650,Z1650⟩,⟨(R Z2425 u63 63),Z6296,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3355,(R Z6992 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z797 76),Z5016,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1850,Z5611,Z1850,Z1850⟩,⟨Z2620,Z6468,Z2620,Z2620⟩,⟨Z3615,Z7366,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7728,(R u1 Z38 1)⟩,⟨Z1088,(R (R Z5302 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2024,(R (R Z5822 u63 63) u127 127),Z2024,Z2024⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6675,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R Z5406 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2270 107),Z6040,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3117,Z6854,Z3117,Z3117⟩⟩,⟨⟨Z625,(R Z4944 u90 90),Z625,Z625⟩,⟨(R u65 Z1701 65),Z5519,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6340,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3415,Z7073,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),Z5045,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R Z5643 u117 117),Z1873,Z1873⟩,⟨Z2662,Z6512,Z2662,Z2662⟩,⟨Z3663,(R Z7444 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R Z7754 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),Z1121,Z1121⟩,⟨Z2078,(R Z5853 u117 117),Z2078,Z2078⟩,⟨(R u57 Z2941 57),Z6718,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4487,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1536 126),(R Z5436 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u76 Z2288 76),Z6100,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3198 126),Z6888,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z680,(R (R (R Z4965 u63 63) u91 91) u127 127),Z680,Z680⟩,⟨Z1788,Z5544,Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z6384,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7128 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z909,(R Z5206 u90 90),Z909,Z909⟩,⟨(R Z1920 u117 117),(R (R Z5692 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2683 56),(R Z6542 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3713,Z7517,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4119 u63 63) u127 127),Z7791,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z5960,Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z6791,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4636 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R Z5462 u91 91),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2347,Z6240,Z2347,Z2347⟩,⟨(R (R Z3315 u120 120) u127 127),Z6923,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4987 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R (R Z5571 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2573,Z6422,Z2573,Z2573⟩,⟨Z3569,Z7316,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5241,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R Z1950 u46 46),Z5736,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2729,Z6580,Z2729,Z2729⟩,⟨Z3756,(R Z7591 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z7690 u28 28),(R u1 Z17 1)⟩,⟨Z1049,(R Z5273 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z5775 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),Z6636,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4320 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1312 u28 28),(R Z5390 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6010,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u121 Z3046 121),Z6833,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1655,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1655,Z1655⟩,⟨Z2429,Z6306,Z2429,Z2429⟩,⟨Z3375,(R Z6997 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z801 76),Z5030,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1854,Z5625,Z1854,Z1854⟩,⟨Z2632,Z6484,Z2632,Z2632⟩,⟨Z3620,Z7384,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7735 u28 28),(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2042 56),(R (R Z5831 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2888 56),Z6686,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4405 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2274 107),Z6052,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3121,(R Z6860 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R Z649 u79 79),(R Z4950 u90 90),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1717,Z5525,Z1717,Z1717⟩,⟨Z2491,Z6352,Z2491,Z2491⟩,⟨Z3446,Z7090,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5050 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R (R Z5652 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2666,Z6517,Z2666,Z2666⟩,⟨Z3671,(R Z7463 u98 98),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4060 u90 90),(R Z7760 u28 28),(R u76 Z178 76)⟩,⟨Z1126,(R Z5332 u90 90),Z1126,Z1126⟩,⟨(R Z2082 u120 120),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2945 57),Z6732,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4528,Z440,Z440⟩,⟨Z1553,(R Z5444 u91 91),Z1553,Z1553⟩,⟨(R Z2316 u46 46),Z6118,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3202 126),Z6892,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,Z4969,Z693,Z693⟩,⟨(R u107 Z1793 107),Z5549,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2522 57),Z6398,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3517,(R Z7147 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5211 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R Z5703 u117 117),Z1924,Z1924⟩,⟨Z2694,(R Z6550 u28 28),Z2694,Z2694⟩,⟨Z3727,(R Z7526 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z269,Z4197,(R Z7803 u98 98),Z269⟩,⟨(R u20 Z1199 20),(R Z5356 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2162 u46 46),Z5976,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2961 121),Z6800,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z4660 u117 117),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5467 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2384 126),(R Z6254 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3322,(R Z6936 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z761,Z4994,Z761,Z761⟩,⟨Z1828,(R Z5577 u117 117),Z1828,Z1828⟩,⟨Z2582,Z6432,Z2582,Z2582⟩,⟨Z3575,Z7337,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z976 20),Z5247,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1966,(R (R Z5742 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2741,Z6596,Z2741,Z2741⟩,⟨Z3762,(R Z7595 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R Z7695 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5288 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2012 71),(R (R Z5782 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2829 56),Z6648,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4332 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z5395 u90 90),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2254,Z6020,Z2254,Z2254⟩,⟨(R Z3092 u64 64),(R Z6841 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z602,Z4924,Z602,Z602⟩,⟨Z1659,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1659,Z1659⟩,⟨Z2454,Z6316,Z2454,Z2454⟩,⟨Z3382,Z7036,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5035 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1864,Z5632,Z1864,Z1864⟩,⟨Z2644,(R Z6494 u28 28),Z2644,Z2644⟩,⟨Z3641,Z7394,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R (R Z7742 u28 28) u98 98),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z5316 u90 90) u91 91),Z1108,Z1108⟩,⟨Z2057,Z5838,Z2057,Z2057⟩,⟨(R (R u56 Z2899 56) u64 64),Z6694,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4420 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1490,(R Z5423 u91 91),Z1490,Z1490⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6062 u28 28),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6868,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z654,(R Z4955 u91 91),Z654,Z654⟩,⟨Z1729,Z5530,Z1729,Z1729⟩,⟨Z2500,Z6360,Z2500,Z2500⟩,⟨Z3456,Z7102,Z3456,Z3456⟩⟩,⟨⟨Z864,(R (R Z5193 u90 90) u91 91),Z864,Z864⟩,⟨Z1895,(R (R Z5662 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6526,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3690,Z7484,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,Z4092,(R Z7764 u28 28),Z194⟩,⟨(R u7 Z1135 7),(R Z5340 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2949 121),Z6743,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z458,(R (R Z4551 u63 63) u127 127),Z458,Z458⟩,⟨Z1564,(R (R Z5450 u91 91) u117 117),Z1564,Z1564⟩,⟨Z2332,Z6151,Z2332,Z2332⟩,⟨(R u126 Z3206 126),Z6896,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z700,(R Z4975 u117 117),Z700,Z700⟩,⟨(R u107 Z1808 107),Z5561,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2541 121),Z6407,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,Z7164,Z3525,Z3525⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5218 u91 91) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1931,(R Z5713 u117 117),Z1931,Z1931⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6556 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3735,Z7566,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4251 u63 63) u127 127),(R Z7812 u98 98),Z287⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5361 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2186 u98 98),Z5984,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2965,Z6807,Z2965,Z2965⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R Z4677 u117 117),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨Z1634,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1634,Z1634⟩,⟨(R u126 Z2391 126),Z6268,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3333,Z6957,Z3333,Z3333⟩⟩,⟨⟨(R Z779 u12 12),Z5000,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1832,Z5587,Z1832,Z1832⟩,⟨(R Z2607 u98 98),Z6442,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3593,Z7349,Z3593,Z3593⟩⟩,⟨⟨(R u20 Z983 20),(R Z5254 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1974,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1974,Z1974⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6610 u98 98),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3778,Z7623,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3832,Z7701,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6660,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4355 u91 91) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R Z5399 u90 90) u117 117),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6028,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3102,(R Z6846 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z615,(R (R Z4937 u90 90) u91 91),Z615,Z615⟩,⟨(R u1 Z1672 1),Z5514,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6330,Z2472,Z2472⟩,⟨Z3388,Z7062,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z827 1),Z5040,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1868 u98 98),(R (R Z5637 u63 63) u127 127),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2649,(R Z6502 u98 98),Z2649,Z2649⟩,⟨Z3647,Z7421,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7749 u28 28),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5321 u90 90) u91 91),Z1114,Z1114⟩,⟨Z2069,(R Z5843 u117 117),Z2069,Z2069⟩,⟨(R u57 Z2935 57),Z6708,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4464,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1498,(R Z5429 u91 91),Z1498,Z1498⟩,⟨(R u76 Z2283 76),Z6084,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3181 62),Z6883,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4960 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1736,Z5537,Z1736,Z1736⟩,⟨Z2504,(R Z6370 u98 98),Z2504,Z2504⟩,⟨Z3471,(R Z7118 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u20 Z877 20),(R Z5198 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1902,(R (R Z5671 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u56 Z2678 56),Z6532,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3707,Z7500,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4100,(R Z7772 u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5345 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5930,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2953 121),Z6775,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4584,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1579 u63 63),(R Z5456 u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2342,Z6164,Z2342,Z2342⟩,⟨(R u126 Z3210 126),Z6900,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z704,Z4983,Z704,Z704⟩,⟨Z1820,Z5566,Z1820,Z1820⟩,⟨Z2560,(R Z6412 u28 28),Z2560,Z2560⟩,⟨Z3563,Z7298,Z3563,Z3563⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),Z5224,(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1943,(R Z5728 u117 117),Z1943,Z1943⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6566 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3741,Z7586,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z291,(R Z4272 u90 90),Z7842,Z291⟩,⟨(R u57 Z1239 57),(R Z5367 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2220 107),(R Z5992 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6812,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R (R Z4689 u63 63) u127 127),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨Z1642,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1642,Z1642⟩,⟨Z2403,Z6284,Z2403,Z2403⟩,⟨Z3341,Z6978,Z3341,Z3341⟩⟩,⟨⟨(R Z783 u12 12),(R Z5008 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1836,Z5603,Z1836,Z1836⟩,⟨(R Z2612 u98 98),Z6452,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3610,(R Z7360 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5261,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1981 7),Z5763,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6616 u98 98),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3784,Z7641,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R Z7650 u28 28),(R u1 Z14 1)⟩,⟨Z1044,(R (R Z5267 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5770 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2792 62),(R Z6628 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z297,(R Z4308 u90 90),Z297,Z297⟩,⟨Z1296,(R Z5376 u90 90),Z1296,Z1296⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6002,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u57 Z3020 57),Z6825,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4708 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1652,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1652,Z1652⟩,⟨(R (R Z2426 u43 43) u63 63),Z6298,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3359,(R (R Z6993 u28 28) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z798,Z5019,Z798,Z798⟩,⟨Z1851,(R Z5613 u117 117),Z1851,Z1851⟩,⟨Z2623,Z6472,Z2623,Z2623⟩,⟨Z3616,Z7367,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,Z7729,(R u1 Z39 1)⟩,⟨(R Z1097 u30 30),(R Z5303 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,(R Z5824 u117 117),Z2030,Z2030⟩,⟨(R u56 Z2881 56),Z6678,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4368 u63 63) u91 91) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1464,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1464,Z1464⟩,⟨(R u107 Z2271 107),Z6042,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3118,(R Z6856 u98 98),Z3118,Z3118⟩⟩,⟨⟨Z635,(R Z4945 u90 90),Z635,Z635⟩,⟨(R u65 Z1703 65),(R (R Z5520 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z6342,Z2485,Z2485⟩,⟨Z3441,Z7077,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5046 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1874,(R (R Z5646 u63 63) u127 127),Z1874,Z1874⟩,⟨Z2663,Z6514,Z2663,Z2663⟩,⟨Z3665,(R Z7449 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R Z7755 u28 28),Z141⟩,⟨Z1123,(R Z5327 u90 90),Z1123,Z1123⟩,⟨(R Z2079 u120 120),Z5855,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2942 57),Z6720,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4508,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1541 126),(R Z5437 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,Z6108,Z2295,Z2295⟩,⟨(R u126 Z3199 126),Z6889,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z683,Z4966,Z683,Z683⟩,⟨(R Z1789 u43 43),Z5545,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2512 57),Z6386,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,(R Z7132 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5696,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6544 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3715,Z7518,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4120 u63 63) u127 127),Z7792,Z247⟩,⟨Z1182,(R Z5352 u90 90),Z1182,Z1182⟩,⟨(R Z2157 u46 46),Z5968,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2958 121),Z6793,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z484,Z4644,Z484,Z484⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R Z5463 u63 63) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R u126 Z2377 126),Z6244,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,Z6926,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),Z4989,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R Z5573 u117 117),Z1825,Z1825⟩,⟨Z2576,Z6424,Z2576,Z2576⟩,⟨Z3570,(R Z7322 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u20 Z971 20),(R Z5243 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1953,(R (R Z5737 u63 63) u127 127),Z1953,Z1953⟩,⟨Z2732,Z6584,Z2732,Z2732⟩,⟨Z3757,(R Z7592 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R Z7692 u28 28),(R u1 Z18 1)⟩,⟨Z1054,Z5275,Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5777,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6640,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4325 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2236 107),Z6012,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6835,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4731 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1656,(R (R Z5499 u91 91) u117 117),Z1656,Z1656⟩,⟨(R u107 Z2432 107),Z6308,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3376,(R Z6999 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z803 76),Z5031,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1861,Z5626,Z1861,Z1861⟩,⟨Z2635,Z6488,Z2635,Z2635⟩,⟨Z3632,Z7388,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R Z7736 u28 28),(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),(R (R Z5312 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 Z2044 56),(R Z5833 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2891 56),Z6688,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1484,Z1484⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6056,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3123,(R Z6861 u98 98),Z3123,Z3123⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1723,Z5526,Z1723,Z1723⟩,⟨Z2495,Z6356,Z2495,Z2495⟩,⟨Z3451,Z7091,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z853 65),(R Z5052 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z5658,Z1888,Z1888⟩,⟨(R u56 Z2667 56),Z6518,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3675,(R Z7464 u98 98),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4064 u91 91),(R Z7761 u28 28),(R u76 Z182 76)⟩,⟨Z1127,(R Z5333 u90 90),Z1127,Z1127⟩,⟨Z2083,(R (R Z5862 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z6733,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z447,(R Z4539 u117 117),Z447,Z447⟩,⟨Z1554,(R Z5446 u91 91),Z1554,Z1554⟩,⟨(R Z2318 u46 46),Z6124,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3203 126),(R Z6893 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z695,Z4971,Z695,Z695⟩,⟨(R u107 Z1796 107),(R (R Z5550 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u57 Z2524 57),Z6400,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,Z7153,Z3519,Z3519⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5212 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1925,Z1925⟩,⟨Z2695,(R Z6552 u28 28),Z2695,Z2695⟩,⟨Z3729,(R Z7527 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z270,(R Z4239 u117 117),(R Z7808 u98 98),Z270⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5357 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2175,Z5977,Z2175,Z2175⟩,⟨(R u121 Z2962 121),Z6804,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R (R Z4669 u63 63) u127 127),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5468 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),(R Z6256 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩,⟨⟨Z773,Z4995,Z773,Z773⟩,⟨Z1829,(R (R Z5580 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2584,Z6434,Z2584,Z2584⟩,⟨Z3579,Z7338,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z977 20),Z5248,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1971 u98 98),(R Z5743 u117 117),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2743,Z6600,Z2743,Z2743⟩,⟨Z3763,(R Z7596 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7696 u28 28),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),(R (R Z5291 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2013 71),(R Z5784 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2832 56),Z6650,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4340 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6022,Z2256,Z2256⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6842 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z603,Z4927,Z603,Z603⟩,⟨(R u1 Z1663 1),Z5509,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6322,Z2459,Z2459⟩,⟨Z3384,Z7053,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z821 1),Z5036,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1865 u98 98),Z5633,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2645,(R Z6495 u28 28),Z2645,Z2645⟩,⟨Z3642,Z7400,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R (R Z7743 u28 28) u98 98),(R u65 Z63 65)⟩,⟨Z1110,(R (R Z5317 u90 90) u91 91),Z1110,Z1110⟩,⟨Z2058,(R Z5839 u117 117),Z2058,Z2058⟩,⟨(R (R u56 Z2900 56) u64 64),Z6698,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4432,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1495,(R Z5424 u91 91),Z1495,Z1495⟩,⟨Z2280,Z6068,Z2280,Z2280⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6874,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z657,(R Z4956 u91 91),Z657,Z657⟩,⟨Z1730,(R (R Z5531 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2501,(R Z6362 u28 28),Z2501,Z2501⟩,⟨Z3458,Z7105,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z866 20),(R Z5195 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1897,Z5665,Z1897,Z1897⟩,⟨(R u20 Z2675 20),Z6527,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3691,Z7490,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4093,(R Z7765 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5341 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z5890,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2950 121),Z6744,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,(R (R Z4552 u63 63) u127 127),Z459,Z459⟩,⟨Z1565,(R Z5452 u91 91),Z1565,Z1565⟩,⟨Z2334,Z6152,Z2334,Z2334⟩,⟨(R u126 Z3207 126),Z6897,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z701,Z4977,Z701,Z701⟩,⟨(R Z1814 u67 67),(R Z5562 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2542 121),Z6408,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z7165,Z3530,Z3530⟩⟩,⟨⟨(R u20 Z924 20),(R Z5220 u91 91),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1934,Z5715,Z1934,Z1934⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6558 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3737,(R Z7568 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4252 u63 63) u127 127),(R Z7813 u98 98),Z288⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2187 u98 98),Z5986,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z4679 u117 117),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨Z1637,(R Z5481 u91 91),Z1637,Z1637⟩,⟨(R u126 Z2393 126),Z6272,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3335,Z6960,Z3335,Z3335⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5001 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1833,Z5591,Z1833,Z1833⟩,⟨Z2608,Z6443,Z2608,Z2608⟩,⟨Z3595,(R Z7353 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u20 Z986 20),Z5256,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1975 u98 98),(R (R Z5752 u63 63) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u62 Z2777 62),(R Z6611 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3780,Z7625,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z7703,Z35⟩,⟨Z1079,(R (R Z5297 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z5818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6664,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),(R (R Z4356 u91 91) u117 117),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87)⟩,⟨(R u76 Z1439 76),(R Z5401 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6030,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3106,(R Z6847 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z620,(R Z4938 u90 90),Z620,Z620⟩,⟨(R u1 Z1674 1),Z5515,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6332,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3390,Z7064,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5041 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1869,Z5638,Z1869,Z1869⟩,⟨Z2658,(R Z6504 u98 98),Z2658,Z2658⟩,⟨Z3649,(R Z7434 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R Z7750 u28 28),(R u65 Z69 65)⟩,⟨Z1116,(R (R Z5322 u90 90) u91 91),Z1116,Z1116⟩,⟨Z2071,(R (R Z5846 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u57 Z2938 57),Z6710,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4467 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1499,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1499,Z1499⟩,⟨Z2285,Z6086,Z2285,Z2285⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6885,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4961 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1738,(R Z5538 u117 117),Z1738,Z1738⟩,⟨Z2505,Z6374,Z2505,Z2505⟩,⟨Z3472,Z7123,Z3472,Z3472⟩⟩,⟨⟨(R u20 Z879 20),(R Z5200 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1908,Z5680,Z1908,Z1908⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6534 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3708,Z7510,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4107 u117 117),Z7778,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5346 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5947,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),Z6780,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4587 u63 63) u127 127),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z5457 u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨(R u126 Z3302 126),Z6919,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4984,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z5567,Z1821,Z1821⟩,⟨Z2561,Z6416,Z2561,Z2561⟩,⟨Z3564,Z7301,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5227,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z1945 u46 46),(R (R Z5731 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2722,(R Z6568 u28 28),Z2722,Z2722⟩,⟨Z3750,(R Z7588 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z293,(R Z4276 u90 90),Z7844,Z293⟩,⟨(R u57 Z1242 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z5996,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6814,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4691 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1643,(R Z5488 u91 91),Z1643,Z1643⟩,⟨Z2405,Z6288,Z2405,Z2405⟩,⟨Z3351,Z6980,Z3351,Z3351⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5011 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1837,(R Z5604 u117 117),Z1837,Z1837⟩,⟨Z2613,(R Z6456 u28 28),Z2613,Z2613⟩,⟨Z3611,(R Z7361 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5262,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1984 7),(R Z5764 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6620 u98 98),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3786,(R Z7643 u28 28),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35856 ok35856)
