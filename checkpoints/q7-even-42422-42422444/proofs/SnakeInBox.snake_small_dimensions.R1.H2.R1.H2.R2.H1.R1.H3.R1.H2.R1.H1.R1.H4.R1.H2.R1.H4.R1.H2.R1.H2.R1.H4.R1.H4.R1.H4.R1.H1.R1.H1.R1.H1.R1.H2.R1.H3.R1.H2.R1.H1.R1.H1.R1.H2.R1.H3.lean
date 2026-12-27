import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27646 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 327691) (lf 155653) (lf 155653)) (node (lf 29139809902597) (lf 125351036895272) (lf 29139809902597) (lf 29139809902597)) (node (lf 581641) (lf 1144050653250650218) (lf 581641) (lf 581641)) (node (lf 2056403) (lf 8781316788803793485836) (lf 2056403) (lf 2056403))) (node (node (lf 614411) (lf 1117004867103031372) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8412580083304722071596) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1130488178931875862) (lf 14295916691) (lf 14295916691)) (node (lf 17114783935) (lf 101165136805910) (lf 17114783935) (lf 17114783935))) (node (node (lf 5570256915) (lf 442408) (lf 5570256915) (lf 5570256915)) (node (lf 11437260579116744491030) (lf 1144034160575987764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17114603727) (lf 1130512369261789222) (lf 17114603727) (lf 17114603727)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))) (node (node (lf 10404369013426501148682) (lf 12885770304) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691421873) (lf 9371972912422530613306) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930565173291) (lf 5903633718300100444168) (lf 59930565173291) (lf 59930565173291)) (lf 3490145))) (node (node (node (lf 1597575) (lf 13691347020) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 981896874993221672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 1130493675550572552) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147495) (lf 855785093665898508) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 102264782405656) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 1008900881645305900) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 1130494776270176282) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3252619) (lf 6493992592248802672672) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235091) (lf 112161729380396) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 1026922976333217846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181475939) (lf 1130512369932877872) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 882802289893998640) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 136353669906516) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545760) (lf 1026926275271098432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429720636300764741676) (lf 720650713075810312) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3457387))) (node (node (node (lf 4630814725) (lf 1138794) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732491784) (lf 1026943867054456872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 112713499443340) (lf 1130534357481406472) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130745) (lf 720657310145576980) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695883) (lf 1116976278524985368) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 7113982004) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120901717) (lf 1130500274231050272) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 6272640672762163413028) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 15301640244) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685107373) (lf 1035944469373550646) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382426148) (lf 138001460691006) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506491)) (node (node (lf 123705863954585) (lf 15435907174) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 1008918473831350348) (lf 14161633475) (lf 14161633475)) (node (lf 13503584176538181550126) (lf 7231889363602151653384) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3449251))) (node (node (node (lf 1122439) (lf 123154362794036) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1035922479140732972) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 1130512367516958732) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 891794095985967124) (lf 2056381) (lf 2056381))) (node (node (lf 3288604689) (lf 7822284261949826400280) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1008918473160097844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569931) (lf 134702523777060) (lf 14698569931) (lf 14698569931)) (node (lf 3293463) (lf 855785095276511268) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349911) (lf 105565599039546) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200686117039) (lf 8043645209526441345082) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040911075) (lf 6051162634893771505672) (lf 16040911075) (lf 16040911075)) (lf 3293515)) (node (node (lf 3422904355) (lf 94565113888808) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 1035944469642133588) (lf 117111747289221) (lf 117111747289221)) (node (lf 974899) (lf 7305793433487435923464) (lf 974899) (lf 974899)) (lf 3539327)))) (node (node (node (node (lf 286731) (lf 1105972) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 981886979388424232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973254153) (lf 138001460928574) (lf 5973254153) (lf 5973254153)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691))) (node (node (lf 1663115) (lf 1035944471588290644) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 918828889097732140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 2105599) (lf 6125039693076896153626) (lf 2105599) (lf 2105599))) (node (node (lf 14161191059) (lf 14227767336) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 1144037459110920244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794207) (lf 1130534359494672422) (lf 1794207) (lf 1794207)) (node (lf 3244331) (lf 7305793449980110340134) (lf 3244331) (lf 3244331))) (node (node (lf 120409073868947) (lf 119860458373196) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744825) (lf 9372062984415078187066) (lf 141300197744825) (lf 141300197744825)) (node (lf 58830516477995) (lf 828744803935240200) (lf 58830516477995) (lf 58830516477995)) (lf 3391845))) (node (node (node (lf 1335443) (lf 14630469643) (lf 1335443) (lf 1335443)) (node (lf 95668720124038) (lf 981901273039798312) (lf 95668720124038) (lf 95668720124038)) (node (lf 981897982156300426) (lf 1103478674856214536) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798647) (lf 891789697939456012) (lf 7986798647) (lf 7986798647))) (node (node (lf 918828891648401546) (lf 119856968712216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 1098995421161226388) (lf 1130507970409906202) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163))) (node (node (lf 954846693886673028) (lf 125355869110316) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 981890277923356726) (lf 103916399648939) (lf 103916399648939)) (node (lf 106993846205060452603936802) (lf 1130534360165761072) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3473717) (lf 891820490707484740) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 126458467762266) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 9372062987713613070400) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 828752500516749320) (lf 15906676941) (lf 15906676941)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 17046790270) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1117018059967332392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1130488178260787212) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 828752501322055700) (lf 1040507) (lf 1040507))) (node (node (lf 1433759) (lf 8412490000317058220056) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 1008908577555300404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510288921) (lf 1103490771094913056) (lf 6510288921) (lf 6510288921)) (node (lf 3211535) (lf 7453232293481722200100) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233367) (lf 17046683700) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 1026943867054456886) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604257418382180388) (lf 1103492972534120516) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309887)) (node (node (lf 123708011454617) (lf 17046683754) (lf 123708011454617) (lf 123708011454617)) (node (lf 5167947843) (lf 9150611993433217990732) (lf 5167947843) (lf 5167947843)) (node (lf 17114718415) (lf 828759097586614280) (lf 17114718415) (lf 17114718415)) (lf 3187075))) (node (node (node (lf 1122313) (lf 102258474139655) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 837764092583657516) (lf 59926403964965) (lf 59926403964965)) (node (lf 794641) (lf 1103512759985618956) (lf 794641) (lf 794641)) (node (lf 2007277) (lf 828750302432985110) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 8412670144302153367576) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 1144026463994478644) (lf 3557187603) (lf 3557187603)) (node (lf 6510321755) (lf 1103490771363348516) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 101166076330020) (lf 3277083) (lf 3277083))) (node (node (lf 101715094446217) (lf 123157785346106) (lf 101715094446217) (lf 101715094446217)) (node (lf 864796144299262110) (lf 8412634134196832010298) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040911015) (lf 7305541231908302716936) (lf 16040911015) (lf 16040911015)) (lf 3277139)) (node (node (lf 15235063971) (lf 102258474123304) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 9372062998708729348180) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811059) (lf 8781541966586139164680) (lf 811059) (lf 811059)) (lf 126452897726475)))) (node (node (node (node (lf 77978150488493595035746308) (lf 442379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 1144016568389681192) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829040083011) (lf 1103463281693196296) (lf 58829040083011) (lf 58829040083011)) (node (lf 958565) (lf 828752500785184780) (lf 958565) (lf 958565))) (node (node (lf 42334217674757) (lf 1117015862219309152) (lf 42334217674757) (lf 42334217674757)) (node (lf 8707709974640019669132) (lf 8412670155297269645356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995625029) (lf 1130507970141470742) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018081) (lf 6272640667264605274138) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 15435874344) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 126450951569460) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843297) (lf 1103489672254357546) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 828759099868315690) (lf 3391789) (lf 3391789))) (node (node (lf 8043618172539877081226) (lf 13691076684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171361) (lf 8486457142587358347328) (lf 106115557171361) (lf 106115557171361)) (node (lf 109412288176132714901618730) (lf 6051225685288554807304) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3539301))) (node (node (node (lf 1089541) (lf 15033524320) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 116555346772008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996997) (lf 1103486371437723656) (lf 5167996997) (lf 5167996997)) (node (lf 17114783975) (lf 6493929535256949604372) (lf 17114783975) (lf 17114783975))) (node (node (lf 81605370723245044590002182) (lf 10201415704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1116987273641803820) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 137999044771866) (lf 14161600663) (lf 14161600663)) (node (lf 3383707) (lf 792721501253402656) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 139649520484396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1116998268757737526) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 138001998348358) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7305793463174249873470) (lf 3408183) (lf 3408183))) (node (node (lf 1302679) (lf 126458870415456) (lf 1302679) (lf 1302679)) (node (lf 6644392003) (lf 954875278302806092) (lf 6644392003) (lf 6644392003)) (node (lf 69826438324327) (lf 738665111585325064) (lf 69826438324327) (lf 69826438324327)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 116557292929064) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 94561624293420) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1103473177566429196) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 7305658332095684329492) (lf 2089211) (lf 2089211))) (node (node (lf 1187857) (lf 837753097467379736) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681310224) (lf 981890277923356724) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398278219) (lf 137999447425056) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326223) (lf 7010528450110397169700) (lf 3326223) (lf 3326223))) (node (node (lf 48929945329673) (lf 14227767350) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705591) (lf 1035953265466703926) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369543845) (lf 1130514570432561222) (lf 15369543845) (lf 15369543845)) (lf 3440961)) (node (node (lf 1008911880453079192) (lf 837764092583575592) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6778626117) (lf 9371927890719907987540) (lf 6778626117) (lf 6778626117)) (node (lf 2105583) (lf 855785093397463048) (lf 2105583) (lf 2105583)) (lf 3416479))) (node (node (node (lf 684626317392527492) (lf 125353386082358) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786292772) (lf 1026915279751790636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704933443) (lf 1103478675661520916) (lf 5704933443) (lf 5704933443)) (node (lf 2089087) (lf 6493992586751244533782) (lf 2089087) (lf 2089087))) (node (node (lf 11879587985) (lf 9371900836136794882072) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1035944469373550644) (lf 12550824083) (lf 12550824083)) (node (lf 6510321741) (lf 1130534359360454692) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 882795692824231972) (lf 3277089) (lf 3277089))) (node (node (lf 828750302635278484) (lf 136351925076026) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1144019871287591070) (lf 8412670162993851039802) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9076870067985174806694) (lf 6051198663690790535176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539285)) (node (node (lf 12013887651) (lf 119852807651368) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1144034160576118874) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 5682263784414951669772) (lf 2056437) (lf 2056437)) (lf 954846692946640920)))) (node (node (node (node (lf 1335429) (lf 12885426183) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 105560230330408) (lf 30239321546787) (lf 30239321546787)) (node (lf 99739700883462732043010058) (lf 1130488177992351752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 828753600296828940) (lf 2007269) (lf 2007269))) (node (node (lf 9887797121270128132100) (lf 10200875032) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288719399) (lf 9371900847131911159852) (lf 3288719399) (lf 3288719399)) (node (lf 51132995510293) (lf 137998776336406) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248821441) (lf 855768597501820954) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801155093) (lf 11543150636) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 864793387331960886) (lf 1531963) (lf 1531963)) (node (lf 17248821409) (lf 138000118513706) (lf 17248821409) (lf 17248821409)) (node (lf 3178801) (lf 891806190613872682) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695649) (lf 8412724209487914467392) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315742765) (lf 6125039683181291503624) (lf 7315742765) (lf 7315742765)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 15435874311) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1035947767908483112) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315496973) (lf 1130512367248523272) (lf 7315496973) (lf 7315496973)) (node (lf 1693419988264583256) (lf 693635712381304852) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433745) (lf 83566373699608) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 119852807667764) (lf 12819226791) (lf 12819226791)) (node (lf 135254024700054) (lf 1103473178908606496) (lf 135254024700054) (lf 135254024700054)) (node (lf 3260681) (lf 101165807894560) (lf 3260681) (lf 3260681))) (node (node (lf 10268893331) (lf 13690830900) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 112157300195382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930162520101) (lf 138004682702958) (lf 59930162520101) (lf 59930162520101)) (node (lf 3359035) (lf 891820484265033796) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293657) (lf 126459138850916) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 981896876067078220) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291535) (lf 7305658325498614562824) (lf 69826438291535) (lf 69826438291535)) (lf 3252619))) (node (node (node (lf 73735) (lf 125353386082344) (lf 73735) (lf 73735)) (node (lf 837765199746654346) (lf 954857684640104492) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695947) (lf 134702523580428) (lf 1695947) (lf 1695947)) (node (lf 893021) (lf 101165002588180) (lf 893021) (lf 893021))) (node (node (lf 139277) (lf 1143997876691976216) (lf 139277) (lf 139277)) (node (lf 106114751766673) (lf 1116998268757737524) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696388745191374922) (lf 1103475378200330276) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3162391) (lf 7010555471708161441828) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929301) (lf 15435874358) (lf 88520954929301) (lf 88520954929301)) (node (lf 96114251527134608856825886) (lf 1144040757645852726) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13208400242012121219142) (lf 138002265997386) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227975)) (node (node (lf 2617548835) (lf 981879282806915112) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 140753462198448) (lf 1071957875511640072) (lf 140753462198448) (lf 140753462198448)) (lf 3359103))) (node (node (node (lf 1138699) (lf 954865384912748602) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8043618180232095678508) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470404363979179180050) (lf 1130511268542185492) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1720444884832141374) (lf 6494019608349008805910) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1812111379) (lf 1116976278525526040) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461703188) (lf 1008926169741606964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101288607) (lf 138001058676774) (lf 15101288607) (lf 15101288607)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 119859653066816) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 981886980462428218) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040037) (lf 7010429355525432049672) (lf 2040037) (lf 2040037)) (lf 3473755)) (node (node (lf 29139809902627) (lf 139646432870440) (lf 29139809902627) (lf 29139809902627)) (node (lf 581701) (lf 1144037459111002208) (lf 581701) (lf 581701)) (node (lf 2056439) (lf 7010429357724455305228) (lf 2056439) (lf 2056439)) (lf 83571944275992))))) (node (node (node (node (node (lf 286725) (lf 1138728) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 126450682740776) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973270537) (lf 137999716098084) (lf 5973270537) (lf 5973270537)) (node (lf 2056371) (lf 6051207673089068548108) (lf 2056371) (lf 2056371))) (node (node (lf 1155211) (lf 1008922873824018516) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 7822338316140471222316) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794259) (lf 1130491477466808342) (lf 1794259) (lf 1794259)) (node (lf 17114718399) (lf 855766398478565398) (lf 17114718399) (lf 17114718399))) (node (node (lf 10134659219) (lf 12482723880) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 1026943867054456884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114603679) (lf 1130514568285077542) (lf 17114603679) (lf 17114603679)) (node (lf 3522857) (lf 891813892429758502) (lf 3522857) (lf 3522857))) (node (node (lf 85232590957989897410068490) (lf 136352327729216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421857) (lf 1035930175990972474) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930564976683) (lf 6051207670890045292552) (lf 59930564976683) (lf 59930564976683)) (lf 3514795))) (node (node (node (lf 1204363) (lf 14228185172) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1026932871938015272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 1103473177297993736) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 855760900920426508) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 105563317338136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1130496975293464602) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 828752502127362080) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957843482) (lf 102261695397942) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 891809489148756016) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 139652204838996) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 9371972915721065496640) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941733) (lf 6125057697579801018376) (lf 1941733) (lf 1941733)) (lf 3244397))) (node (node (node (lf 9463472261) (lf 16643981323) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 123152416636968) (lf 1400875) (lf 1400875)) (node (lf 129756131049612) (lf 1103463281961631756) (lf 129756131049612) (lf 129756131049612)) (node (lf 17249018041) (lf 6125057704176870785044) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302663) (lf 1143997876691861528) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 136347495350324) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973385241) (lf 134702523744288) (lf 5973385241) (lf 5973385241)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 15435874356) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 116555346772022) (lf 12953559213) (lf 12953559213)) (node (lf 13134568224772871192612) (lf 1130534361105285182) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522875)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 9150593979034708475980) (lf 15235375299) (lf 15235375299)) (node (lf 17114718439) (lf 7305676339897124077576) (lf 17114718439) (lf 17114718439)) (lf 3473785))) (node (node (node (lf 1237127) (lf 123154631229492) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 94565113954348) (lf 26941055131661) (lf 26941055131661)) (node (lf 647245) (lf 1130514566540247052) (lf 647245) (lf 647245)) (node (lf 2105589) (lf 6125012669280108625942) (lf 2105589) (lf 2105589))) (node (node (lf 270353) (lf 9371810764144247308312) (lf 270353) (lf 270353)) (node (lf 1466419) (lf 1026932871938015284) (lf 1466419) (lf 1466419)) (node (lf 14698569883) (lf 1103486373316771876) (lf 14698569883) (lf 14698569883)) (node (lf 3522841) (lf 882806693040783396) (lf 3522841) (lf 3522841))) (node (node (lf 101715094462601) (lf 112162668904506) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117023) (lf 8412580091001303466042) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007367) (lf 6272523563778688778248) (lf 15504007367) (lf 15504007367)) (lf 3342667)) (node (node (lf 11208532131) (lf 1116987273641295912) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 9371981933915436531796) (lf 125907840311429) (lf 125907840311429)) (node (lf 1007715) (lf 882780299661443080) (lf 1007715) (lf 1007715)) (lf 1138695)))) (node (node (node (node (lf 286739) (lf 425995) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1026922976333217832) (lf 125905692565667) (lf 125905692565667)) (node (lf 729097) (lf 138001863581764) (lf 729097) (lf 729097)) (node (lf 9224480056518695862450) (lf 6272586616372495335436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155085) (lf 1117009264881107028) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 9150503889449974857772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 17249067233) (lf 6272631660065350516762) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403111059) (lf 14630469672) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184537) (lf 1035953265466703924) (lf 136902151184537) (lf 136902151184537)) (node (lf 2089167) (lf 1130500274902138922) (lf 2089167) (lf 2089167)) (node (lf 3260715) (lf 882796792335859750) (lf 3260715) (lf 3260715))) (node (node (lf 837756402512576650) (lf 123158993305676) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691323553) (lf 9150503900445091135552) (lf 106115691323553) (lf 106115691323553)) (node (lf 109412288176133265261609034) (lf 7010438362724686807048) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424613))) (node (node (node (lf 1597587) (lf 14630871130) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 1008922871206674472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981896882577490058) (lf 1130500272620437512) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114800375) (lf 5903633724897170210836) (lf 17114800375) (lf 17114800375))) (node (node (lf 918828891447050372) (lf 123155503644696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702699) (lf 9371972904725949218860) (lf 11879702699) (lf 11879702699)) (node (lf 134154714382484) (lf 1130511268944838682) (lf 134154714382484) (lf 134154714382484)) (node (lf 3449251) (lf 7305658338692754096160) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 126455380754476) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 1026926274868150326) (lf 103916399648923) (lf 103916399648923)) (node (lf 15504023779) (lf 138001461477438) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 108863999901766) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8265096220299510841420) (lf 5033730115) (lf 5033730115)) (node (lf 15906676909) (lf 7231862342004387381256) (lf 15906676909) (lf 15906676909)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 9328558120) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1144039658134208552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 647243) (lf 1103469879031496716) (lf 647243) (lf 647243)) (node (lf 1007723) (lf 738671708655091732) (lf 1007723) (lf 1007723))) (node (node (lf 1695903) (lf 83566508015640) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681343016) (lf 1026922976333217844) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526963769369) (lf 1130512368859136032) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 747687704002871332) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 12482723894) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956091) (lf 1035951066443415606) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789637) (lf 134703328460868) (lf 15369789637) (lf 15369789637)) (lf 3350935)) (node (node (lf 123708011454609) (lf 139654620758136) (lf 123708011454609) (lf 123708011454609)) (node (lf 5704818755) (lf 9371972922318135263308) (lf 5704818755) (lf 5704818755)) (node (lf 17114718383) (lf 7231916385199915925512) (lf 17114718383) (lf 17114718383)) (lf 3219847))) (node (node (node (lf 2751668233) (lf 102263909990454) (lf 2751668233) (lf 2751668233)) (node (lf 26941055082509) (lf 918828887084285996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256589733904) (lf 1130534357749841932) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 2007229) (lf 7305631311597431685142) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 8486457120597125791768) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 981901273039798324) (lf 3959873587) (lf 3959873587)) (node (lf 6241869909) (lf 1130512369127571492) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 1071957877390688292) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349897) (lf 125356808634426) (lf 101715631349897) (lf 101715631349897)) (node (lf 1144019871287689390) (lf 918836585679126586) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 16577781959) (lf 630578720528236552) (lf 16577781959) (lf 16577781959)) (lf 3391829)) (node (node (lf 11476983971) (lf 105557411659816) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 9150593986731289870426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 679987) (lf 909801897425715208) (lf 679987) (lf 679987)) (lf 10201653272)))) (node (node (node (node (lf 1106053) (lf 1138742) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 954868679756480552) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 1130484879457419272) (lf 58829979623499) (lf 58829979623499)) (node (lf 958549) (lf 7010501415318493364236) (lf 958549) (lf 958549))) (node (node (lf 9887652990688889487364) (lf 1144037459715145824) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 8486457131592242069548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995624981) (lf 1130512368188047382) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018049) (lf 6494019610548032061466) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 868392) (lf 14161240211) (lf 14161240211)) (node (lf 16644513944) (lf 136347495776308) (lf 16644513944) (lf 16644513944)) (node (lf 53332555800609) (lf 1130511270018580522) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440941) (lf 792726998811541546) (lf 3440941) (lf 3440941))) (node (node (lf 1302559) (lf 136353133035596) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 9150539929242110165056) (lf 106115557105825) (lf 106115557105825)) (node (lf 1941613) (lf 7305604282303086018568) (lf 1941613) (lf 1941613)) (lf 3359079))) (node (node (node (lf 872488965) (lf 15301640199) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 1117009263874179112) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996941) (lf 1130507969201946632) (lf 5167996941) (lf 5167996941)) (node (lf 2089207) (lf 828744804740546580) (lf 2089207) (lf 2089207))) (node (node (lf 1187979) (lf 136349643374616) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 1144008871808679980) (lf 11745452199) (lf 11745452199)) (node (lf 2023623) (lf 1130534358689366042) (lf 2023623) (lf 2023623)) (node (lf 3178761) (lf 855785095008075808) (lf 3178761) (lf 3178761))) (node (node (lf 10256524826167014998022) (lf 442420) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911211163) (lf 954875276826345526) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 138002266783818) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 882809986475393086) (lf 3424567) (lf 3424567))) (node (node (lf 1564831) (lf 15033253984) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833871) (lf 8781388844198808289288) (lf 61030076833871) (lf 61030076833871)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 116553870016523) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 837764092583641132) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 747678907909849108) (lf 2056411) (lf 2056411))) (node (node (lf 1140957193) (lf 864774695634255896) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1008911876090232884) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398278171) (lf 1130534359092019232) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195157) (lf 7453250307880231714852) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233353) (lf 14630469686) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216672815) (lf 125351439925302) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 134703462678598) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881)) (node (node (lf 1008911880453079184) (lf 864785690750451752) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6778691653) (lf 8412724220483030745172) (lf 6778691653) (lf 6778691653)) (node (lf 1958065) (lf 882806691161735176) (lf 1958065) (lf 1958065)) (lf 3441021))) (node (node (node (lf 79174032212100) (lf 125351036895243) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786243596) (lf 1116987273641377836) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933395) (lf 134702523645972) (lf 5704933395) (lf 5704933395)) (node (lf 69826975227967) (lf 828752501456273430) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 792721505079361672) (lf 9150566928849641881624) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 102266595197074) (lf 116555346772020) (lf 102266595197074) (lf 102266595197074)) (node (lf 6241820749) (lf 1130496976098770982) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 891802892078989348) (lf 3195173) (lf 3195173))) (node (node (lf 828746454143238280) (lf 139650460008506) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1144019321196232862) (lf 9150539925943575281722) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892581) (lf 6124985639985762959368) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 15235113123) (lf 123151745187880) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 8486529217773582450784) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267)) (lf 1008889888475185176)))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 1116998268757737512) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1103469878763061256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 828755799320117260) (lf 2007253) (lf 2007253))) (node (node (lf 9887797121270329483268) (lf 94568200896536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228259887) (lf 8486484153190006341676) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 1130534358420930582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 891797394520850458) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122309) (lf 11543167020) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576115739) (lf 918836583665713206) (lf 34638576115739) (lf 34638576115739)) (node (lf 17181712544) (lf 1130534359763107882) (lf 17181712544) (lf 17181712544)) (node (lf 3211569) (lf 855785096081817648) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 125358553464916) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 8486511185782886891584) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693645) (lf 6493974564656153624584) (lf 7315693645) (lf 7315693645)) (lf 3359083))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508196) (lf 119853881704488) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344827939107644646129676) (lf 1130514566271811592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 206716307161204) (lf 6051252713483388846100) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695889) (lf 83566507917336) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 123151745204276) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 1130494776672829472) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 7305793446681575456800) (lf 3293449) (lf 3293449))) (node (node (lf 10671562903) (lf 14227767348) (lf 10671562903) (lf 10671562903)) (node (lf 9224218816401005428890) (lf 1117004865827602486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 55531981545509) (lf 1130511271360757822) (lf 55531981545509) (lf 55531981545509)) (lf 3391803)) (node (node (lf 53330676293649) (lf 15301689444) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291503) (lf 7453232278088559411208) (lf 69826438291503) (lf 69826438291503)) (lf 3375481))) (node (node (node (lf 188423) (lf 125353654517800) (lf 188423) (lf 188423)) (node (lf 837764100167843978) (lf 981879282806980652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 1130507969470382092) (lf 16040714443) (lf 16040714443)) (node (lf 1711434936395595868) (lf 855765298966937620) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214731785) (lf 7084387477402337886232) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 1144019866924613684) (lf 12953460909) (lf 12953460909)) (node (lf 12765696388745191374874) (lf 1130496975964553252) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3211543) (lf 7305703376888051138596) (lf 3211543) (lf 3211543))) (node (node (lf 84122774184073) (lf 868406) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251522628260181950494) (lf 136347495776310) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400242012121219110) (lf 1130534361910591562) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293511)) (node (node (lf 2885984291) (lf 1008900880973791272) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 9371954912317672259668) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007735) (lf 7231979435594699227144) (lf 1007735) (lf 1007735)) (lf 3383707))) (node (node (node (lf 106507) (lf 981886982677020730) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 8412553061706957799468) (lf 103915460059277) (lf 103915460059277)) (node (lf 1745107) (lf 134700107235348) (lf 1745107) (lf 1745107)) (node (lf 1720444884832075838) (lf 7231916392896497319958) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5570207763) (lf 1143997876692402200) (lf 5570207763) (lf 5570207763)) (node (lf 11363716796102272647188) (lf 1026940568519524404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843407) (lf 1130507971215212582) (lf 1843407) (lf 1843407)) (node (lf 3260711) (lf 7453277330577507614758) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707987) (lf 123158187999296) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028256) (lf 9371927876426256826426) (lf 175926223028256) (lf 175926223028256)) (node (lf 16644882660) (lf 7231790284410349322248) (lf 16644882660) (lf 16644882660)) (lf 3490139)) (node (node (lf 55528894275619) (lf 116553870131240) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973270597) (lf 9372063005305799114848) (lf 5973270597) (lf 5973270597)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 548869) (lf 11543085067) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 136347495350312) (lf 55528894341157) (lf 55528894341157)) (node (lf 729157) (lf 138000118751274) (lf 729157) (lf 729157)) (node (lf 1859795) (lf 6272568601973985820684) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 1008922874092453972) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 8265060173910305767468) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 1103472078725873686) (lf 1728707) (lf 1728707)) (node (lf 9445881521099734106302) (lf 891795195497594902) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10403094675) (lf 12885426216) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1035951066443415604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794255) (lf 134701315194918) (lf 1794255) (lf 1794255)) (node (lf 3162411) (lf 101166210547750) (lf 3162411) (lf 3162411))) (node (node (lf 102815008776339) (lf 139650862661696) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 9371981919621785370682) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801099) (lf 6124994647185017716744) (lf 61030076801099) (lf 61030076801099)) (lf 3309923))) (node (node (node (lf 1335435) (lf 14227767307) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 112157300195368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 1130494775062216712) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 7305793435686459179020) (lf 8523800679) (lf 8523800679))) (node (node (lf 918813498284261508) (lf 112160387203096) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228243495) (lf 8486529189186280128556) (lf 4228243495) (lf 4228243495)) (node (lf 134154714497220) (lf 1130500273828397082) (lf 134154714497220) (lf 134154714497220)) (node (lf 3285391) (lf 7305649331493499338784) (lf 3285391) (lf 3285391))) (node (node (lf 83572884127876) (lf 119858310889516) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 1116994970222805046) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913024067) (lf 134701986283568) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 1071953475720118320) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933327044768) (lf 1035933474525855808) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941709) (lf 6272631650169745866760) (lf 1941709) (lf 1941709)) (lf 3211631))) (node (node (node (lf 10000343173) (lf 16644137080) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 1117015860944044072) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 1130484879725854732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410315284664) (lf 6272631656766815633428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1433735) (lf 774702702281457688) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 139646432886836) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865689) (lf 1130507970812559392) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 7231871364596804927524) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 868404) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565801365676) (lf 1117009263874179126) (lf 105565801365676) (lf 105565801365676)) (node (lf 13134604253569890156580) (lf 1103490773510832196) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244351)) (node (node (lf 106113677861009) (lf 139653412798566) (lf 106113677861009) (lf 106113677861009)) (node (lf 8338874188302428700867) (lf 8486529206778466173004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911055) (lf 765686709349597192) (lf 16040911055) (lf 16040911055)) (lf 3506553))) (node (node (node (lf 1368199) (lf 125353654517812) (lf 1368199) (lf 1368199)) (node (lf 59926672416811) (lf 1116987273641361452) (lf 59926672416811) (lf 59926672416811)) (node (lf 794703) (lf 134699570364428) (lf 794703) (lf 794703)) (node (lf 2105581) (lf 6272586621870053474326) (lf 2105581) (lf 2105581))) (node (node (lf 401425) (lf 9150503878454858579992) (lf 401425) (lf 401425)) (node (lf 3691421747) (lf 112157300195380) (lf 3691421747) (lf 3691421747)) (node (lf 14698504347) (lf 1130507971080994852) (lf 14698504347) (lf 14698504347)) (node (lf 3195163) (lf 891813892295540772) (lf 3195163) (lf 3195163))) (node (node (lf 88520954912905) (lf 116560715481146) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551866543) (lf 864793390150582330) (lf 140200551866543) (lf 140200551866543)) (node (lf 16577847527) (lf 6493884492663606050824) (lf 16577847527) (lf 16577847527)) (lf 3490125)) (node (node (lf 11476967587) (lf 1144008871808172072) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1117009263874359380) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007667) (lf 7453376393276635529224) (lf 1007667) (lf 1007667)) (lf 9060024331)))) (node (node (node (node (lf 548883) (lf 1138740) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 102261695397928) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 138004682154094) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 7305631306099873546252) (lf 2007157) (lf 2007157))) (node (node (lf 24740152582149) (lf 119856096428122) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707655931444491223180) (lf 9371864818334892130348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 1130500273559961622) (lf 1744981) (lf 1744981)) (node (lf 17249067201) (lf 6493992588950267789338) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013723795) (lf 15033172008) (lf 12013723795) (lf 12013723795)) (node (lf 12886417560) (lf 1117018059967332404) (lf 12886417560) (lf 12886417560)) (node (lf 2089119) (lf 138001058709546) (lf 2089119) (lf 2089119)) (node (lf 3309867) (lf 891803991590617126) (lf 3309867) (lf 3309867))) (node (node (lf 981871590588432522) (lf 125358016593996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744801) (lf 8265096213702441074752) (lf 141300197744801) (lf 141300197744801)) (node (lf 109412288176133265261609002) (lf 7305586267904576503816) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457381))) (node (node (node (lf 1597603) (lf 15033171975) (lf 1597603) (lf 1597603)) (node (lf 126455045701766) (lf 1026937269984591912) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982089117834) (lf 134702523547656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 6051207677487115059220) (lf 16712130791) (lf 16712130791))) (node (node (lf 647175) (lf 125354526933016) (lf 647175) (lf 647175)) (node (lf 11879702695) (lf 1035922479409578028) (lf 11879702695) (lf 11879702695)) (node (lf 1728711) (lf 1130512368456482842) (lf 1728711) (lf 1728711)) (node (lf 3514795) (lf 7231916398394055458848) (lf 3514795) (lf 3514795))) (node (node (lf 116558434312324) (lf 11543593004) (lf 116558434312324) (lf 116558434312324)) (node (lf 103916399583387) (lf 1035933474257109046) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789635) (lf 134703329247300) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 111063023157322) (lf 3522869) (lf 3522869))) (node (node (lf 1302683) (lf 139652607492186) (lf 1302683) (lf 1302683)) (node (lf 5570601027) (lf 8412670172889455689804) (lf 5570601027) (lf 5570601027)) (node (lf 15906480301) (lf 7305649318299359805448) (lf 15906480301) (lf 15906480301)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 9060139048) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 136347495776296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 647239) (lf 1103472078054785036) (lf 647239) (lf 647239)) (node (lf 1007707) (lf 6494001592850987663380) (lf 1007707) (lf 1007707))) (node (node (lf 1695919) (lf 837753097467363352) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 1116994970222805044) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120901657) (lf 1130514567882424352) (lf 8120901657) (lf 8120901657)) (node (lf 3260687) (lf 6494019616045590200356) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 12885426230) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 123152416636982) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789605) (lf 1103512763743715396) (lf 15369789605) (lf 15369789605)) (lf 3375425)) (node (node (lf 864779649745617040) (lf 94561490010152) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042021443) (lf 1035940071595622476) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144045712428351662) (lf 7305703361494888349704) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 112159514787894) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 954857684640120876) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1103469879568367636) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 720658409657204758) (lf 1941693) (lf 1941693))) (node (node (lf 10805715081) (lf 954846691000483864) (lf 10805715081) (lf 10805715081)) (node (lf 3959840787) (lf 1008922871206674484) (lf 3959840787) (lf 3959840787)) (node (lf 6241869901) (lf 134701180977188) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 7453340379872779288612) (lf 3211553) (lf 3211553))) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1144019871287689374) (lf 9150503897146556252218) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15503777959) (lf 5534689829625983565832) (lf 15503777959) (lf 15503777959)) (lf 3473749)) (node (node (lf 12013854883) (lf 112155286732840) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 9371972930014716657754) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 111830139851395718072385586) (lf 1071931485487562760) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 83571943735320)))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 125355869642884) (lf 1026926274868150312) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979639883) (lf 1103464381204840456) (lf 58829979639883) (lf 58829979639883)) (node (lf 958517) (lf 7453223273088327909388) (lf 958517) (lf 958517))) (node (node (lf 9887797105876965343236) (lf 1035953267681312868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 954857686116761644) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 1130514567211335702) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105569) (lf 7010528444612839030810) (lf 2105569) (lf 2105569))) (node (node (lf 1220629) (lf 16643981352) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 139646433312820) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510288929) (lf 1130512369530224682) (lf 6510288929) (lf 6510288929)) (node (lf 3457325) (lf 7305793452179133595690) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 139651667968076) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 8486484164185122619456) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742821) (lf 693629115311538184) (lf 7315742821) (lf 7315742821)) (lf 3408231))) (node (node (node (lf 1409359877) (lf 15301640203) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1144030862041055272) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 1103489669972656136) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023655) (lf 7010438369321756573716) (lf 2023655) (lf 2023655))) (node (node (lf 1187975) (lf 139648178307096) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 9372062976718496792620) (lf 12819226795) (lf 12819226795)) (node (lf 1630359) (lf 1103472079396962336) (lf 1630359) (lf 1630359)) (node (lf 3211529) (lf 891813892027105312) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856673923078) (lf 12482723892) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9224227824150620029098) (lf 1008918473160097846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1035953273856082082) (lf 16443179096) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473719) (lf 891817185730150462) (lf 3473719) (lf 3473719))) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9371900864724097204300) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324303) (lf 828753600028393480) (lf 69826438324303) (lf 69826438324303)) (lf 3473779))) (node (node (node (lf 13221798021) (lf 116557561364520) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 864785690750517292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 1130496974353940492) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 6494019607249497178132) (lf 2056379) (lf 2056379))) (node (node (lf 2214731789) (lf 1026904284635512856) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1026926274868150324) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 1103473179177041956) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 765702102512386084) (lf 3227925) (lf 3227925))) (node (node (lf 10330573015638421454868) (lf 15033172022) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823216672799) (lf 1117018059967332406) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 138001997561926) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1008911880453030032) (lf 918828887084204072) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 6778560517) (lf 8486511196778003169364) (lf 6778560517) (lf 6778560517)) (node (lf 1941681) (lf 891813890416492552) (lf 1941681) (lf 1941681)) (lf 3473789))) (node (node (node (lf 83572078723204) (lf 126452897726518) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318390292645) (lf 7084387488397454164012) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 1130507970007253012) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884832141422) (lf 828753600967917590) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1204243) (lf 8486511163792654336024) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1117009263874179124) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843419) (lf 1103478676869480486) (lf 1843419) (lf 1843419)) (node (lf 3227941) (lf 7231889380094826070054) (lf 3227941) (lf 3227941))) (node (node (lf 828750302635278472) (lf 112163071557696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581121) (lf 8412697184591615311930) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 6493920521460625080328) (lf 16711999717) (lf 16711999717)) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 126450682724392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 9150621011627589025888) (lf 15503843527) (lf 15503843527)) (node (lf 2007251) (lf 6124985642184786214924) (lf 2007251) (lf 2007251)) (lf 1026904286984699928)))) (node (node (node (node (lf 1204359) (lf 12886040640) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 1144019866924613672) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 1130491476527284232) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023543) (lf 765688908372852748) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787525) (lf 10200973336) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 8412724198492798189612) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 1130491477735243802) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 6125057710773940551712) (lf 3195139) (lf 3195139))) (node (node (lf 10182981044251920580612) (lf 102266124582956) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 981886979388424246) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 138001058758704) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 855780692129726512) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (node (lf 7121298999747529801888) (lf 9150593972437638709312) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315693613) (lf 828750301493461000) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 2483200005) (lf 15436177510) (lf 2483200005) (lf 2483200005)) (node (lf 1333088032240467976) (lf 1117012562409111592) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 112713566560397) (lf 134699301928968) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 828750302298767380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 837753097467265048) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 125351036895284) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 1130496975696117792) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 891800693055733792) (lf 3178765) (lf 3178765))) (node (node (lf 711652314142883974) (lf 14630469684) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227823600260169882) (lf 1008922871206674486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930162274341) (lf 1130512370872401982) (lf 59930162274341) (lf 59930162274341)) (lf 3440955)) (node (node (lf 10625612834976808763408) (lf 136354743648356) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 13503516619794991923246) (lf 747672310840082440) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408249))) (node (node (node (lf 319495) (lf 954857684640038919) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 1008900880973856812) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695943) (lf 1103489670241091596) (lf 1695943) (lf 1695943)) (node (lf 2105595) (lf 7305793440084505690132) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 7527109335172172431384) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 954875276826345524) (lf 11879686289) (lf 11879686289)) (node (lf 12765696388745191309338) (lf 1103478676735262756) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3227927) (lf 7453277329477995986980) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462613) (lf 16643981366) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405471) (lf 139646433312822) (lf 106115691405471) (lf 106115691405471)) (node (lf 13208400238163494748198) (lf 138004682096728) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195211)) (node (node (lf 6644080675) (lf 1026915279751708712) (lf 6644080675) (lf 6644080675)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 974947) (lf 7305766411889671651336) (lf 974947) (lf 974947)) (lf 3408255))) (node (node (node (lf 221195) (lf 102261695397895) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 837764095804915756) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698586323) (lf 137998642118676) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902529086) (lf 792716003695263766) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 11543085096) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1035947767908483124) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2089185) (lf 1103489671985922086) (lf 2089185) (lf 2089185)) (node (lf 3309863) (lf 792724799788285990) (lf 3309863) (lf 3309863))) (node (node (lf 10404224882845061103626) (lf 125357211287616) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926222913568) (lf 9150593969139103825978) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030211084387) (lf 7305577260705321746440) (lf 61030211084387) (lf 61030211084387)) (lf 3318163)) (node (node (lf 29140078370853) (lf 119852807667752) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294601) (lf 1117018059967381604) (lf 4765294601) (lf 4765294601)) (node (lf 2023603) (lf 7305577262904345001996) (lf 2023603) (lf 2023603)) (lf 1143997877296545816))))) (node (node (node (node (node (lf 155659) (lf 11543863340) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 954865381221548072) (lf 55528894275589) (lf 55528894275589)) (node (lf 565257) (lf 138000521404464) (lf 565257) (lf 565257)) (node (lf 1859763) (lf 6493929530858903093260) (lf 1859763) (lf 1859763))) (node (node (lf 1400971) (lf 1026937272601968724) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 8412634126500250615852) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 1130493676490096662) (lf 1728659) (lf 1728659)) (node (lf 17249067257) (lf 1071939182068957206) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013707411) (lf 13690830888) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1117015860944044084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2089179) (lf 137999850078246) (lf 2089179) (lf 2089179)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179))) (node (node (lf 120409073901723) (lf 116561923440716) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 1144016568390074426) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 6493929528659879837704) (lf 61030076604459) (lf 61030076604459)) (lf 3375461))) (node (node (node (lf 1597579) (lf 14228217940) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1117004865827602472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1130496974085505032) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800631) (lf 882782498684698636) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046280383705464964) (lf 116558433779736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1026915280154820652) (lf 7449468967) (lf 7449468967)) (node (lf 134154714497172) (lf 138001058578458) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293443) (lf 6494001599448057430048) (lf 3293443) (lf 3293443))) (node (node (lf 116558434312338) (lf 123156845821996) (lf 116558434312338) (lf 116558434312338)) (node (lf 105016045559963) (lf 1144016568389681206) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913024035) (lf 138000521166896) (lf 6913024035) (lf 6913024035)) (node (lf 3424565) (lf 104465953390654) (lf 3424565) (lf 3424565))) (node (node (lf 1319071) (lf 125358956118106) (lf 1319071) (lf 1319071)) (node (lf 9445602263833815416992) (lf 1144019866924957760) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941677) (lf 6493992579054663139336) (lf 1941677) (lf 1941677)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 17046683659) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756131000460) (lf 1130485979237498892) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056315) (lf 6493992585651732906004) (lf 2056315) (lf 2056315))) (node (node (lf 1695879) (lf 6862963498122637312024) (lf 1695879) (lf 1695879)) (node (lf 26941055115281) (lf 954865381221548084) (lf 26941055115281) (lf 26941055115281)) (node (lf 8120967257) (lf 1103489671583268896) (lf 8120967257) (lf 8120967257)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 16643981364) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 1008926169741606966) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1130512371275055172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277119)) (node (node (lf 123705863905425) (lf 16643981418) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 1026932872340865100) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 8781415865796572561416) (lf 16040911023) (lf 16040911023)) (lf 3539321))) (node (node (node (lf 1630343) (lf 126452897726516) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 1144008871808237612) (lf 24741897609229) (lf 24741897609229)) (node (lf 794701) (lf 137998105247756) (lf 794701) (lf 794701)) (node (lf 2105533) (lf 6125039690877872898070) (lf 2105533) (lf 2105533))) (node (node (lf 9731940489) (lf 8265096191712208519192) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 1117004865827602484) (lf 3959857203) (lf 3959857203)) (node (lf 1126020317460381850) (lf 1103489671851704356) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 909828290805055524) (lf 3244315) (lf 3244315))) (node (node (lf 101715631349909) (lf 119859250413626) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551866527) (lf 9150449853951027707962) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911047) (lf 7231754255613330292744) (lf 16040911047) (lf 16040911047)) (lf 3178833)) (node (node (lf 12013838499) (lf 3624304680) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276964839618) (lf 1144030862041235540) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 811091) (lf 891787498916200456) (lf 811091) (lf 811091)) (lf 9060139019)))) (node (node (node (node (lf 548899) (lf 442375) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 1116994970222805032) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829174317131) (lf 1130480481410842632) (lf 58829174317131) (lf 58829174317131)) (node (lf 991349) (lf 6272631652368769122316) (lf 991349) (lf 991349))) (node (node (lf 42334217707533) (lf 1117015861950873696) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 8265096202707324796972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369429) (lf 138001058545686) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105593) (lf 828752501724708890) (lf 2105593) (lf 2105593))) (node (node (lf 14161207443) (lf 15301640232) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 1144039658134208564) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465285836958) (lf 1130507971483648042) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3326251) (lf 1071947978161979430) (lf 3326251) (lf 3326251))) (node (node (lf 981886983952621706) (lf 126457528238156) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171377) (lf 8412670166292385923136) (lf 106115557171377) (lf 106115557171377)) (node (lf 109412288167125515646877738) (lf 675614716802023432) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 15033171979) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455515504774) (lf 1035944469373550632) (lf 126455515504774) (lf 126455515504774)) (node (lf 1679437) (lf 138001058430984) (lf 1679437) (lf 1679437)) (node (lf 2040055) (lf 6124994653782087483412) (lf 2040055) (lf 2040055))) (node (node (lf 647215) (lf 126454038577176) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 9150620983040286703660) (lf 12819243183) (lf 12819243183)) (node (lf 1728663) (lf 1130514567479771162) (lf 1728663) (lf 1728663)) (node (lf 3547567) (lf 7305703374689027883040) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 105560230330422) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789603) (lf 134703463465030) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 130854232637528) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 8486457149184428113996) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 7453223270889304653832) (lf 1957999) (lf 1957999)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 116553870016519) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 1144050653250650152) (lf 96218878664867) (lf 96218878664867)) (node (lf 909391) (lf 1130493675819008012) (lf 909391) (lf 909391)) (node (lf 1007675) (lf 7231871355800711905300) (lf 1007675) (lf 1007675))) (node (node (lf 7600842271574581133446) (lf 1026904284635496472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 1144016568389681204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 134700912541728) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233365) (lf 13690830902) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576148527) (lf 1117015860944044086) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676933) (lf 1130534361507938372) (lf 15906676933) (lf 15906676933)) (lf 3408193)) (node (node (lf 1008894837821472912) (lf 94561624227880) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5704884293) (lf 1117004865827848268) (lf 5704884293) (lf 5704884293)) (node (lf 1958125) (lf 792708307113869320) (lf 1958125) (lf 1958125)) (lf 3391869))) (node (node (node (lf 684626317392527492) (lf 123154362794038) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068262641749675245580) (lf 981879282806997036) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 1103472078591655956) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936815292) (lf 6272631657866327261206) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 11879456905) (lf 9150539907251877609496) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1026937269984591924) (lf 12550824099) (lf 12550824099)) (node (lf 6510321749) (lf 1103512761596231716) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 7305793448880598712356) (lf 3244321) (lf 3244321))) (node (node (lf 720660063086346376) (lf 12483117114) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9371810785588751483038) (lf 8265096210403906191418) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143297191) (lf 5903624711100845686792) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)) (node (node (lf 15235080355) (lf 116553870114856) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839556) (lf 1035947768177016922) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023669) (lf 5534689831825006821388) (lf 2023669) (lf 2023669)) (lf 918817895927611416)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1035933474257109032) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 1130485978969063432) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 738667310608580620) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017446539126980612) (lf 1117019160485757030) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 134700241453078) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105537) (lf 7453250302382673575962) (lf 2105537) (lf 2105537))) (node (node (lf 46732801122323) (lf 17046683688) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261784) (lf 1144050653250650164) (lf 136352328261784) (lf 136352328261784)) (node (lf 1585320401323098144) (lf 1130514568553513002) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522861) (lf 882798991359115306) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 119860995244116) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 9371927879724791709760) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315742797) (lf 6051252706886319079432) (lf 7315742797) (lf 7315742797)) (lf 3424615))) (node (node (node (lf 2483101701) (lf 15301959780) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 1026940568519524392) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 1103490769484300296) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 675621313871790100) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 774702701744554008) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 116553870131252) (lf 16040452267) (lf 16040452267)) (node (lf 2023575) (lf 1130493677161185312) (lf 2023575) (lf 2023575)) (node (lf 3227913) (lf 909828290536620064) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 12885426228) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150620029082) (lf 1026932871938015286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 16845832280) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 1071961172301512766) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293663) (lf 139653010145376) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161584323) (lf 8486484170782192386124) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324271) (lf 7231871349203642138632) (lf 69826438324271) (lf 69826438324271)) (lf 3506547))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 918828887084269612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1130500272888872972) (lf 13893198023) (lf 13893198023)) (node (lf 1007725) (lf 792714904183635988) (lf 1007725) (lf 1007725))) (node (node (lf 3288473613) (lf 83569997692952) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 1035933474257109044) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 1130494776941264932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 828759099465662500) (lf 3277077) (lf 3277077))) (node (node (lf 10330573015638421438472) (lf 15301640246) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 96111964126363120197550110) (lf 1144039658134208566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 1130534361642156102) (lf 61029808136231) (lf 61029808136231)) (lf 3211591)) (node (node (lf 1335331) (lf 954857684640038952) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1008922871877861460) (lf 55531042086981) (lf 55531042086981)) (node (lf 2105521) (lf 101164197281800) (lf 2105521) (lf 2105521)) (lf 3539325))) (node (node (node (lf 83572548509830) (lf 7113981963) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318390292621) (lf 7527109346167288709164) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 882786899080019988) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544902529086) (lf 747680007421476886) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 9150593950447406153752) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703204) (lf 1144030862041055284) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17114603739) (lf 1130500274633703462) (lf 17114603739) (lf 17114603739)) (node (lf 3162407) (lf 828759099599880230) (lf 3162407) (lf 3162407))) (node (node (lf 828750302635262088) (lf 116561118134336) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356162593) (lf 8486484160886587736122) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040039) (lf 828743704423596040) (lf 2040039) (lf 2040039)) (lf 3440987)) (node (node (lf 1351717) (lf 136347495333928) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 1117015860944126048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 828743704692031500) (lf 2007219) (lf 2007219)) (lf 1035911486239457304)))) (node (node (node (node (lf 1335431) (lf 13690830859) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 954875276826345512) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1103472077786349576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 792710506137124876) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 10200989720) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 8486511174787770613804) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 1130493676758532122) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 6272631663363885400096) (lf 3227907) (lf 3227907))) (node (node (lf 10182981059645284720658) (lf 105564659515436) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 11585104751532957909034) (lf 1008908577555300406) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913040483) (lf 1130507971886301232) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 7305793455477668479024) (lf 3260721) (lf 3260721))) (node (node (lf 4228112407) (lf 14227947604) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545776) (lf 8486529200181396406336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315497005) (lf 7305631303900850290696) (lf 7315497005) (lf 7315497005)) (lf 3441003))) (node (node (node (lf 4630683653) (lf 868363) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732508168) (lf 1144034160575987752) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129756131049668) (lf 137997836812296) (lf 129756131049668) (lf 129756131049668)) (node (lf 206716307144792) (lf 7305631310497920057364) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1433739) (lf 1026904284635398168) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 126450682740788) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1103478676466827296) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 1071944679627096096) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 15033172020) (lf 1253401) (lf 1253401)) (node (lf 12953559227) (lf 1026937269984591926) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418382426180) (lf 1130514569895690302) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473723)) (node (node (lf 10625756950164884619280) (lf 139653278580836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 8486511192379956658252) (lf 15235342531) (lf 15235342531)) (node (lf 13503584176538449985582) (lf 6494019600652427411464) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3424633))) (node (node (node (lf 581639) (lf 9060139060) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1026915279751774252) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1103490769752735756) (lf 16040714439) (lf 16040714439)) (node (lf 2056429) (lf 882786896731209748) (lf 2056429) (lf 2056429))) (node (node (lf 139273) (lf 9371783742546483036184) (lf 139273) (lf 139273)) (node (lf 12953460881) (lf 981896874993221684) (lf 12953460881) (lf 12953460881)) (node (lf 104576584816600607743361050) (lf 1130500274499485732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 792723700276658212) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929289) (lf 17046683702) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117051) (lf 1144050653250650166) (lf 140200686117051) (lf 140200686117051)) (node (lf 13208400242012120989734) (lf 5460866824533992112136) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244363)) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 9371972926716181774420) (lf 125908377247941) (lf 125908377247941)) (node (lf 974931) (lf 855758701897170952) (lf 974931) (lf 974931)) (lf 3441023))) (node (node (node (lf 352267) (lf 102263910383674) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 9150422824656682041388) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 1130534358286712852) (lf 14295916739) (lf 14295916739)) (node (lf 17114783983) (lf 855785094336987158) (lf 17114783983) (lf 17114783983))) (node (node (lf 3422773267) (lf 426024) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 1117012562409111604) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843359) (lf 1130511269750145062) (lf 1843359) (lf 1843359)) (node (lf 3408169) (lf 855785095410728998) (lf 3408169) (lf 3408169))) (node (node (lf 10404368998033136959498) (lf 126456722931776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421881) (lf 1026922976736215098) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030211084363) (lf 666607517547266056) (lf 61030211084363) (lf 61030211084363)) (lf 3408225)) (node (node (lf 55528357437477) (lf 123151745204264) (lf 55528357437477) (lf 55528357437477)) (node (lf 729159) (lf 1144039658134257764) (lf 729159) (lf 729159)) (node (lf 2056419) (lf 666609716570521612) (lf 2056419) (lf 2056419)) (lf 1105960))))))
set_option maxRecDepth 524288 in
private def p27646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c350504981ca02c2823c7db0e7141161da8446a087032c1b9504181c2037460e503f8c2a0bdc7da863aa07b09846274f77808a3dda81dc03500d940e668185571aa11afe3e586be9fab3f541664f4f8ca6328465785571f0e32b2358c5ed0cb63d3c3d746798d6219e281bc4b518c140d63e58706a0670654058809520631b1c3e486bc9fdf020c7f7502f88a611546a8502d8d9602c2815c6a9059940a602e805f1a01409e0eb825ca04b155c1d783f2a04700a412e50218ca6114c22a901f9a463e1c6904fd9810a3f6280ec06d000204c280dc65f0cba176280ccfdf194d405e022806ea027404c05847218e4202c280ac7b90db9404e36e87b90d951c863668f7502611a8605886cb0d421b7409b42cf81621b3c16786a98d521c82807c5871929400e03e807f19453ffe2d88a609fa3020c7e84ff98f921b627f7c04301453fb602d8ffe9fa7016c01b80db028e01b40588fd30d653fae15c8fcb80ca08a234dc7a70dd119de330865f0caa19dc80780830d363f2c15c8feb051607ac12e4fcd8aaa0fca7e5c69b19e2403c7e68d091f9608d462080611fbb010c0394fcb8d3619dc330865f0caa19447e581931fba334c803828b1fd30ad41b94fcb9f963fac6944fcb8d36342480780830cee097c330865f0caa0afc14582b504ba00a47fc8cb300fa3fb47e580e119a63fa469c4fed8caa0ad4807808304ba007c7e684490366033a7e5c29900ba19543288fca8d3706cc34d4fcb9fae0dd41b546a59fde1bda34dc69b19a619543288fed06d51a6e80980c5057234243528c41202a04fc02e900f0cee0a0469480e11fba06d432a865106d6400c1ba8163037a326c3758fcb0d361b6409946a5a01e19dc13c8d1b20260ae468480c5050234a414b86550ca20dac1ba86a4a02b403c0268fcd00dd404e32a865106e54046030806e9fd70abc32a865103663fac1b7500f8cee403c15786550ca240440d9836ea02319dc7f5900f8cc2197c32a828f0526021c15a900aa01b0a4c805c1e504b940263e586c8a00f069432a8651055e0e2c1b746778cee34e2802c6eb037d3f9e7f386cea007198432e86550ca20dac7fbc373055e0e9a33bc6550ca23fdc33b8d29070a0dbc800c0b705c13fa632a8651034a0e1c1b746779fd2346c33b826119e2098c635804d01063f340514fff81fa3ff605886cb1ff71a8436e81329ff306ac7e34ff78cee3fa468d80b9017e0abc694826104c633c46358ff5809a028a352c6a5027e05340a38c7f19363fce081813c8d4b08dc0708fdd037a1bc4352871f05a13fc6098806d0db23fbe3e486b28da71f2c369467783661954328837311fa19dc15c82af1a1234a4119821119e13fb61c38d389fd70e1469c4fe98caa085604382149f9703d407e8fca9fcf08847f2c6a90df93f8e3ee879d8fa21e727f0c6fd01621aa43674fd98caa194c7ec4215856a0962108c211003208527efc6550ca6063e042818e9fbb064c32a8653032a065c6598c9b010a3f627edc1df04413f6608581909faf0b247eac0b10e323f4e3e486c69fa3012c0514fcf9aae3e1c6ad4fcd8caa1944606c0b701720dca55ac1e3045101d60308074955f3d1431c4677981a15e433b8ab08d57006c016820e8cef30346ae8651156a15cc55786250a4619dc3ef86ab0f2e0ffc2ac46778ca22ad432383470ced3f2e7e38cb29f93189433b86b18fb21ac43e6c7cd0cb53f1e32a86531f8702140c84c0d868e30343238f471f853f161f884b89f8719444984f478c3e3d1a1b6c45d07ed0dae1b680c906d51cde34485c30d091abe35787369f830c847dfc7390d621eec31d4fa99f521ce27dec61b0c893eee0f681ef0c151ab635687c49f730f1c2234fb78c3e3eb27cfcf9f0e713ed63de87258fa21c927d9c7bf0d561d441bc4fb18d621d327d7c6270cf11cbe3ed872e9f5b192433c47278e4e0dec35587509f571f647d4c7db0e453e9e17c8f6b8cb63dac3934fa58b4a19ba7d1c2e504360c0a3d9c7b30bd93e86328862b0d091dce3ed87729f3f1f6c3dd4f9d8d561ccc1824f9b8caa0cdc19c82ef04ad3e663e087269f2f0b7c16b80ce9f2b00a401585349f2707cc15b82569f230ad412a4f8f8566095a7c6c5a907be10fa7c5c627069a0c0a713ce2704d63c820f3c1e703ca3dfa7c4c3371efe021c0f282b504ad3e1e0448457077610b27c2c1250052084a7c1c2cd1f031bdc3e48718867719541a0833a9eff195419d4f7d8ca21a347bdc3430cdd3dc67b884b89ef3019c31a83f69eef0184076816500e13dd63d386de9ee7019c22b856b87ee158c2b5860a90f3021c19d88789ee3069c319850e9edf18442a48f6d8cb61e2c7b5c7c10fa507a60f381e90c153da6044845908593d9e23080ce88d7112c2354f6581da068c0af81ce9ec703b4030816b00dd075605a80c303a507460ea80b703a13d8630b862b0c893d7e06481d29ebb194432a8b869eb701847acc0ef00e53d5e03080729eab069c0e681cf0d3219ba7a9c65b06f21f3c3e8874e9ea313b432684130b2e136432d87731e9f1f6c3e64f4d856e09627a5c60f0c7615047a4c7bd0f131f443c44f478c7619dc7a2c7bb1e871f6c3ec4113822606327a0c60f098e18fa31ec60f0c4618f279fc47f090200ba79ec64f05d60d2418f423183d60acc1184f3b843608ea31cc60f0c71) (q (ReplayFast.packedGroup 6 0x96214ac0fd00fa3ec2112c6510caa0dd4112836b052a408617f8ffb8816350214ac3750caa1944112836b19f60d241a682949f6305f436ccffb0dcd0a56328865512e508961ba814701b606b40c980b7019201640018ca100fa420c36c86df0f921e9c35e86b30d9a08940588fb119ae00dc036823919ee0b8414a825f203b024c6294fb181b602dc05e80591f6201b4018803318a632640518cf704f241b27d8c1ad194201f41ba80db016e03241618cf719320b846298d2984be33460198092844b06cc67d8377209633da001c1ad0326032c05e86530cbe334466d8003194a07841128c9f1622174c65990a320e108960a380db035a064c06580c900b2194411a81d91fe24074153877d19661bf411240038326336c668814701b6016403e90830db21b7c3e487a70d661b3437d800318ae34a4019823500d9336e0a380db046e0a647f8400380b2051c0c990830dbe1e9c37d86d90f921acc35e8cd101b6032c064865119b63ec47f8806d054e000c01b8cf1044b0894805c5550b993ec606d80b70192016411a82e104be402c7d882a70ba633c2805c07d019202f432a81d7000609740498c549f631b3403e819301621bec06580c90ca2089c2aa85cd19e216cc82f89c899e3346c5888cf099b701640a3819321061b7c3d3870b0df61b3403e80db019602dc064865103be0a7c05882270aaa0b842e6825f0492091c2d9831d0366350a668c14701b6064c05b80c900b23ec403e90830db21b7c3e487a70d661b3437d870b215608dc11a8d29212a0b84668825f19b6077c14f85d3049202c411385b319e134a60c980cb0192194480581df053e02c411390210aaa173469450ab828e036c0c980cb019201643288ff100da0a6414f82a7000600dc8058225212a15542e68d1a9f63051c06d81ad032603247d88ff105320a7c652909519453ec60d680c9046e08d47d88ca48adf15bc2e650a98552346a813c5690b993f6e06480bd0caa3f6c11090271915429e06480bd0caa3f6c110902719793fc602c901d0efa1bf4110800b00063fc280ec0590d761b8480e50a5999a3e1c6654cb7997a2c4465b50a38852411421650a181621b1c3e4871905a1427e68f82ff1919427680a86e6a1373d745b25009802202c4804869ca1331df4386500b8caa337c685808720152c460f28b10a12f079414750918206419214ac295212a33cc1519090a12b020c32a827704b1424e21780a4a097412c848c5d31a1140c681880b0a11f0e5418b508d9a160c7468f508b810e3022844cc7506f92c4632a808704ea096a560cb111581421e18e817ca10b1adc360508381fa04c239cc0650e71420603f824691f7183c47d507b858a0df2839c34b06f1302632a8c088e771f4439d501980b2036c0cb81bd0262405e80a86ee9f831e9c3854fbf834e074a7d8cc9f19a303ac14082e09933020c07582811fe931d63df8750981307ac159825c974f25145adc8b10232267a114c2ad04512d4e31d8b2f8cb61ef43e887ce8e031ca4176c7ad0e0107864ad81e105da0d4432889c896232c446418153182d2c460a5814918392b0664c8cd1028e30fa55ac0b70186405a356c6ad0edd1ce61568ab483c30784176c65512dd078639c81e105da2b04597838520ce0af480d4ac18e72329c0d590188e7334ac1768ac1181241ec0f082ed165e19445ae864705ce0c8439c87db0e461eec17c88fb16b60c2c46b81451a8123ee30f863a90ef146c28747758fa21dd2176c2ed0c8e3ebc3ee87d10e7641ca176c2eb0c8e19441768c010c1e188c7e042ed85d6194458a861503c219445d389130c8e195419087390fb61c8c1768d2b194e06ac1b982b9055e2c5467c8d1d04660bda176c5f10ca218041858b1511f60be408a8119094e2f9a0f0c9130c8e194432a837506d630240f082eb06421ce43a187db0eaa1c8c3dd87e105da21dc5888b1505ee080c2bc8bfe9623191c17583210e7a1f0439987390fb61c8c60489131f623e2c119821b05ee15dc58848778c8e19447d78c0085db188c31d41e18caa19441ba836b1a5632a4042907b0ca6078446b81ad0322005c0828c750282050c6628f63186507863288b5d10ee244c32a837506d641ec323813f16a62d6c7df83210646078417690810ea61d543f08fb6a103016c1bc837b058a0b0c0cb8249026240543844fbf8ca22d7430f865506ea0dac6048fbe96a7194432a837506d6244c604864715820b9c19087390fb61c8c17b82030af22d4a3dfc7c10f7d41fe36780b0a0f732a47ec8c908ed71f443b550798c2a0b9c17c4f5d86ea195483d90791eb941f632a8b6520f7194483d834906a22e9a83dc65116ba0d2c5974fb1a0e60de47d88738a0f30d34591507785ce0bda83acd3f08a6350a7ecc1a91fb141ce175835106411f663ed87d91f6d41c66518587195d41be076815f00dd41b614b829919e541ae230850ea0d3039c7f7505da0ba0af4833c6510caa06cc1b9506580c606bc09e50638ca2173422482cea0c3197c2ec505f80ba1b3437d80b10b72089a82ec2bf20351c163e48704a07b414c81e8c54a0b7039c03750598ca6345c7c38d14a0af1ee437c5055846608dc610505384d6098c66d505181da073235bc7b90d6d413e3298c3b1f0e30e281dc05d046e40ea826c05b0265412e329845308aa340c7c38d008d43) (ReplayFast.packedGroup 6 0x7c01482ff027a326a805c65108c2402c813c2bb204d402e230819d0ba6420c8059087096a41c46798d191a16322c0a5823705fe3fc2843c44d08963542841c29b054a33da805c5d308c2067403e80590ca202c436587b90df2100483e8d1520da0adc805507d88c2067403e84b520e233cc83ad05f191541c632882b70ace1732836c0590caa340468a8d21010e0adc12e823703ae088a82fc0fd05fe1a82817c557170540861559094a01f0934005817c9fcf155c1f94d319a7a0dbc1c28d309a870ed466bc0eb088d1b6636c842c8cef19dc6a14c879aae0ff46a74c838066025a53ac0b10d9e1df43d485c08def318c14782630ded1b6601080ce8da30af41b941bd9fce02c20bdc655010e0adc12e802d0ca6116c216400381be000c0d680cb0192194c200817b195a3e1c2b78cd682f7069c0bd8401035a000c84590030326032c06480590ca6194432a81b303621bac36886d91f0e06f453a86e50f961b240588c8720ea0c745bd8b79190616d46694a7582fe060407e831d192106f606480cb000610040d986eb035a422c801819300b240840de80b0852b324464a800d05291b4606480cb000615bc36c44558da202c20bdc1a70802000c0c980cb0192194c0d981b10dd605ec53a86d91f0e15bc83a831d190e320c22a4c879936114c64a4c8380b2320a36cc1b1036610040d680032116400c0c980591996324c81780fd028e1b6253ad08b1a2a15bc81046eb8dd60a841518d3d0ade350a375d08b1a1e34542b78c8682f706c40d98401035a000c84590030326032c06480590ca602c436487cb0dca1c1c8178f870ade06f40bd817d001603f4126900f193505ee0de86cb0f721b740d9819302f60c7453a8cc4837b1b2c3dc86dd0d8e1f2437581b30006422c0de8d0ea05f324c68a8d3d01fa421a22ac45519a5408682c84531a35406664390189f9f194c7e750199a1e0a8c6a14a759fc229d20dec1bd19793f8602c814702653f6e2b9821299af000c84581ad083f07848388cb2852b161c20f41bd835a000c8458ca3032601640d88c8b028e420c14a83490379321e15090a88adf19442b7400d85420c74006800f0306105c1264c83828e0a5222ac1a708a92b068178d5708a2356a53ac1b119211d1e1308d0e8e8b1b1c05846f786ee0c7453a46c58ace34821acc5d319490d5e1ab82a7055233ea1abcd09054a350a1a7c25f05990b467f082228007000c0d686510caa06cc0d88c91190232241688237046a32346438b1119160c742e98c9b069e086c59385b116450d3e00181b119120b4411b8c8d0ba606b464081b3192208d46438b1119160c741a7807d054a069c64180db032601641ab8c9b0ca617fc2fc8655049a2e0c38385710f963e1c3648c9508a602c21abc1b1000632241688237191a174c64d8235190e2c4464586530b0e32547c3840119250b4600181b1191206cc64881a719060b441bb8c8d0e8e0d3c0d68c8100fa0a9406d819300b20d5c37e877d0d9e113c0584357854a194432a822106920d3450842d1800606c4644834f035a320403e81b319220a940d38c8301b6064c06580c900b2194c32882d1044615541ac85cd191a326c2ab8c931f0e325422980b10d8e1b243e487cb0d7a1c1c1ab8c8b063a161c1264359869e06b4640807d1906036c648819300b2198432e82bf074641f47c08c9b0b6640821a7c0c9017a19540eb81df04ba322a168c059000606c40d98c91035a320464481a71906036c1a782a50dee1f2438c835905a2427a1acc1b10006069c64180db035a320403e8c8903663244152819300b21bf43be86cf01621be43dc87450e121b141ab8c8b03be0c741ac824d0b6a1d1e2e98c9a86af06b40d88c8100fa069c64180db019202f432a8259212a097c6688c46869f01f415281930196032405e86530caa3f6c37e86f90efa1ee4367874501620d5c18e8c8b04ba00b4216844b1929000e001834f15821d1c80c4cb783262e5a3a3c19305fe0a943a38cb701fa01640d38cd688ab194c2298455214932de0d6871e8e8f06b438f8235046e0bfc15281930196032402c86510caa01f40d38cc101be32dc0ef831d164e0d5c3a287470f721e9c37c905f044e402c669501980064062825c5871a1d4086153805901ba42827fac26118b63fd46724f818532032c06486510b9a15541118f8105a12b060018ac12033069c0d98cc49e9f1f44694c7b10bd9335e8538b978dfa1df4370813695830dd41a78003035a1c7c03e82ff054a04bc0c980b70192016403481a71582420c36f87a70df61c2c8538237046a330465b82e116c3077c18e825f048d1c7e0d38c9c8d870d2c4af434f8006069c65d42c98ca6194432a8b29172e0d445b040038366000a112c059046a00dc0364003844a051c0d682c900060d3c654400383260b243618cdb044a051c06d82a500060d3c0d680c9017a195412c9003032601640f08ca51946077c2e98cb3089e161c0588f4f0d96415c11340038d860b240da86610cba000c16d83a28d870b240d68225028e32841a7c0fd20310b268108cfb0d86314c0d68ca1044a051c06d8193019202f402c8655037a0a54378834f063a1e9c679871f04ba096484a81e504be33dc66b823905911b0e0d68ca100fa08940a380db0326032405e80590caa06f414a86f1063a1e9c67986c31a52))) (q (q (ReplayFast.packedGroup 6 0x171418e8b7916f6060c203800b020203fc123826504c21b745bb85230c4a15643c987950fb61f443c387b10a8617b45ba8c030aa2302a36ec5670d8a34022e2c00500fa0164200846b053602c436587b90df211842e28d1500ce159c20383f70766344a2e2c651056e41c42e6855520d911ae2d78005001e01f402c86530c8e194432a8d1f1a42301c0ce8f8708be41c4691856f1a16423467b908303be2de45bd86c5016216245bb86c90c4a1f2c2ac86e50f2a060c3e8810101fe34a2006c31d141100160018005001a1124226844f08963f3c2b78c4f1aa1003600282ad000600340ce819b1aaa401c64884b508d5003600282ad0006194432a8373001a00141568065001e01f400180590ca6100437580b10d961ee436e8c090b8a19dc69e8f87203a1d5c69f45c5855a422c032800f0006194c32a8767189e171418e8b7910f6161c80e8d508b8b0164649400d800a0ab400186510caa0dcc200800d033a1712006c401001a171622e8d3c801b001484585c5203201f402c80b10802003c32986510caa00343ae831d16f22dec2c385b116ee15b422c8d508ebb117468a418181621b243e586e50301171600282ad00ca171411740058006194432a8005055e0dca3abc653010e412c446429582a606fa002c295000a01f402c85d306ae10047d8446b880234f21b6c7570f961d72002c005052b1134227844b0ba63f3a002c19d001e01f400180590ca6194432e80050a1e174c1ab80b10d921b2c3e587b90dca1c1c3ae86dd080211ac3b3836d00ce3e1c25a83a9052a146c81280f1083b021c15580ce814f0224214400588ba11841ab800508023402002c07d033a016405886c90f961d7438386c70f921af422c845d019a0304007865508020d3c6a880a7083a10642c3800516c131861558655010e0964218c2dd019d003636487cb0e0e1b940ce807d1f9e33c400686c90f961d7422480bb0182003c03e8fcf083210bc21884331a9e31ac02780a496c33454810825918c2097c04b40a7854a02ec060807d085e10c42198d4718c240840278d1516c2029a007c0df19d63564604901b19d6194c32880030a1e356432e82ad1ff6003c67584011ab2302433b844f0dd63f9a6acc00319d6003c32e865f1ab219dc2279027201e1762813c3571fcd403e32986510a1e19747fdd0070a353f9e200800f00fa01647d8cd3d096a32446a080fd0336052c7fe4d599ab2357600186510caa1b426acc00f1ff535563288655032a0dcc6624d318cba146a693c65319ff02242164ceb8cba197c23085d9000619440668655001e11742008d30801f037c0074cd785fe161c5914cd180ca0ab406742218dca1c1c1104c878ca2113c8138fce989f0224329842d076a0084214865f055a335c067400f801e194c7c3846b8802102c6aa400f801e0c740ce807d00b211ac2268c4f1aa212d464a8d5901fa052c7d8456f857615ba627c44b08d7003c150819d00fa016405886c90d961f2c3dc86e50e0e1b74200846b0442354425a8c9501fa04cc0a58d5888d7100400782a100fa067402c80b10d961ee436e834f0ece30241b6846b0752354425a8c9498131944813476780b2302407e813302963572235c6530ca2000c1a7850f0a22003c150807d033a016405886cb0f721b7436487cb0e0e1b1c3e48767063a0db40ef824d082611aa362c0590aaa0b4411b86c49813355c25a8c9a8753067403e905e869f11742308d5684430c74150819d00fa161c807400f833a01f4007840d04420aa40bd844d089e3f3a154c40d089a4162110c65308b2022421683b5075200840168f87068e016432a82a9181205ec12e8357055602c436587b90eb2321c1a782211a010d3e02c83f307fa155c67f42a9881a0d3c82c400fa12a113c84a82a9033a01f402c80b10d961ee436e800f2116313c649cd15096a322c07e813302963462627d08b069f100c68c400fa12a0aa40ce9025189e003c0ce82a900fa016405886cb0f721b741a7836d80b2340425a8c8901fa04cc0a58d06869f021c154805901621b2c3dc86dd0d8e1f2438c83470caa33440628221096a324c11b836d069e096a1b6c6cb0f721be402c802d03ae088c2aa836c9927016484f8d27191a052c09a4221810e1b2c3dc86f90d8e1f2438c86b30552000c02c86551a4208dc7f3825f04b600a40eb81e5044233ac17f8225192604fc09e4fe785520b32668c0870006198432986510cba197c32a825904ba097c00f81e50526334422e850f019e03a428d4cd18d8e1f2438c82a91a4208dc166400f855201f40ce805901621b2c3dc86f90eb20fc46688d032072348c11b8223001e0fca668c07d19a2100c6834cd1875e016405886cb0f721d647f34c4f810e01f402c80b1000619541558b112042096412e825f003e075c6278cd1203b194c328865d08ba143c06780f10a35334636387c90d7a01f46758c61006e024a627c07d00b202c436387c90d7a313c01b901d00b2155c11a82d0989f1b1c3e486bd00fa33446275025855201f40ce805901621b2c3dc87591a2e33cc8128d15096a41d2812c059204942568058d5b0896346c0438c091a120d1c1ab819d00fa42546ab84b520be326a84ac4031ab933c636587b90df21b1c3e486b31a36021c6048d09068e0d5c00180590caa33c4155823503b2089412e8221027e) (ReplayFast.packedGroup 6 0x11c0384359a106342c62a8d1901ae0d5e225907d07fe3452154c0471ec503fe22580b101ca038c660408da106067403e8003184a309c615805d01ca112c18e81df01621b243e58707048e097c1318261181e3084041804d007603a4051403b8ca6194432e846110ed000632a8001017a03240c9808d195232bc650808100ba0a9407f841f19662c44810825908a6327c624825f007610cc00280d50e3d03fe15f8358811b000406480bd000619540468c33055203fc68742a98002023469f85d30cee161c0018c33016e030c04bcfdd1a7e197c62d844308662642046c001019202f400186550ba60d5c04b8c3b1a06023464a82ff055203fc68b42a99a0601746ad807d0326194432a831d03be2c9c59185b50b62089c0d386fd0efa11ac83f40978ba60d5c00080c9017a195404681a705522c44810825d012e01f40018653184a305c6208c1d1842303c02e82ff08a600ec06a895b2066104c4a942a9811a174c15444178b0e426a154c65505520c7420b86551a12326c17f894a8553194c32386510caa346c6028cf319160bfc4a9894b12b60aa44af44178b0e25ba099c2ff01fa0a9402e81df02650c6e0d38cbd19e6322c22580e30751099632f86550886105c18e826508520bfc18d8c528853195418d8c46882f33cc62a8c8b08660bfc4a7431b8866258a132c6530caa2c8c58e8413163502360d880018006195400080870556097404680971831023632a8001010e0aac12e8003011a025c619408d80fa174c32a8001010e0aac12c825f20422c440ce82650006023461d42658002021c32a82ab01ff097404bc01f00323d62046c0031882114c612805d000630946108c0f054a00ec21980d9000b40c404b40018bfe17e432a80010ba6107c0ce819b1a7e33ec6878677192212d42c385711a7a03fc2ab81791705000680180030ca6194432e80010ba6107c18d8429000a30cc695808d08ba21da046c0ef072a05ac0e64005800a194432a831d011a340c64a8d5b00ba077c07e82ff164e2c8c2d88133972e089a046c00508ba0c7422480ef011a194c32886550a1e09946848c891a0e161c110805b01fa3d743e58cf916ca1b6c1ca8133029232ea132c31d0cba195417f8265191e3d745b283950a35023618e86530caa21a44358b1d164610541328587082e03f468481df075204dc36f87a70d461c2c00882470062023412f80a318d510a6000842889ab252c1a689608893000c32a8c25182e335c620431b8ba6107c00080051a1e345c6798c8b1a36114c1d48003184e03bc03080d91fba3152154c31b09ae135433985850afe1ac2000c2a90ba6107c00085590302057c03185428303194c328865d10ed00062e982a90002156427d8f6480030aa42e985590176018c0008d3302c601da000c5f90ba617fc80182a90ab212d42b88005000233ec69e86770aae161c4e04001a05211243298655063a00045bc858719a6038c0c04001863a17e42ff85712052112432a80010b0e08845c187cb0d9202c40718cbb0aae332a000c44900c6342466981df01c602c436487cb0dca1c1c126841302fa000407c903318fe31ac025815b20b5156600185ff0bf219546128c331876310418e8587096a15c48178c388a8704f400b906e88d7038c66642c98006038c60e42a980c600148018003184e345c679805d0ba6346c229846b02be0b2415480b085930b2468b446b9a2e174c68d845319e601740029003197a0b2407180b0869f056c03742c99a36114c679805d0d961ee43ac84b51a2a0ebc23583f28553036462a804320b5001600282a1053e33ea002c2c91a1d000e2e280050ca6000c7c382a88007171400141918f4e1b5a001c1910006194432a8fe90322000c32886550da20d3a0c8c00503221714654442d88b63022154c401195909962a18c9a8323064480d80050006118413282a904ca06440018fdf210600146528cad1942037411b84b5190232c40cf82ff02963fc2132c0031fbe0992214c5f90c0212e2132c005080632c20c8c5d30006194c32f82650322422c7ef834f011210a42168d4319a1064613280050006194c32a85590d8a02247c3842d195a00ac0c846c58ab2174c13280031fbe00140018cad069e019c630455984ca001400186530ab20224216802b076a3f1c1fe8caa8ab3000c2e983571fbe15622e2c0031fbd15661f88ac1000a01646598ca1195e0d3c2ab83af16220fcc64f875b03b208d43be86fd04450d3e002841e84cb100406680c7018200140f08003069e407422c82650b0e35422a1c587191511ae68d855719e50b261528cf2855315bc7ef8cac84cb001400186530caa32b468a90230321001606f800481ff33ec33b86530bfe17e42b88d3d0aae2fba007c37705910036224817b20e2421a002c005001e194c32a80ff08921134227844b1f9e321c6ae8265001a3e1c25a8d3f1a0611ac805400d889e11342258fcf001e194c32a8d011a7a354411b817b001a0aa2235cc95063a0bfc58e42658ca6407a07fc0050cba197c2ec80030ca2195436880ff0307118460440ff880203fc0ce819b1a7a12d464840ff880211ac230800500fa016432880ff1a7a33ec83882370532343c0ef86c50b9a02fc05c8fd504be098c7fa40ff880211ac2d78005001e01f402c86530c8e194432a829b01621b243e586e50e0e)) (q (ReplayFast.packedGroup 6 0xcd2089c08502250636042818c831702140c5406f881a01ba001c003209d135e0238f5a84630194118446b80063102231c003187d11460018c3a8893000c61c4437800630aa214c003184d107e0018c24882f000c61043a5800630721cec003182d0dde0018c1286b3000c60c4357800630ca1a7c68b0cdd0c6e03181a302c204f20acc1a300c605647f942cf80fa03e40be42a98e521eb438a424b81ba40ea123c343051508862d6828a83c308cc16641838a1e120c27341339f821ba2058c77d0e91025e1d28667073901be00082af20cd00ee3a58762806301141a74001800206b47ef8000801f000c617400d84063d2a002c1ad1fbd0006000908b001e32bc20f800d195a017c22883af0076025c6528ca9194e000c60c80ed2116328c150900300ca05ac154806f193e005c0188043009209841238c491956320406b8437033e001204bd08b200632a464e8199001a32b402f8ca30542329407080b10d961ee43ac83770576019404b81e31f9a08aa04bcca5001a32b402f82bb2116328c8018c9f04c215a4831403b801e000484585d3083d003e04b8d2b012e0004007803b1a3e000c61980ed2116343c69f80650cc2197c0b582a900de339414580430092098462d81e11a7500ee001803b1865025e110800f0002060c04b824b04ca04cc69c4265857601942b4822e849703b40b581a70399025e007818301da000404b80650cc219741cf816b00ed091e03281a30279060e110831d012e003c80d800103060064845824701d2020c330865f0306078c14580a283070aec0328182848f000c6158c3b0cc2194c32f8655051e303c1318a7d14f2110c2144221801e0004845809700ca34340018c2701da345c68586610cbe05ac154806f0516010c0248c55207a344c0f0c445086e2482099c1331a65025e000800f0ba6422c80c809703c200ee032803b059d078618e82ad033a422c80180650006195461d8c410b0e069c43f8221203a1f2c61c86c90f4a0ebc0f0800301b2303c32a8c410b0e21fc22980f1055a019412382e104be092c2de870d0aaa1df411587610032424c20d4097801e03c4000908b00ca000c61382650086025a132c001001e422c39c80f1055a198432f82650002422c00783951a190b3e078806500e5099614882e0848f000c1ca8c2e830715a4115409780de05ac686400f801e406c0c18000801f003c69f80012116343c2e986770b0e000c61980ef00ca025a007c00f000630ec0388000801f000484590030ba601c400741e18caa2b04058805f10fa161c6ab407181de0194039803b803208a2007c19d2116406400186551882309c2298587063a21f411087cb0d920b24058400d88be15ba000c001001a32bc0078ca11952420c01d81a700063064653816b20a100ee6588ca501ca112c0018c1901da01740408ca90cc219741ba839f0552327c119803b033e320425a83ff195900ee0018c191fae01c412f8fef1891003e0068caf000232a48418ca50cc219741d18c9d203632a465081e100761054007403b810203840cc805d06ee1954167825f0076328c0ebc0871e9900ee0018c1900c2098c62480e71fb90036000865d0cbe003469f803b0bb233ec68f8003186635040eb8ce5055234aa0ebc46100fa075c0cd8c91096a0ffc69e41d784660764072844b05320174328846b05a21b1c2aa87c90b9a1c6415b8747059900ee00680011a7e00ec80d4181856e173204dc061013503fe0d884b88137011c039403b88c2347c66280e1032a33ec14c805d000630cc030807d01fe1b1c3e486bd0302032405b8fdd00e6316c01880470866026c01d90528267195418e841680e309ac06b8fd68077021c330865f0caa403412c400d8cba000483081330cbe1984000803b010e0adc32a825904ba0794149800d01d2075c00f90830ca2032c2e6855500e23f740d18003184a415460b805d044603f417f8cb68267197c33080010076021c15b865504b209740f28293001a03a400f8f66801b000401d8087056e195412e81e503ae007c00c800d016e01c40398003184a3074820905500ba0ddc7c04071803e006400180731855003632f8661010e0adc32a825904ba0794149801f04be420c0ce807d0006003423080cf01ce30ac0018c25183a410482a805d06ee3f5a01dc19d0002194401d80c9019617342aa80711a06345c12381a302663252123c003187602dc06186610cba0e8c6668fdd06ad01c601d81a7007602dc06180010cc219741d181b100e2091c18e8fdd000619546128c2b183a305c1bb82ff1631091e0d89083063501c601d81b104c900ee0009083033a01f400180711876340c68b805d03be0c7401d824700863d8c69942479a2e348c330865f0caa0a3c631826301ae091c38387cb0d9202c4221846314ed0d5e68b8d230cc2197c32a86f6811b1b340584071800202340388cf3063a00ec1ab80431ec633e21abccf719e6198432f8655051e110c629843304c629da038c001011a420c0ce807d00ba00ec038804306ae0c740ef844904be0d64123870d0efa1b3c235c44b209111260768fee86b33d8c68e4357a106342c68c80e506ad01c684186610cbe0a3c221807106b110a62098a7680e3112c0388c5718ce03941d48c4707fe40da038c44b063a03b4030865501b210cc1d48a7704c6099c6468cdf02be) (ReplayFast.packedGroup 6 0x164c29c81f7078e154c41b4cdb860a335e31c8cd38d5e1f1a666c2e71f4d332e0448085198b120c2734cc1903a1a344244cbd901a045440b82e7102632ee3118cb785f232763818c9c996318bc2a14cab8e3e1f7a654c34305b60e9a653c60f0c721ef4652c7890d92178c2a04c9f8c5e1a4c2a14c9d8f8e18ea64dca2d07a2287a64ac6490b3216c47e44c938b3209143e69047063d07ce331865d03e307c40f9860a992301fc14b907e991f078c1154c8d81e20e5417043f388a60ebc2ab83f2991703c4644c1a5019d321e07881a7019d0aae15582568fb31f643dd4c839e9218ea2a3c5210a8d1eae02a87aa86130c342a1430186021784184417d833603f40be4c81855e0b823cbc0df0896318a01fc03f0f2d31fe00c801705e531ae04382b5019d319e3a7837a98c7016c7fe46e781ee066c3b286e702f9318627e836a98b7154c2d485ab0155315e14b81db04c20922617c457185d31560cb9013026915be199856e98a73e643a84c4f86a218f47a28fac9893072428d4c478a3e1502620c6d70f0d30fe349866e825b04140c54127825a005c0934c3b878e126a61cc2b506e130ce23e84a4985f0eec1fb43ef8b4619ba1f3c3e700360fba615c68f0cdd309e027843d076a0fa2612c4e90a2d308623e84a69583165456045e78ed61e2429f85e70935307623e84a886470d2c1914c1987be12a260bc6950a35304e172834d0609303e36386e90b1d302e23d84a698130f7c2a94c078de21f1431c4c058c3e18e2601c7bd0c712e5e34b866e970714bc296802e88630b542184b77868219ba26fc4eb09bd2dd62e580ce96cb31d41bd4b618dd21b1a58ec65b0bb618e2192c2e706492c460f282569583020403f8a0894f32cbc31c4a098a42163a26fc46f09bd258e04180e9019d223600b820e90ff19b421f487d809e029243dc0a7208a33fa43cc619042521de43b8f2308123c7a43bc3fd08063c82435c043014921a60d4810b0315138e27181128fb718cc2ac47d781de1f560248f568fa7057409e4131833e0bfc09847d1a0561b823e7c0c903991f2e141866e877b0efc1de860a87370e6c1c9866e8f9311ec252438b855e03c41c582e08f831a5c1d047b981d63f423dbc38f0cdd1ed60d8813c8f67175c337478d808a1e323d8c4e90d891ebe34685588f5b06cc1b447a983661ea237ac1db04921bd410446cd837e1b3434f46ed837e025435f86ec8f570edc1f647a9857a3d9a3d3c6d50d811e96173831e8f4707a410947a19eea1a7a1c4c3890cdd1e6e80b904c8f331c348024797892e04723c9c1e7041d1e360b490108f17413484e817e8323064434f4785803e083a3c1c3b307ed1e0602390108efb097c051477b820604f2146c19b01fa4132144c28d0cda0a22143c04d01d20a1c051476f8d060af41b847698aa20fb23b3c3b307d91d9680a904c8ec7196c385837a876f0ee41db860a8ebb1a1c7b046fb8e5e1c8a37ac6f50e1104de37d8f75026d1d6e081875982ba04923abc0fd026d0b4602e82d08cf3192433c456b80ce15aa3aac1971fa51d4e1dd8f7287530a941d4474b8c923d1a3a4c08510f11d1e0288f848e8b19547c4407380ce01ca3a1c1971fc11ce60cb8cda8e6f01ec64147338c923eba396c6531ed101b602c806c8b23192c2c8458f8c96163a2c6c64b0b19162e325858a89bb193426e44d98c9a13622a2c6110a89151e308854682fb01f40be409980f60262124c07f049105fe03e817e812701ec049441b8102106a1f9c05f07e5089e02e822684470174111413780b604da09ac05b026904c602d81308833020420c409580f6025217dc61505f50be630a82f885fb185417e44a18c26128224fc613093d1276309849c85ef185417b424d80fe093231dc60f0c7519d63248674863f193c18f44df8c9a137a26dc64d09b50c9632783248647193c19143218c9e0c8231fc60f0c7d126e309849a8cfb192433e467b8c9219ea2a4c6110a9114fe308853e8a8318442a0403180c600c238fc7c10f651c663e087968e2f1f0439947158f821e2a364c7d10d911c463e887108d3b1ee434e46f58f721bd236ac7b90da91c363e487448e171d543a947078eaa1d0a381c7550e591bf63aa87168df31d5438146e38eaa1b8a37bc7830f011bce3c1877a8de31e0c3b746eb8f061d92374c7ad0f411b963d687988dbf1eb43c646a38fb61a8a36ec7db0f351b5e3ed87928da31d2c3d545298efa14a2367c77d0f5111e63d384788d9b1e9c378468b8f961a2a365c7cb0de5196e3eb865a8d931f3c32d46c78faa196a362c7d30cb517b63db85ec8d4f1ed42f646a38f5e17b22d0c7a30b4114a63c2852888f31da423c40118d4e004234fc6a300211a7634f80108d171a7400842cf832a0b3a342c0e700864042114c065045119de30a90768ce718bc7de46478ca21cda322c0871f2517160438f8e8adf021c7c840ab810602aa213c089084d10ae044842a845b0194116422b80ca08aa117c065045d0976043825c84ab021c12a4257810e095a12cc08704b1096e043825a8ab3194434243378caa0cda253c61b094d139e32984e687ef019c1fb413d80c604f203bc06100ed029604180a48147020c05140a9810602a22a9c6190aa512ae30d84aa894b186c25244a98c3612a22a1c6170c890cf632a833c8673195419c43358caa)))) (q (q (ReplayFast.packedGroup 6 0x1a0600e80130249153e0cd8fec837b00840098a7507da15442b986190a9e10041ff846508d239741b4806500c601846c78dbd1bae36c40de866f0d02377c17f8875109a382411985d31b9d1a0606280c31cc906f603080651b7a018c6c786710d0206f43418e0911121fa444b88510c7e065c3e286f71aad06f603280611b7a07640318d8f00ae377c2ac819f05fe0a942e98dcf04661f940de4a758a9e10041ff846508d201846eb8e8b18a9214603280611b7a015c6f68e09054e29d2340c06500c236f40318d8f0cfe18c43408e0910a2377a745c6331ab1315603280611b7a018c6c7861b1cba031c06280c3003a004c2878c210cde049409f81671b4231546ef8e6586fe0dc262ac05705fe0a943f38c549cbb031c06186510ca6143a70dc7bd1c271c9417b454f8042004c2d2854f07d51e9e04a87a70239356e42c8dd49aaf13bc28b48078b3a201a67bc401080e397242fcd7d07f235ea42cc401080e3ca242bc0210026153c1f6485185fe21d23f9c5ab0cdd190e08c84a08c83019c03184011d0a051c75e436986d218bc6ac864110a215e442c806700c2008400983d307da378c2008f388c83019c0328013003e19042008f0d0af208d41098ef28c8301940308013003e36f42bc82131b6215dc42f436990ae0da43498cf71ab61fca1b4c8710c2e031406180b500ce0184009801f0af2084c1ff840b089237546d686410c86355c1198dcd05c217542e9866f1f420d041b448959d8e08e477c487180ce019403083ff081636e2433c06700c612e242bc62f10ae12ec6ac885090bf217c10188710436225242fc85f0436219a707c233046a373a705c7e305ed382603380611bda155c6f34d57818e030c03380631aae143a6c3c23702a2391a6aecd87028a35d26adc62f1ab3019c031888388f612e23f9c8830fe612ec3f84883898613244414d57890612e26aacdd7029236226a8c1411b11353e6a78147029a38ca6a7ce3d028639a209bc137044d351e06180b5039d350e1a6873306f2350638587e09a7f0d7c69ec33f074534ee68190789a7301ac6ce4d33846e08d476b4d2b8026007c1094cfb8cd633ea694c6050c1207d2691c341066d1d860ec82a704451b3e00d8021004e00b479f84a888bf117c1fb43738172141c1b945bd883616f436787608eaf066c3ab4d21870e0e4419a4d1f81d2028a68ec4850786182a68dc19b01fa05043c54d1981ce3d5a68ac3e500a2154a689c6c70dd2162a687c87b0885342636e872299f3250445681191335325632a833f0cdd212634c8f7a9083011403a48318a4214fa415c5df0bc23422410c34d06f5023e30a808e902f104403cc079102d1ac631485230d61191e318864684d30d1c2ac407984d201e4422481384d6386a403c1ff0a9109b63098c9480f301e464f42699026201c134883d105609b4311860f0c9e336441084ed16a5209e3de863a84d3201c1348831104e210466c882090830bac30784f31082324c1a8884909ee20ac2378f508bdb17b442dc6f10935203637885ec84d3201c4098269107a20ac274860f0c9e09b436487bd0c46131c31c426d8b322102134c0791026188c307864f0106021c41384ef097a203431c87bd0e4a1b2433b826d04d2386a03cc07910b533662d28d18997b0be4432c7030f8e18e242dc411100d212e2d78558906f020c00a8087004a084c14848038a821f8e36f872888230d0c041808705b633e2207c2e505f101e603c881684333e6433b40918c1e0d443a54079903a01e41c3839510b5023e7b5867680f3207412f8d15002a00941078cbd10ca20dc68980bf004a3f2c044808300f2021c34b8cd90b4a168c420884b1d9a3b4c7078ec11d3e39bc14c88130fc6200c410840f0822023c048819701fa08648044cbd90ca344c05f80251f96021c1cb838519b2168c4258d0f102521b63de87250ced20de6898865017e00947e5825f0112020c04380851c1639947488e97106e3a2c1358e93072e0e1466c8e950b4a0bfc219886c90cb0dfc1c7885b84be0054012820f017e3f2c04180871026200c40681fd197a343c18e8e1304c63b62425c84b03fa081442d484b909607fc4324d198112020c2214d178a42150266cc66f002a009443c8087101a200c42081fd048a336268ac0bf017a022432883730001344e12288409a1f3b4473782ff1d8112fe25f8d0d88de127241ec089010a20f2685c4130b1d342624e8d0785f2340e3818770997b020c04380851c123a2c1318e8c907b11f42734837802a0094107481d903a32f441b4033806601b241bc023017a04f441b8c9f108920de1858844903b207465e8817004602f409780bf004a0da440982eb108a200c179880d107a0c14398872505ee080c2bc8836907b18bc30b80890002189c3148849107a1a1c7d084af0ac315843054d018d1e32c240eccbd102e008c05e881d027933ee43c829099f3169c1474cc18dd21cfa40ec813108a0d241a8881d198233de1858cb099e71b1c36f853e99e31ba42c64b6196c21632675c30519a7334c31d4ce58c9e1b22649c64f192514a62948010997b332c65e882a99b7188c66d4cbd902e04bc65e84fd1026188c175884906a23edc66fcf9d0fbd32f665e88171026302c31182eb0c1e193c4188827101a13a423784bd0c7a1ef4392876b1e9e1b2433b849b0a3a) (q (ReplayFast.packedGroup 6 0x15a049c20f0aa500e601c81be80cb420484c8c908073065c07b879a8043004c200801307fe00e40308131022a018c01087ea80af038463140218072222c009813100c20fe42268de3016a01940498057033e00846ef405781ee018402b872100f602046b58deb087a2222049c061187a118c06c80e51ad6024c6e7402180c2004c1fc8de3023a04c408a819b1b2a0c9c01040658186222c09880f700720184009844d013203140328dbd05fe377c1b884fd023b222c009813101ee00e4226809903a902d603280611b7a0a641538dcf0ba637b204cc06500c236f402b8395070e373c6ef829901ca0bfc0cf87e70e410256344866e80730184009803907f2378a01cc131022a222c03081411b4230f4231809507320e4401c866e812b0184098813f0282368406180b50399008601080399816215a010c061187a118c28c866e803b065c07b904c8027007403387e50072007403380990026102c7914013823a04c400e80dd026a050c00987fd046e0a6412586bb0d5209ea009c1350286037401a80670ffa08dc12586b50d7e1b2c1b687fb0026102c714401383b20084009809504d610bc104853707d504d6033806308163a1208ec3f30039026603385d5013221bc449409980ce018422480c50f66323413f87fd0ff608d43ff4039803a04c403380991d6a06f4757803910ea0a140338cc900c211243e540938baa1f2a01cc06700c639ac07b80651d56045409a803500ae00840098e0d00f6034c1ad86c10126025412f842f00723a9411281d90d6a1a2c36983c9023a3aec24683e886b7019c70680d300c639ac07b80651d56045409a80350d6e1b54112811d1d4a12343b484071d7506f60988099037a007213dc0b5002619020dec06700c639ac07b8115026a0194755824b0d6a1b2c36986bf006a0474246806500ce3aac11b80dd016a00840098407037a1da41f483ed1d4a10bc29b81d9012a08243be8e0c849b0d2c44740c7846a3b6a058c0f70ec9007e0338013003e21e46744099803a04c40a6811500c601843f5403980261e1200ec06100ce04c46ea806700c2379c030806700c636340a28823091a125c6f08d5910ae01840338c370892007433783990a32075200ec06100ce018c6c680f700ca36e406380c5018600741c88d47209a1b6c370903501623f9401c8d9303160c9c18c832d1bba370c15282ff06b6077c12682270ce216c42aa85cd1bd100e6030806700c6363407b904d0db61afc010801307d210bc0328db9016a01f401c8d69184e028c6f2827b0506112c6e68c5501ca3fb201cc0390dce026418c825f0689208e08a8c0b10453566030806700c636340a281150fd5355e01c811c864f030c00e83269a8f018403380631b1a030c00e819f033637746c98327864e062a3d3c03901aa1e9a695c6050951343603d829901ae115262ac299053e36fa39cc2ff0e7129d63e1863e8f97031405a839705c21ede2eb87ca872f0e5c3db4897848a3cf2356c6ad0c7d222e033888b0fcb10043f24893880e3512098c893080204c23fcc59d040a0bf4340c7e30a9104c63fc813111261a5420580670d023caa449c1310ff2222c34a8680911f1f6447d46818a36059c340488b80ce01846ea83ff1bad1c6e10482cd0d961c6a444c0b50026029243ac0b50026028a438cc9d081d21be01080130c3618641f644519a4e01be037845090c313ac686485190ca41e20dec4011d7504c63fc813103790da62f082f8826304c41b4888f1d16218444988fb10de21363de8725081d1ff6033806510e23c323fdc40b1de51fe63fc806700c235f42058e608fd705bc3f547f988020ffc0308d7e8fef18e435187ba8263144409847f58a4216542a045fb8c0a17ec25c47f18d2e32523f7c72505f91fb60cb8e888ed300840098768837b0074009812a8263019c03081bd026237543f2c40b1e5519063be82cc86db1544695413186da102c098813f1a8e19021f7c61907dd0ea60a38e36826b019c0318e6b028638fa098c36d080e102c0de846900ce008400983a9026a1f9409883ed1e711f96063806700c6018423d816f18423dc2098c13107e7101c20580671e7104c6205855102610ebe19882f28263019c032806300c23a147868e6102de3bcc07b82250d663fe40988f35070e075209ac407081606f4232846708d20da403387fb0fde18fc3de87c30f761f143c486e51e861bdc1d7851707e61fd409a8f388adf11ec60c43f38ade1fdc1f985af0b861ff43aac61f0ce915be310851f0aba151411a87ec87e7019c03286350ae2147429f85950ff10ebe32c84ef0fe211ec25483df0fea14fc29087f887530db4203840b037a119423483690fd6019c010801302ce3ce475e813507da0ea41f5413580c6019c742819700ca3c3400f85370aa23bcc11a8037044a076435986b51ff21b2c3a181350412001c07e82ff04be1d5474d8f35053e15bc78c43a99ab20f7c31a857a86db06f41b4806700c20db426384bb0992145444587fb1b3e059c605436d837a01840338de6837b119c23283ff080206f42e886890fca0ea41b6806500c236f21b6c4cf00c213946f68deb075e0fcc1b684188fd30d2c7db43a988d211941ff8401037a1a5c34480c3018a019403180611b1e36f46ca83a906e2377a3f2c0c70186143a0dec3f908020ffc03081bd1bc5) (ReplayFast.packedGroup 6 0x156281bc3350c8a182a04ac6190b460252819c61f197940c630c865505de14bc305502fa05e165c2cc8a8aa05f2ac42cf8bce9b2b11b42f58d94a05707f417b502784f60ce26cacd95095140960fb903e841f07a41074bf18c9219345f8502383fa3b1a810c6231d11407e2d48552a03b195401782ef06d940661da842aa013187c804501791f6404e7a587bd0bd2384a807c5e11c154036324861f2017166c5a950098c462d72802c7ef0c7d400e10189128d831b046104fff8fc6311a5f5c9bb0b3a24b25e1c2050406276a5ddcbbb09da13a45e14bbb97d613c45dd4ffd840a080c4f14ffb936a13a44d54ff595c213b457c4ff39efe0cdc15a82568ff7183c3fd4ff1927e13a449e4fef8c3616943f84b538c1e2d4a7f6c20513b13fa6274890a9fcf25e4274897a9fcb183c53c4f499e9218e27f1c47d094a30841da8fe180a60faa7efc115081d2d6630f8b589fbb07f45204fd78b2a16644944fd38ee2255a7e7c99309e226d27decfbd081d3f361a6863d0f763d0c3994fc9935e13c44c64fc7822a30827e0c97b09e225d27dec115094d3ece4db84f113293ec649f84f11271024e2d180929f5f0b147a94fa98b4e2dda7d0c5970b2a2eb27cec6190b461fc2627cc4f04ad22562d180a70856116c44a80929f2708147ae4f918b4e22527c4cf89132d3e3e7d9863a9f1313a44cc4c838b2a320c4184f859d763f8c33a4f818b3a1b223b6c3d30ed9216e42d878e93a7081410189d29edb3db44184f7b9f9615c2627c52f189d3dce25d83d309351c5638a87509ee301541f646bb8d763aea5acc6210c462d6233ac5b10c4a19d23fbc2e50fed3d9e1eb85e69e1b07fc7a5476d9e1a1db424d4f6589d613bc4d248238232208a74ac4bd1d293d8e01482569ec312f45a44f5d83fa28b2250cd0709413d6e10189e49eb313bc4aa4f518b3a081428f8f1e9e9b0b9431486a29e8f15cc4bf4cd199a21762794c0f10f9e0b8270dc5b70b6a03dc02b47719c3618f2371c4ef127d055e3b886e302ad05563b886e302a93c8e7ff8a669e3f200c7634f0d8dbe20c277cc6210c753b6615f8ed18b5e1762766c2051d8f0b9417b4ebd8d8e1ba475d43c38b2a0f0a049c02d0036024a75dc5230b62162a5e3c5990b2e295a553c6c50e2a0362544caa70b3a166c5444aa7954e167c5e343c38b32165c543409387860ed404943e987d2154a75aceaf130e13c44cc4eaf89e613bc4c54eab809a029217dc7e305f53a6e3c787910e061bc474d82fa90570afc14548239056208a752c57312853a7e2d88d589d3717ac24f4e978b2e16545e44e958c261fea749c5970b2a2632748c46713653a3622d85d89d17080c6234e898c2a29e2742c3bb08ae109a735c45b0b99399632585210b2a39867b685409c370b9470d4d138c9614842ca8d129cbb14ac71fc6350c152dde32a8b769bd719446f54b2385ca2c8a706c3df0949382606583709bd718cc3054c3f868630fa6f4c60f0c222c326f2c349181d367e1a68c0e9b2b045417c4d9382320be26c6c6170d2219ba6bed0890c7128262ca8a089ab3189c1a6867c9a8f188c31d4d1988621762686c6350ae1209e32585230c423d3c4134ccd8c2a333267dd0791f6a23ea58acb150fbd332609c802e99673eac33e4caf8352042c0c648238c721ef4392876b104532b670d863e9117192444546bb8c3e1aec3cf43698d921b143de8f9906d218ea654c11911691fbe3f787bc994700bc17884870c15328608c88a2992309e42234c2b8c2e30aa646c01b0425322e22d8326987f185c61f4325864a3ea433b4c5588620a4a3ecc7d90c71164629185b10b21313e0f28552984f1c0c17c484d909a18f2607cb650c792cbe1f1820d0aa52c563df88fa955f183c3098af483430684067489585b60c9a449c5b10ae62c12445c6c911131ef447d4879823222aa43ac21305251ffe30887fe90df06e444e486b83d60acc12e4857820a04aa3ffc64b0b2a1ffa411c49d0bd60be23ffc521181d1ff6324861f14f11fee597863e8fd719243258b148b7b114c2de47e78c4e313a22fc5a308bd1f963348cfa852b036c14a45338c0e14ca3e5c05d1a1912fe27584be8f670abc64544dd89d213723a5c60f0e951ebe0f6822c813306b404c479b8d2e32a22a3c5950a8d1dbe1a687328e6f06cc3b7407381de01ca36ac0d30e6d05ee03e8653010232bc7c38cad00fe328c8458ca102f632cc2ff85f90da91e163488cb08087010c68c477d835a138a3b4c6871f41163e291858e8ecb01f403f83248dcf118415b80ce8dab155c2b8883a8d97185432786c68d83045417e46bb8f7e18ea35bc1ff0b3a311a345c2ad045d190601480170425171631987ae8a670cdc19e83410c89146608180170056118e60583ec88bf169460583e68897078c116444980a204aa1f9c4eb09e626221e4c8a7098222ca1ccc0e710d504b60d6812c86db182c1db835b8a6600ba061c61f01850c9e34b85d8850b159c22f427b83d61712063c895046e031a125c24b04f62464101892884f707f40ff8940849723f4487820511fd082600d812483ab040c3e941bd835e0dc209ac04f014504c60249010823b073c42481cc81b3166c29f40218b363d2a009c01300421004031806107fe363a062c4eb08de126a061caaf0ce902d608a8c0a813313940c64057832e))) (q (q (ReplayFast.packedGroup 6 0x45467d4531a02617742985013a02618ea3fbc6150fed329e3088ca70bba176c730504d86060c1c0cf904c995732ac7d651098b5e3e4285ac5210dbe1ba485a8540a01f0d0c16d900e9c3f015470f4cf18c2233c274bc5a70fe1337e3138cdf0e652f3e74b8bfd0b362f3a883cfbb04590e3607c819502fd073e0d18161039d0e0e1c683830cdd43ee87d874ea20b169c7be510385ce40ca7d5cfab20f144063b78d4121a543fe1878f26a1fb13c436450fb8e760b9c19050f985d60c0a87bcd5921923e2a87ac7250c9e0b9c6ca86a2a1e736d42ab8dd4988331042ae50f185d60d2418150b59f0207dc121828aa13734ac2a9401d828200727c4c6892169162e2ca858a9f03165484d40958ca202527b2cf651f112cbe2d68b2e906316544184c098b5230225bdc64916f52e1e3248b869bd318546f446b18c961ac2390c05b0e41312634c8c489b0f08d46c3454f80fa153a652c6111f010b663088ca485a70b6416980cea07313b43624c878ab20adc81c8339022206325b2cb650c752dd62e48b7485630ac4643436386c60d8406750ef83960e8a843d08721a52f5e26084c717ad43b672c8dd702863a02875c04900e943a604180890889439e042808909cd3fd686a84b895bf2b7c7fa5007a00e00025d4c46f093d2d162d88af091a30d2c46848f791ee2d125afcb5f1751434677f82351ba1363e2978d8e9e272fa42ec42d585220a4c16a825c834b069461c4cb3869632cc33b4d51848a09c26a7cd4f1b3a35446bb4d09848a4154684858c9e230b9c8724201840219da5c3c64f0c962e1a5bdc64d0c9e2dea76ac59f0b322daa769c085010e3dfa720c34b21a1385670a8edd04c63b4a6c7c5a31b1d204e78888131d9d387e0448e409c3b06cc19b4e179c2e3c4c70f82671dbd385e70b826104d6387270bce1704c63b52872c34b0641417621b905d00010b8605980bf05c1438606690e0a1c70b14120500181924002870c0bb05c106a60d4810b02790c961228324911b00a44464e41876a00ba5b7c4c709822dba215c42b0a5a0ed42a94d8f803200b41f443a99b1e39041d48d7ea1bf28ac10d8bd49cdb0b6c1494d8f9b42363c0a68e6c9b4305040a18da0999305bc0318cc896272c4c53250dd8b0e092286dcd2700011816302855291ef131c47b47278e4e0bda557c615155d436615c822aa1af0af42e650d588ba0fda609c62718252d7e5c4834916bd434e1a5837aa1a341446298676a19f109421f50cda0c6139a865ca4508ce289a699d0cd1cb52d9e8658b6696fb2df46d48d331d85416e0fe823aa0ab07f433b4a3f946a031451f4dc9817202dc1b74b13959a09145894a97954612ec54b4bfb81960fda5f4c0b901761732413c60f104d2df65be8dc897b70aec1154b6796ce0d4459848efa0b623bc2648bd896fb08e41198db496e72df425d8b72973b2fa42608bda968b41545a24b93971a2e4c25d8b9c971b13045c64be997d212ec5fd50cda19a3a0a46fc34911bd43360a18dde9b933bdc6998dc8876f0bcc1db50cb869a0d2c59250c98e2e1f7a084c1070212182a1e2c48507892c7e17382e5163d431e43688faa18b086c7c54bf5948a086c5fa50c3962a1d52210c44310f610847b450c187a63db285fc68105ed42f63da84b8a02f081480b4ae995d213b45804371817202dc1b8458b8a42162a36cc45b0db142ee1a683789c4f389c77850b987a22b72849d09304e542de348851aa16b0d942e58558a0730d9481c8334a01f1a5c1d142fb840a0bec2a34531a01e15021adc6350c1614c41ad4f0d8c4614842ca8f0c8fb3187c3ec4a7594ea1502705ce0b0a8d42ce17286270e3d42c62d284468e231c443a750af8b3a165455850ad8d12156253ac6df14e942ae0ef8065852e0192854c0e5053a3f52853c64d20411fde31187f6952b16742ca8a949f4b1a247d246d981121b626c9c2e51b253d6e1028f5a9fdb080c7f650a585e23fca7adcf5b14cd428e0a18e7ca1431dbc7d58ec6a13f1694615509b8a42163284ac6150cf217847d34d178406345a7b6c64b1ed9424e37e8790917307fc45c4d179d8e1f8c68b508d840a42267058d1699e31b1c2908cf0a10f314c17c50838436156a83fc80305ed2a2607680768edb12ec3b643c387862a2283ec6111cc941de17284be8943046425050378caa40da83ac5af068e1da23fec60f0ff941c622c80a69a0f17ac81544bf8232341c25f4c399efe30e419b506f89e213bc56e503b86be40ea836c6490c963002833c6c90fba19ea831c459084d418632586c8957f188c55f505f823212fa603c2e51f4d2fc60ed869d0e1242025e3c1e50555208e26288229783192c8104bb18c46301c0624ae595ca167c2cb8a9495cb2ec42cc8a8294c72f1c5728a62963b192c5f84a79963a1c0c17b85e50bc229e2550caa10b2e16645424aa19782167c550505b898623ba82cc6230c422d025edc4c717b5415625d8b4ea0a70b943118302971b131c5c65051858a0de2827d04f160e12ec57a504f898e130457648f789822cf2477c8f7097623ba825d03d06692b962cf8ae495bf13c42748adea0930cdc19c80872079411604280870671410623d8deaa07b0bbc178802e8f2f02043cb41f58a5e07d281dc339066e021c2fe903a9f4f18547d34b1d8f8e2c7281dc68d06be3e6c19c9039856e) (ReplayFast.packedGroup 6 0x421a60acc15189635841308d649897098c1338da6984f021c0428c269863021c04283410671309e19f8338982b358c6d2826b1b7d1fbe10187ef11f52f7e617844297b300b401582f29787169c6154b8f87be34ac6044b738b2a345a5b8c83119061e442f08c26968b25a42778964960700ac2448af5a22a139a54acf491061284e4d084ef1369281e32c912891db13bc4cd488792ce13ac4b2434f8ca20d3a442c96709d225a2433c34110aa094c8254855805e062482447e585221d2607580a48be314bc1058c088b8f0d2c87d90d28afb421436a40258bee19ac0128087002a020c76987e500f114c63c482f59c2617a42a2415f8b3614c2031c8ed00c6057c009861705ea186c82781a70bde17d425c845d0afa102c2fa85ef05ea185c25c86190af615b403188ed02d63054611830f02d6185c30d838711ee0bfc618457d822a19ac334817301da010c8a18f5719c200540248d2d092e3154442415f80c623b40b0815f081630b217ac06311da07040e388670b8e17bc2fa84b908ba13f4581806311da219c0e381c10392186430d82f50afa17c45c78bdf21422cfa2f8c8ed00c607240e081c710ce2c0c2f785f509fa12e422e82f50afa186c44385310b3a16543a485f110aa275a3a4c61b17cd17c62fb866b0be2198c30d86692186420c2d787490bb210c454a488785ea44d22bec6190c2e186c2be8bdd040628ca2bec8850c3217dc335861b10aa080c4438b8f17be033c4478347069615f45b848558bee19ac30d8855142628d4067888f068e0d2c503857d84a20cd217ac4fd160618642478495168a0bd457a860d0afa23ea306c9bf0406245a2bec7bd0c321834324861f2186222c7a7857d0a7226ea5a2c617092a18342608f6d1cca271a59ec623193a3b1a581c06311da071c0e481150c2e2c0c18781730cd2010c7ab80491a5a111c24b8b729607018c4768867038e07042e3d1310c3217cc2f786630c2e19a42bd84fb019e12d42e38cd10ae1018e331851b00c5085e4f98b0303fe2972031c063042e185c49f84bd128d2b1e5e18fdd1539018e56388ed1896018c10b4af58c2e3db4101891480c712ec08a816f02ee13041728617025e26d427e8063197e272a031c6630cd6185c18783a3027644c403184fb1f2d2bce2f482f6958f198c28d86170c3623da10bc61b12a223b408a8c4b02ee05bc60b8cb9042e018c09785f30bee19ac30b861b061e44c459e8af50276188c31d87bb1e861cbc6638bd915ee3edc1a890c3158e16bc19a82b31a1a2d145794bd98cc619ac1d1861b0c322bbc4f785ef0a161564169913b17b1331e30d861715ea188c1a3888f060a2bdc175835f158d2cf659e913497b3186423082d30422145465a4b3d85ca23b408a8c4b02de185c0bb830f025e188c31d87bd0f761c943978305068e3b1c8078885910a186430d913713ad221630c861b1f25085e031812f0c3217cc33586630c2e186c4428bd917a62bb409d830f167a0b943118cd3060e0c1410b90df068e34341d1846105a644b45474cbf868e337a65cc8ed022a312c25a816e9897312c331851b0c2e12ec26089b4989723b430c85ef0c2e17d46ab91391986058c25c80430af615b465c8c4b0fae10146634c4b989607dc335861b0cd232fc149826b0466275a89ccc171aae145489c4d5791da04fc89f914319c2058c64280f7003a1b6c36980431aae31328a1c619008e084c0f282110cd619a402184d7051d45062f785f5097144fe30c85ef0bea330c65a81630422011c10981e5097219ac334807300860a3a89bc203152123b630b88ed029e44dc1898cc2a26f2a2489b513d8c32092a89dc1ff14b144e630c861b17a628ac1018aeca26f23b40a88c2d0c2e0c4a476c8ed0c2e22ca476d1370982101430d84c711ce13f4478861f190623b289bc6190c3633e2896c59d2259088e14c8222a173027c1494f6d8c32185c4de4cf38a3e33ca5eac5951ed92dce30c861b21722bba5b2c62316c92dbe5b78b7291d7186430d876689972f5426588eaa26b185c30d89a091eb12f426288f4a267268408c8946a26317dc335913090cf17bc2fa8866a2633b4c40e50838406431a82dc62921051c06380905a90570b94314821b2056156c36b872289c30d2479e8379048620aa1e0c3c109c233fa897c35f073d04b609684e684d316bc134512d840a14c22f3c5e718053fae2b88fbb1fd544ae02580aaa253080c29842b188c20ac270ec1ad1c3943e610d90f8a02f187c2ce9016a24f186c892c6530cdd448e53d8a530406274286dd0db076a00023acc47b18161d642524bb1897a2ec27c1cc0b00a6129238ec35105d60c7a06bc26b01ae3e0a166c71d059911560cc80e308a90ade15b825c9a8318a410d90f090433504410511b949227dc10289e2961b07f40ff8b0c9d033a0455e81fd14e13a0610181ff14a100de01b911a9aab35540a981471d0144860148124a23f042409247598206014c3ac511d80a6049288dc23900d944660028358a223005c888511785d60c8288ac1ad031542563249094a227243c7058912a22300ac1f543b7805a00ac1db510f936222bc0dc897e9f972554486821b13610ace0f582b31f952ad60818ab5027904a60228128a21b26144db81b91169413602d805d060d091e2d382468f430c1c826805b0f41442e15d822ea027)) (q (ReplayFast.packedGroup 6 0x18643f94df98986397a6fbc04f1a3d30b630d8c2c9beb298c7f247598eb212e26f9c09f08412d8e1a1869716c537c61028c46828f051c6e840d78466035a2adc5230b62156a688c1990fb11af668886bd1c0937be5ec83bc995712e408190bc8fa70bac65541b188f6302c252805307d600ac1d984b903621f4a6f3c62316a534ae1af8d2a9b4b1bfc11e4d9b84061b1a6ccc68d067e44ba6cbc64f05d63d3a579c71920b504ce3d290e50266315a363c6150d8e196c36f870315e536262ce82050f121c94579caf30a8135de1a587d89acb0d2c30f8fad0fb21f84289870b21a5358666f87dd0fc21c9439d870b1ac241e26b1c627069a185433c4d61a1a6346c8724d5f8422084c2d3909685ff3b0c77082ff1ce5355e08c89769aab19dc17e811912c922c66aa85951161355644c82030aee22bc62387910e063b1c44f4d4d8b2a43026a4c50d16e93516310903e9a571a341d0839f19e30ac42ac43b588b20ed264dccf11936288a688c08b0d7a39bc1358e7899fb022c13188128f9f02e43e74c9b879e326a678c3d3193533a607480a899cf253c4ca834d12e9333e0ae850d0279178e36285e30a7d33062c68cc1063d330e1a185a7224d3226074804b014931ce88681d11d7131b631990ac98d3080c3f182fc98bf18c4315857a98b312f47f24c5398a631646cd82351d4d316611c82331b31314e7508d97046e3a72628c04700e931368498540988b06cc3234c438b4a30b634a866e9773166c2ca8bb8983716546784afb95f627c452d86b715f930461f084a89747178c7a547e38fc615121dac3b519fd0826015820891eb265c08c893c899723d42654b79a1da2de471981511b112de60a581451aed2d8e16d839e96bf23bc2038de68f1b35543c648db88f63832137c26f05520bda46cc5ab0aa505fe7b59022826704cc0bf48d1848a1c723abc2bd19111a8621e9018820b04140c6456791a223641a6835111b50a964738e58826f05bc1864007800e0a946af410f87664352033c067019e009c1fb4007826e043c6f780071bfd043e6fb810f0d42058c09e437387660a12087c137021e37bc6ff80070816357a003cb5f000e05246f9410f86e6043c086802b188a310c3ab856b1bf90dce22e8136866309746918256826f1d5c6fe4007800e0ecc5b14007a1aa001c2b68df4800f117425a8def095a43542aa86a1188a310c5bc81370ace15ac70082a70a9e001c6f88df917460cc40888f5706e63f0a5bcc44f050a3802350c2a51abe02dc5bc42a5881637fa113c2a5000d04de06f80e31be62d7c6af403781ba00da005c577061d00261de83f6800f067c02d82ff000e40b435090570016089a003c007001204da5f2cbf709762f925d1c04916c52de63ea8b639bf610146ff406180c203bc0674b5f951205ac6fb41e184c207821e0c45907812cae34190d68eaf0ffc6ff417d8eae42740be45618aca1582546d05118a640aa477c3f90802378a018c64b0061239e47784c1099a131c47348ab914e22ac25e88b291e316742cd8a8c91c72d5c5d183491701237e46f8b2b06a22d8a46fc34d06962c8246cc8d111be238a468c8d111b11e3675c8d9d029639a23b0cb6716bd1c3631e8b5682a7052c0a881531c551c161a08d2a8d7b1af413382611c0d1af670182631ce1064e65488f08253226c4918119123100c6326864f16f1007e16d801f006204a46b08c1b1822007c6168129825200c430b82db03260c5c0b58c6d00c6333a0c9cd351b4a04a60188d630c360b743c6812902ca330a022d015003900c66b182db0d7a00c430d8129032500c638286bd05ba01140188da51a6901160da87050d7a358c30d8171008a04aa382c61705b60c3a35ec2db003e35920c9c617062e064a352c01b07ed0a86676806318dd007e30b82db061e007a140c07f0541064e63980631a69007e00f84071a5a10044758d2e803f185c30c857b0ba6007c16d80df081610040c982810d4a04fc18b8d348d4b185c30c857b044a34142b68d528503102c20386190c36097c35a86bf0daa10bc1f38d4a832715540c98c6918be04fc2b68c51046a08943528760803f186430b85a70502007c20385d30e0a15ea0c9c617062e316200fc281189a034c03d85a70cd60a4402c86190c2e186c16e825f0af6174c67784070802113c6738ce9003e0f9c2b6842f0886335436a8457054e1af420e81930e190a061408cfd080e23ac6734cfd850231762008ce88e0b097c13a8d57088e34446a684010546351462e856d1d0a1af467e8d490e0a077c86e4dbf80a604aa6d3c04b0255358e30b82db061e358c2058d3498e7185c18b8c729b4b018c6394d63802e0b7416d8d631b4a01cc09c91409b4b0b6c6b24c1182ce30f40318c109acb185c1878c2c9ac740446b0c617062e30b2475c04f11d5355e30c861b07ce015422183b507d931762238c5d1a8a3a1436a84331a9134ae19d81ab0669234e457899d0232250a468c8d111a532a66548948942b285444c4d1789de242250ac90d037224124f5c9eb13a62852689c0ef00ed334e23d8e3e99a302240438085067a182427348218b522082663c63d1f3e3cf2410c3df21d112fe17384be8e4320843b740bd8ca6030405e8089010a060a150c2a10e4132fe13382631c8d32e619f8ed298ab184468941479d66051c73f4c4b85ce) (ReplayFast.packedGroup 6 0x40c08387030f8e187430588830d6b158c3c1461d8c3a18bc31c89ca8a2732a419044cf9152228426784fd1169133e45184cf0a2611ec60586b38eb239b4104812508ba041c2b5451386960b9c3268615114e13ac28d81b521a61d8c393874f0ed6031429e85791159133e4518d771165076e07081da864334ec43041db86420c7c0bc81db0d99089689988b2806f13d401b4133869a223a01bc1330682141c01b8225099e272c28389b712e6268c32784ef1d29133e1a18037026608942678507181604544c28341136e25244b9895f0c9e41e40b282e70c463e9c3928cbd0a26319a267c5071395089609983430d66260c1a0813312e2133c4a3822512b91ace24180370c1e0d0c32486b30d6a159c36487dd0eaa16bc284850521ce199c33680131a311ad63598343068225847e386b5098e1acc1a19103126d1ad6359834312f51ace1a183410a0e1acc35a8b1515a51ad63598341126a131c6bb46b386821acc35a8d65098e3f344a546b58d661ad43f482e71aee1f7439282f9022a125461089988d6b0d044b446b3806e222a33cc349222d04ce27a8507068204cc01b83430cf224d41a18341006e04cc33c86670d6a18545a2897312c219243e68f430ede252a33cc6670c9e1ad43598949127624dc33c87dd0ede24ca359c6b50d651b0e25d897a8d6b18bc339875b03611ace17386150c9e1acc757808f0f9a196c7d3872f208e1c2c35a897508ce25ea35ac6b50c1a245c4af85750d7f35044e246b5899e3c448698d1b18262554233894e8d67261c4d18977133225442788d628cf3184c37186c882670d0c1a080370aee04ca1c6c2e7040639a2099c66709ea1414581862f0906133c1fb8759097221a4662840d02660e344c285670c2a2e1c3e68f430d66366c4bf8f850af22e821c6cadb15ae3e144a24133881a1ad4099894512863e144a44133881a1afc099840d133e3e144ce4133970e1b0c09984ef13663e144d8413386960b9c30a87cd0cb6411c3858703011e41e4788876520e6434c33c9067022e06541c680e105861894099869b107216d404646c392de3e144b646bf93462e1c4db84ef1b3615e44df46b5922e24447c289128d67285c50e86751431159e4bb84ef12f507be31b857a82cb0d2436140f592ca04644504037806e0d041a180f502ca07bc4b0850709ea15e44b2897312d225c4126c34d09761f620f7c16501ea0d041a1850706d600dc0f7824d06a213d42bc830f17263c9a126c507130907be0b280f506820d0c283836b006e133c1a481ef09ea08942bc8b9d21fd08961a482eb1ac21dba0f7c165069207bc283822501ea15e401b84f5160e413c3ec422589ea2c220f7c5071292059407a85110af200dc827876f0fbe1efc31e894682cb0d044a5850712be0d0c4a6803701ea05941a585110af2257447b87d882cb13d44aa40f581ea255c0a3c59512b503d60f7816504be051c2ca876f0fba1f7c3f087250e2e1c2c07a8940828f097c0a3894483df0d0c4be85951301059628381650b2a26fa0b2c5071391051e0a3876f0fbe1f8438b870b01e9051e1a686270cce19b439187251e861d3c33e8ed906f103d61728ec7069a304c6a1837b1f160be400e80e104660a643e8403789060d04333803718161d640968577185d00de1a1830f06820d0c283836b11c6120c01b813f02ca12946108de121d603d428c814682cb237c2ca8945044a2724489908312dd00de5b7834306820934471850706d600dc60584f5022a059446f8595128a07bc1129009098e32f44288b22844b2d9c60041ef97f2290c3f78bf682cb3c9c0f78eb302ca102c6e841ef8a2a26bc2ca89b2806f0d0c1a0850706d6159c60587471dc203d475980371cfe040c3da40f589ea074201bc8411ba2198412f80db006e1acc35a8ff90d7e1d0c36a80f51c4202840924037806e089478d8eff0d1608a40f681ef19a52dbe4718341090630847f1812c8eb318bc3ac867291c70934333875b18660f7c283834313262654673888e849b09346108483068204b4471824d085e12941ee90628eb7120c31787c9181619cc1f283dd0eb615d47fa424d91c615e479c824d068213d45b7424d9e72165c12684f517c909361a184f50a0e2e4c1268b9c8deb3eac3f44297852e1bd279cc59706820d0c79c8f490c7e1eec2838f4313021fa44e44f498b2e25ba79cc597138d3a9e2cb894495a72b2456987e91611238e2cd85971375237e46f88e29d4318d4317857a9d3b0d443994e858242048c0174e79a08a3e6a6fec59b1bf9156e312855a999f040c6674e7189de3dca669c61b19a52c0e2128b029aa316646a84e338c9238ca661c697198539be2d2843e848f0b6c1234ab582b62ad2715c5a71c5539b623d8f82990f0d9464345ed8c2617b216ac5a705a939a62ca908886131a3c1844a798c2a29e23b6c4ef0ed9399622790a887d3168c1f44e3f8b324232719c615216536860a28da09c570d0c7364e13867e40ea645c5a5191521f6074887c9bc30494093805318652d7e2728f6891df2d7c1ff88ee96bf2d7c202840b1bc12d7e5af8f389c0f0ae411745e789e20f5c25e85e69c0b06c43394e038e2e0c0a700c62921f1357e2d382db1abe39b211fc21b047d1c5635b871520f537fe1298f7e9bfb13cc7b3488b8c1e222a5bbc5ad16ed37ee28f905a8fe7))))) (q (q (q (ReplayFast.packedGroup 6 0x25320b3c1b9037d04ce3bf81b90a2d016602c82e7006e04cc0b381db03ba35dc4d6846f049226fc237863f195a1ef40fb876b018a0f1c46c852b1392209c4e242498d5a39c20eec037003a254c0ed811b022e04cc01b8035022a302c7b2805905ce193c00e846f0c7e32b43fd87bd03ee1cec3b587750eca03141e3853d07960f3c0ee8959049214ac46c42499376191c1a3831f0b0613620eec63f03ee1ef4307825f0c42209c7a7851d03ba236441981e18d3a16820edc115181600744a841bf8c7e1f1437b851682cf04546058035133200d408a8c0b026600dc7b2805905ce193c4d2846f0c7e1fec3de876b018a32b41e381f70a7a26bc46c89b30a56209c4d84133822a302c01a811f898e13044cc40598682252c00ec0350682007402c811f097a25a208fc059003a00dc1a08035110a25a44b3893517621934237877120420f1c29e87f703ee25ac28e88d880b30d0400e81151816259201cc52320b5007601a8343003a045401c8c0b171900e601a8037068600747f3864f0c4600e44bc893708de1dc481087f70c7207dc29c851d0f7a25f43b58c3b11b100e61a1801d022a302c4bb401d85d6188c12f8349007218f46078cdb0f7a1eec3e3814101ee065c00e873b0eea1cbc38586db0dc2405479e911706060de481a86d30d521bbc03f8d1b053e077c0708057049206fc20a84e909b211bc0f08771023d00e61a48115006a0d0c6058b6505d6188c1a48637029e22ac67581b5022a04bc1878170806b01640b38035026610d433380390692076c28d4039822a302c27e89cb044a04fc390834905d614446a18cdf01c2065c01c4435806a016409982eb09fa059c21a894705f21c8c7a1876f139510d601a8059026613f41d886230c761eec7a187e912910ec61758cba87571c0c3e38d4682670d0402c84fd02ce00d44b9813312e1076e0da8b64806b01641a08037006a059c4a584fd16f6257c49981db0dea25720edc9330a22045460582e7155e0d2c4a98811101e25744a8861f0fd2131424a846f022e046c3ee87df0fc21c7c392873b0eea1c2c17b84d921a641cc1d881da82cf059c1d584fd12bd0eae0b38059075613f44a489170aee15e421a87310d7d10d6392860d1d8d0eae0b38035068213f45678579170228441018ec70e520bb437283ab0aee2e121d5c6290436147c2ae84030479059e1a187850cce0eac605830d02ce146a1d5c0590cce0eac39081b50a350eae02c834107560d2c4a543ab868200d401b83ab129624cc4a88495091e254c48084351e861dcc823867b09b21e942c3895a886b1c8c33b82030af2255a1d5c3411296016401b8953126641e4391872b0e4a3d0c3b986f10e9e19ec7d690730c4a254414e846f09d6425426c849f0afe0eac21a85bc86df35e40a58e34862315e445688b1113905f60a48d6c82f30dec63a88fa823b32a44d140c38056006c095405986860d0402c80c3023a199c0368c0b022a13f44c182f90e061f1c47d8984823b0b941738b1881f343542fd40c3868624da036c7c908f61d641d9857721a9016601a834300b225dc26188a280b313f41a189850cce0d0c1a0851b09fa01644c1878502ce05ac4b08343006e00d44c1834118c213f45bd80d312f2206c4a68937103225dc482806d08de13ac3138615022e046c061871d023a03e426c87771f321c5c33b90f9040625fc2ba897c823b189c3e940f98b122602061c6270e7a1d043838f990e2e38cc37987e10cee43e426c867d03f2080c1d885850a5101b62058d7880b30d041a18165111d00d602c86670a3606d427d84fd068200dc27f818f027e0d0c335866118c2030c3c2816702c205ac605803500da25cc390894a80db01b407c895f0692377c20084071e6a3ccc2568783076615d42b58c7f07d903e61a590d31d323a0c6ef874f0e9a01f407c811d01be1cec7a1867b1f5a113c2f08c6305460c7a036c0d31cb500d60c78961130a25341a88e991cb6377c01a80df06a2189c1758cdf1f5a03f40cd828d0fba1f7c7ba873b0e2e1ae4200831f060601b42038f35053e08d47998f870f2e3bb402a85510ecd030e333851b036a13f4336817912c205f45938b250c3e030c76c8d7c82fb1c844b94179836a05e40be8349181e44044e5417d82f2257c6bb895c82f325344c287e71305059626a80d382ca26141a8894c8067034c019411d833a066c74140f581ea233202cc03706820d0c02c811d02ab13f44a4411d8cce24d449b866b0cc219b46bb8947023a049c23d86b2823b24d449b834b0ce224f43268809181624ec30984eb0a3613fc27d81b50f9e258c1b790d30ec6388c3a784390ed624e47dc80c480b300dc1a083430cd6198433385130ce213fc02c8dc9039a146a02cc6670a360d0401b84ff031e199c330866b0686144c267866d04be06d408e80ed01e20c4409381550c3a0b9c869834b0b8e312c3a687271bbe3c7403e88f51e8608e402c81791cca19ea0aac967110e259407a817d08de12740978154862306d427d866708f612947368c0b022a049408384b30eb21b34188894b12c20d3479344b388f619ac33084b30d6a182a366c2e7189640cc4c1461d92f225dc6ab832082fb258407a8e371cb638e41a6817c8a27187428984fd12e5187627e89ac8a270b9c27e84fb0a26268c23d84a51cda302c08a812505f2) (q (ReplayFast.packedGroup 6 0x7a4247474785be1762280c2e51a890ad628082b48e871e1c36e8f808e8302e47af472b8a16033a393c3c70e3f36543fb471d876e0faa21ace13035a141c21a45038d1a140c38e90ef0da912ce28584b28e3b140435642c38ab217f416144358efa06341789036815303ac0544013802610d20d0c01303410a0600982808a27004c289448980261222267c013099d1c5e0098cf08e1f004c74241678026059a1adc01306b512ce00984b28e0f004c70f46fb80261d5a37ac01310cd1bce00988548dcf004c5c146e18026328a36dc01320950b4e00982d286c7004c1b146d580262dd2158c01305611b4e009903c8d9b004c82446c3802640721b6c01306d91076009841c8d7f004c63546b980261eca218c01308611ad600989628d67004c3d446ad80263e5a067c013019d00be009802e8cf7004c79f45df8b5e0d1c63645578b5a30fa06cc4f307ae155c2ee85df10b60362339cdfd18050ad60098cd90b4a1a2428184310bb237cc5ba425d84ba0adc15a85588c27017c30980a28c3b169428d842101d2347c02f861380363da22f6c10d20c9179e2d484468bc30f6425245c785ca045465b45c18b4a0be22dfc233184516f67268d75046a391a2d0cec91df608e46dd4589a146395a2c3cd850466360a2c2c151029638c22c1c64d207115ae2cc86b08aaf166c2f345458b36147c55340dd8c4621c206dc0db01ba35f229cc5391dc914f67728ec30a73155c77545298d2a1762293c5970ff5149611c8dbc8a2f11f40894513867e0d7c8228d2a89b318843118a0289ab03b43ea84aa899f186432a90311945131637d8306897f18cc04d84b8896735241b18c6c893f23b44d74217958e085a24ec01d0515068604281a083c7296425d8a5c808f011c7ab80b9191e078c7ed4495889e0a742e040f781ee067a245c3410669122674284a88503122c244802e833f067c140406d8d1e01b2224c4491b7e154a247c04d04251196278890c887319243278b88833710e40ca819b1ccd10e63f68e62886b021c3734165975e0f4c5e240d382ca034c4b943cb8a3e080c2a2432190da18e217cc61b0cdd0b0e1af828d867e0cd2100c63d1e8a35620f0cf5b03bb27e40ff820314cd06ee34485d8835f26842798992834732fc003416786d640f461c4157835e068c3e09000826727fc50284bd13f502b62ce82c503fe313202fc443026a10fa01bc0371792167c55440378b3a166c5454035a15e2aa42cc8bfc803b0d0412f8035003a059c0ee8439026626d44b889c305ce00dc4d08c0b022a41e439187250e5e411c3a7805f037206ec4ae8629069219e418290f11a820de4146821f0fa1017e08a90790e4a1d3c1bd834912b900de00e813302ce270c01b89ab068225c421c81dd122a25741a4846f05ca193430a86291a82086c39887350d5e1c5c392873b1e9e1b943f087511d8e0be410087651e7a149c29285230e660de408b8c5705861c24387869d0da202b402f85bf0abd04ce3338133027e125421c848f0cc219ac1a08167063e07740ab890310022424488890105ce0d2425d81e10c520c84398874f21e20c1408b837906f6087c232805682af199c24a864d0872123c01b80350cc219ac1a08167063e3d940ee815708de12ec0f087310af2127417283cb12da25ac3148434879735041e589b8893b255c4a583cb840639c4681867683c3123c25d849508de199c3268037006a1984335834102ce0c7c7b281dd0c2a097c3b586c910c20314738811b022e0f2c1e7857912ae25ac4198835137218a46cb85270a4607820abc99d12ca25441738d410e621c9417b82030af2266a099c495091e00dc01a86670cc219ac1a08167063e3d9421c81dd093a055c4b288a7099204cc39290791aaa080c188c57919f1055e1a081dd0872199c330866b02ce0c7c2478495093a0c4425d81b900d6417c08c8156893b240c44c84bf1211125621c80370682059c0ee89671352242c4a98d410e621c9476382030af2269a247c037006a0d040b3843903ba269433386610cd60c7c4b4864d133226c4237848f12aa41e448687230e5e3502247c82f105a0b9c30a811b022e25543148349121a350439887170e4a1cec7a787511d8e3cf429385250a461a743848c5706f110e601b834312f2199c330866b06860d0400e81670872260c18f8976887300d41a186c3003a0d0c4c18343068200dc01a816703ba11bc3268fe712c20b9c4bf894d0c5215e44be84358a3e0f4c2f643b19a06218218fc62f08f61f243ac83b721a907760ee8035006e3fc40b38667063e24ec3098579128235344a2431f8af20c7a1b4c57912810c7e317847b0f921d6433981b107b24352124c61117a9077600e894683b719b46874167803a059c2bb894682cf00742bb895d003a24542b989bd16e6271a04dc3b30a160fda00ec09b003a059c1d8803512aa026c00e816720f21c0c3e38f40837f183c1b44167806a0d044b483410136007426381bf0f7a1c940b382f8837f18f44a5416785ca252a04dc035127e131c01b8035127e0d0c49b8ff10136059c44e409b8cc219ac1a1801d068224d401b893d126e35dc4a48633126e23fc31b8933061e188c1a4863d0f7a1eec3e3876b0e5e1c2c43090f106f224ec119847b18163ba409184a50aa21e8a02cc0ed0135007602c801d1265016600e834300b2) (ReplayFast.packedGroup 6 0x2e3c2d587510d3d0a0e2d483db219d05361018ec681b7036c44f828301b6177c480891b126618fc3e3870b0f860bb4162907b03fa09040a690048bbf036c2ef823f1266036c38f86591046254238fc0db0c961fec4748a030d2a194c38dc01d0fe5177e31b83150bbe169c38d45df83a218dc18a80db0e3e3ae214dc59512ad08fe4998957047e2402141c0db129908fe2908595040629d20c9c6231d8e3e3c119905281b70a0c06d819305362274311863911fe1f0c1768919058a01ac11f8ea48537036c31186390f7a1c94207811510c2408c605812883270a6c06dc0db0c6e0c542ef81931d4a08040aa41938c4618e43de8725081e15cc3ab88d30402238427e819291c3364c27e89a290c31c943ab88991b2624222efc6230c721ef439289370b46177c38dc01d0ea1177e2078ca11aae238206dc6230c721f1c38587c30dca18dc18a80db05361c6c2ef886f20f60dec6cf857314c20d1c533852314fa416a2efc1d10c4618e43e3870b0f7a1c9431b83151d8e15cc2ef837d046608e47548d9d045a006403a471b83a2285475c429b8c4618e43de8725120a24dc811891e81b7074431b831501b607dc14d8b3d15d90a6e06d81f70c4618e43de87251d8e24da06dc1d10b46188c31c87c30dca18dc18a857301b6049c72c8eb911a62854291821b0ab6416c782910d0b5e1a2c0dd40db8ae607442d185370c4618e43e3870b0c6e0c5458180db0e3621bc00e837d05363a8a38dc1d10c4618e43e3870b0f7a1c9431b83151d8e177c00e871a8bbf188c31c87c30dca443c29182010436416c88685df10c11c6e1be829b857e08cc14582b31d51036e0e886230c721f1c38587bd0e4a18dc18a8a15003a23fc751825f0c46103c1be837b007a0afc14d828b05260acc3428ea91b3a076406d871a960724dc31186390f7a1c942078115171e149e7e0864b0a4e25d252ac68b2216176215cc22f22160ae463647519a6e30b2141c6230c721ef439282830ea233e43b9c40f12811d4631186390ea21ef2248c77317a50a0e52a86230c721ef43c487f5162a092c31b86230c721ef43c487f510620f1c2488b030b2a1e7432583150506379a581c31516052c5631186390f7a1e244188b07878e1f22581c1d115db21bc75c42838b4e1a544cb8e6f21621034342858b001e16bc2ec8283003e19ba248c20309222422020c6230c721ef43c487f510621e742ca87bb0e5e1cec392864b1d123b34248804094ab188c31c87bd0f1225f43fa8937040624124e9c9d313d607fc52a4a7d8b5e31b2404cd1b060919ce33989ba8d3f26cc233899089a73ec46f344918b2a18f43dd864b0c460b942488e8889a33ecc100880888f31a247d4404180822b04290864b0c460b9420781fb0fee41341d680fb00221a7c84c847909a2134c2c58a090cf20a8c84047518e4a1d444a0472b8a1a1caa249c493104d28762cc859714d50cc6198833c9353165c49049899daa29f23b8c9a913111c7e50e894c8a771dc41e3853b0e3d061601181848fb314ac3ec47478b4a1d1a06cc4bd01b10ad627b82b4952f176c54b42998c2a43d206bc29901ad2b6e3258b608bc718442f146e18caa1b82569c62f1c092b1e2ce8c4c957713bc62c4ab78192321a553c64b18352a5e32b8ba2951f0afc67e46f399a21bca52ec6151e99023e327808e9457284454b476d8b2a1db237acc310de91b6e82286da943b25540dc889e90df21bc49f47278c7e1ef439287890c9614843938830942f1a547d44a118982131c5474673932219cc4cf4a0d8b4e30b23d9c12d0f66109a351c3d31665124630785211906124435148198ca6332c40c4a0392a213ac4a949ff8cca199c14542018b6208024fcc115183926c655d84bd156d26764ce84ef136126a6274898a8f9f1f3c4ce4997927613cc49c497b933e13cc4c8496d868230e2366c6230c422d420c3c1870c1238720c3c18709cd06161a0802b002e1b6c3668251030a033a4b3c64f0c962832281c6830a0525965a584bd1681258e0c490a492c3241c2cb89129207253c2cb895a91eb41bc57684f315c123b64bb84f312e923a67ac895088cb119448348e3933613cc4c648df8b322ffa466cfd717d522c64a784f112a9228e32488a2915719243258b5c9147192c4e4488792a213cc4a7438987122422419c8331a2e28aa442c1390fb1220e291846f0fed21b6074828e90d316b417c44cf9cda1f241ee84ce90cf02d4426486199ae414a42dc70f181521564d384ed1319214626389ae907318642d4834e906713bc486482d89de26da40cc48306b51fb63f6828a901f133426088e8855b08c415646e38dc624ea287c5ab10910e262798906855b08ac156828a86ff0dfc1c441b38366143a404c9b109e2263a3f7c92b0b3e263a3f6ceab051d1fa66eb8e59029a3ae23ecc52d01f11f4e05d80cb03a51f467ca81088f9f13cc4c747cd8b2e104c75e47c18b3616545e647638c9e1d8a3d9c459025b11f409647a99fda27c23d2c3431abd1d1628b87448f47007414847978cf6129c25283d90e1d19ee23f867b0e1e0f84255445188a2406a3c2c583132d1dfe1e186c88eef13ac4d3477389e213bc5d647678c92192c5ff47638c962dfa3adcd591db242ea3acc2e520491d5e39287519fbe302a3a7c733184a0d1c0da900e8e9b165485a448f851e))) (q (q (ReplayFast.packedGroup 6 0x37940ca81008083036c0bb8191007e05e41268041027e06dc00e85a501a62d940da8c170c4618ec3e3870b0f7a1cec49f818512d106de311864b157612f431d87bb0e5e1ef40698b65036e04047e6897282031cec31182eb0cf21604182810108de1e2a0c2c58b167905e601f81770322036c0fc818509a2236c23882d10b3228440bc891885a3236c3258de705a21b8a238c8db0c46192c2b9820116a6166450885070c9624ac48c88831249061646d84d10c4604fc0c2864b04022d4c2cc89228403141c7b241f981b605dc01f86550c32188c0c8863b0f763d0c00e8c43049a07e410082d11612224c6ac42d1898205e2100c6190caa007462185a50c4618ec3e186e50ae61a24285850d06f607dc59e89f3160a218c29184311da2416a0fcc0db02ee064401f824d0c4618ec3dd8f43097a01040bc876f129105e6311863b0f7a1c9459e840f022e046c2b981f9167a0b94311863b0f8e1c2c3dd872f1e861ef4392834d217605e46ac8f8b040234440c980e10b6e16d40ec883b05a107e62b986230c760b943dd872f027e211c4e2882708e2245c0fc821b0f410dee00e85a506f60fce043808305210dee00e85a50c66142c2868f89086242e4067424d91b604fc02081858c4618ec3e3870b0f761cbc7a187bd0e4a209449d89a3081e0d3485d81791ab2386c6094041803a025201fc19102ee036c02084d10c46192c09f85df007e3f5c5a9404182ee169431181910c761f1c38587bb1e8601040c284fd182e1a540da875b06f60d244b941858082036c0bb81910b4a0074311863b0f8e1c2c3de873b0c9604fc2ef803f16a616544b5849109c1010606d81770b4a010450b84fd182e1a5427a85f709fe007c27d81c70bb21cdc4b681850319010606d8177032204fc2ef803f00820fcc2ca84d3135e09344df44d3803a18f42d286330a1614347c48431019e027c149849183ee2cf44a043f3827e177c01f83c88083192c6f38595133500fe371849f007e01020c8c17707e6064446d849109a31a5427a861c892318dc5c985670c96247c2cc87fa83230fcc0bb85a501b6064460b84f5038e184c21043f387e6007404a86230c761eec7a189850eaa16c47a343f3803a05dc2d280db0c7a064460b869509fa070427d84310bb216bc86189848323134c2b3864b0c462d4c2ca897c82ef134406d81770c96188c30784f50a4e18ec3dd87bf1e86064427b84fd09220fcc2b9853a8923192c2488de689ef188c31d87bb1e861ef439284fd18160454207876f14c62ba46f341918c4618ec3de864b0c1e1dfc0c884f68a7714ec5da8e9f175d1bd629185b120b5134626885ab0c46149c31d87c70e161eec7a181770d2a13d421586f5107a13f43ad89948deb188c31d87bb0e5e1ef439287bf0c1e13f429d8bb515ba238450f453b8b2e1e12215c42b0f91134629381770c96036c29d84d109ef04fc4718997007e13da31ec5a7106d14ee2d386230c761ef40bb87c90e4e10ae80c842a8a4f134c476864b0c461ecc5a944d3981604543ab442b8c3600746168a1718c200020bbc1770c9610ac75a8de70b2e261c25e898a8857188c31d87bd0e4a192c23d842b1bce165c4c584c702ed13467498de682ef05dc325862309a23ad45048fe5107a166449044d18c7a1ef4392864b0c4611ec2158fe5092316644d4442b9f7a3ec20bbc6230922192c06d813f02ee3ad47f28597127218f43dd872f0f7a1c94325862305ca2cf4207803d0ae6261c08b881f120e263c0fc852314ba086c23887a082ef18dc248830f01b6149c311801d0c961bd451a857309a23f9449c85ab003a18f43de8725167a103c0fb8115085612ac796857f1e5e174c149839910fa05da268c09509a1124629386230922192c75a8e931fc91246248898d0c7a1ef4392864b0c46165454a853b09a51c9e3928623184230cc08a83c7081e320c4a044918c96165c41e8de709223ec43938fc8907b192c53e44918c963e846f388f5008212423d9c59712e91bd62d5801d1842141c8938c33107a048409183dd005e1ecc37a825306e2175c3f64a0995ca2d4a2c5c1f709c11606311860f198e16046cb42a39582162c50482a317e129de2cb8a7695db19b484d4a7d8b2e13cc6f34a358c4618ec3df864b0c1e165c2c18de7142b13c44d248e1869a064a430ca99204628d2418c0430fae0a4a411c93909da24f227bc6230c761f1c38587bb1e86010427b8593119a3a4c34a882289ef0104311864b1d12238c311863b0f8e1c2c3dd8f430d2a16943ad899b0eee13dc4df48238eb60ad44df470586823b4c382870e8cf7192c2ca8de68be320842f8867b1c191dce1a087048eaf188c31d87bd0e4a103c49b470585de094c7bf870502091d4623e90cc81f7302c7ef894481b7036c07d889e8e3f0f1c124469f99062dc430f8ac48793188c3258b5281b7036c07d869f0c6e0f2201fc6230c761ef4392840f167a1eec39782e5209a00fa34fc2ed1139177e311863b0f7a064639287890f92302c1e3811510621dca07dc4cd01b500fe01e863b0f7a1e74325860f0a422b0464181fb1e9e03ec1d68191007d0bb6311863b0eae1ef206dc0db12b6036c311863905da1ef439285df128a3b1c0fe892c8bbf036c48942ed81b618dc18a801d0c4618e43de8725128a3b1c207891303ee080c08a8b5b1376) (ReplayFast.packedGroup 6 0x1ef4392896f074e2a844bac467124125ce1d3892692df167c2cc9023167125b664e902292cb131c493491f83fa408c4588a7891870e9c2b984d9118611944b08b530c9a17943258cb7022a308451d48c388ca230c481cb530c9625121d3c3a7123e03bc03b87d512063d5a48fc3a7007a31242d186190d3218dc189800f0736146a481c12309550e9e01e8c490c6e0c4c01e8699074e13f431b83130b4600f419385af04ca2df48618916892f070c24b48f58b560a4a1d3d0eb00ee21040768aed074d23ce2638ae091e3379c2638b4a91db131c58248b5898e2be2321c7bf0b061ef43258a150d9115f645a89490c86268a019c57d0065239649d892320462542470c1fd1679230e4f6859f139905c63ea80ed02e123061358e28917b1a5489248978b36167453548938b3616744ea488396d2167c53d48778c3e192447d8b530f7a2164652859b13a9218e4c48ed514ed21664ee859f144520f68688ee08bf7158c2fd47118ba61c4241bc8f308262392416c0c71b7208cc6e648278ca23e92388c0f30da909c6138871120a11d0e3a187f484d30914649826915b5208636487311a811ece3d987fa903f18a410d8c410d6d097632881f104b91ece3d98b528a8b26ac276899287af0f5c2a2418b8196062a1a4c877069108ae28f8ac6826708ac86c8132842b2ac41248aa883af075c10a85588e733afc7878ded1d0e3c9439c8f369013068c72247f7814603ac3c547e5a0d2110a3c2c8f10f0902ce04480b300bd17762ee85f08f8f20b44d147b38c42188c4b244eb924613ac49247a18b36167454241b9930606e44da478b97d214a23c2cbcb0b3e2aaa3bfc61119e51dde064825703570cd40d58f7e8ec31af40a18c148eb7167c4c64757819a3822069cde701a519f6313867d1c061f7a393c34d17251a7e34f859b0b3a2a0a351c3d1167d19e63f2828a8ce719cc33c8bdc8d3f2a442cf8bac847f08fc4d04679879e0f4c5e4467387a20f4c5d9461d807a1d82309cddf08023cd22f8c6111cc1178e3278b80877b0ef425c44718ca6197c00090db08e116060748440873b15442bd43598c462aea153c581054d089e0ca819706b23f641ce40e381c6089a126c24d149914ee2f184070a75178e6ed84011e61177e10d88ae8b6f35c41198d728b6b00ac1f6458b834e41aa2c4c5a30a5e154a29dc3f91bb90a6e14d853a8b03102c2028db68acf230445e88bb0122230a29dcf2b0802375a293c6a3166d14962928e0f1b6208dc76f45259dfa149476544ff9b62100477944f7846a13862038ef089a7014c1f6449783961b52248c491046e1622248ce53028639da153c2a71b7910862008ee4854f101c785429f853e0a9c6e3437b86f61082238c447014d09d613a8bc6885736b41fc8daa884336dc1fc8db886f7101c2008f088693372c1fc8dcc85a31024201887704723bba0fcc1f91ab50a6e20583ff1ba90a5e2d482f8849b289c2098a3c847f13ac4d541f990b20fe46e941bf819a410a0dbcb431462086c5f041b58dfe09020c8c4f109da269208bc93d09d624ea07dc90b09d6242204ac777133500f604a803d12b5025604a8191007a06d404a803d01f6134450e811681f703ec2d180950c3218dc00e830f036e13d4621800f008610820dbc03d012a240c08bc4fd022d064601e80fb012a192c46d8c0b022a13d40c881b70b2610ac50e41b7837e222c06d4191929e13b44a940fb807a255c01e809501f606440dac4f51405064e896891a832313f460587c9022a0f1c34f41338576156207dc03d01f60a6c08bc88b12bd03ee27e809481b713f45624095807a045c099809501f600f4474803d01b60f7c0c281f712aa13a4499895313f240120c2c821171e302409081230dcd04ce01e8117047d025601e8955032200f43258637012a04cc47b87fa826700f42cc891a812b064401e8095097a254204ac03d0266007431f87bb1e8615cc04a89590cea257a099c191007a192c31b818501a626c42ca8d9b0265064607d88db007a06142638b49160e09220c2c03d0c960a6c3fd40fb807a22c401e80fb022f131c4aa40fb807a192c48187fa81a73d8459f403f933e13bc4d9403d807e00f44a286230c761ef43928057925a408c4894041a25a24b201ec25f007e25140c285370c32034c020803d142e25ba01ec6230c761f1c38587bb0e5e1ef439d8725167a0b9465b803d06923cf41bc8193052d0106311803f01a618ec3dd872f0f7a1cec4a28b3d03ee0b9465b80db01f606142f885ad133e26cc25e805712de193c1a486791bca01044044057807e036c07d8945030a17c44cf89b3097a0b9431180d3196e045c41f863b0f8e1c2c3dd872f1e862cf40fb813f06f627246ac90bb1826367c14e844f00ad061601f89bb0c4618ec3de8725128a05e60a689128203193c6f340fb807e034c08080fb02f2188c31d894505ca1eec39785731226270486284fd139105e6311863b0f7a1c944a28991081e1e243df897b0ce626ec4cf84970b36178a07dc6230c761ef4392803f01f505de0218292820300fc4c8803f1d21034e01f8980808312f42378bb10fee0f1c28e8552807f06440bb80db027e00fc46d8179008213440808923124e188c31d87bb0e5e1ef432584bd1576034c48e41018c4618ec3de873b0c96166444b8b451bcd034e39d83490cf2)) (q (ReplayFast.packedGroup 6 0x16bc2e187432252166c3e085011671168606c8101048e38ac0b783ab034e3e442e186cd02de1d8c7e487848b07186c820441182de036408082471c560eac16d84110b4e0d0c2c185af0b8625143a687c30c763be455f45839f220402208cfb1034e2b2c5718abd0c9e188c7538b52875710441a185031f21069e1af8251201e069c35a85c91f21040630285c701b205bc36081010756160c23285da87570eac894410181b205bc30286c11f6216842c189e90202279a2d0c60501b23ec40b785c70d820eac2d081ff0bb9168652886230b41176e89689d10202273a2d0cb530bba193c0ff9122875716841d588968b8f05bc3028fc901b21b042e385831416040450045c782de3f243ad85c70c462cdc5388e811642167c04745c782de3f243ad85c71f922d4c4c085da8b8f3f242e3875b94be2b8c55e8acb0b3e0402360c6370d770d7c613833f0d1a18cc28584b30a1a144c3568313038a0e8a302c4fd01b1176e3278a7a8b8f220c31d82e70f7a1c9481589288787320c3de87bb078e0a6206cc0d90786171c4ca89170b3644a21e1c5db01b30f0c35d85c70eb603643608cc31116181423240d98eb603642e385950b36241c8418b6a8eb71aec0b78fc90eb6222a06cc3c30d76171c06c861b1d2d036647d87bd0e4a187c3248eb50f9e2d4c2ca859b01b2053459c47cf9d6a187c324816f0f0b2d4c3adce9313751b06894838911151aee1e186bb0c6e0c4c5b1834722121d2a35dc2db0b4e1a640e4900f068e3b443a545c78b8e2522321cf910b5e1d3206cca43144a036451845c78786171c35d8fb10c851aee1a185a705b6091c71583990d7630b48458437082e107c11988fe8d77265c321d00d1271171e0b78940878705bc35d83c30b8e1e14896912913c9177654b85dd16a5171e4a483c38d7605bc32190170d8227541e185c68d83405c47e859b202e171a321c6bb0c861b0447d87bd0f12192447f8807078e1f3a360ca570b36171c4e646438d7605bc4118643202e171c2cd89208c87190c47d87bd0c92329448c46bb82de26fc0b789290d7623ec3de87250c3e19243ad8b53121e250442a81fd0d811aee0b786ba90470e2443b47cf9866208c65246bb91c61d6c4454643940e265a302c88b22522b7a2edc16f137d171e89489188b43167444b859b029a295a2c1c89310b115f65ec8d1c8927181425243c988f61222063c0c7105a36b21d3c895200d06de2638aa082df05bc24989510ae605bc6c7822d0b4600f430c85c71c560e640db8eb507121f3c424821b083d06de0db849302de0f240db803d0b8e38ac1cc82db068615f4249857302de363c11685a30c3218dc7be888b176a15cc2d1861917c62f9c5ce821b117a2f4444a84130b4106de4b0857302de124c82c863b0f761cbc3e186e5007a171c715839905b615f42c18d8f045a18dc5be8313036e165c5d784c70dea2eac27e8bb4836f06dc5eb83a720a5171e2be85830ae605bc24990590b8e0e244b689228b8f124c0b78ae50b8e0f261e48a308b8f05bc2b984930afa160c572888b1346416431b84fd130228aa2c1c4930ae605bc2d1803d0c3218dc5788add0b060d0c82788bd15d6251427e859708261aec57b458382de124c56e89970ae6416452c859f120515f60b784931b1e00f42be8e2b073215cc01e890905b608b4292457d8ae605bc24990590c721ef439288e51211124e260816f092615cc6c7822d007a15f416d8e2b07321494480457d8afa05bc24988870ae6160c1e7894e8b07160c3de86390b1f18844ac45838e4a1dac24d89011a0e246a2bec933092715cc0b78d8f045a00f4249858f0afa160c531894505b638ac2cb83990a4a27b22c7c49302de15f42c189971309160e25e893e8afb124c47f85731286086c3118945098218e43e186e50ab60552249c623092618ec3de87250ae605bc6c7822d007a258481184c10b0626a4496449382de124c75a85731b1e08b401e84c10afa2f04489457d8afa160e16d8e2b008614922bec86512ea249a249c2e50c4615cc0b7857d12f61f3c2498cb68afb15cc0b7803d09821ff427e86230c721ef43dd872f0ed6245c4e28995079e086c432857d20a624c41d3c1c9068e403a182c0ef052505be2ed85ab007a0d0c1d386370b06163c2b98e2b048e1a5c16d8cc300860acc5be8313116222d41d1834702de131c3078b3513122d34321863a82df188c172863b0f761cbc182812f0b8e05ba45ac87d1912426a2c7c933074e00f42ed86230c761ef43ce88b111e615cc1238cc311da090c45a89450b2e104c2c748b18b0600f445885da8c87165c32148b19c56091c16d8043056614922c1c8c3098e24042ed803d198622c41d3846512c2160c8538a208b0725842b984d90c761efc2ed803d1986183c2c1890a91870e9c48648b1874e27cc23389ec90cb188c43290228bb70e9c461857312de247c4b989651302176c3108623116223c24c0c63b0f7a1c94811902b116217945a94973874e247c4b7803d0ae6168c30c88ed0c1e3be43de84c71301247e48f8921123e119c4b9491f92de230c1d3891f130d262631086231695247e31f8fb5123d261e1d38fb112de2616307863f0f7a41844a249819f6233943f88ac892df15cc46183a712de26041d389649303167c47984c7166a2efc8118fb51df125be4618a630c7e) (ReplayFast.packedGroup 6 0x1cf47cc9023106501be0728f650ca61a5c1f7834303ba3ad42d486e30c321fc45a2820100de1f1a072c579007a284a037d0c703fa20ca032c01d03b9011e2738d29050100ce0a18032800716ac00180470aa23242023c0030cc2180c2ff85f90c0216ac32f83db1062011c149872d00dd011e04386530d42027c13b80011da21acc23540038bfe2cbc33086530b56000c1488c5b04421a843eb806e800716ac2a8844701fe027c64c85ab0aa243a412f843f044e011c02186531f0e40a42069119085210dc00180e5083e11ac22681df08b61bec1ab831d033a0192113c5ab0eed03fe07f8043044d03fe64c85ab01fe027c12f82bd0ca6154421f8f87081a1ddc0239029008610dc88c842906ae0b24001841f063a11348554047885a011c23542bd8aa210fc15e8c990bb1089e11383a4857b194c15e86d88eef326476840ff8b56154432980cb01fe00ac67f843e81ff16ac2a890e9041a154421f83bb0bf2180407f434b88de1db2138c34b04e11dc630a8ce48cbf18642a9865f0c15181620586048ecf245427f81fd125d1d863b081a3834620223b1c01922411d7e3af911a8eb73ff43ad475f8eb62c347fe8a648eb729245868aa88eb31d9c44787fb11be2aaa3a6c06f20b91d1e0fb90c68c4f189c18190c90e651316172821b098a408a3a2c21b0e03408c16287008e871664684470986a23302154c2c503fa3544154905489ff13fc376c40b07fe36b2366c0ed0fa91b0637a89448d6b25744e1821b12291a9e187869d96fa2452106c20d041600ba26bc6d30679088e2d182230aa61f5c2ec422389ae17620ecc60b0a9a190206bc1d901ae08cc111417382e627ac56a81fd1501167e5488f5d15dd13b63d0859e882313b4208467b83fe281233cc36b0001190e10282e71c150ea63ec901e82fb039c220414b82a2361c0a58e2e82a70ea40a9817d1b42053c6c0417d82a605f46b7460d8c1a101473d460d82921014756460587fe37722f7cdc51e320ff478b4271858a09c2297c2d10a5e0fec6e545df8bbe227a2f3c5a706090dbe699836f02a205146c545b585661a2c14441a5834a348a2c6c0170b690c16342830500ed15263bb818d1fe514be4168eda8a2f381c885876883f718440fd4503a1b22f6c3b443358462436419a44f38b5614bc105855289b321b43f6420783d2081a25ec6530aad0e9e28b8105094d0e6e2d186190736194c1d34499839611ce1ef85e71fa215ba20cc6490c9a2fb21ebce9b0a910f36101913a83bb077449343c38f523fb40ff8a5a8347001c0d1826b1ca907e60fc88b7040623121d0ccf710bd0d6630884f307ad0c66777840108550ad629b83d102c90a8e2d280cf1916017a103c1f10cf107ee1248f6f19e625141028aac83f3081445c41dd89de248a0c9c4d903b905ce29b89d282e305c40b941798192032c2e64155a0fa251206dc04907d9035606a86ec81b33fdc1d040af862607e2020c02d1919008610880d8801b00f40208021001a186c05785ad1efa036c01080af0b5a003430d8f7d00821ad40aa85210c96320c1e3863b0f7a1c943088d951e9e0b944af4155804202bc2d6800d0c363df430240af801a00847f78179225a02bc311891a815f1ad40bc912d001a02bc48e40db8c46257a057c521078618ea006c6b501b605540c982b5015e14842ca864b12a2188c00688331bcd02be12f83190a4216543258021085e18441ac862305ca18ec7a58c830f7a1eec10381fb079a1e747a7872f158211bc239904d0d3a0a8c384875f083202bc22990810b190d66290859512aa12f41ac8a74856b00840c981550d6a1b8c33d89b10c7e190c3e1419382aa1ad40c981798d6a24cc48c8f0d11fd055606d815502f200820aac1550d6a01044af85210c46165429b860d1e9505e619f835f208a1a6432a8c430bde140c2ac41558082055206dc6b502f2036c5b984991211036e06d86b50b2a192c47489551d2a25420bcc0db0d6a165432586e31bce24ca06dc0db004205e435a80410d4e2dcc15a89168933188c2ca864b1bce21c424c8c828d4f252c1738e6906b3080c48040db82f2008406d82b50c4605e435a85210c960104010861115ee2b3c32182eb0d4e11bc27a8b0081b7010406d41798d6a0d640bc81938b2a192c0c9862305ca38fc4938abb124505e60bc835989fa01041ac89488d6b25144ad900316791816020894886b344b44984179923224d4499893b127e16743278358808323ec0bc8041068600842d686050f85190e1a185ad0c0b0b6c321417992b6251447d87bd0e4a05e2020c8fb0f7a1e2429b824b0fea01044a244f989f233642d2847f064e017c21186ac8be33fa448645e3a2121d522f0c02b0319057e31187590b4100860af80210b4207dc59e894e82bf24e4010c0210b4207dc0af40219266188c2d081f7128a148401045dd8c92178a2edc0dd1691171e00e83448b43036401e41dd8ffa0774653459f977a167c54e45018c9e17c226cc7fd1eb6329a26ac51f103d06460c8877088ff1a5c3a3446588fe17820d9c6531f0e401c000865108ba34c40d9431f8c2e0c7a208c64b0f990eae3048744834f14ac44241019eee1352069c0d30ff5036606c8101048e38ac1d5841108ca16840d382431f2216bc2e18aa712ce13648058a24882303640808247048610442d082031f22)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc34a8689009202f400d80190d1e1a5c01e906d0112199c0c18aaf007e2d7c7f982e30c0e061c01a86c50d923e643ee875f05ee02844e5876f15b1027604e90b0830f16942b981e10aa5060e0248c1d017a012c85840bd809216940c1843e809302cc34a8689017a01241f083d90112199c1ef81870da61a3c33188190af5061e0148962830702cc34a86890d2e199c140404984da022405985a50d2a085402f80bb0886013c07490690cce061c2e885d700920fc434480bd0d2e1a3c331865304f6060c36986db0de6120c0c481eb03ca07cc40c84b7007a09dc141852504a61ce2141c8f70e4e2e7213bc6050c2509b604480b30b4a085402f86890d2e0dc210ac0b30ba201241f8869501121a2434b868f0cce198c3298425050200641f1857b16be0f047f985fd0c0e15c47f59026809302cc34a803f078e022434b868f0bae09b41f18055007a0124187875f042a260c1628ed684db09dc05985d701121a5434486970d1e1694136827b81661a2434a866701121a5c14085a500be02e42e8868f005a0a0c1d983b90af63a847bd426d8cce198c14081870ca6017c05d81830312120c01f80bd0da600bc1ad878305161b6c13d81e5018e00f44e18a1b149e278c5268a33140a0d34136428b86e2017a13bc0b301121a5434480bd0d2e199c2d2906904ee110a140c0bd04ef14242128b5f0da630e2059c0b30112169410886190fe215cc2bc81e1807a112c0e9c049061e270c17580a0833f186472e41558b4a15442b990b1009a1fda059c5a5008e18643f88573007a15e44e1830f0b4a0124050821b14aa016a050c03d12b9012601e8914808f194c2d280a1008e10945af81550fe201241e080b302aa067c2fe862d1c0e0cf20cfc577220d050e74089e7139e081450040498112092c02440df83c2292c55581fd161d02ce01e80fc8093074c2d280a1008e10945af81550fe2108c04480b32162037c39b84d700a6012401e814301fa15dc28385cd09ea1d020a1c5d30e6e0a0413b40df8a0e037a07ec947138e26f44ae8b731229037e2d285d90142011c2128b5f02aa1fc404480df06e2320206fc5a503a642c40508047084a2d7c0aa87f1011202cc26b80530b4a42c42ec87d70502169414582ff1d1e3b847678eeb1ce636a472480fd01be113c0a1819e85170c3c2bb8bdf09fd0a0625a84fe83a7011c044843d20d2074c25a88ee83a702242d280a120d2011c284842516be05543f8828101d632043dc833d05c6074c09b82ff1a9e05b446b88d51cd2232a140c0890b4a028483480470a1210945af81550fe202cc2ec873709ae0274025827703a713d40e94277826e0bfc5be8d4f02da22ea023c089008e02ce2d280b283f307e413b40478a0e1694221843f009e0284044805f01d617641408569008e06242b2837320d2194c3be828b0cde092c62e8c1e851719ac195836c85031694221805f03cf03ac78941938cf62d520aac66b0bee3dfa050c155065219ac05083c10112194c0c982ab1d4207c20c9c65308460f0418286450ac2182c62f818082ab141c32985c10b4a028404484e50cde108c84f840d09ea17dc70e83370d7e055423f8c3882ab16bc01f85f7066e0d1c0aa874b173a1d640c98c550b3a2aca0aad06d006a1d7c0aa89bc8143169432980a10cde0cb466240a1811216942fa861b09ce062405084451b7e092c150416780c633b2050c0890b4a017c21f80b9013a186c12b802d07d902262d28653068202240c380a10cde007c0b382930516027c00985d882cf02242d283410ca6028433783ef02ce09e42214167803e17dc1a0863d0b4a0a3c245809f0d661762050c3410112061c3448695017a104405081670312079c282843104420a04141820c85030d040f3866301121a2434a80bd0822061c2828431044202840b3877d0b4a194c1408635091d0a063298341213e15ea129c9c3139616c452641e781121a2434a80bd08220d040c3809f04a2141406741678682139c3048dff050102261a085a50ca61394211816703ce022433741e7868217dc00f8e1d1a463dfc35f809f07490226211808903ce142421841e782ce109427280890682169412981e7005e1c1c05090b084a70d0414989ff0142094c0174167884a108c272808906821694014801705e21bcc70e8f7f0d7e10c404f829308521a5c34481668853194c1f786408823169422143a58682169414782932162094c3834045808a1bba1abc6190a1d0c762088944860b16942ec42eb8436016a164c0fb09ea20ca15ed0f31bb10a76628830482ff18540bf4291988e1e4438182f70bca1b1a13bc8c9119e07f445f41558d8e0552113c5e520fd08662cc824505d61c22100c01d11e9077e4e188d30996396207ac0f505f907762308b2a80b73c1402d84051e01016e02d87d51b6a102c782419d8a96042207fc7d502e9039e782805b080a102c7808db500a63d5a02dcf05081636d40778ef707fe3c0c2028f0106e63c1c14e844f01da3aa428a80e71c3201ec06884b51cea016c0a481970f310396343862b0f5a1562037c1fd1c8101966a882190e2500fe7b28eb50ca600fc24f800d1426169461580650dc620cc01f849f001a284c474814d0e521b7c35b8577133900fe0728eb50b5218640378a130d2632545a28f650ca61b8c2ab81dd04021f1c474803f11a2) (ReplayFast.packedGroup 6 0x2e9c44e88a10a4616c43a140cb8c5e327c18586170196145c88582310f5e08b4703844b045e1a2c00c8029005a1d8c14680b90192033403a813d07ee114425c8c0b09062dec0a081dd034613ac44d815306de09d42c9814914a2294c1a88a66829333346038a688283028c052801d0441032e3178c9f0616185c14080cb04e205041bb8277029242f425c810d03b1052664f830b0c5e09c41bb86170c1211ec0a48c9f061618bc13883a084ef327c185862f04e2050413b8c9f071e0ddc2ea8c2a8507327c185861704eb0e447aa41d983b242f20a4c5510f55050668990eb00ee01d462880b701da005c09e85df028208cc71d8e4b029238b2065cc9f0616082414c80ca8413082486a40cb8c5e09d42588c9f01960a8401582828543327c185831b20ca403a065c30b03520ddc30b82a1027a419406480cb07ee37bc19f8e7885430ddc30b80290056043430585790a690a1e00b801b17f604f213ac10f0502327c1438153072a09d411b8d7f080a35ea143c281193e0c2c2ef42818c5e327c1858617050e43ac20f82a107660a8c140911c8547327c18590eb1ae6102c72942a1993e0c2c875862f04e235cc72984031ca10a1e64f830b05420a1c1bd427184e2049a143c841050d0a86153829980ee01d405d86a4852f14940a782768297052c292428b85ca18a439786d714ba0c1c2ae846d025e3f12143ce5107f2393a142c6850f020a4a141c2851f210a0608180f90211008e0119110841b109c57a41e58d721c5a0d5c6cf095218242408ed3041a15241d581e5035509fe36a80cf0ab20abc2ec427b8d0a03b4098844684eb09d46ae8dce84eb1614248414b84ee052c13a81450b0d09de2de85b7047208dc721427582963572138c47b195505063068eb11cfa050472b40098a160022136c2331b5503962e98769055e0392129c2e521420d346a182330c4d082e87588410955077e538800d14e5008e01480230f2e163207ac0830f2e0e62078c2530b2e09d407885a104da2372078c2530b2a22b413a80f104e22282078c27511121c9407882530b2a082c31b851101ea0c5c47d87bb1e86049c2b9867503bd03d644c8003113a18dc1a18697052e09dc0fb90c701e909de1a180030d2e0a5c16d82470bce239c43585248417227446488c70cee33ec0fb8115041604a213ac2530b2a22b430c82530b261fc401e426d8e8e2272129c27511f61eec44487890fea07dc290853f078e192c2d0861f0a222274136825284eb2224307864b04ea43f4452427591121444325889d04a61dc401f88ad04e32274809856e84a7183c36484e904a62282136c771053200fa078c8fb0f763d0c33a88af0ae603c44564253809222a202cc59900b109162cd84f11b35088e3c4820305e9085626484c313310676484811911fd014e0298209024a06747f0420b971e05ba0f9c3b1081d03ee07d906283d704441d741dd889616d20e6c3bb08ae349c3a941cb890a0ef20e4c46f101a2ea2001c65d0005071e5fa8b4e8387165c68541c1884236a20dac1070c0e17f43048665099e11220c9c68521d6111a0c4c203058a36240da418787a2166c10186810299060e392814c82ab064c5394117981205ba07dc0491ed103c66c4889c81831a3469f40bf938e26ac2098992817b20dc47c40b38af20c3a050c9450b622c5a02fcb41145e2bc48118a92801f13ac07d811711c2280a000cc170b46186434a80010aa2003c85882870cde20e4001815480b30914138400f801e000402c80a106ae017a050c653112a1d3202fc0010d5615cc02c855121aa23ba009c5230e85003e00085730b46186434a800f0bb2004c7d4820b056e017c3c5801d0fd9017e00986190b4600741a740138d2a168c00785d9000201642a886ab050a23ba007c4f500021a5413a800f07de09fc1c58579068a0fbc13f90e12002174c2b9888d0d5606341fb80bc801f194c8389006800315e427e8001039207040e385730b461a5405f80b308c2077400982b10306270c07880c119d211c41f7834509ea0284557800f00be063429985530f061b343b340c18ae602cc1588013018103c62b98001038213f405f81c7002602cc15880f0830705bc078c4d10183168c24e40bf8d2a168c2ec8001038215cc27d80c1017e43543c183bf0aa5030666c843109a102fe34a85a30bb200040e081c709f6107427a81c920e2401c1f7801d0b8e0e2c17080a1017a063402fc1a700bd02f619e8607061e088c14d40a1874e124c1f283dd09ad02762968552801f2b9c58b831d15fd0006000908f013a0004794801d0002186434a80f10b4601dc007409d813a000407881310726168c30c8695001f003c337409d80020e4c30c85a301e2154c2ff8f548003168c30c8695013a070c0e5800100ee02f4050816f19b21fc42ec85af01822d8c05f82a3093242c415d81271a3e2df400b8567027a2de2060c00f070502fe04e80010d2a02f40b78cd90396070c1cf8b63054637dc06684f503b500062d186190d2a0e1c1c888bd07de17fc0008553203210f4746887a817b168c34a85d9013a072c03b80bd05761a7205ec09d0ae6028423085cc816702fc06085cc814336640508817092d02862d18528813b1a542d185d90ae613f42d1878b02f20732044c35d1a79017e00b802b111a0fa2024c0890092169405e809d00be)) (q (ReplayFast.packedGroup 6 0x5400e861b141a285c33c404b9326119c4da40158ca200543438023803a21a43f98ad2802b11ec3198651003a005401e868d10d2008c30d83130095008e05280ca802b211400a850d0a1610c200ac0bd0a0e007473680150a1a1cac1b2825100e900562d38015004602f40848e6d016e1e5c28380bb014e015400e887480ab04247368139005e0f7425a8054816f005405e81091cda1e5c319865108f6186c25c87c907661b4c37083eb033e03e2052c633003a1a341af85070a1a142c8228ab705a61cac0e280c0804702f400a808302121e5c0868749014a03a40608083002a02f40848507021a18cc30d8023016e00ac0d386e0816f16ac04181090f2e043405280b70e920074017818d0dce0f742c18553095606d413c83390e6e1762011c015017a020c084810d004603d2086c0830036013c1e440238056008c1e440f5802a02f4041810901ea1e5c017863308f612940d883b30535042623d802d05de129c2838704817b00543198651003a11ec30d80bd0212006441382068213021c08480830c66194423d861b01ea04342448def11dd0436041879701ea18cc328861b076e013c43e870f1991021e319865108f6186c04381f1094a0edc42d4109817a1e8c0848c0a817b16b405e4109824618cc328847b0c3607a4109861b08f60484319865103d20bcc2a68dea8197194400e861b0d1a21a47be80bd8c66194423d861b0b563e0c38e84a4802b0c4c00a40758db6178419c40158ca2007400a868d10d218cc23d861b0097144c12e85a705b613643cd401589fa02240e8831508f6141c03a80bd002a0144025850d003a169c28580ca817b304483880bf1d6d01d630d850709fa0074413808903a20c5483880bd1d6e01d469c824c817b0c540e8803d017a022475b41078632101c21540cb88620a4a054c86f126d028e1128e3c811306e445940558a5a0f12023c4310401010632d8fa70e060b9c17e8a0f03fa29fa008c041011215e464f830b1132028c02a8c0b033a02a42bb8047145e27ec516840f0e521c8c36f801113ae16746f840119816327c4fd8a2d145e147c429884f0c5e0c2c44c837504be007425e85ad1452193452e828b075a11dc10e821f053a0f5416d83770022363435482150596395a023c0a9193e0c2c44c80a300aa302c0ce8047003a12f42d683d3140228dc83b8a41216e363413d8376808f327c10886930616226430b84c307a6169463e8e4b140207cc51b8507008e0dfc06f8a0b06a2396a054cc9f0616028c02a8899181606740548c791cbe130c6058a2d0ff2275c00e85ad1b1a0852054cc9f061622640518055181606741e38577059218544808909121e244417286290a3e1fe447e84bd121619340e440558c5e185c093827108f612941f0820b0152158c02a40a9841209c2051c57901461a4c64f830b11322b4c093819d071227ec50f8a2d07ce326c2cd8c77180d028e64f830b1132123408c81270af20f9c64d8df88113010447f407788f6076485e40418aee010202ac47b024a041c08481cd03664172026cef307f23bc2022c20303fa2a1a020cc9f0616032c08a8149008a314402080770aa201543d282108083011408a804d0112154402084628113327c022830b18a2052408a80778956234c03b821b054d01de44f8951023224ca022c07705b6045460580890292327c18580450d0a149403b88d30146227c2618950814704bc349862f193e0c2c3428525003a185c10d8629083e028c62983a3029e0d1c832889d0602121c08687310e6a182c0c186e50a3a33e42ae854b07e20dea051c01d01d20c6c0e78017028209f46c64089993e0c2c3178115021e234c34980450d0a05240a5889d113e18a4172821b00ee007404483a3068e0c0c39881830621022664f830b008a1a140a4841f00ee03a42d3828280ef327c18580450d0a052408a80770a4a302c094808902960472044c0a318a6234c04481288147347c00b831a811304bc0a7889d113e18a42624077993e0c2c342808b022a0afc1ca80eb0152028c09a8c0b11a601dc14388ee80ef0454605812902a60ea40fc822b19f1011664f80450616344c71586170af2092c2ea8417072d01167158149022a18bc64f830b011204f40878145029601dc03a8a89017200640228254828b04a408ec89d03461ca4811889e808b0cfc64f830b0c5e045409e810f0252234c04481490d2634f40608333065e0474312804500ea00647f9404591a60454292814b18a622742ef88a7113e07f46d1819b097613140228294827b02243498c9f061604f40a2831b20ca34f20a2cc9f0616022409e833f035200a40868ff2827b1ed4014825a8113052408a8693193e0c2c04481a9028a072c0a8831b20ca04f41d1889d0cc2226c18f81dc82a3045400b80750a4a07640948c1503ba054444e41d9890e129a0e5c115114204f400b80750a4a054460a891c827b0c6c09e80b700ee0a5c6294145867e3dfc2f68338811304543178c9f0616043c0948e170d7a051444e81dd1142022417181d9205502263178c9f0d26185c32a833f1a4202247bf81cb01f2138c30541dda0aa076639481a38dbe068a087c47b0956043c25c41a391a61adc1884149822a327c185851704621ebc1168e07089608bc345801900520a3405c80c900ea050409e81dd1816047446981290ec2) (ReplayFast.packedGroup 6 0xf4007c00f015e03ba018c9450b3204344e6400f8a0e18cc077861901e2142c05f80510b5210fc077805101e201e427e85070c66186428580bf1f1a003c018868d03ae16a432883c707b60f8c07c857314aa02a4079854b0aa216bc31c87bd0f861c943b586e5021e0b8c01c80fb0ff500e600780390ff5043e30c860b03ea121c0174039821224b449280c514da00e402f410d928a250c01c8a5082131664815894481f723f42cc891281f300c431b8bd711ee28ac2cc8de681e7188c2c7405181de0004077850701e201442b98031032205bc0fb87b3036e03d431087ee80a3014407740f181de18cc346835f0ab2186419f843481df07bc07785c31f220082077c1ef0c8e0d7c40b85c30c62142c05440e79816203a05fc6510afa33fa054c68d0ab211fc1b1408988fa1aac446808903161d4204fcec70cee2c6a001c579015e000c2b981e081030c3c01e80be808f2b0c10d89f6800702bc2b98579000600f42d58341008e13cc15681d2808f16ac077800306820fcc02485790ae602bc1ed83df07c620c4369804701021dcc42b8335066e00f41878c390eae270c07381790f0614e415e82351229020600185ab06820fcc07783e307b61b4c41883df0af202bc04f800101e603e418b807f010231cc1528ba71d721fa445380a901e221e207cc001015e03bc00185ab0682027c1f983e307b61b4c0798831009215e407c8caf061e05b207cc001015e03bc00185ab0682027c1f983e307b61b4c07988310af20cec19b8251061e06f40b640f386821d043e981a10349027e16e90b8800703bc07985ab0ae6011c04f80f90bae000c38d40f985260a24333824f0bb239ac22140f3813e007416a409f808603bc00185ab0c321edc2b985ab013e08c44ff8a54813f15e4057803d0d4d011e34480ef0b560074319850b0a1a011c1f9809f04fd011e2d5801d07e6142c286804681df15e4057830f0b5615cc077823104ca1a2c4ff85d881df00040b785790ae6016c0e3891500b6270c10d8467167502fe35a805a815f3e442d580af01de15cc05f80010c3203cc0c087f1037d03ce2c5900e81df02bc16d8697068616ac123828f0ae603bc0f38eaa81df16ac30c834300062e5a05fc6970b5618641a19124815f186488240ab8c9a1ec2039c20500e5027628f862903061cc43ca8fa320ea416a043c2e5151901de49f8bf7154601944b4405387ba0272025c57911b60144000803d00950146028854b0ae615e41ce811707be0f9405583dd00a6142c35d80870a0e418c42289470a1a1ab448a892f017e07f470a405380a215cc029809b0c6601da029c05107be194430c80af0c66014a057c05107be15e42a58573073a045c42283e50156128c25982df038a03cc55a84be80a303bc00b863300f212ac23d85c90ae6168c30c857900a2154c2c4852d07920fdc42080ae80a3014407c40ef8b4603bc627868901f60d7c16140fb80f2168c285850d0d5a0c9a07cc651041d03d66fa832110c61fea077c3610b96171206ac65906fa0de4139819901a9005e3468633067e384c1af8507156e14340c68f63002d00160028454811b001404640c1800a3f52056c1fd0649029e5c884bb1735025e1e7852680e71674363401b8a6e032c10885770786006c51c80cb00362764053851f01d227f200dc0970022032c170900121c2006c343862b0baa09fc07784fe8037025c065801121c202b404d83f7005a006c28180731d9613dc6d840a7812e0afc0658afd14b6167462387910df2029a056c097057e004406586870c5614dc3ae85770baa084417090e1200209fc0f280eb01de1bb404d8c2f096a110406081370f22045437c870305fa2bf4053c9f11e762ae204bc011019614dc2bb809715a2296c10883c315f627c43c882c50df203d4120409781f2147c00880cb0786025c2ce8c470f1e1e44378870301f604fc053907f09fa17ac17282e905fa2d1c59489fd1ce202b412287a70e2903ee06583c301f2025c2ce8c470f221c0c29b821100220c347668ed716520b144fe4097819627641e18537042203e428f85770a2e29bc0c18629012e086c3ca855d08063b2a004c62b0ca2185c00440f98aee2bf400880cb0a6e2e5454d8205042228e40c482c501eb102c76f40e98b3a081478f40cb8ca200745e140c19772311c06083d1176d03062a38c4717dd02f60088308816f130c25040a78cae089a052c59905ce09a2051c00d134d025e10d818304063692049c813151e099c76b40898d562234106407597e6290410d8b48802f063c0c6801700e9020600088e680ff0c5c011c12703a202240514005800a008c1ba803c8047008c04080048047008c03f80048103003401188730c4618ec002407f8ae63be441d402390361ef4011879d106a2b0441f40239f3a008a03ec09301f5008e40a87bd0e76008a03dc1270c36447a002c8111016025c40d8005100a2004172807b00fe0b140fe826e80471d944054005814e20bc00287790dd220fc5608001106900164218691014a20a4002807d0102137c0118824814f20fc0528829010213a4421807f0ffe15e441a40a5814a141c42340a5814a210c040807f107e029c39f86e91582164441a85751075029e04b807d00fe2054191881a814b0d044218bc3000b00140bd40978022210a02acc0d012d00563e484f5076a))) (q (q (ReplayFast.packedGroup 6 0x15dc27e803f04220234030809500ea12ec4cd869f1edd01d649f807509da42fa04ac2170976025a030c4f71de2378c11980611e410236046821b02ca0ad41e7899a804b15dc28b8211012a3c2c765809707a60f3c012817d054d025628b8211012a050c2028ec4812b13f404a80a701461c0449f84bb15e1028e54f84bb1525025627e8095014602748118a9109762a72051c4fd127e078c25d84d51335025e1e6899a812b18a439487230dca1cbc2af9075060502462bc8bf28043169434b8020811b149c04b86a281130224046809104c23bbc2018ef081233c5420185ee811b022420483fd0bde09847794089811a02241308dc507f6370a046cdab04c2370203cc34900f202346d5826b1acd0236044826b1ad60fec6b440899b5a0fec6d8407980f210241fe88c11de501e671384031dde09ac712404d809a0ffc2028eee80e30dec29280c70a5e0b441fd826c800f001c3e8405f800e37ba02bc007117901460038478808b001c1db403d800e1b0a01dc0070fe100e600383968063001c7dd4021800e19ba006c0070c1500160068001004200e408f803f000618fc3e186e5000a14ac01d89450fd61fec2cc80308077047c31f87c30dca1ef4392803f0072228c3fd803b00ae256a01dc599007a23f2002c00d0ae6003400180210072000408f85a316b218e43e186e5000a154c0fb803b128a250c47f89490dea24ca01dc11f00722d6431c87bd0e4a00ec76389008077047c01c8b590c721f0c3728045023e00e45ac86390f7a1c9401f902311561ecc2cc895a800b00340008021023e00e45ac863900060f1c2a8816f000a01240018039170e2d6431c87c30dca1ef43b58725000200fc3d980fb0076126c2f58109008b24b401ec93112561bd448d403180062514791803080771f0c37287bd0e4a00e402f895100761b0457b403b8f861b943de87250072086c43090230ab624b2002c7c50dee1eec7a187bd0eea1dac39287bf023e183c00d80c5133202ac01d80050b3204244a282e51685001601c8a6d14b221740028a988077006c0628039147e213c4f789fb000b00144264021801a00840228473007a0034010804b0b4600040b7803b0322014426381b7111626da028c00d0b4600f4010816f0076223402881ad0319014601e800d00020084025857316b205bc0fb85a300762c740c880f5067e15442a687931a2a06aa022c03d0d2e0034010804b0ae6168c16f8f128077001c3f880888043000c006401f997201e2006c00d0079003e07080c0801b0144010801f001a203c00780450f7a1c9467c840f12ad007e0108051001a007c26680e711aa045406e401f80a2219c00f40058fce13a43998755184a119c1aa8353089e11a4002808d00761a6c16784dd09b615fc23a841a808b30143864021801a01140108051181604544268956808b01c4010800d00a2131c610811509ea176a010c01f00e2011401088cd001e003402485dd12d626fc04885af09f202a2038c00d12ae003c006805100e2312408f809508320114466902080e331240108051181600344288fef022a0034007884d16ae440c590402180420116028800d008a01c42d081f70146131c59e8b48814700342d081f71fa501c6007800d008a014403880a305da2d5a051c0a3098e30143dd8f430bc5028e028804500e200341768b4880e300344d7811f001e00344df8c050f8a1bdc3dd8f430b5a0d0c4ab80710e9e006a038c0070ca62e5a022c00d001e26fc028800d12ae23ec3dd8f4302be1a640318e9d12d5006e49e80710af2269c05187231e8601c400d89ad008a1dbc4a940a392a605344854045808a25e203ec00300fa3e32038c9ab008a00f2031c00716ed011600889ab014600444d5893d015e254c59e892503fa242a019c1ff21c5007e0068956800f0114019801f0cd619a40318177000d018e8a18032800f00cc021803300e2034c0b4806301ae001c0b380630c32185c3af4007803e31bc638826b000d035e30b892e81a7018c0388033003e186433586170c3619a462886850526089406980f280c701c4019806302d603b400f86190cd6185c33482850d0a04c418b84470041018e06f80630066007c30c86171a4a15ec02191430aaa15a46328ced01ae341206fc0710066198c30d80df02d231ec28d811e81bf00cc3348c5103261682069c0330c3605a409340719a6a01c41ff8d2e80e30dcc2028d2c808b007c33186690bb100ce019840b0066007c33186690bb20ffc2028c3706e630d2019cc3d003e186430d807108ba101c6928d4b07ce23ac1d98783096a10bc63284d31ee2325c63d8045006633b2038c4011aa501162b68044806709ac0194045808a01c460f823719a901c611c85be808b007c6148cdd046a33d2012c04515c5007e06980ef0aaa18642f9801f05ae0b7c10880250966174c07c8385072a01c468683f5019e03c489e8cb5190a338c6778cd5089e038a038c0d3070a186410880ef0bee185c30d82b3045201c42b6828d003200b41f681070a761d7c0a180df06a2003453d8a0b03fa2b2a07cc619003e084430b861b19c21d7c006859f098234d2079c75f18dd03c6335861702760c4c0ab40ef8c32185c2bd40d3803e0afc30c861704220c3c670875f028605cc01c8d4301bd02fe308859d1f5d02a6006803f01a5014600689408073) (ReplayFast.packedGroup 6 0xf1c7cc840d08261ac443f8d95021100663ae84fd007e0144005814f00662abc03a846f01ea15ac0464013806613f401f80510025003600386890ab214cc2d78f8900a213f4328833d001a160c1218b1104ae12bc243803f0032150c0958033004e2a9c0024027802e13f42c4817100fd008e00d8017000e014400584fd0d1219440428caf0efa06b40c68105005200ac1788f6900be18cc7c48559004e00c400682570daa15e402580990a9a034401980231dce3b8472482ff1d9e39cc09f841501ed017e03281ad00161944013867f00bd019600b80b280bf005c3b4830e802f014400b80068027004c002405b8422092c27f405180a2001a027c957121e086c4dc4045878e1dfa013c18d0226044402d4013829641f2003c0130c5602f400980770c5615e400586890ca232c4032850d00be001c01384b9103a058c0b088ef08be01141f6804f0e221762013c0130af218ac005865100be032c1088077090a009c06d824b0099011e4848913121e0d2c4864027802618ac00585790d12032c0eb848508da0844032851700ee13f403883ed009e009c0238e1708163052003c0130c56002c2bc86890196019428b8cb10a1601dc27e8169199e1944003807880e311b425680710692022402340798422369c0618dbf07ee12e4038807908da011a03bc06d0025017e02f90d480cb0194072801280cb0044009405b9f2a0032018c651006204ca013c0270a49011e4eb89e113b61db44ee40379936444c47f401380161a24009910b1c0e1f6a009c013015e0c3c005815700b5004e04a800b029e00cc2918013009600140a880351006020a009c6150016053c29184fd0d1200fc31980130152029404b40138c6603d4005814f0a4600dc2d281fd008e035c154801300ca03b42d782bf064d011e005814f0d1218a481187290e461b943978fa3068e212c82d40378016053c34480370212028c06e810f008e0bac18780af021a408c391872f1c020d1c01986331096004a023c00b057100de0058689006e168c52a809f006e000c344804b0c66075c005814f00ea0f3c03b8047028a3bd42a88ec080ef00dc00184fd0016012c03a83cf013e00fc0a780330a46119c07380df12d22c7c07180770c5202dc41580ad058e0b0426285b30a9d027e01b800309fa027c06281fd08ce038a062c4fd08ce24fa021c043008e016a04fc4fd08ce039a04cc0030016053c187805b008e03ec021c1fd05d6031201bc00b029e00146f4859b006e052c057804301f6080c07780f101e6193c4104037800a166c005814f1ffe00142cd800b029e147c27e8037127e03c42788500806f001404c814d006d0266002859b0016053c28f85410dbe13f407380a909e21b2a041c0830cee02a2041cb73006f19dc06b400b89fa191c04180cf0ae6002c1af80990aee00dc00282110296141c019801b025241c429087f50f0e1e3c3c886dd0dd61c0c04f83d10826070c76e843b028a098c0a4818703bd027e04f81088133002c2bb80ae80171a242e180cf0ae6002c2d385d8808713f4090400b801615dc10880cf02963b5c2e18eeb000a020c2aa84fd0ce203ac03480431c2200cc2278149092a1fd436887910df208f43e580990d9a040409e8ee28133010c7088ea3032a065c7478e73021603e404c84331dcd03ae2bb814b0106084406784fd0aee07040a4856d16f9033e283850b019e15cc2bb8de9000a020c27e81290c8e006c32682bf068e311421886ad006e052c7b783d1020d033e04184fd0aee045c233811e8107191c07582af0106169462284fd0d1219442bb816505ba007417c803f0ae6001431e80cf08b2110438f803282cb191c075808302ca0e04870850703b505962bb84fd0ca21a242d282f9007e15cc002814b20fa00ca075c5a50b8606ea041c5a50b861a242ec80830c8e0abc075872a820f3d4c08340fd800603f2057c0af01f9057e0008005800a26f20abc0050d69011e002804680ef001403b407f800a01fa011c0050045055600288b2808300140204153800a0552050c005014103f600280fc82a300143ad414f800a270a0a5c0050ebd052600290ca828b00145894143800a15120a0c005047d00d60028034827b00143394139800a10e209bc005035d00de0028036826b00141124131800a41b2097c005205d04a60028bba824f00147fd4121800a3f3a08fc005110104760028844822f0014448410f800a2cea086c005151504260028ae6820f00145c540fb800a245207cc005132503d6002892e81e7001456c40f1800a2b32077c005158503b60028b3081cf001452240e3800a2a8a06fc005169d03760028b6c81af001459240d3800a2c5a062c00514e503060028982815700144b840a9800a283a053c0051395028e0028a26813b00145324097800a278a04ac005128d024600289f6811b00144ae4075800a2682030c005015e2f3a019c005138d009e2bc84fd002215dc013893f0066024454e8b990e8a2d22019c5790aee009c27e893f13320f4c11186ff012a08447e58517047608f476282bf00d2100c04d80c6804f004425d89770af2266c2bb84fd012a00fc01381e31526027453640278b3a0b6437f840b00650096285862b0d0e194465885770a1a1e0c61783f70012009c02f82e31f12141c067801b0c9a0094030817d0b02030c25a813680c3)) (q (ReplayFast.packedGroup 6 0x6c08c811b0026080c001895f00121924312800f19660d644a58147001a253c00482031d160a443c8803f09de1c2c37e800100c6246c16280d480370014009851f07a631a2009c901000700141e98013001e008400d87890a62000c011401b801e00843ee8d590035008611187951bf5004e1e9851f000e245c1018028800b23fc0098004802b003c10d834d1ab219f43ef85e915e5004e00980071291004e00a8013001624cc6ac87df0e3237ec4a14017801a268a00ac00b001e2444007801f002a003c1298942802b003c0058958801f16c44ad800f0b622512007c5b90b7618940128017069a005402e821b001d005e01085b1002d008e1e5801a802f008c28f864900560a2c3c380270796005a015c21b003500a63f18ec6804f00341e9801c804b3d44010c5b10042004400a8555009d00860088020801f009460987211a86065c00740258d5e1f847d6401585ca0d34313400380060d341728205002a04fc6a1876f0c4e337c39087dd043e065c0708725081e02c416640018d220002011c62f00010026004894c804300245d0401f801225fa00ec00912ed006e0048904803300244be40178012286200ac0090619004e0048936802315e4000400b8aee0002004c011000100161b4800080073404000c00d012a03ec00980af000207f407a40018002004c057800b007e000c04780aa800303ec000801900ea02540018001000a004c011800907a60f5a009c0c101fa025407a8007014e002c00a4003800600142ca80328007000c0094015815601bc07d400b802e00540058095000e0234098800901ea05fc07d40178caa005419f8020802b0234003809505ca03d406080a7069a2a3407d40138066166407a400d801a1f241e3806d0012004c002400d981600342a887c8801b01b423d8015000e00042d1857300a6053c00d87c91fea000c0068017061e00747bc801f017208bc02185cd0a79007e3ea8fbf02e9007605d87d301fd003600a801b000611ec2d180530ae63fd42fe86970076007c387800d1ef2033452a825903e900360368015003600343e485a301f61a5c23d80530ae63fd42fc8123003a05a401c8a550a4a0ffc063401d8b4600ec003801d1eee1f5c02a8f56803b1a5c2b985a302ea0e6c52a8b7c803700342d1857300020054036815510820c4c00d878d0d2e0e6c52a8b7d01f500360368573029e168c0038009022a0f7c0c2858902aa0c4c001803300fa04c40c9822d001a01ac0218da8802b005400e847b004a12dc81840258f920f74036811d10b5007608181a921221dec0648763024a0f9419886070aa623643368e78802b040c00a81850f6900562b9806d002a007408a80070272053c019812f0a46009430a800900810056036801502ba0c4a00ac06d0f920f7c40e810307ca1b9c001912b156a15cc013858302b2049409d802b06d618740148e210d1608c400a80f480571a5c06c402986d6005c30e883c804f207408187c907ba0f9401786e70c0607b4013877b03aa056c1f785d716fa005a013c5fd0c0604ec03d4025806603bc04e80d301e2028410c400d812e16640068090804702d40088c490269006e0aa81d1062a1e3200cc0050406025200bc57901f500560458092801b1854020400b80c204ba004c00d001639b423d87c90c6a006400b8465023a002432a86d3007a334c28c85fa8013002c0048019000a1f241e380ab0066006c00a80f50c86025200dc00b015600cc00c80050f920f1c6058115012a0b9c17d80af01e9005e00b80088033002c00487c907be005a006c009001a005e27a8142801b002c46d800d029e001428f80f5012a03a4046400d801600240578014801703ec004815f0066002c0ff80f5026e050400485ad003a015a005c00b026e050400485210b4a015c02480ab003a03d402c80c109f216bc3a180948017002427e80a68013002c0938121007e00cc23e8c19022a002432c80490ae602ac096814f081a3aec3cf8f9920f20252005c121024e012400280ab01f602541c680328013029c003c507000e00642bc800d068e005c028800b09fa008c0048b51154a2e7c0438b0a801313f40058051002e00642bc8007004600341a3801b0c9a00245308ff1017e2b5a004c4fd0016014400c8579000e008c0048069004a0624495402580a2005c00c84fd001615e40038023165a2dcc5d24023803619342f889df148e01cc4fa40098032001c02885790016008c00482e3125626e44a18e3f1381001e0068683000d008e00c80510af2016a003c0190af201441258689003218ac02885790422002c28b8007001a0d941b3801700460fc404d8c2f08ba435403384b5001200b4068854306120b8c0f5832f027e009c0b4817d0956009401b4027854e009c2058daf1b22360c14f8db308a6153a013c4e11b61008e00c80510af208440058517002e14f4186804d0d1213fc3eb816908be176200cc00d0016005c703808080270924019400d80361934028800b09fa00340328c6d0032053c0938013000a00d402287c88033173c28580650036005c028800b09fa01b41088019004601341f88025008d008e3c183e7076a1f9427f401980ca0144125400d8c66008c02880071f1239e434485590b5e006c326800b09fa0034171801900da012c0a78033024e00146f4803520fa07ec3628c5502a6) (ReplayFast.packedGroup 2 0xc00580070002001400489c504a62562004c0011221000e000800b003d0006001800100220062001c011000a00042aa804f12ae0b940018007137d000e00790f6800300340008909001a000400e8003002a2542001c001000e005a000c007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27646 : (runProg 6 (evenMask 217) (s27646,get4 s27646 0) p27646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  intro h14 h28 h30 h36 h40 h64 h78 h84 h90 h91 h104 h107 h108 h110 h111 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27646 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4051 u14 14) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,(R (R Z5096 u84 84) u91 91),Z878,Z878⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5871 u117 117),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u121 Z2959 121),Z6900,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4548,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6172,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u111 Z3256 111),(R (R Z7253 u28 28) u108 108),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1362 u28 28),(R Z5396 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u111 Z2435 111),Z6424,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4987 u14 14) u78 78) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1634,Z5576,Z1634,Z1634⟩,⟨Z2726,Z6749,Z2726,Z2726⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4080 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R Z5140 u84 84),Z938,Z938⟩,⟨Z1898,Z5976,Z1898,Z1898⟩,⟨(R u57 Z3020 57),(R Z6992 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,(R (R Z4737 u14 14) u78 78),Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5294 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,Z6244,Z2162,Z2162⟩,⟨Z3322,Z7400,Z3322,Z3322⟩⟩,⟨⟨Z470,(R (R Z4926 u14 14) u78 78),Z470,Z470⟩,⟨(R Z1470 u30 30),(R Z5425 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2512 57),Z6508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z7708 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5019 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1655,(R Z5639 u117 117),Z1655,Z1655⟩,⟨(R Z2795 u56 56),(R Z6789 u108 108),(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4108 u14 14) u78 78) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5172 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6028,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u116 Z3106 116),(R Z7078 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4766 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1183,Z1183⟩,⟨(R u36 Z2256 36),Z6308,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3375,Z7489,Z3375,Z3375⟩⟩,⟨⟨Z547,(R (R (R Z4946 u14 14) u78 78) u90 90),Z547,Z547⟩,⟨(R u126 Z1535 126),(R Z5468 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2582 u52 52),(R Z6588 u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3595⟩,⟨⟨Z791,(R (R (R Z5047 u14 14) u78 78) u117 117),Z791,Z791⟩,⟨(R u65 Z1703 65),(R Z5734 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2850 u56 56),Z6821,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5203 u90 90),Z1077,Z1077⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6076,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3199 126),(R Z7154 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4828,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5366 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 Z2332 111),(R Z6362 u28 28),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3428,(R Z7522 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z578,(R (R Z4966 u14 14) u78 78),Z578,Z578⟩,⟨Z1588,Z5513,Z1588,Z1588⟩,⟨(R u116 Z2640 116),Z6717,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3668⟩,⟨⟨(R u1 Z828 1),(R (R Z5069 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,(R Z5779 u117 117),Z1756,Z1756⟩,⟨(R u57 Z2941 57),Z6856,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z5107 u84 84),Z887,Z887⟩,⟨(R u36 Z1833 36),Z5918,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2963 121),Z6918,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,(R Z5264 u117 117),Z1123,Z1123⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7294,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R Z5402 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u111 (R u107 Z2440 107) 111),Z6448,(R u111 (R u107 Z2440 107) 111),(R u111 (R u107 Z2440 107) 111)⟩,⟨Z3521,Z7605,Z3521,Z3521⟩⟩,⟨⟨Z644,(R (R Z5004 u14 14) u78 78),Z644,Z644⟩,⟨Z1639,Z5586,Z1639,Z1639⟩,⟨Z2738,(R Z6754 u28 28),Z2738,Z2738⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4091 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5149 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1921 u117 117),Z5986,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3033 57),(R Z7018 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4743 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u110 110),Z6260,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3326,(R Z7413 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4931 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1478,(R Z5435 u91 91),Z1478,Z1478⟩,⟨Z2530,Z6532,Z2530,Z2530⟩,⟨Z3568,(R Z7741 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5031 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5652,Z1659,Z1659⟩,⟨(R u126 Z2815 126),(R Z6796 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4120 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5181 u84 84),Z1046,Z1046⟩,⟨Z1977,Z6040,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4778,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,(R Z5333 u90 90),Z1203,Z1203⟩,⟨(R u36 Z2260 36),Z6322,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3384,Z7495,Z3384,Z3384⟩⟩,⟨⟨Z553,(R (R (R Z4951 u14 14) u78 78) u90 90),Z553,Z553⟩,⟨Z1554,(R Z5488 u91 91),Z1554,Z1554⟩,⟨(R Z2586 u52 52),Z6606,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3611⟩,⟨⟨Z803,(R (R (R Z5053 u14 14) u78 78) u117 117),Z803,Z803⟩,⟨(R u36 Z1713 36),Z5741,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u120 Z2859 120),(R Z6829 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R Z4313 u91 91),Z141,Z141⟩,⟨Z1083,(R Z5208 u91 91),Z1083,Z1083⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6098,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u126 Z3204 126),(R Z7192 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4862,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5372 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2351 62),Z6374,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,(R (R Z7527 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z586,(R (R Z4972 u14 14) u78 78),Z586,Z586⟩,⟨(R Z1600 u91 91),Z5536,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u116 Z2646 116),Z6724,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3703⟩,⟨⟨(R u65 Z847 65),(R (R Z5074 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u100 100),Z5788,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2946 57),Z6868,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4063 u14 14) u78 78) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5114 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1877,Z5958,Z1877,Z1877⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z266,Z4668,Z266,Z266⟩,⟨Z1127,Z5271,Z1127,Z1127⟩,⟨Z2141,Z6200,Z2141,Z2141⟩,⟨(R u126 Z3302 126),Z7320,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5408 u90 90) u117 117),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2454,Z6462,Z2454,Z2454⟩,⟨Z3528,(R Z7633 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z651,(R (R (R Z5008 u14 14) u78 78) u117 117),Z651,Z651⟩,⟨Z1644,Z5612,Z1644,Z1644⟩,⟨Z2745,Z6765,Z2745,Z2745⟩,Z3783⟩⟩,⟨⟨⟨Z35,(R (R Z4096 u14 14) u78 78),Z35,Z35⟩,⟨(R Z969 u91 91),(R (R Z5153 u84 84) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 Z1925 40),Z5994,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z3055 121),Z7042,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5308 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),(R Z6280 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3341,(R Z7440 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z514,(R (R Z4936 u14 14) u78 78),Z514,Z514⟩,⟨Z1485,(R Z5441 u91 91),Z1485,Z1485⟩,⟨(R u121 Z2547 121),(R Z6544 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7769,Z3574,Z3574⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5037 u14 14) u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u1 Z1678 1),(R Z5713 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2836,(R Z6802 u108 108),Z2836,Z2836⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4150 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R (R Z5193 u90 90) u91 91),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z6050,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7100,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z334,(R Z4799 u91 91),Z334,Z334⟩,⟨(R Z1207 u56 56),(R Z5344 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2300,(R Z6336 u108 108),Z2300,Z2300⟩,⟨Z3390,Z7503,Z3390,Z3390⟩⟩,⟨⟨Z561,(R (R (R Z4956 u14 14) u78 78) u91 91),Z561,Z561⟩,⟨Z1566,(R Z5494 u91 91),Z1566,Z1566⟩,⟨(R u116 Z2602 116),Z6632,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3616⟩,⟨⟨(R Z807 u78 78),(R Z5059 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u36 Z1724 36),Z5767,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4346 u91 91),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1098 u30 30),(R Z5216 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2091 57),Z6126,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3211,Z7204,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z368 71),Z4867,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z5377 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2362 62),Z6400,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,(R Z7542 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4977 u14 14) u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1604 u91 91),Z5545,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2665,Z6734,Z2665,Z2665⟩,Z3715⟩,⟨⟨(R u65 Z854 65),(R (R Z5080 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5834 u117 117),Z1765,Z1765⟩,⟨(R u121 Z2950 121),Z6885,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4069 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R (R Z5123 u84 84) u117 117),Z919,Z919⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z272 u14 14),(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1135 7),Z5276,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2154,(R Z6220 u108 108),Z2154,Z2154⟩,⟨(R u126 Z3306 126),(R Z7366 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z456,(R (R (R Z4921 u14 14) u78 78) u90 90),Z456,Z456⟩,⟨Z1447,(R Z5418 u91 91),Z1447,Z1447⟩,⟨(R u111 Z2490 111),(R Z6480 u108 108),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3545,(R Z7669 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5014 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1651,Z5632,Z1651,Z1651⟩,⟨(R u62 Z2781 62),Z6780,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4101 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5167 u84 84),Z982,Z982⟩,⟨(R u40 Z1940 40),Z6004,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7064 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4752 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5319 u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6298,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3355,(R (R Z7449 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1497,(R (R Z5460 u91 91) u117 117),Z1497,Z1497⟩,⟨Z2567,(R Z6568 u28 28),Z2567,Z2567⟩,⟨Z3589,(R Z7799 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z777,(R (R Z5042 u14 14) u78 78),Z777,Z777⟩,⟨(R u65 Z1695 65),(R Z5728 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2842,Z6811,Z2842,Z2842⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5198 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6062 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u62 Z3191 62),(R (R Z7133 u28 28) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4812 u91 91),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1222,(R Z5350 u90 90),Z1222,Z1222⟩,⟨(R Z2316 u47 47),Z6354,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3422,Z7513,Z3422,Z3422⟩⟩,⟨⟨Z573,(R (R (R Z4961 u14 14) u78 78) u91 91),Z573,Z573⟩,⟨Z1577,(R Z5502 u91 91),Z1577,Z1577⟩,⟨(R Z2634 u52 52),(R Z6660 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R Z5065 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6847 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,Z3880⟩⟩,⟨⟨⟨Z194,Z4384,Z194,Z194⟩,⟨Z1108,Z5227,Z1108,Z1108⟩,⟨(R Z2105 u43 43),Z6140,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7227,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4899 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u111 Z2431 111),(R Z6412 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨Z615,(R (R Z4983 u14 14) u78 78),Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5562 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6739,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3738⟩,⟨⟨Z866,(R (R Z5087 u84 84) u90 90),Z866,Z866⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5849 u117 117),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u121 Z2954 121),Z6892,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4052 u14 14) u78 78) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R (R Z5097 u84 84) u91 91),Z879,Z879⟩,⟨(R u36 Z1827 36),Z5898,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2960 121),Z6903,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4562,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z5258,Z1116,Z1116⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6176,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u111 Z3257 111),(R Z7261 u108 108),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5397 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2437 111),Z6428,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3515,(R Z7590 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z625,(R (R Z4989 u14 14) u78 78),Z625,Z625⟩,⟨Z1635,(R Z5577 u117 117),Z1635,Z1635⟩,⟨Z2729,Z6750,Z2729,Z2729⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4082 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z5142 u84 84),Z940,Z940⟩,⟨Z1899,Z5978,Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R Z7005 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4738 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z6248,Z2171,Z2171⟩,⟨Z3323,(R Z7401 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z481,(R (R Z4927 u14 14) u78 78),Z481,Z481⟩,⟨(R Z1471 u30 30),(R (R Z5427 u91 91) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z7714 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5020 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,Z5642,Z1656,Z1656⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6793,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4115 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5174 u84 84) u117 117),Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u110 110),Z6030,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u116 Z3115 116),Z7082,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4767 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,(R (R Z5325 u90 90) u91 91),Z1187,Z1187⟩,⟨(R u36 Z2257 36),(R Z6310 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z548,(R (R (R Z4947 u14 14) u78 78) u90 90),Z548,Z548⟩,⟨(R u126 Z1541 126),(R (R Z5469 u91 91) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2583 u52 52),Z6600,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3596⟩,⟨⟨Z794,(R (R Z5049 u14 14) u78 78),Z794,Z794⟩,⟨(R u65 Z1704 65),Z5736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2856 120),Z6822,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R Z5204 u90 90) u117 117),Z1079,Z1079⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6080,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u126 Z3200 126),Z7175,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4837,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1235,(R Z5367 u90 90),Z1235,Z1235⟩,⟨(R u111 Z2334 111),Z6366,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3439,(R Z7523 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z580,(R (R Z4968 u14 14) u78 78),Z580,Z580⟩,⟨Z1589,Z5515,Z1589,Z1589⟩,⟨(R u116 Z2642 116),Z6719,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3670⟩,⟨⟨(R u65 Z840 65),(R Z5071 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5782,Z1757,Z1757⟩,⟨(R u57 Z2942 57),(R Z6859 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z3898 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5109 u84 84),Z897,Z897⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5922,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u121 Z2964 121),Z6920,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z247,Z4582,Z247,Z247⟩,⟨Z1124,Z5266,Z1124,Z1124⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3293 126),Z7308,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1439,(R Z5403 u90 90),Z1439,Z1439⟩,⟨(R u111 (R u107 Z2444 107) 111),Z6452,(R u111 (R u107 Z2444 107) 111),(R u111 (R u107 Z2444 107) 111)⟩,⟨Z3522,(R Z7608 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5005 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1640,Z5606,Z1640,Z1640⟩,⟨Z2740,Z6755,Z2740,Z2740⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4092 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z5150 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u117 117),Z5988,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3045 121),Z7038,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4744 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1158 71),Z5302,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6264,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3333,Z7416,Z3333,Z3333⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4932 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1479,(R Z5437 u91 91),Z1479,Z1479⟩,⟨(R u121 Z2535 121),(R Z6536 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,(R (R Z7750 u28 28) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5034 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5710,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2816 126),Z6798,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4128 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5182 u84 84),Z1047,Z1047⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6042,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7091 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4784 u90 90) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1204 u56 56),(R Z5334 u90 90),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2261,Z6324,Z2261,Z2261⟩,⟨Z3385,(R Z7497 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z555,(R (R (R Z4952 u14 14) u78 78) u91 91),Z555,Z555⟩,⟨Z1557,(R Z5489 u91 91),Z1557,Z1557⟩,⟨(R u116 Z2589 116),(R Z6614 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3613⟩,⟨⟨Z804,(R (R Z5056 u14 14) u78 78),Z804,Z804⟩,⟨(R u36 Z1714 36),Z5742,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u120 Z2860 120),Z6831,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4316 u91 91),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1088,(R Z5211 u91 91),Z1088,Z1088⟩,⟨(R (R u40 Z2054 40) u56 56),Z6100,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u126 Z3206 126),Z7195,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4863,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5374 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2354 62),Z6376,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R Z7530 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z589,(R (R Z4973 u14 14) u78 78),Z589,Z589⟩,⟨(R Z1601 u91 91),(R Z5538 u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u116 Z2647 116),(R Z6727 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3708⟩,⟨⟨(R u65 Z849 65),(R (R Z5075 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u100 100),Z5821,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2947 57),(R Z6870 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4064 u14 14) u78 78) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5117 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,Z5960,Z1879,Z1879⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6950,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z268 u14 14),Z4670,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1128,Z5272,Z1128,Z1128⟩,⟨Z2143,Z6208,Z2143,Z2143⟩,⟨(R u126 Z3303 126),Z7332,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5413 u90 90) u117 117),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2467,Z6464,Z2467,Z2467⟩,⟨Z3530,(R Z7639 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z705,(R (R Z5010 u14 14) u78 78),Z705,Z705⟩,⟨Z1646,Z5615,Z1646,Z1646⟩,⟨Z2772,Z6772,Z2772,Z2772⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4097 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5155 u84 84),Z971,Z971⟩,⟨(R u40 Z1928 40),Z5996,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4749 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5309 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 (R u107 Z2232 107) 111),Z6292,(R u111 (R u107 Z2232 107) 111),(R u111 (R u107 Z2232 107) 111)⟩,⟨Z3351,(R Z7444 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1487,(R Z5454 u91 91),Z1487,Z1487⟩,⟨(R u121 Z2548 121),(R Z6548 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7772 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2837,Z6805,Z2837,Z2837⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4151 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z5194 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7103 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4800 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5345 u90 90),Z1210,Z1210⟩,⟨Z2302,Z6348,Z2302,Z2302⟩,⟨Z3413,Z7506,Z3413,Z3413⟩⟩,⟨⟨Z564,(R (R (R Z4958 u14 14) u78 78) u91 91),Z564,Z564⟩,⟨Z1571,(R (R Z5495 u91 91) u117 117),Z1571,Z1571⟩,⟨Z2611,(R Z6638 u108 108),Z2611,Z2611⟩,Z3619⟩,⟨⟨(R Z808 u78 78),(R Z5060 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u36 Z1726 36),Z5768,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4347 u91 91),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1102 u30 30),(R Z5220 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2093 57),(R Z6130 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3229,(R Z7205 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z386 u104 104),Z4881,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5378 u90 90) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 Z2365 62),Z6404,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3489,(R Z7548 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4978 u14 14) u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1605 u91 91),Z5549,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6735,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3733⟩,⟨⟨(R u65 Z856 65),(R (R Z5081 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),Z5838,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2951 121),Z6886,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4071 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z5125 u84 84),Z926,Z926⟩,⟨Z1894,Z5970,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4734 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u7 Z1137 7),Z5287,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,Z6232,Z2157,Z2157⟩,⟨Z3318,(R Z7379 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z460,(R (R (R Z4922 u14 14) u78 78) u91 91),Z460,Z460⟩,⟨Z1459,(R Z5420 u91 91),Z1459,Z1459⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),Z6492,(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3546,(R Z7688 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5015 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,Z5633,Z1652,Z1652⟩,⟨(R u62 Z2789 62),Z6782,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4103 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5168 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1949,Z6008,Z1949,Z1949⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7068,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4753 u84 84) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5320 u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2253 36),Z6300,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3357,Z7461,Z3357,Z3357⟩⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1498,(R Z5462 u91 91),Z1498,Z1498⟩,⟨Z2570,Z6572,Z2570,Z2570⟩,Z3591⟩,⟨⟨Z778,(R (R (R Z5043 u14 14) u78 78) u117 117),Z778,Z778⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2843,Z6812,Z2843,Z2843⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5200 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),Z6068,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7141 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4813,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1223 120),(R Z5351 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2318 u47 47),Z6356,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3424,Z7515,Z3424,Z3424⟩⟩,⟨⟨Z574,(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),Z574,Z574⟩,⟨Z1579,(R (R Z5504 u91 91) u117 117),Z1579,Z1579⟩,⟨(R Z2635 u52 52),Z6672,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3649⟩,⟨⟨(R u1 Z817 1),(R Z5066 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5773,Z1744,Z1744⟩,⟨(R u57 Z2938 57),Z6848,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4392,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,Z5229,Z1110,Z1110⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6154 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7240,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4900 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1312 u28 28),(R Z5391 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u111 (R u107 Z2432 107) 111),Z6416,(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩,⟨Z3503,Z7582,Z3503,Z3503⟩⟩,⟨⟨Z618,(R (R Z4984 u14 14) u78 78),Z618,Z618⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5565,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6740,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3739⟩,⟨⟨Z873,(R (R Z5092 u84 84) u91 91),Z873,Z873⟩,⟨(R u36 Z1820 36),Z5852,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4055 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R Z5100 u84 84) u91 91),Z882,Z882⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5906,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u121 Z2961 121),Z6905,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4564,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5261,Z1118,Z1118⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6178,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3259,(R Z7274 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5398 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 (R u107 Z2438 107) 111),(R Z6434 u108 108),(R u111 (R u107 Z2438 107) 111),(R u111 (R u107 Z2438 107) 111)⟩,⟨Z3517,(R (R Z7593 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z637,(R (R Z4990 u14 14) u78 78),Z637,Z637⟩,⟨Z1637,Z5580,Z1637,Z1637⟩,⟨Z2731,Z6751,Z2731,Z2731⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4083 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R (R Z5144 u84 84) u117 117),Z941,Z941⟩,⟨Z1902,Z5980,Z1902,Z1902⟩,⟨(R u57 Z3029 57),Z7009,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4740 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1146 7),Z5298,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6252,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3324,Z7404,Z3324,Z3324⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4929 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5429 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2521 57),(R Z6518 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,(R Z7729 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5029 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1657,(R Z5643 u117 117),Z1657,Z1657⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6794,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4116 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5176 u84 84),Z1032,Z1032⟩,⟨(R Z1975 u110 110),Z6032,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3120 u108 108),Z7083,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4768 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,(R (R Z5326 u90 90) u91 91),Z1193,Z1193⟩,⟨Z2258,Z6316,Z2258,Z2258⟩,⟨Z3378,Z7493,Z3378,Z3378⟩⟩,⟨⟨Z550,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z550,Z550⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5471 u91 91),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2584 u52 52),Z6602,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3609⟩,⟨⟨Z801,(R (R Z5050 u14 14) u78 78),Z801,Z801⟩,⟨Z1706,Z5738,Z1706,Z1706⟩,⟨(R u120 Z2857 120),(R Z6825 u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1080,(R Z5206 u90 90),Z1080,Z1080⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6086 u108 108),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u126 Z3201 126),Z7176,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4857,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1239 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2336 111),Z6368,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3443,(R Z7524 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z583,(R (R Z4969 u14 14) u78 78),Z583,Z583⟩,⟨Z1594,(R Z5517 u117 117),Z1594,Z1594⟩,⟨(R u116 Z2644 116),Z6720,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3677⟩,⟨⟨(R u65 Z843 65),(R Z5072 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5784 u117 117),Z1758,Z1758⟩,⟨(R u57 Z2944 57),Z6863,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5111 u84 84) u117 117),Z909,Z909⟩,⟨Z1871,Z5950,Z1871,Z1871⟩,⟨Z2965,Z6939,Z2965,Z2965⟩⟩,⟨⟨Z259,(R Z4636 u117 117),Z259,Z259⟩,⟨Z1125,Z5267,Z1125,Z1125⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨(R u126 Z3294 126),Z7309,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5406 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u111 (R u107 Z2446 107) 111),(R Z6456 u28 28),(R u111 (R u107 Z2446 107) 111),(R u111 (R u107 Z2446 107) 111)⟩,⟨Z3524,(R Z7614 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5006 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1642,Z5610,Z1642,Z1642⟩,⟨Z2741,Z6757,Z2741,Z2741⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4093 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5151 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1923 u117 117),(R Z5990 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3046 121),Z7039,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4745 u14 14) u78 78),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1161 71),(R Z5303 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 (R u107 Z2226 107) 111),Z6268,(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨Z3337,Z7436,Z3337,Z3337⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4933 u14 14) u78 78) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1481,(R Z5438 u91 91),Z1481,Z1481⟩,⟨(R u121 Z2541 121),(R Z6538 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R (R Z7755 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5035 u14 14) u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u1 Z1668 1),Z5711,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2818 126),Z6799,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4130 u84 84) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z5188 u84 84) u117 117),Z1049,Z1049⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6046,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7096,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4785 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u56 56),(R Z5338 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u36 Z2262 36),Z6328,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3386,Z7501,Z3386,Z3386⟩⟩,⟨⟨Z557,(R (R (R Z4953 u14 14) u78 78) u91 91),Z557,Z557⟩,⟨Z1560,(R (R Z5490 u91 91) u117 117),Z1560,Z1560⟩,⟨(R u116 Z2590 116),Z6626,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3614⟩,⟨⟨(R Z805 u78 78),(R (R Z5057 u84 84) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1720,(R Z5743 u117 117),Z1720,Z1720⟩,⟨(R Z2877 u117 117),Z6832,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3873⟩⟩,⟨⟨⟨Z162,(R Z4328 u91 91),Z162,Z162⟩,⟨Z1095,(R Z5212 u91 91),Z1095,Z1095⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u126 Z3208 126),(R Z7198 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4864 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),(R Z5375 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2356 62),(R Z6386 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,Z7533,Z3470,Z3470⟩⟩,⟨⟨Z593,(R (R Z4974 u14 14) u78 78),Z593,Z593⟩,⟨(R Z1602 u91 91),Z5540,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u116 Z2649 116),Z6731,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3712⟩,⟨⟨(R u65 Z851 65),(R (R Z5077 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u100 100),Z5827,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2948 57),(R Z6880 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4067 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5121 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1885,Z5962,Z1885,Z1885⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6953,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z269 u14 14),Z4674,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1129,(R Z5273 u117 117),Z1129,Z1129⟩,⟨Z2149,Z6212,Z2149,Z2149⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7334,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z440,(R (R (R Z4919 u14 14) u78 78) u84 84),Z440,Z440⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5414 u90 90) u117 117),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u40 Z2472 40),Z6468,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3531,Z7660,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5011 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z5627,Z1649,Z1649⟩,⟨(R u62 Z2777 62),(R Z6775 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4099 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5156 u84 84),Z973,Z973⟩,⟨Z1930,Z5998,Z1930,Z1930⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7044,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4750 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5312,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R u107 Z2233 107) 111),Z6294,(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,⟨Z3352,(R Z7446 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1495,(R Z5457 u91 91),Z1495,Z1495⟩,⟨(R Z2556 u117 117),(R (R Z6554 u28 28) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3577,(R Z7778 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z758,(R (R Z5040 u14 14) u78 78),Z758,Z758⟩,⟨(R u65 Z1692 65),Z5716,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2839,(R Z6808 u28 28),Z2839,Z2839⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4152 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R Z5195 u90 90),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z6056,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7107,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4807 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),(R Z5346 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2304,Z6350,Z2304,Z2304⟩,⟨Z3415,(R Z7508 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4959 u14 14) u78 78) u91 91),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1572,(R Z5497 u91 91),Z1572,Z1572⟩,⟨Z2613,(R Z6640 u108 108),Z2613,Z2613⟩,Z3620⟩,⟨⟨(R Z810 u78 78),(R Z5062 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u36 Z1728 36),Z5769,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6841 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4350 u91 91),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1103,Z5222,Z1103,Z1103⟩,⟨(R u57 Z2100 57),Z6136,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7217 u28 28),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z387,Z4884,Z387,Z387⟩,⟨Z1296,(R Z5380 u90 90),Z1296,Z1296⟩,⟨(R u111 (R u107 Z2428 107) 111),Z6406,(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩,⟨Z3491,Z7570,Z3491,Z3491⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4980 u14 14) u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1606,Z5560,Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z6737,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3735⟩,⟨⟨Z859,(R (R Z5083 u84 84) u90 90),Z859,Z859⟩,⟨(R u107 Z1808 107),Z5845,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2952 121),Z6888,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4072 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R Z5126 u84 84),Z932,Z932⟩,⟨Z1895,Z5972,Z1895,Z1895⟩,⟨Z3018,(R Z6978 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z286,(R (R (R Z4735 u14 14) u78 78) u90 90),Z286,Z286⟩,⟨(R u7 Z1139 7),Z5292,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,Z6236,Z2159,Z2159⟩,⟨Z3319,Z7398,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4923 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1461,(R Z5423 u91 91),Z1461,Z1461⟩,⟨Z2507,(R Z6496 u28 28),Z2507,Z2507⟩,⟨Z3547,(R Z7701 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5016 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1653,Z5636,Z1653,Z1653⟩,⟨(R u62 Z2790 62),(R Z6783 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4104 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5170 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1957,(R Z6014 u108 108),Z1957,Z1957⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7072 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4754 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5321 u90 90) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z6304,Z2254,Z2254⟩,⟨Z3372,(R Z7470 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1499,(R Z5466 u91 91),Z1499,Z1499⟩,⟨Z2579,Z6576,Z2579,Z2579⟩,Z3593⟩,⟨⟨(R Z779 u14 14),(R (R Z5045 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),Z5732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2848 u56 56),(R Z6814 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4213,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5201 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6070,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 Z3195 126),Z7145,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4815,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),(R Z5363 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2319 u47 47),Z6358,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3425,Z7516,Z3425,Z3425⟩⟩,⟨⟨Z575,(R (R (R Z4964 u14 14) u78 78) u91 91),Z575,Z575⟩,⟨Z1582,(R (R Z5505 u91 91) u117 117),Z1582,Z1582⟩,⟨(R Z2637 u52 52),(R Z6700 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3663⟩,⟨⟨(R u1 Z821 1),(R Z5067 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨(R u57 Z2939 57),Z6849,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4405 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z5231 u117 117),Z1112,Z1112⟩,⟨(R u121 Z2115 121),(R Z6156 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3237 u47 47),(R Z7244 u108 108),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u111 (R u107 Z2433 107) 111),Z6418,(R u111 (R u107 Z2433 107) 111),(R u111 (R u107 Z2433 107) 111)⟩,⟨Z3505,(R Z7584 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4985 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5570,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2720,Z6741,Z2720,Z2720⟩,Z3756⟩,⟨⟨Z875,(R (R Z5094 u84 84) u91 91),Z875,Z875⟩,⟨(R u36 Z1822 36),(R Z5858 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2957 121),Z6894,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4056 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R Z5105 u84 84),Z884,Z884⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5910,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u121 Z2962 121),Z6906,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4568,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,Z5262,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6180,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3291 126),(R Z7289 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5401 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 (R u107 Z2439 107) 111),(R Z6436 u108 108),(R u111 (R u107 Z2439 107) 111),(R u111 (R u107 Z2439 107) 111)⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z641,(R (R Z5002 u14 14) u78 78),Z641,Z641⟩,⟨Z1638,(R Z5583 u117 117),Z1638,Z1638⟩,⟨Z2735,Z6753,Z2735,Z2735⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4084 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5146 u84 84),Z943,Z943⟩,⟨(R Z1920 u117 117),Z5984,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3031 57),(R Z7012 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z296,(R (R Z4741 u14 14) u78 78),Z296,Z296⟩,⟨(R u7 Z1148 7),(R Z5299 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6256 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3325,Z7412,Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4930 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1476,(R Z5430 u91 91),Z1476,Z1476⟩,⟨(R u57 Z2522 57),(R Z6520 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3566,(R (R Z7737 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5030 u14 14) u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1658,(R Z5649 u117 117),Z1658,Z1658⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6795,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4119 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨(R (R Z1976 u104 104) u110 110),Z6036,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3124,Z7084,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z329 71),Z4770,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1194,(R Z5330 u90 90),Z1194,Z1194⟩,⟨(R u36 Z2259 36),Z6318,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3382,Z7494,Z3382,Z3382⟩⟩,⟨⟨Z551,(R (R (R Z4950 u14 14) u78 78) u90 90),Z551,Z551⟩,⟨Z1553,(R Z5481 u91 91),Z1553,Z1553⟩,⟨Z2585,Z6604,Z2585,Z2585⟩,Z3610⟩,⟨⟨Z802,(R (R (R Z5052 u14 14) u78 78) u117 117),Z802,Z802⟩,⟨Z1712,(R Z5739 u117 117),Z1712,Z1712⟩,⟨(R u120 Z2858 120),Z6828,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5207 u90 90),Z1082,Z1082⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z6088 u108 108),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u126 Z3203 126),Z7189,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5371 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2346 u110 110),Z6370,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3445,(R Z7525 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z584,(R (R Z4971 u14 14) u78 78),Z584,Z584⟩,⟨Z1595,Z5519,Z1595,Z1595⟩,⟨(R u116 Z2645 116),Z6723,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u100 100),(R Z5785 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2945 57),(R Z6865 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4061 u14 14) u78 78) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5113 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1874,Z5956,Z1874,Z1874⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6947,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z263,Z4666,Z263,Z263⟩,⟨Z1126,Z5270,Z1126,Z1126⟩,⟨Z2140,(R Z6196 u28 28),Z2140,Z2140⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7310 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5407 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u111 Z2451 111),Z6460,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3525,(R Z7629 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5007 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨Z2744,(R Z6760 u108 108),Z2744,Z2744⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4095 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5152 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1924,(R Z5992 u28 28),Z1924,Z1924⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7040,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4746 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5305,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 (R u107 Z2228 107) 111),Z6272,(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,⟨Z3339,Z7437,Z3339,Z3339⟩⟩,⟨⟨Z493,(R (R Z4935 u14 14) u78 78),Z493,Z493⟩,⟨Z1484,(R (R Z5439 u91 91) u117 117),Z1484,Z1484⟩,⟨(R u121 Z2542 121),(R Z6542 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R (R Z7765 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5036 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z5712,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,Z6800,Z2825,Z2825⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4149 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R Z5192 u84 84),Z1050,Z1050⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6048,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7099,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4793 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),(R Z5339 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,(R Z6334 u108 108),Z2295,Z2295⟩,⟨Z3388,(R Z7502 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z559,(R (R (R Z4955 u14 14) u78 78) u91 91),Z559,Z559⟩,⟨Z1564,(R Z5492 u91 91),Z1564,Z1564⟩,⟨(R u116 Z2598 116),Z6628,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3615⟩,⟨⟨(R Z806 u78 78),(R (R Z5058 u84 84) u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u36 Z1723 36),(R Z5748 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6835 u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4342 u91 91),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1097 u30 30),(R Z5214 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7203,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5376 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2360 62),Z6398,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,Z7539,Z3471,Z3471⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4975 u14 14) u78 78) u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1603,Z5544,Z1603,Z1603⟩,⟨Z2658,Z6733,Z2658,Z2658⟩,Z3713⟩,⟨⟨(R u65 Z853 65),(R (R Z5078 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u100 100),(R Z5828 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2949 121),Z6884,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5122 u84 84),Z917,Z917⟩,⟨Z1888,Z5964,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6955 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z270,Z4702,Z270,Z270⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z6218 u108 108),Z2151,Z2151⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7337,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z450,(R (R (R Z4920 u14 14) u78 78) u84 84),Z450,Z450⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5417 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6472,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3534,(R Z7663 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5013 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,Z5631,Z1650,Z1650⟩,⟨(R u62 Z2780 62),Z6779,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4100 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R Z5166 u84 84),Z976,Z976⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨Z3071,(R Z7049 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R Z4751 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5317 u90 90) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 (R u107 Z2234 107) 111),Z6296,(R u111 (R u107 Z2234 107) 111),(R u111 (R u107 Z2234 107) 111)⟩,⟨Z3353,(R Z7447 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1496,(R Z5458 u91 91),Z1496,Z1496⟩,⟨Z2560,(R (R Z6556 u28 28) u108 108),Z2560,Z2560⟩,⟨Z3579,(R Z7793 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z768,(R (R Z5041 u14 14) u78 78),Z768,Z768⟩,⟨(R u65 Z1694 65),Z5727,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2840,Z6810,Z2840,Z2840⟩,Z3840⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),Z88,Z88⟩,⟨(R Z1072 u117 117),(R Z5197 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),Z6060,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3181 62),(R Z7124 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4809 u91 91) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R Z5347 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2313,Z6352,Z2313,Z2313⟩,⟨Z3417,(R Z7512 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4960 u14 14) u78 78) u91 91),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1574,(R Z5498 u91 91),Z1574,Z1574⟩,⟨Z2632,Z6652,Z2632,Z2632⟩,Z3644⟩,⟨⟨Z811,(R Z5063 u84 84),Z811,Z811⟩,⟨Z1729,(R Z5770 u117 117),Z1729,Z1729⟩,⟨(R u120 (R u116 Z2922 116) 120),(R (R Z6844 u28 28) u108 108),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4355 u91 91) u117 117),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1105,Z5224,Z1105,Z1105⟩,⟨(R u57 Z2102 57),Z6139,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3233 u64 64),(R Z7223 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4887,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5381 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u111 Z2430 111),Z6408,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3498,(R Z7578 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4981 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1614,Z5561,Z1614,Z1614⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3737⟩,⟨⟨Z864,(R (R Z5086 u84 84) u90 90),Z864,Z864⟩,⟨(R Z1814 u100 100),(R Z5848 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2953 121),(R Z6891 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4079 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z5138 u84 84),Z935,Z935⟩,⟨Z1897,Z5974,Z1897,Z1897⟩,⟨(R u57 Z3019 57),(R Z6988 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z289,(R (R (R Z4736 u14 14) u78 78) u91 91),Z289,Z289⟩,⟨(R u7 Z1141 7),Z5293,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z6240,Z2161,Z2161⟩,⟨Z3321,Z7399,Z3321,Z3321⟩⟩,⟨⟨(R Z463 u14 14),(R (R Z4924 u14 14) u78 78),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨(R Z1469 u30 30),(R Z5424 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2509 57),Z6500,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z7705,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1654,Z5638,Z1654,Z1654⟩,⟨(R u62 Z2792 62),Z6786,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4107 u14 14) u78 78) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5171 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6016 u108 108),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7075,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4762 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5322 u90 90) u91 91),Z1182,Z1182⟩,⟨Z2255,Z6306,Z2255,Z2255⟩,⟨Z3373,(R Z7485 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z546,(R (R (R Z4945 u14 14) u78 78) u90 90),Z546,Z546⟩,⟨(R u126 Z1530 126),(R Z5467 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2581 u52 52),Z6580,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3594⟩,⟨⟨(R Z780 u14 14),(R (R Z5046 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1701 65),Z5733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2849 u56 56),Z6818,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4254 u90 90) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5202 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6074,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3197 126),(R Z7148 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4825,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u120 Z1228 120),(R Z5365 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2320,Z6360,Z2320,Z2320⟩,⟨Z3427,(R Z7518 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z577,(R (R (R Z4965 u14 14) u78 78) u91 91),Z577,Z577⟩,⟨Z1583,(R Z5508 u91 91),Z1583,Z1583⟩,⟨(R Z2638 u52 52),Z6713,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3665⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5778,Z1755,Z1755⟩,⟨(R u57 Z2940 57),(R Z6852 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,Z5233,Z1113,Z1113⟩,⟨(R u121 Z2117 121),Z6168,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u111 Z3254 111),(R Z7248 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,(R Z5395 u90 90),Z1358,Z1358⟩,⟨(R u111 (R u107 Z2434 107) 111),Z6420,(R u111 (R u107 Z2434 107) 111),(R u111 (R u107 Z2434 107) 111)⟩,⟨Z3509,(R Z7588 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4986 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1633,(R Z5573 u117 117),Z1633,Z1633⟩,⟨Z2722,(R Z6744 u108 108),Z2722,Z2722⟩,Z3759⟩,⟨⟨Z877,(R (R Z5095 u84 84) u91 91),Z877,Z877⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5859 u117 117),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u121 Z2958 121),(R Z6897 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27646 ok27646)
