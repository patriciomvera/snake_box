import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35913 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 6125057705276382412822) (lf 90117)) (node (lf 10846928735012479320070) (lf 85769423388696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 7527136367765052981292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 138004682424342) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 109960827576452) (lf 9060401176) (lf 1071961175254089754) (lf 109960827576452)) (node (lf 16040583343) (lf 119854284357656) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 1026920777310191670) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 1130525564072607792) (lf 2023603) (lf 2023603))) (node (node (lf 936845489248239752) (lf 819749693805658123) (lf 855785095410728998) (lf 936845489248239752)) (node (lf 4362575901) (lf 918820093407363100) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287405265141786) (lf 954875276960628812) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 828753600028393480) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606860) (lf 981896874993221643) (lf 999913478834339920) (lf 10478164998020038606860)) (node (lf 125907571875973) (lf 12885770304) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942032) (lf 1008926170815397978) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260721) (lf 909804095509102604) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1138823) (lf 3539307) (lf 7305703369191469744150) (lf 1138823)) (node (lf 3154468899) (lf 864785690750451736) (lf 3154468899) (lf 3154468899)) (node (lf 42336231399437) (lf 918828889500385324) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 137999715434528) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 85767678558219) (lf 104465953177632) (lf 95118293082253)) (node (lf 1466419) (lf 116558702215196) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 9150620988537844842550) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974951) (lf 1130531062570352702) (lf 974951) (lf 974951))) (node (node (lf 1745043) (lf 94567329038380) (lf 1071978768245702694) (lf 1745043)) (node (lf 864796144030826654) (lf 8412697168098940895260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 9150593979034708475980) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 8560081958509419560968) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 1035944471588290644) (lf 7674737355146901635140) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 1117018059967430756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 8560054939110678544396) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 1071964473520586774) (lf 4630618117)) (node (lf 26941055082509) (lf 918844280247222296) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1026915280557473836) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 1130514568150859812) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 12886007872) (lf 1044943972181000224) (lf 1187979)) (node (lf 105015777091751) (lf 774704905331245084) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531287651155091524) (lf 8265123235300205346880) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16712130793) (lf 138004683096168) (lf 16712130793) (lf 16712130793))) (node (node (lf 84023517546408279781031942) (lf 100064887128118) (lf 7231979457584931782704) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 9150566961834990714964) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8560172030501967134728) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 1008926169741606923) (lf 1071978771064275024) (lf 1335331)) (node (lf 57729796874311) (lf 15301640278) (lf 57729796874311) (lf 57729796874311)) (node (lf 56631493189671) (lf 138001058430984) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 7305766414088694906892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 3539327) (lf 6272640667264605274138) (lf 581639)) (node (lf 1433647) (lf 1008922871206674456) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 9150449851752004452406) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792527921200) (lf 138001058709546) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1140957193) (lf 15301927012) (lf 936849888569327652) (lf 1140957193)) (node (lf 16711688377) (lf 8265006121918684200988) (lf 16711688377) (lf 16711688377)) (node (lf 16711852233) (lf 981894675970048072) (lf 16711852233) (lf 16711852233)) (node (lf 2056413) (lf 828747002958528520) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 105562176880704) (lf 1044939579503476798) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 12214517814) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610177917086) (lf 1117012562409111638) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211553) (lf 6051207673089068548108) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 9060614250) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 126459138850916) (lf 13490512009) (lf 13490512009)) (node (lf 131407143297191) (lf 1130512367516958732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 1071978766500872204) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 7674584207470803320854) (lf 155659)) (node (lf 88859811120685952352403462) (lf 12885426200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 864785693569187884) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835916005) (lf 765696606900404250) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 352267) (lf 126452897726488) (lf 1071978767440396314) (lf 352267)) (node (lf 11215908654132681342992) (lf 123152416636952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461164236816) (lf 1116992771199778870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 138001998348358) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 918828891312324652) (lf 936849888703545382) (lf 5570224147)) (node (lf 4362592303) (lf 8412670146501176623132) (lf 4362592303) (lf 4362592303)) (node (lf 120410684874907) (lf 954875278705459276) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 8191102041038283653128) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 112157300195339) (lf 130856783380574) (lf 1302559)) (node (lf 8412670172896167502018) (lf 116561655005256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 1035947768579670106) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 8560027917512914272268) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3457393) (lf 882806692101259286) (lf 1204363)) (node (lf 783720904639398026) (lf 954863182198259736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140365) (lf 981879282807259180) (lf 51132727140365) (lf 51132727140365)) (node (lf 13355929156955920744490) (lf 16845832224) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552835717) (lf 85769020735499) (lf 122058139484192) (lf 112711552835717)) (node (lf 1466531) (lf 125354795368476) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 8043699256020504772672) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 138004682801220) (lf 7986798647) (lf 7986798647))) (node (node (lf 1745029) (lf 864791193341919286) (lf 909828291207708714) (lf 1745029)) (node (lf 35738221944865) (lf 9150566931048665137180) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241755165) (lf 1035940071595622476) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 936849886690279432) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 1117009264881107028) (lf 8191291225207982391364) (lf 14966841503)) (node (lf 127007083520195) (lf 13691125836) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 137997837049864) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 7674638245168773726220) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 1071965573032230934) (lf 11074084997)) (node (lf 97318390292621) (lf 1026930672914726936) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 94565517049900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307430383788) (lf 1130500274633703462) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695889) (lf 13422911560) (lf 130855843004448) (lf 1695889)) (node (lf 135802102669479) (lf 7527091322972686172188) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 8486511185782886891584) (lf 14832804037) (lf 14832804037)) (node (lf 17249018041) (lf 7453115184498247565320) (lf 17249018041) (lf 17249018041))) (node (node (lf 100066162565254) (lf 900825487650652224) (lf 8560145030894435418160) (lf 100066162565254)) (node (lf 13356277955) (lf 11543429164) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034719) (lf 9150593983432754987092) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424537) (lf 8191246156226359771144) (lf 3424537) (lf 3424537))) (node (node (lf 3422871587) (lf 119856096428122) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 16643981398) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777123) (lf 1130514566271811592) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 1071961174314565644) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 196619) (lf 7010528444612839030810) (lf 1630343)) (node (lf 3154468903) (lf 1117009263874179096) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 8265060179407863906358) (lf 14966972619) (lf 14966972619)) (node (lf 958563) (lf 1130514568553513002) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 15436177510) (lf 8560145024297365651492) (lf 2214731785)) (node (lf 4228276267) (lf 864776897878818844) (lf 4228276267) (lf 4228276267)) (node (lf 16644833492) (lf 8265123239698251857992) (lf 16644833492) (lf 16644833492)) (node (lf 140754267504860) (lf 101164196823048) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 8043492070650799079562) (lf 954873077803057163) (lf 936856486981271620) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 126456051843126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 123152819290198) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 7231799293808627335180) (lf 3195173) (lf 3195173))) (node (node (lf 1315106069726666756) (lf 136348770959472) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 15638012101) (lf 15435907174) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 1130488178931875862) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440987) (lf 6272586621870053474326) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 7231871356900223533078) (lf 548883)) (node (lf 819750800901554310) (lf 704536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981896882577490058) (lf 8486403088396713525292) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117020816129425608) (lf 1130507970409906202) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1400971) (lf 10469212171) (lf 891803990382395424) (lf 1400971)) (node (lf 106114751783085) (lf 125351842578456) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 9150566945342316298294) (lf 123709085556937) (lf 123709085556937)) (node (lf 991349) (lf 138003608961118) (lf 991349) (lf 991349))) (node (node (lf 1728659) (lf 94563771711499) (lf 7231979452087373643814) (lf 1728659)) (node (lf 516151) (lf 981870486714236956) (lf 516151) (lf 516151)) (node (lf 9224362949183415074970) (lf 112157702930508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 7231889363602151653384) (lf 3449251) (lf 3449251))) (node (node (lf 6375612447) (lf 1117004866834595916) (lf 8191237178713918963774) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 125357748158536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 1026943867859796064) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 8560036924712169029644) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3506547) (lf 1044936278686892054) (lf 1597587)) (node (lf 1417261) (lf 100062672109592) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 8265123224305089069100) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 138002668584992) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046280383705464964) (lf 1116978478823964700) (lf 1044939574134423584) (lf 7527046280383705464964)) (node (lf 1515699) (lf 136349911810076) (lf 1515699) (lf 1515699)) (node (lf 14698569923) (lf 954868679890862144) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 138004682817606) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830433718291) (lf 954863185889493046) (lf 7453340383171314171946) (lf 47830433718291)) (node (lf 106115691389105) (lf 1008892085954936860) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 1117004865827897420) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 7231979435594699227144) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777241) (lf 123151745466379) (lf 1071984267817189444) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 123159530176596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 1130480481410842632) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 882806691430170636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 8560289131788860375062) (lf 13221601413)) (node (lf 130304007577765) (lf 954875276826345496) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 7527136373262611120182) (lf 1695823) (lf 1695823)) (node (lf 16040706222) (lf 1130511269750145062) (lf 16040706222) (lf 16040706222))) (node (node (lf 1302663) (lf 14228185172) (lf 7010510435711887654948) (lf 1302663)) (node (lf 9076653869361651925158) (lf 8412535038512355262492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 105560633327680) (lf 47834326425623) (lf 47834326425623)) (node (lf 958557) (lf 6124994647185017716744) (lf 958557) (lf 958557))) (node (node (lf 153933305790472) (lf 954868679756480523) (lf 8560172052492199690288) (lf 153933305790472)) (node (lf 13624729795) (lf 126455380754476) (lf 13624729795) (lf 13624729795)) (node (lf 6376087639) (lf 116555749605460) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 8191264170624869285896) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 123152416636939) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 14630600794) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777095) (lf 138004682309640) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211601) (lf 7674737324360576057356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 94567328481304) (lf 7674611231267590848538) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 126450683002904) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 9150503894947532996662) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 138004682588202) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 917511) (lf 8191246171619522560036) (lf 5436088337)) (node (lf 1414164371881738266) (lf 900805693153017884) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 1794139) (lf 1026930673720262728) (lf 1794139) (lf 1794139)) (node (lf 210014640521278) (lf 936823494652723208) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1286173) (lf 1026930672914726923) (lf 909835988728627270) (lf 1286173)) (node (lf 112713432342723) (lf 109964048269376) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401323032608) (lf 1117018059967332438) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227943) (lf 8559964867118130970636) (lf 3227943) (lf 3227943))) (node (node (lf 11611185285) (lf 900805692213133336) (lf 11611185285) (lf 11611185285)) (node (lf 14027399305) (lf 16643981418) (lf 14027399305) (lf 14027399305)) (node (lf 1908841) (lf 1130500273559961622) (lf 1908841) (lf 1908841)) (node (lf 3178845) (lf 747680004065984534) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 8560036930209727168534) (lf 1138821)) (node (lf 8486322024707295297670) (lf 15435874328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140427) (lf 8043699245025388494892) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080077512) (lf 1130517866014703642) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 1044926379994693664) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 100066027552796) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322191048) (lf 9150593966940080570422) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991351) (lf 1130512370872401982) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 1008900883859898412) (lf 8560172046994641551398) (lf 12013756563)) (node (lf 864796144030826654) (lf 85769021210652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869909) (lf 981896876469731404) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 7231916385199915925512) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 116557561380948) (lf 8560226103384309628990) (lf 4228112407)) (node (lf 56630687899719) (lf 136352864600136) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 1035953265735155812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 7305676342096147333132) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3424633) (lf 7453367393773962166294) (lf 872488965)) (node (lf 33538124898341) (lf 981890277923356696) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 9150566939844758159404) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 1130496975964553252) (lf 7584194637) (lf 7584194637))) (node (node (lf 385035) (lf 11543863340) (lf 1044942872669356064) (lf 385035)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 954868681233039424) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583272) (lf 1130525566220091472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832446984211) (lf 981884783653765174) (lf 8560226092389193351210) (lf 47832446984211)) (node (lf 1153027620231119024) (lf 1035913683316555804) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101304989) (lf 1117009263874195540) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 7305793433487435923464) (lf 3293455) (lf 3293455))) (node (node (lf 87045020344130017658339344) (lf 7114244107) (lf 1071978770393186374) (lf 87045020344130017658339344)) (node (lf 1646665) (lf 14227996756) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 1130493675550572552) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293511) (lf 999900281742016524) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3408255) (lf 855768595756744730) (lf 1105927)) (node (lf 1062946280693907620) (lf 1026932871938015256) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 8412580088802280210486) (lf 5302214727) (lf 5302214727)) (node (lf 62129722695729) (lf 1130525563401519142) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1695903) (lf 1138774) (lf 7010555471708161441828) (lf 1695903)) (node (lf 9076653868811560468630) (lf 7379562406379015110684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 918844282260521032) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 761917) (lf 7674521149379438624776) (lf 761917) (lf 761917))) (node (node (lf 1946378259) (lf 1008911876090232843) (lf 882809992917844030) (lf 1946378259)) (node (lf 15235375299) (lf 105565330604086) (lf 15235375299) (lf 15235375299)) (node (lf 123160269373646) (lf 1026940568519524438) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440925) (lf 1071971069650927624) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 125351439925259) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 126458870415456) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 1130496974353940492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391829) (lf 8560199054298754662412) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900799099506311300) (lf 109955994812427) (lf 999900282681540634) (lf 900799099506311300)) (node (lf 12819226795) (lf 1008926169741606936) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192783) (lf 954863183674900534) (lf 62128917192783) (lf 62128917192783)) (node (lf 13651122103079349665842) (lf 1130507971886301232) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940557) (lf 16643981319) (lf 828755801064947750) (lf 14026940557)) (node (lf 532541) (lf 918820091662532636) (lf 532541) (lf 532541)) (node (lf 12765570287955625001034) (lf 9150620998433449492552) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17248821441) (lf 7231862342004387381256) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537319477261) (lf 109960223391816) (lf 130855172767814) (lf 33537319477261)) (node (lf 125908377182403) (lf 119859653066816) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248821471) (lf 136347495825494) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 6493947545257412608012) (lf 3391789) (lf 3391789))) (node (node (lf 1026915284114751620) (lf 1008892084880637976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 909809595953266710) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408225) (lf 891795194289324054) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 828752501456273430) (lf 155653)) (node (lf 10847144907794593103878) (lf 1116978477548142616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 7822284272944942678060) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738633) (lf 137999044313114) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 119855827861528) (lf 7674737332057157451802) (lf 1138699)) (node (lf 1450033) (lf 1117012562409111576) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1035927976699150390) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 138004682637360) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 819749699509993516) (lf 882806693175001126) (lf 1204243)) (node (lf 4094009373) (lf 9150503880653881835548) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 8043735291414593568844) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 7231871349203642138632) (lf 3219847) (lf 3219847))) (node (node (lf 10537361549) (lf 981896878281670732) (lf 1044949475108126800) (lf 10537361549)) (node (lf 125908377247941) (lf 12885819456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 9150593986731289870426) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 1044912086343483404) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3285391) (lf 8560081966206000955414) (lf 1204359)) (node (lf 7181033515) (lf 1008900880973791256) (lf 7181033515) (lf 7181033515)) (node (lf 51132727140421) (lf 9150503889449974857772) (lf 51132727140421) (lf 51132727140421)) (node (lf 1630362445917470794) (lf 138000118136864) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 112710479126669) (lf 981870486713761803) (lf 107764488110112) (lf 112710479126669)) (node (lf 450611) (lf 10469687324) (lf 450611) (lf 450611)) (node (lf 1728595) (lf 100063075188790) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 138004682752062) (lf 974935) (lf 974935))) (node (node (lf 1286277) (lf 1116987274916986924) (lf 7010555475006696325162) (lf 1286277)) (node (lf 105015575691422) (lf 8486484144393913319452) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321693) (lf 1026932872340865100) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 855785093397463048) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 116557561544788) (lf 8191246189211708604484) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 125358016593996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304034852) (lf 126451354255462) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522881) (lf 1071950179198124044) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 7674737329858134196246) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 954873077803057176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 9150611975841031946284) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 1130525563267301412) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 12885426187) (lf 130855171833888) (lf 1187975)) (node (lf 105015777091735) (lf 9150359765465805717532) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 8412697187890150195264) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 828739306377019400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 819742003734659206) (lf 100064618741814) (lf 7305766433879904206896) (lf 819742003734659206)) (node (lf 4765294659) (lf 109962706092076) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 8412724220483030745172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 1071964472581062664) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 1008926172627337306) (lf 1071984269562019934) (lf 2617548835)) (node (lf 44535120453641) (lf 15435874390) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 1130507969201946632) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195211) (lf 7453340366678639755276) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 9059893259) (lf 828753601236353050) (lf 1122439)) (node (lf 3288719403) (lf 1026937269984591896) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 900819988146356278) (lf 14966989007) (lf 14966989007)) (node (lf 13577312604388730732592) (lf 1130507971483648042) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731789) (lf 15301959780) (lf 7231979450987862016036) (lf 2214731789)) (node (lf 136352328261814) (lf 8412580074508629049372) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950537) (lf 1008916274136924232) (lf 16711950537) (lf 16711950537)) (node (lf 2105581) (lf 7231817306008113594376) (lf 2105581) (lf 2105581))) (node (node (lf 120407194837147) (lf 105560632983563) (lf 130854635896894) (lf 120407194837147)) (node (lf 55531042054213) (lf 119858981978166) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 1026943867054456918) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 6272568601973985820684) (lf 3244321) (lf 3244321))) (node (node (lf 1315075282931302404) (lf 7517061131) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14027399365) (lf 15301689444) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 1130514566540247052) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490135) (lf 1071984264059093004) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 8560027923010472411158) (lf 286731)) (node (lf 127005338427555) (lf 13422362648) (lf 127005338427555) (lf 127005338427555)) (node (lf 8043708269824413548682) (lf 864785693971841068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 1130496975293464602) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 614411) (lf 9060614168) (lf 747687700647411744) (lf 614411)) (node (lf 11216124826914795126800) (lf 123152819290136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912858317001) (lf 8265123229802647207990) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 138002266783818) (lf 1859763) (lf 1859763))) (node (node (lf 1237139) (lf 954857684640038923) (lf 999900283486847014) (lf 1237139)) (node (lf 532543) (lf 954848890023739420) (lf 532543) (lf 532543)) (node (lf 9224371956933029675210) (lf 9150539935839179931724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 112159515033676) (lf 130857454469224) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 13422477384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 119854284488794) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 828753600296828940) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3482023) (lf 891813891356016662) (lf 1335435)) (node (lf 95669055742090) (lf 100061329932312) (lf 95669055742090) (lf 95669055742090)) (node (lf 100344827939109294114947084) (lf 1008900880974135340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1630361895557480490) (lf 138001460477984) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552966797) (lf 85771235967004) (lf 127555697704992) (lf 112711552966797)) (node (lf 1466515) (lf 126454307012636) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 8265060184905422045248) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 1130514570432561222) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702723204) (lf 900819990092513334) (lf 1044936280029069354) (lf 116558702723204)) (node (lf 1441187619047702576) (lf 8412724189696705167388) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 105180088500219139439820828) (lf 1035940071998275660) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244301) (lf 999900281473581064) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459926) (lf 1117009265149542484) (lf 8560226106682844512324) (lf 999903581552459926)) (node (lf 127007486189767) (lf 136353133035596) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132933) (lf 137999045009434) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227973) (lf 8560081960708442816524) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 8191264178321450680342) (lf 13221568645)) (node (lf 95119232770189) (lf 1035937872303685656) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1116987273641803820) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902862) (lf 101166210785318) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302667) (lf 13691314252) (lf 1044957166320730144) (lf 1302667)) (node (lf 105015642841255) (lf 7822239228152575868956) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810645) (lf 9150593972437638709312) (lf 1810645) (lf 1810645)) (node (lf 16712016057) (lf 7674476113383164837896) (lf 16712016057) (lf 16712016057))) (node (node (lf 819742003734659206) (lf 918839886160166976) (lf 7305793455477668479024) (lf 819742003734659206)) (node (lf 13624713411) (lf 119858310889516) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001999) (lf 1026937270387376212) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490073) (lf 8560181037701221892104) (lf 3490073) (lf 3490073))) (node (node (lf 6644097059) (lf 119854284357643) (lf 6644097059) (lf 6644097059)) (node (lf 57729259970569) (lf 123159932829786) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608643271) (lf 1130517864806744072) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457357) (lf 7453367388276404027404) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 1138712) (lf 7231889373497756303386) (lf 1122313)) (node (lf 4228243499) (lf 119852807929880) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 8412634131997808754742) (lf 16040714443) (lf 16040714443)) (node (lf 958547) (lf 1130517867088445482) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 1106026) (lf 7305793448880598712356) (lf 3288473609)) (node (lf 4228210715) (lf 9150449837458353291292) (lf 4228210715) (lf 4228210715)) (node (lf 16644735176) (lf 1008916274808094792) (lf 16644735176) (lf 16644735176)) (node (lf 7986733119) (lf 855758700152094728) (lf 7986733119) (lf 7986733119))) (node (node (lf 981871590655615114) (lf 109960223178824) (lf 999906881764573252) (lf 981871590655615114)) (node (lf 97926681115941660810297348) (lf 12214681654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 1117015860944044118) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227941) (lf 7305586270103599759372) (lf 3227941) (lf 3227941))) (node (node (lf 11611185315) (lf 10469212184) (lf 11611185315) (lf 11611185315)) (node (lf 13490495625) (lf 15435956326) (lf 13490495625) (lf 13490495625)) (node (lf 9076843046387410583718) (lf 137998775877654) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473755) (lf 828747003898052630) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 7305658333195195957270) (lf 548899)) (node (lf 1035923583015338118) (lf 14630469656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 900814490588217388) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093924) (lf 1130511268944838682) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1663115) (lf 10470121500) (lf 909818389160312864) (lf 1663115)) (node (lf 106114751766673) (lf 1117018059967332376) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 8412724203990356328502) (lf 114912724066449) (lf 114912724066449)) (node (lf 958565) (lf 138004280049768) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 94567328825388) (lf 7305793449980110340134) (lf 10403111059)) (node (lf 516143) (lf 1008892084881113116) (lf 516143) (lf 516143)) (node (lf 9224371956382669815962) (lf 1117004865827684428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 7305676339897124077576) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 1117004867103031372) (lf 8560172060188781084734) (lf 2080595991)) (node (lf 1630279) (lf 126457259802696) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 9150612004428334268512) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 828755799320117260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3252619) (lf 130854232965142) (lf 1597603)) (node (lf 26941055131685) (lf 1116992771199516696) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 8486484153190006341676) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742797) (lf 138003608223776) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980775231620) (lf 11543085063) (lf 891820483057057824) (lf 7527046286980775231620)) (node (lf 1466533) (lf 6715389547731715719196) (lf 1466533) (lf 1466533)) (node (lf 14698569875) (lf 8043735284817523802176) (lf 14698569875) (lf 14698569875)) (node (lf 136356019617974) (lf 1130517869235929162) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 30238650343447) (lf 100064618528822) (lf 7674701312056231444522) (lf 30238650343447)) (node (lf 141300197744825) (lf 9150593952646429409308) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832853149) (lf 1026937269984608340) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 7305766411889671651336) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 125353386082390) (lf 8560226107782356140102) (lf 53330676293661)) (node (lf 1035937878814244998) (lf 125358553464916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1062977070778040516) (lf 1130485978969063432) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211591) (lf 891813890684928012) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 3539325) (lf 1071984264730181654) (lf 1351813)) (node (lf 130304007577741) (lf 112155958018072) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 7822284278442500816950) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 1130512369261789222) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 14227767307) (lf 6494019616045590200356) (lf 1433735)) (node (lf 9076653869361651925142) (lf 819740901202378780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907527) (lf 1116998268758130752) (lf 65427317907527) (lf 65427317907527)) (node (lf 958525) (lf 828744803935240200) (lf 958525) (lf 958525))) (node (node (lf 1261025489527685128) (lf 105562176667712) (lf 7674737344151785357360) (lf 1261025489527685128)) (node (lf 14161600707) (lf 11543593004) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 1117009263874359380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 8560199052099731406856) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 123154631311456) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 14630649946) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777063) (lf 1130488178260787212) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 8560181039900245147660) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 100064618266648) (lf 8191120065332397817882) (lf 9740205143286557491204)) (node (lf 12819243183) (lf 7114244120) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 8265096208204882935862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 101166881873968) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 1106032) (lf 1071965573971755044) (lf 5436219409)) (node (lf 1414164371881672730) (lf 8412616103305648078876) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 52233044189259) (lf 9150611991234194735176) (lf 52233044189259) (lf 52233044189259)) (node (lf 25636356158) (lf 999873890375434248) (lf 25636356158) (lf 25636356158))) (node (node (lf 18143888236557) (lf 1035937874518523976) (lf 936857586492899398) (lf 18143888236557)) (node (lf 125907571876035) (lf 112163071557696) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321437) (lf 1117019159478976598) (lf 15101321437) (lf 15101321437)) (node (lf 3260711) (lf 1071939184081682444) (lf 3260711) (lf 3260711))) (node (node (lf 15369347237) (lf 954848888546885656) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035209) (lf 16643981424) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243941) (lf 138001058545686) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277151) (lf 101165136347158) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 828755799991205910) (lf 1204357)) (node (lf 1400875) (lf 868376) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 8412634126500250615852) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930565173323) (lf 1130525562596212762) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 81000833945388945089052676) (lf 864776894657298443) (lf 101166881308704) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 105563585773596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 1026920777712959542) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 1130514569895690302) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1035922481624170540) (lf 7674737338654227218470) (lf 14161240211)) (node (lf 105565935550638) (lf 85769423863836) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241869901) (lf 9150566957436944203852) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 7305703361494888349704) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 981901276328181844) (lf 1071971073274806334) (lf 6375596055)) (node (lf 56630687883331) (lf 116561923440716) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930162274341) (lf 1035953266137808996) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 7453250294686092181516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 7674728322658879438870) (lf 2483101701)) (node (lf 24741897609229) (lf 1026926274868150296) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1008900882047959084) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194605) (lf 1130500274499485732) (lf 7584194605) (lf 7584194605))) (node (node (lf 253959) (lf 12214919222) (lf 130855037599776) (lf 253959)) (node (lf 34638307581975) (lf 8412490002516081475612) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262509879364) (lf 954868681635692608) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 138004682899536) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84022336846697872777953286) (lf 1008906381149601846) (lf 855785096081817648) (lf 84022336846697872777953286)) (node (lf 140750441922744) (lf 85769424027676) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832804045) (lf 8412697198885266473044) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 7453367386077380771848) (lf 3326223) (lf 3326223))) (node (node (lf 87046200935750735069642768) (lf 9060614230) (lf 1071984267951407174) (lf 87046200935750735069642768)) (node (lf 44535120453701) (lf 136353669906516) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062977070777794724) (lf 1130494775062216712) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342663) (lf 1044936278015803404) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 3441023) (lf 999883785980084250) (lf 73735)) (node (lf 1062946280693907596) (lf 112157300195352) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 8486367065097252634678) (lf 6375989323) (lf 6375989323)) (node (lf 62129722499121) (lf 138004682555430) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1695919) (lf 14630871130) (lf 8560081973902582349860) (lf 1695919)) (node (lf 12953526455) (lf 7527136358968959959068) (lf 12953526455) (lf 12953526455)) (node (lf 12618104419007622332438) (lf 9150503904843137646664) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711431637323710524) (lf 8191029983444245594120) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6107144219) (lf 1026926274868150283) (lf 891817192172601406) (lf 6107144219)) (node (lf 8338874188302428700867) (lf 109963377180726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269373598) (lf 1035947767908483158) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490077) (lf 8560289124092278980616) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 125353654567012) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 15033253984) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143526599) (lf 1130500272888872972) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 1071967771384430604) (lf 3424597) (lf 3424597)))) (node (node (node (lf 900799099506311300) (lf 112159246352408) (lf 1044936278955327514) (lf 900799099506311300)) (node (lf 16040452267) (lf 1026940568519524376) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 954863184077553718) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 1130512369932877872) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 16644104312) (lf 7453250308979743342630) (lf 11879456905)) (node (lf 499757) (lf 8043699236229295472668) (lf 499757) (lf 499757)) (node (lf 12765570287955625000986) (lf 109958679838792) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 141303889002688) (lf 7674584199774221926408) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 51129505521677) (lf 954875280517398604) (lf 936859785516154954) (lf 51129505521677)) (node (lf 117111747322053) (lf 123158187999296) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 8412724223781565628506) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 828747003226963980) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 1026906483658555416) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 8412535047308448284716) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243913) (lf 1130514567211335702) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440993) (lf 999881586956828694) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 7010501420816051503126) (lf 286725)) (node (lf 10847144912192639614982) (lf 11543085080) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 8043645201829859950636) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 1130493676758532122) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 106507) (lf 123151744958475) (lf 8560181047596826542106) (lf 106507)) (node (lf 62126769446959) (lf 1026943867054456856) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 100062672371766) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 104465953628222) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 864785690750451723) (lf 891813892429758502) (lf 1812127763)) (node (lf 1564735) (lf 8043735265026314502172) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 8265096220299510841420) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 7305658325498614562824) (lf 3227907) (lf 3227907))) (node (node (lf 14832345229) (lf 1008918473160097803) (lf 130855843856464) (lf 14832345229)) (node (lf 125907840311429) (lf 136352327729216) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1026940569324912730) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7010501415318493364236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3375473) (lf 1071953478404145174) (lf 1335431)) (node (lf 7181000739) (lf 1116987273641295896) (lf 7181000739) (lf 7181000739)) (node (lf 59928820162629) (lf 954857686519414828) (lf 59928820162629) (lf 59928820162629)) (node (lf 1630362445917470762) (lf 96764875374624) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 112711552868493) (lf 981870490002604060) (lf 108863999754272) (lf 112711552868493)) (node (lf 3691405347) (lf 119857237147676) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 1116992771199991862) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 999906877268279364) (lf 974903) (lf 974903))) (node (node (lf 14295474309) (lf 864791193073483830) (lf 8560081977201117233194) (lf 14295474309)) (node (lf 1581121) (lf 981870487788011548) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1026932872743518284) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 882806691161735176) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 116557293158484) (lf 8560181070686570725444) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 126457528238156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132963) (lf 1117019159479058534) (lf 130307766132963) (lf 130307766132963)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 8191246163922941165590) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 109956934729752) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 1035922479409578028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 138004682539044) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 12886040640) (lf 999913472794427424) (lf 1302673)) (node (lf 135802505339063) (lf 7084369465202851627036) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 981890279399964736) (lf 1745107) (lf 1745107)) (node (lf 16712130745) (lf 7231754255613330292744) (lf 16712130745) (lf 16712130745))) (node (node (lf 86871553228934) (lf 100063074762763) (lf 7674701315354766327856) (lf 86871553228934)) (node (lf 5033730115) (lf 112161729380396) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034767) (lf 1008922871877861460) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 7453376393276635529224) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 1026940568519524363) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 868438) (lf 57729259986953) (lf 57729259986953)) (node (lf 13208400238713586335814) (lf 1130511267736879112) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3244363) (lf 7674701295563557027852) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 85763786211339) (lf 6494019610548032061466) (lf 1237127)) (node (lf 3288719399) (lf 116555346771992) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 7822338321638029361206) (lf 16040730831) (lf 16040730831)) (node (lf 13577312604388730732592) (lf 1130511270018580522) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473613) (lf 15436144742) (lf 7305766427282834440228) (lf 3288473613)) (node (lf 4228358187) (lf 8486367050803601473564) (lf 4228358187) (lf 4228358187)) (node (lf 136354475966664) (lf 109958277021768) (lf 136354475966664) (lf 136354475966664)) (node (lf 2105565) (lf 8559982879317617229832) (lf 2105565) (lf 2105565))) (node (node (lf 120407060603027) (lf 1116998269764829248) (lf 891820490707484740) (lf 120407060603027)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051153) (lf 1035951066443415638) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277089) (lf 828744804203675660) (lf 3277089) (lf 3277089))) (node (node (lf 10773348923200854310916) (lf 9329049706) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035269) (lf 15301738596) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266394310) (lf 1130517865075179532) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 693636808134836246) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 6494001593950499291158) (lf 548875)) (node (lf 127005875298467) (lf 13690830872) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 9150449846254446313516) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 1130500273828397082) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155211) (lf 136348502523928) (lf 1044925280483049504) (lf 1155211)) (node (lf 91882494649641645491191824) (lf 1117015860944044056) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085573325) (lf 8412697182392592056374) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 138002669437008) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 954857688331354156) (lf 1044936279760633894) (lf 1269907)) (node (lf 4362592311) (lf 954848890426392604) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956933029675162) (lf 1026932871938097228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 1071947979906400264) (lf 3326211) (lf 3326211))) (node (node (lf 2214846487) (lf 112159246647372) (lf 7305793463174249873470) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 119860189937736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 1117012562409242714) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 7010510422517748121612) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3359091) (lf 936849887629803542) (lf 1597579)) (node (lf 94569476931722) (lf 981884780365135896) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939107644646129676) (lf 1026915279752052780) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 138001997414432) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 85769423388683) (lf 15973416992) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 10469851164) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 918839884616663104) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 1130517868967493702) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 918834388870463542) (lf 7231979454286396899370) (lf 1237015)) (node (lf 1441187619047702560) (lf 8486511165991677591580) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305051) (lf 112157703094348) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 1044936277747367944) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749209) (lf 119855827861590) (lf 1071971073677459524) (lf 35736342749209)) (node (lf 127007486173379) (lf 14227783764) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307766132901) (lf 138001460928574) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293509) (lf 1071953477733056524) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3441021) (lf 8191291199919214952470) (lf 1155205)) (node (lf 130303739125901) (lf 109958276907032) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1116987273641852972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902830) (lf 138001058676774) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433739) (lf 13690830859) (lf 130857453813792) (lf 1433739)) (node (lf 105015642742935) (lf 819740899860201500) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745093) (lf 1026926275673751616) (lf 1745093) (lf 1745093)) (node (lf 1153058410315186360) (lf 8190984947447971807240) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143619768329) (lf 918839882200645643) (lf 7674728336952530599984) (lf 18143619768329)) (node (lf 14161584323) (lf 123156845821996) (lf 14161584323) (lf 14161584323)) (node (lf 6510338135) (lf 9150611997831264501844) (lf 6510338135) (lf 6510338135)) (node (lf 3162395) (lf 1071965572092706824) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 1117012563684425818) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 125358956118106) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643239) (lf 1130525561388253192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490125) (lf 7674728317161321299980) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9739988966106397196292) (lf 94567060045848) (lf 7305676349792728727578) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 123151745466392) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 918834386655871030) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 868363) (lf 7674728330355460833316) (lf 5435957257)) (node (lf 3422904347) (lf 7527172387765978988572) (lf 3422904347) (lf 3422904347)) (node (lf 16644833480) (lf 8486529204579442917448) (lf 16644833480) (lf 16644833480)) (node (lf 25636552798) (lf 882780298318970888) (lf 25636552798) (lf 25636552798))) (node (node (lf 981870491076804746) (lf 1008916276754251848) (lf 1044942878038360132) (lf 981870491076804746)) (node (lf 97926681115943859833552900) (lf 12214730806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348640) (lf 125351439925334) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162407) (lf 7453160222693544607756) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565667) (lf 774704900767711256) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 136354877866086) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1130494776001740822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 7010456384819777716246) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 7674593214670058078230) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 15033171992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 900814490990870572) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 1130512368456482842) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 774704907143184412) (lf 936839987327189024) (lf 1155085)) (node (lf 864788446912544912) (lf 7517061144) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 1008906379203444790) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 16846274744) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 981879286095626284) (lf 7674728331454972461094) (lf 12013723795)) (node (lf 106115691372719) (lf 1026906483659030556) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 8486484170782192386124) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 8191120055436793167880) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 116557292945492) (lf 7674737351848366751806) (lf 4228112411)) (node (lf 47834058006599) (lf 13422641224) (lf 47834058006599) (lf 47834058006599)) (node (lf 1035953273856082082) (lf 123152819372128) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 7010528436916257636364) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 8560145016600784257046) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 900825483422728216) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323595) (lf 981879283881033772) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 16846274592) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 11543830572) (lf 936856480001851424) (lf 253969)) (node (lf 1515685) (lf 7084324429206577840156) (lf 1515685) (lf 1515685)) (node (lf 981901281160872082) (lf 8265096213702441074752) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 1130525565817438282) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 100064886964278) (lf 1071961176327831594) (lf 47830836387863)) (node (lf 141300197695665) (lf 1026906484061798428) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305045) (lf 116555346788436) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7674701293364533772296) (lf 3244303) (lf 3244303))) (node (node (lf 35736342700049) (lf 125351037157387) (lf 1071971073811677254) (lf 35736342700049)) (node (lf 1035941177416278150) (lf 126458065109076) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1062977070778040484) (lf 1130488177992351752) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227975) (lf 909828289194442764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1613957) (lf 3359103) (lf 747682203089240090) (lf 1613957)) (node (lf 130303739076749) (lf 981896874993221656) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 864791189785149494) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 1130514568285077542) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 1106006) (lf 7010528450110397169700) (lf 1695879)) (node (lf 9076626847213796245654) (lf 819740901605031964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 7822338331533634011208) (lf 52232641372183) (lf 52232641372183)) (node (lf 893021) (lf 7231799291609604079624) (lf 893021) (lf 893021))) (node (node (lf 153933775577096) (lf 105558888153099) (lf 8560226095687728234544) (lf 153933775577096)) (node (lf 15235342531) (lf 11543642156) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 1117009263874408532) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 8191291192222633558024) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 123152819290123) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 136354072559706) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288199) (lf 137998104789004) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 1071965572361142284) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205143287027277830) (lf 105557411430411) (lf 828759098794573850) (lf 9740205143287027277830)) (node (lf 16040468655) (lf 7516897304) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 8412670160794827784246) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 138001058758704) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 917515) (lf 8191291207615796346916) (lf 9731940489)) (node (lf 1414163271698956314) (lf 900805694495195164) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 52232909905995) (lf 1035937872572366920) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018081) (lf 1044909887320227848) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537319477275) (lf 109958276907019) (lf 999907981276201030) (lf 33537319477275)) (node (lf 117111747289283) (lf 116561118134336) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212113) (lf 7517061206) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 6051225687487578062860) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565637) (lf 85767678558232) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012041) (lf 7084369473998944649260) (lf 15638012041) (lf 15638012041)) (node (lf 66527500755045) (lf 1130507970141470742) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 855766396733489174) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 7305676347593705472022) (lf 1335429)) (node (lf 58827026571307) (lf 917528) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 8486421102795223040044) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930565173291) (lf 1130531060154433562) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 81000834017446539126980612) (lf 900805696441352220) (lf 1044931877552914464) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 109961632350236) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322190992) (lf 1026920778115612726) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 1130517868430622782) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286291) (lf 94567328989228) (lf 8560181054193896308774) (lf 1286291)) (node (lf 105565935550622) (lf 1116978477548617756) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869853) (lf 1008918473831350348) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 7674638242969750470664) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 1008922873824018516) (lf 1071978769856315454) (lf 6375858207)) (node (lf 56630687948871) (lf 13690912844) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 9150621013826612281444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 7674611223571009454092) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 8191237156723686408214) (lf 4630585349)) (node (lf 59926403964941) (lf 1035933474257109016) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 9150593961442522431532) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 1130507971080994852) (lf 7315693645) (lf 7315693645))) (node (node (lf 385055) (lf 12214255627) (lf 936857579513495584) (lf 385055)) (node (lf 11437512784544503578646) (lf 8486276978811053899804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531287651155091538) (lf 981890277923536960) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 141303956300009) (lf 130856782831710) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 84023517438318590189256710) (lf 1008906381418037302) (lf 891813893100847152) (lf 84023517438318590189256710)) (node (lf 140750441922736) (lf 1116978477548781596) (lf 140750441922736) (lf 140750441922736)) (node (lf 14832803997) (lf 981901274113589332) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 7674728314962298044424) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919820304) (lf 7516897291) (lf 1071978770661621834) (lf 87046201075363972919820304)) (node (lf 57729259987013) (lf 14630469718) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1130496974085505032) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 130854232883212) (lf 3408201) (lf 3408201)))) (node (node (node (lf 188423) (lf 3473791) (lf 6272631660065350516762) (lf 188423)) (node (lf 1062944631225090188) (lf 112157702848536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 864791191127326774) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 1130500274902138922) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 855785095276511268) (lf 7600842271574581133446)) (node (lf 16711622839) (lf 864776896133988380) (lf 16711622839) (lf 16711622839)) (node (lf 15101239497) (lf 8412670170690432434248) (lf 15101239497) (lf 15101239497)) (node (lf 2105595) (lf 8559964864919107715080) (lf 2105595) (lf 2105595))) (node (node (lf 6107160603) (lf 105562176831552) (lf 936853188446388286) (lf 6107160603)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 1008928926708908190) (lf 119853881704534) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 1071984263790657544) (lf 3522845) (lf 3522845))) (node (node (lf 15235113123) (lf 125351842578443) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 15033303136) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 138001058463756) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 8560226075896518934540) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109960357789828) (lf 116557292929048) (lf 7453340374375221149722) (lf 109960357789828)) (node (lf 12819226791) (lf 1035947767908483096) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 9150539923744552026166) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 1130514568956166192) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 16643981323) (lf 828759099599880230) (lf 14026940553)) (node (lf 499741) (lf 8265060165114212745244) (lf 499741) (lf 499741)) (node (lf 12765570287955624935450) (lf 1117002666804592712) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162371) (lf 8560027915313891016712) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958042) (lf 112159246434380) (lf 1044946176573243466) (lf 10478164998020239958042)) (node (lf 125907840344261) (lf 125357211287616) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 8486511200076538052698) (lf 15101305041) (lf 15101305041)) (node (lf 3178801) (lf 7453178237092054122508) (lf 3178801) (lf 3178801))) (node (node (lf 56628003266595) (lf 1035913683047514136) (lf 56628003266595) (lf 56628003266595)) (node (lf 58829979639883) (lf 9150404810258172526636) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 1130517865746268182) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 1044917583901622294) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 7305649325995941199894) (lf 548869)) (node (lf 10847144912193109417990) (lf 12214255640) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 8265006130714777223212) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196222757368004680) (lf 1130494776270176282) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 221195) (lf 125353386082328) (lf 7674755346455666966554) (lf 221195)) (node (lf 62126769446957) (lf 1035951066443415576) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 100063075024950) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056371) (lf 138001461477438) (lf 2056371) (lf 2056371))) (node (node (lf 3422740499) (lf 918828891043889196) (lf 909828290939273254) (lf 3422740499)) (node (lf 4362592311) (lf 8265096193911231774748) (lf 4362592311) (lf 4362592311)) (node (lf 122610245001371) (lf 954875278302806092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 7674593206973476683784) (lf 3252619) (lf 3252619))) (node (node (lf 120956816408716) (lf 1008918476045942860) (lf 1044957171689521246) (lf 120956816408716)) (node (lf 125908377182341) (lf 112163608428616) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 9150612001129799385178) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 7453223273088327909388) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3408241) (lf 855785094336987158) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 864791188308672536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 9150539918246993887276) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630362445917274154) (lf 138000520839200) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 95118293049477) (lf 1026906483658555403) (lf 114361557975072) (lf 95118293049477)) (node (lf 1499315) (lf 123155772080156) (lf 1499315) (lf 1499315)) (node (lf 6107603027) (lf 7822338327135587500096) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 1130525565414785092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1745053) (lf 864791188308672523) (lf 891813892698193962) (lf 1745053)) (node (lf 35738356162593) (lf 981870488190664732) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820701) (lf 9150611993433217990732) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 891813890416492552) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 116555749425163) (lf 7674755369545411149892) (lf 14966579351)) (node (lf 113812943986883) (lf 13691076684) (lf 113812943986883) (lf 113812943986883)) (node (lf 130307497681061) (lf 136347495825514) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178821) (lf 7453277316283856453644) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 3375485) (lf 8560181045397803286550) (lf 1122437)) (node (lf 97318390292645) (lf 1008916274136809496) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1035922479812231212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 1130496976098770982) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 13422878792) (lf 1044949469739221024) (lf 1433745)) (node (lf 101717107859607) (lf 7379517370382741323804) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916741) (lf 8412724209487914467392) (lf 14295916741) (lf 14295916741)) (node (lf 17249018089) (lf 7305541231908302716936) (lf 17249018089) (lf 17249018089))) (node (node (lf 100065692762246) (lf 1116992772206690358) (lf 8191210149419573297200) (lf 100065692762246)) (node (lf 5033746499) (lf 116559775957036) (lf 5033746499) (lf 5033746499)) (node (lf 6510338139) (lf 1008922872280514644) (lf 6510338139) (lf 6510338139)) (node (lf 3326231) (lf 7674737322161552801800) (lf 3326231) (lf 3326231))) (node (node (lf 2886000675) (lf 119853881704459) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 917590) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208400238713586335782) (lf 1130512367248523272) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3342667) (lf 8560145011103226118156) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 1105944) (lf 828755800259641370) (lf 1368199)) (node (lf 4228259887) (lf 116555749425176) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 8043699250522946633782) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 1130512369530224682) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 15435874315) (lf 7674701308757696561188) (lf 5435957261)) (node (lf 4093992987) (lf 864776897476165660) (lf 4093992987) (lf 4093992987)) (node (lf 15034122440) (lf 1117002666804428872) (lf 15034122440) (lf 15034122440)) (node (lf 1941725) (lf 747672307484590088) (lf 1941725) (lf 1941725))) (node (node (lf 711654513434574986) (lf 918844280247222283) (lf 909834889216999492) (lf 711654513434574986)) (node (lf 97926090784102505085681668) (lf 125356540198966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690051105) (lf 123152416637014) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178789) (lf 7010438364923710062604) (lf 3178789) (lf 3178789))) (node (node (lf 1315106069256880132) (lf 136348770959466) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455598217) (lf 136354743648356) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266394278) (lf 138004682342412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 6125012669280108625942) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 828753600967917590) (lf 286739)) (node (lf 127005875364007) (lf 14227767320) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300426) (lf 8412616112101741101100) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835899593) (lf 138001058578458) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269899) (lf 10470088732) (lf 101166210138144) (lf 1269899)) (node (lf 11216124835161333678096) (lf 125351439925272) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085573321) (lf 981884781841825846) (lf 123709085573321) (lf 123709085573321)) (node (lf 1126035161941164210) (lf 122058139672670) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1466515) (lf 94567060389932) (lf 130854233096230) (lf 1466515)) (node (lf 4362592303) (lf 9150539909450900865052) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029609626) (lf 112157300277324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 7010528434717234380808) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 112157702848523) (lf 7674728344649111994430) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 123158724870216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1026943867457142880) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7453232280287582666764) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3391859) (lf 999900282413105174) (lf 1335443)) (node (lf 95668988559498) (lf 1026920777309929496) (lf 95668988559498) (lf 95668988559498)) (node (lf 100344827939109294114897932) (lf 1116987273641639980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194667) (lf 138002265882656) (lf 7584194667) (lf 7584194667))) (node (node (lf 7526974222789667537028) (lf 1116978478555529244) (lf 882809985133166624) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 10469900316) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 9150503900445091135552) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 1130525565549002822) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238247673875) (lf 954863185621057590) (lf 7305766430581369323562) (lf 30238247673875)) (node (lf 1441187618913386528) (lf 1008892085552283676) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832853205) (lf 1117004865827848268) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 130854232850440) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732825) (lf 123154362794070) (lf 8560289157077627813956) (lf 35736342732825)) (node (lf 927851487757353094) (lf 119860995244116) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108474179749) (lf 16846274677) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 855785093665898508) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 1071971070590451734) (lf 11074117765)) (node (lf 97318390243469) (lf 109958679560216) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 7379562420672666271798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 1130507971215212582) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 13691347020) (lf 828753601907441700) (lf 1695883)) (node (lf 7010591510958326464662) (lf 8043600157037493141532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641470535) (lf 9150611986836148224064) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056411) (lf 8559919828922833928200) (lf 2056411) (lf 2056411))) (node (node (lf 153933775577110) (lf 954868683179196480) (lf 8191237171017337569328) (lf 153933775577110)) (node (lf 15235326147) (lf 125355869110316) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001951) (lf 1035944469642133588) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195163) (lf 7674755336560062316552) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 1035951068658057312) (lf 11476967587) (lf 11476967587)) (node (lf 12101532530700077023300) (lf 126458467762266) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 135805726957799) (lf 1130531058946473992) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 7453376395475658784780) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 94560952975371) (lf 7453250302382673575962) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 125351037157400) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 918834387058524214) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 1130531061228175402) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1138794) (lf 7674737337554715590692) (lf 3288604689)) (node (lf 1414164371881738282) (lf 7822320292945868685340) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 136354475966664) (lf 1026930673317609544) (lf 136354475966664) (lf 136354475966664)) (node (lf 25636552766) (lf 891787497707929608) (lf 25636552766) (lf 25636552766))) (node (node (lf 981871590588432522) (lf 1026930675263766600) (lf 130855038550084) (lf 981871590588432522)) (node (lf 97926681115943860034904068) (lf 136351656640566) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457250336) (lf 125351842578518) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 7674521151578461880332) (lf 3211559) (lf 3211559))) (node (node (lf 15369281699) (lf 819740897712504856) (lf 15369281699) (lf 15369281699)) (node (lf 15638077641) (lf 917610) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 1130496975025029142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 7305604289999667413014) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 8191102048734865047574) (lf 1106053)) (node (lf 1035927981531652230) (lf 15301640216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 9150485875051465343020) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 1130514567479771162) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217805837) (lf 819740897712504843) (lf 999890383049900064) (lf 42334217805837)) (node (lf 105564995961004) (lf 94568469331996) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085524113) (lf 1008906379606097974) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 1130511271360757822) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1008900880973791243) (lf 8191237165519779430438) (lf 14161207443)) (node (lf 106115691372703) (lf 1035913683047989276) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321755) (lf 981896876067078220) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 1071950178929688584) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 116554004594699) (lf 8560181067388035842110) (lf 6375596059)) (node (lf 56630151028807) (lf 13422690376) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 1117015860944126048) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7231889365801174908940) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3408249) (lf 7305793441184017317910) (lf 1089541)) (node (lf 26941055131661) (lf 105558888153112) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 981879284283686956) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 1130494776941264932) (lf 7584194661) (lf 7584194661))) (node (node (lf 253963) (lf 11543085067) (lf 999906875724562464) (lf 253963)) (node (lf 12349489316) (lf 7379472334386467536924) (lf 12349489316) (lf 12349489316)) (node (lf 1744981) (lf 8486457142587358347328) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 138004682850378) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832447000599) (lf 981884780365135883) (lf 7674728333653995716650) (lf 47832447000599)) (node (lf 106115624272048) (lf 9150611967044938924060) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305037) (lf 116555749441620) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 8560145008904202862600) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293657) (lf 126452897726550) (lf 8560289158177139441734) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 14227947604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1044961022799544484) (lf 137997836353544) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3260743) (lf 936849886958714892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 765696601867157530) (lf 13221798021)) (node (lf 792728653582860428) (lf 1008918473160097816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 8043645207327418089526) (lf 6376005711) (lf 6376005711)) (node (lf 62129722695761) (lf 1130517866820010022) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1433759) (lf 704523) (lf 8560054952304818077732) (lf 1433759)) (node (lf 9076653869361651826838) (lf 9150404801462079504412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 8412634141893413404744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 892989) (lf 7305586267904576503816) (lf 892989) (lf 892989))) (node (node (lf 1269787) (lf 981890277923356683) (lf 1071984266475012144) (lf 1269787)) (node (lf 14161633475) (lf 136350985551916) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195679) (lf 1008926169741606998) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 8560226073697495678984) (lf 3391773) (lf 3391773))) (node (node (lf 12013854883) (lf 1117015862219309152) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 125359358771296) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805324288167) (lf 1130494775330652172) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375445) (lf 8191264172823892541452) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79174032212100) (lf 109960223064088) (lf 909828290133966874) (lf 79174032212100)) (node (lf 11745452199) (lf 136347495612440) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 8486457137089800208438) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 855780694075883568) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 1138800) (lf 1071971071529975844) (lf 11879456909)) (node (lf 1414164371210584090) (lf 7822338307344378200092) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 52232909840411) (lf 1035937872975020104) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 130851010773000) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521691) (lf 109960491778120) (lf 1044943977549987910) (lf 51129505521691)) (node (lf 125907840311491) (lf 12885606464) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321425) (lf 136347495776342) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 6272586616372495335436) (lf 3195179) (lf 3195179))) (node (node (lf 15369281669) (lf 981870486713761816) (lf 15369281669) (lf 15369281669)) (node (lf 8560226109437932765320) (lf 7822239236948668891180) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 57731273498697) (lf 882787998188994582) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375457) (lf 882787994900365334) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 7453250300183650320406) (lf 1597573)) (node (lf 7181017131) (lf 16643981336) (lf 7181017131) (lf 7181017131)) (node (lf 51132458688581) (lf 918828889097732140) (lf 51132458688581) (lf 51132458688581)) (node (lf 59930564976683) (lf 138004682457114) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000834017453136196747268) (lf 85770967367708) (lf 130853695258656) (lf 81000834017453136196747268)) (node (lf 105564995944592) (lf 112160655638556) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 9150611981338590085174) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 1130525565012131902) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474323) (lf 94565516541963) (lf 8560226090190170095654) (lf 14295474323)) (node (lf 105565935485086) (lf 8265123215508996046876) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321749) (lf 1008918474234003532) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 8191147077034557440008) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 1008922874092453972) (lf 1071984267414536254) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 119860458373196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 125351842627684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 8191120057635816423436) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 8560172038198548529174) (lf 2483134469)) (node (lf 33538393350181) (lf 1116998268757737496) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1026915280154820652) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 1130512369127571492) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 12214951990) (lf 999907975236206624) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 774704904928591900) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531287650685304900) (lf 1116998268757917760) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303956299961) (lf 138004683014238) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84023517546408279848181766) (lf 1035927978913873974) (lf 130854233178160) (lf 84023517546408279848181766)) (node (lf 140750441873584) (lf 100067101294636) (lf 140750441873584) (lf 140750441873584)) (node (lf 14832738461) (lf 981901274516242516) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 8191237149027105013768) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919787536) (lf 136348502523990) (lf 8560289163674697580624) (lf 87046201075363972919787536)) (node (lf 40136939708425) (lf 15033172054) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 1130500272620437512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 7231979437793722482700) (lf 3457353) (lf 3457353)))) (node (node (node (lf 319495) (lf 3506559) (lf 6493992588950267789338) (lf 319495)) (node (lf 1062946280693858444) (lf 1117004865827602456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 864791191529979958) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792527921232) (lf 101166479220778) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1187857) (lf 15033171979) (lf 891813892295540772) (lf 1187857)) (node (lf 136902151184567) (lf 8043645193033766928412) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950549) (lf 9150539933640156676168) (lf 16711950549) (lf 16711950549)) (node (lf 2056429) (lf 6493947543058389352456) (lf 2056429) (lf 2056429))) (node (node (lf 6107127827) (lf 105560230330379) (lf 999903583229689918) (lf 6107127827)) (node (lf 46734412161093) (lf 116560447045686) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269275294) (lf 119854284357718) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178785) (lf 5682272791614206427148) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 125353654616164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 136354475212896) (lf 15638012103) (lf 15638012103)) (node (lf 135805726941383) (lf 1130507969470382092) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 1071971069919363084) (lf 3359063) (lf 3359063)))) (node (node (node (lf 109960827576454) (lf 116557561364504) (lf 7674701303260138422298) (lf 109960827576454)) (node (lf 16040452263) (lf 119853881704472) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 981884780365398070) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 1130517867491098672) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 16644137080) (lf 7010555472807673069606) (lf 14027202705)) (node (lf 4362575917) (lf 918820093004709916) (lf 4362575917) (lf 4362575917)) (node (lf 12765561280206010400794) (lf 1117002666804641864) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3187075) (lf 1071946880394756104) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 112155958018059) (lf 130855441203274) (lf 85837127663781805736280076)) (node (lf 125908377215173) (lf 126456722931776) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821457) (lf 1008926170412744794) (lf 17248821457) (lf 17248821457)) (node (lf 3244337) (lf 1071941383104970764) (lf 3244337) (lf 3244337))) (node (node (lf 56628540203047) (lf 85769020735512) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 7379562415175108132908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 1130525562327777302) (lf 66528037642341) (lf 66528037642341)) (node (lf 3514795) (lf 130851950297110) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p35913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0e11286df01820314063831f05264b0c12d92c784be4b160e7822ea587089406280c7063e0a4c741832524f2032406082310dba1b3c05280f901ea103c75d8e35067e374475b928f0582016c0458e5b04ca4a0a960c4150d9e489c21c84371d623aa475d834307764aec75f92bf88d2158295ec8430f614aee22a8061032e02fc39887350dfe1c1c3e787b50906150c1cf52b982c202fc3a792b7908a1cca112c2251d294ad63af81baa55b041402e92aca4631b7491852b38d9e05ae047816aa5630c8c139833e9b5f1a1c33d806500ce0b546d752af818a0a52147c05b01de4a3c1318089051e06a40d281a11d7e380470f927d029a041405f92ad8e621ccc39a86ff0e061c1c3af874f0e8206ec0b0854302790a3e131808906460c7c16182c1064a380472d814d038e0a3a3c0c1a124d51c26147814d1c0211de0858142851f03bc947805f03721d7c3b187650dfe1c1c38487310eda1c7c3c080bf040601d4036828f0b7a0e5c23b803d1d623aec2ac8ea8a557017c100876d0dfe1c6c075928f25560534001806ca557017c0a6813b04024aa63a188230ee54a9e09d806d0e7a4a96421871a844b4aa495382db044a4a54738831f018a0a5495252a9844a4a54738827325494a9e11292951ce20c6c19892a59d0608cc15a8e44a54710541ff52a190ae20b294fc3311d294a560489294a50310dc20752158126485248dc70b0ee908963678b4b044a06a475f86f38aa22d22112cb5311724a547388223044a246c5a786310b0e22cc45a88b70d9e2d2c949830525020c6c18f82b9018e09f41398e5b1d0608043b887070e6a1bcc05f80e501d6379c6e8929d808a01da379d27d07fa1bcc31188592537212c40c52819d2a0c945a988b9252a39c411188b3116e1b3c5a59293066238d4741928301de3aec944845124fa0ff49408ebf1d6e157424a840ea53303dc14c52978eea02fc3858738a5171b3c945529584f208aa949d28f1c694a461f5807ca51f0624367818b031a387c700928d811e4a2a05dc0bd017630760e38200863b0c74700491b923636bc60e528b822605ba944c289250f02fc3be928590861cc2941c6cf01e60a243be86ff0e6202fc229845524e54a0636780ef05121df43c086ff0e121cc43b280bf24fa3afc2ae8563037a05c4940816b1c3d4a060b881731bce49fe02680aca4fb1b3c22e845b24e73ac49138eb69b5f03440698322983b49cc6d786830cf60c1460e827d16ae47842f885e716aa17e45a84c1d923649e419181a51c0238d460e8dd1029a281293dd2751c89307660e8076a4f303140638322a4ef019c13e9275839a0842939c91b06360b8474a407d80c601f248dc91b0dba19ec93982dd0d9949ce48d86cb1d2949c6033827d039a084a414c6610e271c4c414491b92362d5c2f8926f860a3042918c0c701f630ce19f831e983b1b7c3418049009616e2608c6990dde477435b491b8dbe1a0c2d98b5724e2304476086df0d0616cc33d85f9123617941e9923098231b3c60a8921189230dc1be837324de308248dc6cf1822246c6228c3306fa0dcc9378c1ca4e33b043028b5480f3012c03c526f88220fec75b526d88ea1112935c6cf24d3023c0b751e18d324782933c2c11d290c761618e9486370c7406b831a8f17036418f47178e2e1e2a0ebc1d703b21a3a38ac715107d499629181b10ad905f60ad817c8e3320d438c885524c71a64378471190721c443ce832aa4ab06a492a831ea4c31ff438a87a10659497e36c832ca4bb074401a47fb8ada1a5425287fb0fb612f292dc1cf009e07e292cc6a50de1495e3cc878590ae1e1292ac0db0abd494e3ec884b0ff1494634886baa49f14c4374524d826e0af2925c7590fb720ec3ed474b8e2a1d2a924c05303f11e4e3f687ff0f25491e3eb87e590ae1f92922c7110f120af2921c4d724831f5c3efc8570fbd48fe01780310b29028e29f80a3030d48f6355923b826e136291cc68323f148de13b8228a46b1adc919c56b094320e441d87fa8933126406484a0a46318145a1522f8d2a129425d522d803600c41c5522b80c603ec03b522980c60fd403e457b86a215ea913c09308ce0d4420952258eda210c3be5223818a03242ae522180d20eba90fc7b7243b208c3a1521b8b9617543475219819e035401a41d38db6201c41d884c83a307440e9868ea42f01a423383aea42b11a4209521388e20372908c1110969483e29b844aa41b018c03b520b821604aa904c537089d0fce03183f300f5481e32386e8a40b018c1f6807aa407120c3d8920190861f3a2bdc09308ce102a2bac57b0aea1ba28ffcdc909ee37322adc093069647fa2acc46100d20f441a483b087cf156c06c855880f3018c07e83e700f147fe218845f081547f636d832b1092212c3cd51fb83ee07bc01a51f98a7e1ba28fbc4f90db61f948fac857108d47ce13d822aa3e31a4435c859f23df20dc402c84b100947b632391eb8a6e1ba28f4c51b07f613fa8f3c51709f54796247849701b9478e34886990bd617c48f0c6b923bf1bbc8eec83523b7215c42a51d98d221a7435d51d78d1219fc2f585e504fe08428eac69123a71a7c35d4ae985f20bf457451d1895a12bc01a51cda39a473e31a8beea39b07cc5aa51cb8c760a1c33251c985460c1c17c82eea38f145c2a191c5895213e235bc6910d6d) (ReplayFast.packedGroup 6 0x4d145e286a30aa21bc442a8857106a476416e8bf0a6c31a4434c86bb8d76129c28c8837097a1f6642587d88f1b4a7c5c0878d268b4cc4707478d86624d949b0878d26894d9647582fb05fa2d4c55692cb0142029c03b8a1b029a4cc46da478d8d321a443c68857106a1aea94fce111c564a2c6fa929f11d6286c0a68dc326c703ec96d5361a68e0b6c5b5529f9c56384436e833d1cf22e0494f8231269e398c11b93491bbd4a7e73c83291c221b7c5a9929f2692096a94fce11251623bc343867b04360bcc3ca87a510c23a8c377827b0d4a4a7c16c8b6aa6bf08bc731535d864a31729adc30b18114d661988e0e98bb0c441858c5ca6af4bb49aac5bd0c954d4e351854d0de14d3e047934ea6a30684191534f845a08ac01780d724d54d362fa91f0a517067c9455349811e1b3c9a4534b811e1b3c01c8ddf269304340c1816ca68f0a8c18882f0a68b0b845f8534385024d0623286508de71bcc0ac5231818a48c2985c049265d47fe8ff8db48de70a0498586f3267f11c432846f38d9e3a443798b4aa67b119406e52e184c60994723475380ba39b473392e103361d4a99dc34700294ce69968322a62b117422d9314a66f06941618322a50303d4940533582b24cce1408650a66304343c0527f818a032c93f532f80c601dc0648650a6170564140930b265b0364328530b82b20a0499683229bd74c2c6f4818b1bd54cb616d831ea4530124914532b8aee1572994c14d00d94c9e3678e69244e399a147c09104f208ac117823103820a3a987c6cf081e4c3c20a803901354b3e9678c1ca64b20cc3b85323834a0b0c98e53218ec64c7e419871ea63b01940a4531b8d9e37249138dc6a63303d403b5317829a06e298ace55244e394a969c05d017e4b4c0a0531390ae1e32988c0d906454c3e3678093244e103c6f084371d594c3607780eb1b6d4c2e0c681931c054a1e422872885174a1c1455309857230728fac6790db647d441653078de24c1636d91f510a94c0e8ed8802a603167c950c6792542200a97fc04f01591dde3b788450eed4b3e9678770a5fb11b497452fb831605cc05f809b25871cc44218726a503023402280ac8e1f117c940470b8f7602fc387873a8dff1db43ba86ff0e161c6c3dc92c2a5f31cd405f4707817e1cc439a86ff0e0e1c6c3da92c3a58601c297bc0bf07421cd497ac8330f694bce125822aa5e3017c0308e52a5df070411752ed838e080a940c08d0d9e4a02975c34709aa0e92974c6cf0ac14b9e017822ea5cb017c1008c1d0382397413c822ea517023c94552e3a44e3aba970c103020a1e0470552df9c2a489c70b52dd80da000c09d43f380920fca96dc04700ed4b6696980bea5af20cc3a052d580ce01da969c741259f20cc39a47838e161e0a966c193032e37fa961c00707414ae604380891c154a4e421873ca50b017401d80e9029a01b4619c0bf250a1c6a3a9c4d502811c0e4118752844b1b740628c3282b31b7c1128703011a056418e827d2526096494fc1d5045d4a4e18e92671d294a3e19281b8a4cf0cc4912c2c106350c76949831c9b5f0ae419292ac8e134894144431d82b2391472d81c300be1c0c04692c3044a0c747418273049239c4044826924ce1c24191831f05720cc41008771106636bc39a80dd08a202fa384c2250e06092473882690112017c0d48ebf24fa02fc39a87070ee2307415c8708a4cf1c0c71a92c301d23744022920c8e134a7c18d431d82b2391472d81c30e06023411282310dbe0a0c12c8279045e00bc3c08e1f010e0c7414780ef1c690c7613c8703011a08bc01292c308a249f406e81a91d7d0a3e132805f017e4a2439a83250e0e0c6c3b882b90401056638182250462092c1278e711d0602241318159031206a40d28ebf1c0238d493e805d01de02fc39a87070ee2499c72d9289183a0c9415c831a82b31c0c112824f0dba056413e8323063e0b0419f41599c6a1c0c112824f1d061c246e880eb049639c472d81c700be0a3c0b892b31c3e013c961808d015e098c0448231251e0c7418d832505124a0c3be8ebb0dfe10fc21b86fd1d523adc01e834502b20052952d2a50ed9499e033827d039a499c10852ab832604ea147c28f1c691c26381804f00c64ae2147c28f01a61c249668dd08e131c0c112824b1ce20a3c13e8e5b038e034c1278e8304c6022418e831b064a1c2218ec703044a093c741824b1ce2071c13182b925560c72966c703009e4ae69618076a55b0a2491282008e7f210c3b6428f8e0608941278e83049639c402792c30dba0c7c19f828f241a3742381c70301964b3a381cde7044a4b2c71a80e304e6021436f92cd1ce2097495c92cf01a206a40d281a11d7e380470f81730e0605349694703820a017493e928f255a02fc1348e5b04220ae409d873d0e7e1bfc381875f0e9e06ec2a38160a59f08949658273259d4b4e6e892d180a648aa95cc225259609cc95c92cfa53e0c7a95ccde7044a38d401787811c3e05cc9668e710dbe09740e68e5b04d2017c01980e3251e021436780d9035206942098ebf1c023adc93e810509ee4ae2966cde7044a4b2c71a80e3251e09cc04282310d9e091c1178e45005e00cc01f87811c3e05cc04c87270dfe1d34966831f01b206a40d284131d7e380475b810509ee0582966c225253e4b2e36f92c984b6097c04882792589)) (q (ReplayFast.packedGroup 6 0x7143708139030e081602d814d031208649c9873d10861c6c3a188230ee60534074818901b2035c02d800f00da09941348005007638ec10293a90b7a19547384219829a03a409c818901ae003c13282691c1a4ea470541c58dc204e40c38171029a03a4096818901b2032c02d86cf1c0e021c08293930e7a1d0c3a08843104620cc38d87370ea205840e28e55244e103c38784391ca6395c72883c3007a01ba0e2c08703121a1c33d84f71cb206a416c8e4f26ba0c241fe80be82734bbc9b881a301b2035c9cf81c5040e38e409c42078dc21b7404480850116388c6ec8e69264e1c3c26a85811cd615a44d8413982724e7c06c80d70ca239c209cd37103420624065805b0d9e087409c814d1c5238ac9de826b0072043405f816d0e6205c44218727013208ec15a8e208273087409c93710342062402d820700064d2c09d826b25b1081e10e81c502724dc40d0818901b2035c06880cb00b61b3c103816d005e00c4081841302761d0c41187370f6e02fc13582131d363a8c2de85e125d63a62103c06b04321d140d082191c5a05c40e2813926e2062402d80bf0e621cd41d188431066081c3af8741046e04fc14a8e269c5b09ac1318e78843305c40e281a10312036406b805b043208741d180bf04d6194475143a382724dc40c4805b0e621cd442188330ebe1d0409f93bd052b15340dd421d81b2035c93a421982e24e7c0ab84770342062402d86dd012a03841038231043a08ec05f873110861d7c9c68295056a0cea103c0e1038a04e49b881a103120364068805b01324e5c3958729077220cc42287410e6604fc05f84d504d63a6475185e1076907160d180d901ae194475f4139a6e2081c0d181a10312036406b80d10196016c36782b91c5a396474f8e33273e03a40a68e6d011209ac71f8e4300760714942806d0e36210c3d886fd262a3ad491384131d5e00cc1a0834b0432005475385bd02720efc1d1531581b2035c22c8eaf1d7e4c3e2f086549c5b38b4977c20725bb036406b86511cb54a9e02d803d079601ba93dc6cf262938b606c80d71c5a38e6328927c9c5b4dc40d0805b1c5a1ec4421871b1c7200ec93d92a71c5549ee71c803b1c5a1ec4421871b273e4dc402d927b1c464a9e0749328a4f738b43da88330e6a062406c80d700b6022413580bf24eb03a49db4e399c5a1ed44198735057206840c4805b1c7e38e471e8e21011209ac07480be9c734e7c71f8e389c5b38b49cf82b926e206840c480d901ae0344065805b0d9e0844017803302da104c0b88e2f1d3639a4074814d011209ac05f873110861d7c18681b89c7f035c06892749c5b0ae49b880d701a2016c71692a70b7a4bac93d85e124ea38fa93dc2b901ae034493d52a781b2035c06882190caa07347224e2d81164e7c9b881a10312036406b92dd0caa022c9cf805b0b7a4bac2f08e991c5a4a9c73352dd9d4638d473892a784d64a12103c20726e11d16074930d1c4d003e02d87450fea1dd4100800f000a4a9a103d30f0346062406b80cb00b64eec13693bf040e38cc0a687450fea1dd460e820125de39b23a2c05b0e461d1496e53bf81d203849ded3491ba9081e9dd826d261e062406c80d700b64ef441187370ee60804103800b0b7a02fc32a927ca77b4c3c9df93bd2783036406b93b6a77f4c3c94581a10d0e19ec0fd82d90d9e2d8a9ddd30f0342068c0c480cb00b61b3c9a58e2b1d3e03a40a6806d0e361c7c42188330e7a1d8c09d813f020615349dd53bd8eca1d0c0c480cb00b61b3c0a6813b027e040c2a193bb82da05c40dd53b9849e0a629dbc6511c694c3e9879370a76b031406b829ca6e3035c9b8530f8342035c065805b0d9e0aec9a58e2b01d20534036871b0e3a210c42287310e524c3c05c826504d239e4731934f275208bc1188ddf005e02640b8816ca61f068471580e903463a7c0c480d90196016c3679349021a377c0b6808502e202fc22d845708ba4c3c74d528f9cf20aec6f842958312031406b86df04ba38849478294a58b09cc9a852b7802a02fc95b87009c7738ec72e809125894ece9d68e1e848f073c12353b181b6127a9d7c065034e05129d6c2eb1ce11eae41987aaa7571e5c3dd53a9811a092411553a788a2396c9d2c2750ca14b0e96180bea7471ccc05f5201817e121c9008730a7430bac73c539f81224de29ced37b065d091e048824704594e6e99081b8a7330b0419e539780b6038404c806f272b4c7c3955393820a04ea9c8c5170952150c27d536d80ce4db29c7c1a104e60c7a9b4c69126d14e361388295018a4e129c5c2f906160caa9c4c26f045d4e1e42c878f90961e3a96bc05b01d206340dc813b25ae1d8a9c2c10d24d54d8e0319362a7070b6c16953818faa4dfe3cb872ea6fb03dc1278294a5ff023407b824f25fd4dee41c879ca6f3075413b822ea6e34a2c9b8537784e2084235cc6b926eb1b6c41b884b10914dce06280d125b54dc606c936f8ca2380235dc6910d751c5638a87dca6db09c493a44a1894215b29b5c33106354da634c86b8a6cf21643f3c84b0fcd4a7e1ed849a907320ec41c478d8e7202fa23bc6dd08ee0c14185831117022dac16d833a88ef4a7c23b93311c0511de3c6929f11d64d9c9b481a5058611da9b4d3311bd14d9e6f99365a516383a9a2c7e30ffe217a3c6d29f0d9e2f443c683250636) (q (ReplayFast.packedGroup 6 0x9ec7538e63038a39e40708039046e4aee9618098a52f009c06e47298e0a021c37086cf0dbe1ca4049846b081e104c20a83410696113c04a8eb504c20a0475392bb26953ad69de87289c8708cc37947298e0a13dc110815f02b604e49b78e9b05020c8c18f82b9064a0624717470589ee1b3c17592fb004a008401380d301aa08bc94b422182be057411082251d3e0a0499b8e90844b021c1758e6d01224de413d93bf045e396475a81c1039e09b4721803b044a4d0475c422580b603b42298751017e16f43998655108a11bc380933b1d5d088603292fb04424d2c14093c28443019497d84f702be056c0ae808700b61b3c22e8225265211d423293431d4e3a6c07080390126103c20984150682026c3958729106621143828733002a088405f532989ee019497d86e10d9e1b7c994809308d6103c209841506820d2c22780952786098414093b31d4d4f0e27b9329277b11ac32853299d360a049944225844a11949dc93331cc5089603281390dc21b3c36f93bd012611ac20793bf0826398c1a58281266e113c06e80f704494ef67348e9b04f24ca699b8e8aa5f713dc0ae808705d64bec994809126f209ec11781c1277e3aac9de84610ca14f0607c825ea77f024413d822f00661b3c2358412a77b016c7558eb31caa11bc076845704da19549d3c5bd0ea14bee175815d08ba13dc043805b0d9e4e9c23a8465277239a471193710126103c0748039082a4bec9ddc2610ca14ee623293b784f619429d3c45d09ee021c09c86e10d9e1b7c720809308d6103c209841500660d041a5844f012a4e9c9d9937104f608ba9d9c087257703b41e192baa74f098413380dd045e03dc72e4e4180b638bc7348eb301d202449bc827b045e0f0c72a81cf04da39049cbc0bf00764e4e39a931f00e14e3675f84d51c013a9e74f8e9d1bbe13dc75353719cda376473584f70e1e39a239dc73b017d4dbe6ff84f71bf54d7e73382eb1d314b7696e8ea2a6bb4e7c73852738d9e49ca9a5c6cf1d323a7c91384f71d354ca699384f71cd94c5602d814d02794bbe1df8070a5c7031406b8298a5bf13546fd52dd84d639c296cce7125af05641758ea2a52f104c73452018ad24802947d31f0fa51c1e1e2805b0e0d4a1626a92d28313053496b413983124e7c06c80d70ca2056409c93b31d4549ee75884591d6d49d639880be9d4f1c3c74d4e519c5a099c731418981b2035c328818898674ae470581c70ea11d9e367845b08ba4b7a0e2c6cf08b6117474d92271d3106260e281a503121d1672d826d1d45062661981c5034a1d1409c818901ae032c02d8e1f1d463afc93e8087017e1cc442187671ca239c4117822b0382073c1188e450076078a728c1391c7f0bac70f4e39a5c63ad2619c0e91c691d4694b82028e8b069c0e2c1c501b2035c9b7473d909620bc33c41c5838a4f021d7c6cf0622315a0e2c1c501b2035c184c65102b1081602d8744838b07140a680e90272062402d820506120a541d78e111cf204149c992d70e7a05c40b988431c72377c38d806f25fe00ec71e43af861206240a6820501d209b40074309840a04e40e2814d01d2035c7038e4f020a0c2496b8dd702e249fc1d782eb1c8d08160e2820525b91cb606c871f81ae19421d7c23100b64ea41258e491c6e099c01d828900da4c7c3bf43098272381c04381c5029a03a40c480d7019605cc0dc876505d6208c723872d045608c401c8098840b04e40a680e90312036406b80d100b61b8436e82bb1c2239440438105040a05c40c3830903720cf43b18765275220cc4118e630e0a1c7c3a0873704d204f405f875100de00541dc839506820ebc74c4751818a035c01d93b91c79081609c82bb1c22021c72880e9025a062406280cb00b638e43a88e9d1c7e00dc01c803b007a377c71e8e97015a02bc97f823108724a3c74d826508a64a220e2c14d01d204b409c8189018a032c02d8325038a0ae418d82050576384404383091c7239443a88e9d1c7e00dc01c803b007a377c71e8e97015e4bfc21c928f1d3609942298c3300e938fe09c8e11020a021c0a680e901b20344065805b0d9e01bc38d88430dfa00541a084131d360d141a38e971d320f4c1d747519c7204e47088105010e04b40d5814d01d20364065805b0d9e1d44037871b10861bf400a834108260f9c74d85631c7d1d4606280cb006e00e401e8ddf0ea23a5a71fc1391c22021c074818900b601bc38d871f108620cc37e8763002a06ec1a28e3f1d2d394606b80cb0382071c9af4e39825a04e40d586cf1c7138fe06280cb02e6377c0268751887e02ba184c13905720c6c15d812d0356053407481890d9e05c418481bb0ec620cc38f87511c730f9c71c85771d3938e61dc80d901a20f0c1e48e991d2e38861a483ae861304e415c831b025a06ac36783088ea305343a1c0e90747016c03a43098ac60f9a102c325038a0ae418d830d1c9d0716192814d01d204e40c4805b038a0814703808727261cf43a1884310461c6c39b8309017e0e8c71b8745807601b21d1c0e9018a032c02d806d006e00e46eb92ff015a392412592e0861349ec72c81a91c9e0c9c9d38e48840b04e40c480c501ae0a54102829d1c1908160c48295040a0534074805b27261cf4421871b276a376c01c806c852b05340748265001d08762de8654843339c41238e44838b) (ReplayFast.packedGroup 6 0x135409e4e8b8e6a20cc3da87bb04e24f826abc4750dba1b842c086cf1c4637bc2b484d51aad3a1e3dd81391d1606540c98e871be93a2e7458ea30f764e7c74592dd27a53a1e7438067058e4ddc017814a9d171eec9cf847108de3a34745935e9d1b06540cb8e9e862711d437086dd0ad216041894e8b88d611c43dd939f010e016c7468e8b017e38ac1358e229d1b11d43dd939f02ba021c02d86e10dba160474580bf062615a474f826b1cd90c4e3678d7f04460c4c7314e8b8f7609c4730cea71bbb1cd441987b525f64ca49ee8e9a8f771eec6ee8451061137766ee87bb061309cc1844e338ca23a8a6f0c13904e60c7c1988e289bbb37740ac87ba9bbb04e43dd8273063e0cc42328e8d0f7611c46f0846f04e604e418f83311bba3a226f0c1971c6537763dd827302720c7c1988e4d0f7611ac1398139063e0cc40438de104d23a9c745834725f609cc09c831f0662057404387b3108a1f0c1ff841d1cc2376c6ee4de1827209cc19182b900b602fc39a88330f6a1dc46f09329002608226f0c2731d4d1eee6f093ed0f76378474e84651d45378609c86cf1bc211442b093c8a7971b3c22881390aba15dc75653c9a79249f475f53c988a24e926f0cde10f764f2a6f6c6cf02724f242ae4de1832a021c02d8de1274a37b26f0cde127d14f9675884611d754f4e04393e49bc3036c0ca87bb010e04e402d846b08ca11bc7598eb91cae3ab413680bf0e6a20cc3da8ea725d64f7c6fe47bb9bc21eec09c86cf27a615829f3c8450f8537866f0845108aa114c9d292729bc31eec09c86cf1bc21582207c093081d4dfe02d83c326fd37863dd84710e8a11c49f347bb8f76378471c93eb27db4e947514e398d9e115c2298e38a7d737849d293e98e8a4f9e043819527cb016c6eb53e380b602fc39888430e3601c400287509bc31eec6f08e9908de3a8a6f0c4510f760574043805b032a37b40ca845101b6033c043846b08de3aac729826d017e1cc43998843108a1c9c3e193e307fe001c1758e671bb608ac6f0823101394f8e20e8de11bb60bac73347bb8f764e9475187bb274a1d1422a808700b6065405f93a502854dfe1cf8341068e4f5c75b47bb8f763a7c72781971d46036c22a815d010e016c2358e9b068e4dfc9f0cea725f54dfe3d987b5108a20cc3e1873507fe02fc20e82691bbe376c73147bb88aa021c02d81950f7637b63a28dd7817e050e17581428f77065406d80d5019e1154043813900b61eec9f080bf04d609b472c8e4709aa08bc6f6802f02891eee235819501b6033c1e18455010e016c9f180bf04d609b47208e47068e376c115839f1bae08c43dd841d26fe4dba9f1c05b0e6a20cc3da93dd073d4f8623580db08aa1cd441987b527ba3a9c99453df81aa042c0a253dd832a021c1a382eb1c8138069998ea282bb1b3c0ae81391c0215829edc157031637ac71593d9859a0c8a9ebc6cf27ab024c2094e019c0205749e9c4711d45380670080e901d6389c9e993a51c6937567118ddb1ba937966f28ddb1cd54f4e70080ed257e05729e8c3c909054f3e04986cf08260d2c013840f0dbe09c494b80dd01ee4822987c27f261d4f361388650a74f016c9d3533b832a021c99d48199032212c42c86ec9c030bac70053cb82721b3c95f8560a79315dc75d52bf88c611c475d4e0182ba4afc70052f381261b3c2348413069604e42ae840f07f20c140ab86e10dba4c9c7328455077e39c4735870f277a12446ec818704ea388c19e81731cba0c9c56c52bf8d9e04e495f4e4581b61582700c15d278a04e470092fd24f53806738809126f20c143a28195010e04e402d86cf017e1cc4421871b04323ac42368560843304e4367821907863aec231932a8433024409c805b0d9e01c401c803b0ac2379c72280db25e5050e39a88330ee239c404893791cb60c143a2813900b6086413781c3045e0804012802f05720aec0a18e00a78f09fc32853c58d9e04e49e1c4710ac1003e15d800ea7834ecc7558e6708a64ee475653b388b2115473493b91d654ea6133826d1c914e4e02d8e531cce024413d822f0382080a720ce69277239029b8c47127494cee08282bb25a5376e13793a882bb05746ed8ebe9c67062c71952c181920a726edc15d1bb63a8a94bc0930d9e4a5a6edc2eb1bb54a5e22f80ff252e104a6edc15d1bb63a8e0ac8ea29bb74cec96080db04c24dc4137939301d603b46ed870f1cfd4e4e0ae86cf2676489c0498413069649f40cb808700b602fc39888430e364bbe02d8eb11d5200f4977537182ba39c2960d33b02ba4dc49ae92c0a6e3024c09c80df01d603840769371045e009406e845f1cfe4ea46f252c182ba0c143a2933b24fa065c043805b017e1cc4421872725814dbe01c809ca583024c04381390d9e39c4115822f046200cc0e784111c8a1054960803b013a379a99dc4f702ba3ada99bc05b1839088602d8220a5f7114c02d834725f54ca602d92fb87860e8237fcc1d1d4e1bfa75ac0bf0e6a20cc3da83a11d4f16f43264ddb81d603846ed472981d611742df87068e0b4e4c05f42258f9e1212110d3550ea1057e048822f004a1b7c048822b045e03740e793c082bb05740ad815f04421c143948281044a3a7a394cdff0272089474f8323063e0ae419281891c651c160ad815d010e016c382872908ea3ad413082750502)))) (q (q (ReplayFast.packedGroup 6 0xd1c1f28308843b05243a087450432033c06d87b11ce1052603a87410286021c37f8dd7043a38b417581491c9d087603a87410dfe375c10e93b71cc5087610e80750e821bfc6eb821904ce4edc9938e4708e60ee4043805b017e1ccc42287c300ea375c0ae86510c96031c9d387478936004c9514741832a062c71546ff8dfe1d040a18e2d010e016c05f874705d6393a3a3c73510661dc4232805b26ad1d0603a82eb1d391bfe0ae808700b61b3c10e846527724eec7318195017e11cc39983b9077e211473287c30ab64f743288e41018e0c261ff84150935087610c80751cae39ac74e826d012209ec11581950ea508660a18e8304320c1403a81431cfe1194700421982863a0c0a180751cfe4ee41848e5c80eb01d422a84531c724f1493940758432056410c8d570f7604e4367821d04323a8c3a0809104321d14043805b017e1cc4421871b00ea1bfc75880690f7649cc01b807107720f247108ea8806f021c02d80bf0e6621143e1874f02ba00dc003800300720ffc0b087471bce10540b8823101651eee10c87bb1aaf3a8c9cf87408f77086403a8eb108da3a3410c86ff0e8a3a8c06d80cf0e821ec6115875384621d1e043805b06164a223a0c21927591bfe0a18e83043301d409c821905020c8c37f93c705823a2237fc1430dfe4ccc09c828106460ae4043805b08e211bc7298eaf04ca065c14780bf259e399a37fce7b08de4cca10cc07504324e7c9e3846f26bd086603a81390d9e1bfc10e807504321bfc04387411c9e4edc13281491cc51d0603a821904ce0bac03a86ff0c9616f4328827b010e016c05f873510661dc49c984730ba20f3473746ff810e016c06d847108de3a347298e9904da02fc39a88330ee23a9c729805b25da4e4a10cc143010e39e473d819508de4edc9878e5d1c924ea40a4c1c7044101d603a815900ea3a8c03a8149273e4eb20a4c0750432021c02d874502920c7405f41498e8a0f0c09c86cf0e621cd442188330e361ed43b8937f0ac24e34032813900b6396c9c68071000a080415c814880eb08649998219278e04e43678075043b1584746407584320f0c0a180870272016c10e8e2d017e1cc439a884310661c6c3da877105d6393c9f18c1d00e201d42de82b9000e19541cf80d3026e05246fa430982864e8210ec143061208749d482651c9d087610c83c3010e016c05f8473277e09ec10e8ddc88e7021c723935527c50c260a18e791cba4efc13d8eaa843308649cf92d90432036c09c847106123a349ec92cc861311ac2388219273e036c1e1814302ba04e402d86cf06120c8c15c82c1059a11cc3a082630dfe088c6ae47418786021c02d80bf0e6a20cc3da87411bf63a443d892de8dff3a0426a8df088e70e4c7368e691bde0d1c3a984d50e8e4eac1cf430988d6036c0a1808700b638cc2358219273e036c0a1808700b6398c72e82671aad08661848219063b0654751421986120c7496b8218863b0c743a242198dbe050c06d80cf08ea0c24738822b045e073c12f80330726021c02d80bf0e62210c38d86ff043211ca37fc3930d9e104421c92ee8613036c1e181430272016c2388309017a065c7468e591d020c7c191832505721eec37f8e6c8f77036c067822f0456070411892ac861311c406d8143010e04e402d87bb06460ae41848e591d02099405f92cf1c790c260a18309043638dc71dd2e104d2392271bc3090272036c3dd8323057211ac043805b017e1cd441987710f624cdc72a47b1810e016c05f873510661ed49f0430981b61eec23580cf0786050c043805b061208bc01781cf1c7a38ec1328e551c6e00ec038871b10861ec49f04e3b81b603540a1813900b639f471d8347007601c438d88430f620e7c26a81451be138f606d80cf078604e418f8325061208ac118805b017e1cd44198771251204e406d83230572033c9728e4886133974723826506111eee23580db019e0f0c0a1808700b639843dd822f039e3aac7278e791c7a09949cb4eab8286021c02d93a91aad398623580db0286021c02d8e339c5a355e73080be8f77036c0a180871cba398c723826706133a9c9f1414382721eec138814308a20c246ab865124fa04e475f92fd2795355e184845104e20e4c22c845d1aae4a5c9d2927a9aaf1b3c75c8eb3279e1572184c4510d9e11542298e3924e6157498793cf1d55050e3dd82710272355c18481430f7609c49cf8e330ca24b62756ce9d08c23a62719d3e51baf11942378eac8613375c1848dd70f7604e41388323059a0ae40a1939f02ba38cc0ac5267817e4f9c3994e33810e1b3c2328e8b1cd637f408284d51aba088c9694dd78f7609c471986511d46021c02d87bb273e09c4719865125ba375a745c47108ca3ae2719c1430f764e7c71992dd27a63a8a719c4651d3a0bac73541438f7609c409c81431aaf06549ed414382861eec13883051aae38ca0a1c7bb273e021c02d8e8b25ba02fc0a18ea29d17355c9e687ba9d0f10744c14d578f763a1c9338d5702b23a262378e889aaf3a1c6ab81589bf70e7c0088347028237ea6abce870f76499c2388e911d0e1eec09c827106460b3423884750dba1b842c0830527b64e7c0ae808700b61b3c6ab8e8b017e088c994cd7f0a9a3572745c46b1d0e1eec09c827106460b3418293db00b61cd441987411d1638bc6fd814d020a) (ReplayFast.packedGroup 6 0x11dc7088e171b6a381c7058de91c32018c07d82bb082611bc06e808d051e0f92209ce071bd20aec23b86210c3e36ac36793711c2a386c26a8c7f059b1bac17282e909e504e603a8139082601a41c9846f25fa086413a86e10d9e1b7c16680fb01ba023422582eb1d364d2c74e8e871bbd104e367937105d63a6c74c8e9f1bea135427b8bbc87b704dc6f942cd806e0bac6e14139843209d4343867b05b200dc37086cf0dbe36f47318e691c8e37bc03180fb057604e423780dd011a250449c828f88960fec49641399bde1b3c9b88e671cda135427b8c7e80eb01d409c8e3f1d45088674f8e2b0dc21b3c36e85811d3a15a46bf4189806e374209cd3df274902f674e80f11c5502d601b8db701e2372a03ac0751ce10206025808080eb01949d28e69043239ac2298e4700be00dc6de8075257211c423780b5017e039c6ec80bb808a4c6205ace691cce0d1c7058e6d09ee114c01b8dbd25721ccc42287c307fe105c20e8e651bb2012c98c407580ea09ac1348e4e80eb0f6c731403780ea4cc403a828f006e01d40ac807505024ef201bc55b0dfe062405a80bd00ea00dc09c805b1c0e383405d8091252a09e41178231063e0c8c0e08dae817700dc70b818900ea04e42398e0b05020c8c15c80bb0eea194432687f508ca11bc2de87b91c324bec70a418980ea0624110841302b108862ad81890dfe01d401b8e071c1a099411081588313156c03a8189051f04e413e8323058200dc707418980ea1a1c33d8189051e4a2c166938f258a0cc416a428f81d200dc701418980ea04e436786870cf60a3c130831f06460c9415c8707011e4a2c959816f05aa05c40178103066208bc71d81888e0f01d409c8261063e00dc703826526b23832147c55b0dfe01d418280371c1a381c14784511c010a3e01b8e17011601d409c805b017e0a3c39a84731c1620cc140877126120c8a37fc075006e04e4343867b04e60c7c191833126ca0b5203ac03700ea156c70841c588a211649878e9880eb01d40e284130d9e024c09c8706882711ac9e341c5838a01d4367809302721c2c0b780310dfe104a385d3a908e608863679227006e04e402d846b277e4f5c018834b24d6384c7068e151c0e382c01e83bf01d601c438d88430eda4d5a03ac70b00ea4f1c11044f586162d02110c1c500ea156c9d4803702721b3c70b8e070ac200dc9db8e0b038e022c70680eb0286386c3b3822089e713d427991f4859b03a40758e2680eb071409c86cf019e0b3403a43af9c5a394472e4075806e11c40a18465075e11bc22880db1c1a385c70c8e1504ce01d20e2c1c50e1704e49c284728ab71b3c047855a831337bc0c48e228e0f0b3423946ff819e1b3c2adc1390599156626984cf23e911ce01b8e1e87cb1b8436786df011e02340498dd308963a1c70b43db84da391a0e2c03702721b3c0e283091c21071613a8219075e071432843af81d203b471841c5806e11c40a1846f08d6114406781c504d6086413a81390d9e0ebc1ed82cd1c310f6e01b81390d9e01d41668e16875f00dc09c86cf059a38520e2c219006e04e436781c5273e382c184c08f059b04340b7421da57a1c6a10cc4652749057e047815e838b4e941848275006e033c235847108de086410e81c5028609b4166430981c203b46f242cd8116114413a803700b602fc39a88330f6a01d470c8e8b1d4e4a2c9758dfc843b00dc09c86cf1c2a057c7334219806e04e43678e0702be391a0e2c03702721b3c70b8e6902bf4b9c0b74143833206746ff928b1c3501d6753805b01161c2c97d4037806e03a40758e2700ea00dc0748de080eb01d475182eb006e03ac0748e27006e03840748dd480eb050c23293a5006e03ac09c80ed274201d20a1c03701da03840758e7f1d3a0bac6f24037828605640a1803708a24cca0a1c03708a204e43678143038a158474f414385d6050a0aec30b075d050e0a1815d02be3a0c36786dd1d460cf471a832716f1057e01b81491cc6057c993845b278a39b20afc45d27664bcc736414988a24eda03ace7f1cba09ec0af4037806e056401b828100ea04e419182190292098c10e93410572021c72b82cd278e37f46eb8e8b020a064c942421d843205241318139006e0a0419182b900ea021c02d8c1d0eea1fd439c80bf032e3a2c3284149843201d401b8281268604e419182b9063e0c9402d8e6b01224de494a822f1cae08c40e08265255900de0a48ea305d605249ae8036829301d43a080870432050c01b939f1ca209fc0a482eb1d3a119432a930f0b7a174c74c87071d41052613f939f1cd6119432a930f0b7a174c73387071cdd00de0a492d7043a01d43a0808700b605243a280bf0e62210c38d814302ba04e436780371d3a3a647568e4f1cc601a4913815f1d36031c18485591d2e00f42ad4309817e1ccc42287c30d0619ec2de85e70ea20f6c3a340378292396c10e8741010e016c0a48745043211cc048830907ca034c06d85bd0432021c02d80bf0e62210c38d92731d6200dc2adc07107720ed2239c1491ce10f9604880bf0e62210c3be875103820c2c116823105110c2604887b1043108760a492d702923a8c0a48e5b028601d40a48ebb0e821d1409c821d1ce2057c063815d00ea3aec1c9808700b602fc39988450f861cc4421871b04321b3c6f692ef1d7e156c3948eb71d82)) (q (ReplayFast.packedGroup 6 0x5a6047816882cf023c0b3416d811e05b2289c6cf0a250ece03483b2876b01a41da473581224e22399c03726351cc61a8921687e703f41f94729806e373238fc0371b951c2e01b8dc88e1300dc6e34707806e371237fc0371b7d1bae01b8dbc8cab00dc6dd4621806e36e230fc0371b6d156601b8db28aa700dc6d8452b806e36d2239c0371b85106601b8dce87fb00dc6d443b78c861ba21d7d39b00d90ca6085814780ca051a189c82b0ef50bb637c91ea85cf191c12c428984ce03bc1938288859b1be48f64221818e194a10cc6470889071603483b682df1534614415d8f2e1f1a09cc0bf00ea09cc198831f018a0a7205ec8430e9901de60e821f0e1101d603a803702de01d401b815d00ee02f49cf86dd067a01d409c80371b7e36dc19380371b7a36fc6d486cf0dbe4d240868db104b649ac11b935b180a068c30f8621059a373205ec075006e02f40b7c1391b85057609c8dc8817b01d494586870cf60b6436e8077067a02f409cc10d26e649aa05ed28b006e36ec6df8db31b6e0aec1938b5880ef01dc05e80370272370a05ec077017a04e607d804725a902f603b8075006e37246e880371b6e063c0458271273e019c04786cf02ee086405e83130b7a195410980d9005e05ba05fc0371b8101de03b803726c6370a03bc07526c601da05ac06325b501de945808f006e36ec6e48db71b6609b40c782bb1ba2022c02f803704ea08646e580b508a602fc39a88330ee201dc10481c1038e08bc6de407784ea3a9a03ac07500ee387c09c8e111c06383419386dd067a09fc01b8db5261638349cf8e0b0dbe381412c8233168104e603b8e1700ea4e7c70f81771c2a0d1c22c827f1c22382c13592b9043202f470c8e1d0782380c030818f01e23ad205ec2710ba6193203bc075273e4ae405e80771d363a8c13f9341038a38ac0c58e7901de4e7c1d781771d32018405f873710461fcc39988450f860d1c7318dad1d3a4f1c2388e9f09ee15a411083ff0aa6187c310841905ce0bb42ac407780ea4e7c2398075027201dc023806702b90c760e681f880ef01d405e86dd067a04e49cf8047063a019c03b86cf018a03242b0415d81fa01da09cd39f027102f603a815d017a01d4138933e862700dc6de80b51b96371c6e7826b08a601841a383c125ed02f603a939f25723a341948e9b1d3e13dc7518e9f08b600dc6e180fb1c564e7c033821902ee3a7405e8e99062601841a380bf0e6621143e183ff082e3a5c025807682bb05740c4432980ea4e7c0ae813882ef11bc987415da5a203ec138939f00ce1b7c14c929d04b901d60ae80750652387a05dc09123e501d603a815d1c221b7419e8e072752383470180ef031e386c3b383270176387c02f84650ca2192c13d85bd186502ee70d8e03006e36d40318e1708ee1b8436786dd0dbe38642c0856919820fec65580bb089505760ae80751d363a8c727832902ed0f9613d8654865311c438f92e882ef38ac0c580871d3e116c0bb93b91cf203bc02f8265017e1cd441987711cc6119473c826500be4d5a0bbce2b0316021c73c80ef00be099474f845b017e1cdc41187f30e62210c3f884f70dba0cf401b8dc300c636b437086cf1d3a16041108569138633042a983290d461bbc42a885910ae212c423882f02ee398c13d822f0dfe007498c41778c3e188417686db0cf205dc20c84a50a5505761f28eb70dd6035c06586dd00ea0cf41f28707034e4eb41158e3504621a1c33d82d902ba4ea40ca80871d060c9c0778c5d07fa396c02f92888e0f01d41f2870b1d051bae1f28eb700ea0f943758e830e161c1c3948037082636da394d3a91cb60c9c0ca80870d9e158402f809101b64afc115823125051c2e03a83e50e16104c0c4470b8dba0cf437081871c6a0c9c3678ebf1bce13dc0b98ade8e0f1b3c72286ff81221b7c963822a8dd74eb41f2c3e504f60244115823100ea4ea40ca80870dd6395473e8e2f00be0c9c077814925111bae03a83e504f64cb436f809104f608ac11781cf04be009400e823127520654043803702921bac23880dd01ea1bfc6df46eb8dba0cf49d48195010e1bac98c86ff806e36ec6db930d00be0c9c94446eb806e1b8436786dd1b7e389c74080f509ee037423285811cfe15a41858cc087cb1cb41f2847385d639a21f2c3e508ca1b3c99584728ab7018c07e92da89e71cdc05f44738dba01d419e813908261b840c382eb0d9e39746ec8e231cda05cc19384f715bd104e022806326310f9603a86cf0dba0cf49e1831d85d61b7437085810d9e39747118e6d1cd60c9c27b8569198104e601b82eb1b7901d603a81390e5a387a09cc07501b24e94751807501b24e9406b80cb03120bac09c8e70851f03fc23080dc82730a3c117407580ea0244137822f004a04e40c480fb06390a3e07d83e4827301d4048826f045e00dc14780c902720f946da413980ea0a3c23780c9012209bc117803702720f946e1428f84de194209cc0870272086403a809104de08ac1188ddb048e086c97893c1051e4e94064809104de0f94117428f806e0a3c6e443e5804a0c7600e8076851f00dc6dd8dcb1b7236c4136803f083a039c0a1d2c3013901d603a8139063a387a09cc1391c224dc40a14139a6e23a3203ac0751d4604e403a8e3e827339c403ac6870cf601d416c80370dc21b7c13a82190272) (q (ReplayFast.packedGroup 6 0x47440954cf78c0617fc67b52758c6e3a9a939c5f90bfa17d46785263a3de1ada2d0c5870b4148e602b8c28a46f0bfc14391fca43f19846fdc713107905766fd839e802b057400a52178072107404d521389ee0ffa902c7c70ea547fe13e8210a3e7110c73f4119823249a27d4c05700693afe2c88ebb8d621a3a75cc5b90c8619140594eb7833e044c0a54eb588da0ed2759c7c310be1fac3d886230cda1bb2758c253053f03dc0584297853e031c14b4eaf843e44d2756c31123aa47743784eab84e60c8a754d1db0dd91fee36c87fa9d4f16142cf4e9f894a12f274ec5c70eea200a74bc4a51d2d1b4e36b86d30b0a4c0274dc56d1d331f1c42f4e97a6a612f43ed885a9d231bdc3744e8d8a6a3872745c10d02cd3a263ab87f89ccb0be47324e8781f21272741c59d10371f3440d43919cf213021c4c389003e0e42740c7470e26199273fc0f9016139f6028843906960e2a73dc68b0b7139e63dd87529ce31bd43744e6f8a2e15b2716c6311c5939ae3ec88050b3a19cc25d45018aa21402733c62f0c4d399618582f29cc718d43a6877b0c4d39863a387b10c5139762a092629cb70e0c2dc4e598bfe1ada72bc6f9067539563ad87529ca71dec3e44e518b1e00d2727c54709f939263dd883f24a1391e3ed84bc9c8b1a649284e4184f20c7a71fc3690ed21f4271ec839097a19bc9284e3b88fe38e631c842a9c6f163c2c680349c4f148c7134e358ef61d32719c4ab0a15386e28c8e1a9c634dec1964243850e090a717c1cf045138b604580891c4138ae41c881a9c4f021c0428301036605fa711c83924a138862c386289c3b1be437442f785460c4417b4e1b894e13fa70cc27926a11ee602f87b925ea246c97c800b0405385629f80a301ba384e04681869c2314c42884e0f86920f4c9104e0d80a202ba703c40f27aa0d2c9044e05a50e1eca701c0ed01c203ac7d44e01868e0f141d0821d00e11fce02e84d50fe6487c0a04dff81ca1084020809c9bfb00f41df83a11bf708740374df584ea37ce232864e9be3067c08981669bdb191c2264de98192031c3284de784e60a626f2c0fb009648126f0c0e70082109c04e4ddf82ce05ac08d850a9bbb0a6406d849a9bb713342754dd78afe1ba26eac1a50289374e0d4855e9ba303fc14c4dcf807601c26e6c4630abd372e018810f022207142edc5db0bbe1a3a29ec53d0dd1372608593ae9b8f09cc14d435586aa0d4c3474dc584e60cc46dc4dc3869a0e2a417c253105d370619a86e89b7f4a941004dbd854e0ada6ddc3e100f536e607f829c9b6f11b40e24db581ee0a726d9c03900d936c601c83c9084e01bc6d7d395013536b694992b49b5700649064da984ea0a626abc53b0dd131fe139829c980b06a46024c5d8256043c15b4c3386860e7a614c34d07190ebe01c8173075d307629286da908f11c44234c058502484a42bc1a510ab042c0a24853a64206ea428c42701351ffe3ff872a909f1184910484d818e031418f444184aa1ba20c2c0f9030a1104057484ba6261d32424c6cb09d508963e08224908f0a0432948458ebe06f2421c349038920ee98f807090670124906483186860e82417c443016120b60d2931c905718dc3a7482385020c7a40ec34907aa0e3240bc7cf090520561be8643247216ca409c5af0719204698f83a2901b03e421f80b090130d241c648078db60d3e3d1832c869b0d3c1a6868e8fff1dac0f14741829a1d0216bc6cb0c2d0b3e167868105ad01de02f8076828702140a1475180be1d423fec0ed27a1081e2a082068feb09b499d47f388b64baa147c069051d1fc60c69314852b063414a47ed810a4dba3f1c03723fd01c602d807080db016c036407380b601ca037c05b00dd168634985a08403017c100409d810a027204fc085013d089e044822682c3021c0b043a180c20e8204cc085013110060458400873f01841cf43a580c20e92104c05f0411080e02f8202828301740a0413d80ba04f209fc05d027d04ee02e813a87ff022c1ff409b810a026a25fc695097d130634a84c0897b1a5425e44bb8d2a12ea2d1c6930b451676349859c8b3f1a4c2cf47e180ca4b6a3eec83b10211f5641d87e08f1320ec3c4474990761d223e6c83b100d1d3e425874e8ef3212c3bc475790961d5a3e5c83310291dae419876a8f83210c93a46fd90861bf23d2c8430f811e8e3d287a28f2b1e943ca475d8f4a1d723e3c7ff0ff91f0e3ff87ec8f7f1ffc3f147bb8ffe1f723dac7ff0f991d6e3ff875a8f6320ac40e47af9056204a3d4c82b0f951e5e41587be8efb20ac404470d90ae1c323bdc857102d1dd642b880c8ee31e5c3ea476d8f2e1eba3b2c8230ec91c0642287008ed321143d44767908a1da236dc8530db51d4e42886da8e9f212436d474d908e1b6a3a3c84f0db51d1642686da8cf320c433c470d905a19e200ac70d00291c0638080148dfb1bf400a43af81d2016c1d74741820a0174955473980ce4dda39bc091246d102e049840a8167023405940b1811a02c2108c06704211036049840c8823024c208421580ce0852109c0670425085e0338216845f02441174229812208a2115c091045508b6048822c8a1b1b3c286450f8d9e143a288c6cf0a21142e367850a876301a41d8414b80ca052a03fc06300fd02be04680ae815b0234056414580ca051203dc06300f5) (ReplayFast.packedGroup 6 0x67c0a240f5890620ec3e94045808a03d2948c04b25210ec623783b084430324110440b8696102a995c50524d14c660eb8210a62b0d64347530184d2082297ec1831d1503d607a807a9c6338c49b4479d8fb61e72969c4950b014b1e1848186a3a71d1c3d88622a2531ec43f54feb828a0b627b4c837100a167274bc04700f93a0e1b18e598b0e167271ec5390b01270e371833c903318bc2a389c30ce619bc40c86229c2b0564140864c9387151c3178eb31385275e28f8e9693a7061c02680b09273162c49c442f8e8e1ea421749c98c6e161c74186229387145c2a384f8935716842c388030ef6188a4cfc5890c45266e32380ab04b526661b983810069261e19c82830cc1260e8b78f2f077e45e24bdcf0122060efc88248e98bf223a24a0c893019a032c19180cf019a22fc188865122c524f6356891d8dee1b32425c7d70fbe136211ec84b258608f4014801909be04aa481c5271d3d08f645f823d019e0334065809112460c8c328890d13cd212e11e891d117e0a8c48189d713ce4bcc4e68517124618d410f92f3139a0bec425815b024e22c2481c23d123a248c4eb88bf120626aa49cc60b0b65240e4f3851f0d2a240a49ac5b50d160ada498c9d30a8e272248ec6f7263124264848f6f082e3da2484c41d084240ea1d7c18b075d226609b902e8d77033c060849e8c3b033c0658093011e19fc2af85128c3748142b6423d9126024c04786910c360bec30e86bb047a4b4c44c893d121224c4293891d127214b428789350a821a74496cea90e992476498852725a60bec348874d0ef6056c498852725a60bec4a0821f109619d43124909a5e624e40ad8091011e419c10f8940847b4b1c98a88930c36187435d891d25e62424496823d1d1a270a11ec691019a0234048802b011e14740ad82a305f6419c7bd8feb047a1b6c3ca82f105760844831492d8dc64c6248ec61b019a032c48e83230622033c06680910ca23aba481c2a3120524764d1861b0c3a224c35d890905f6149c34f86911242417248cc69125f9244e8ed86ee921b0c4475749038622279235dc1272586024c04886bb0a7e14cc4c389c313a6087c1fd9128914b1eec25d46bba586267c49e869f1ef21aea43fc52520b919e63dd86788d771aec4e1461d8c361874481887f25e60bec3488127114a145c8e988370e9e18d4455487f92061a44049808f121a244c28a851f0a2e21fc4cd91d30a1e144441a89990a82128c3ef923c922b14fc22549138ac60bec06780cd019600840478e15125a190471e9300921b240c484c0cf019a032c04883230ca20c4475788aa92070bec34892d31132049c498851f0ea61eec28f808d011e061c29992f71271187630e861a912b1d3c438c83726d1187629182fb0d2218743a7883723aa22fa30ec63511dd186e449890310e2243448988950a4e0bf4151869f0d22024c0489251106e1d3c4c18909122a1cf448e861b0c3a44a248ac093011e128c2538e111229244e34f92c31232147c92888370fb23962438c90311264b1c9798915011e21c4093889502b63fac09b891291270b8447f897b112622e2978c6db0f2a4d1a72cc08d011e061c29992f71229260e319891c912722fc47b92dd25e21a7c348932b0c5a191c44982fd20be4bcc4c1874f11c620dc72c49838a5214744c1532b811a024415a825ca5bb0234048864525b94bc615a92f0a5870234047930ea3c3448c1208f949b5703046d550658d220c448f0505d9c461d127bac23b04663e924bdc2e111fe25ec7ba889302b6417c97988da9ef3033c0658093011e157c2874f75a0ba4b0c7bc82b51ee94176066823101820234048808f1eee0ad482e8241053241927bcc08d011e08ec1198f78a64f3e1411b90d8a637161c2cf5319819a032c060829906460cf298ac0cd0196024c1918074a58708c4961497b811a023c4bd930f8a72061a4bdc0cd019e032c010808f12f638544964e3d8a3e38f24bdc2fb0d2219044bd930b8e8a4c2641c8e449c7b1a443a987450f7638f2980c69112624bf69ba91d292f714942908127133d24b617d8691125a261c8e9883925fa1d1428f812712f54bf631a898aa5f70fec27c52f7894e12f2979c093011e14bc979524d8d564932898c52721f71aac09b84d9248212f282fc029003204aa80fc21f07f644c480f82bb21f53dd60468091011e3dd482e823720bd4bce2558510a5e30234048808f04ba4bbe3738186a5db04b415e52eb8b921a3a974c7471c131c4c32f484b8122023c17a8e0910954b9e3d88790905320a43a352e58e8e1df42ce52e184b64b7e06680c10539380622c8e00a5bb07cc12e52db9c6a189296ac2bd25aa1ada956d3050ddd279617d92ac924324844f2863b1239248631786351241277e2ff88f693b7276c31b863113c9276e4ed862f13bd4b5e34f92d6a48b491442d52d984a20a6296bc2bd24a24b5638b8840a5a718d44a052cf807201bc9ca87eca59b1c5425e52c78052032c0a552c3819a030414c4e479c8e1d1273cce7909751ae634886b8a57f09dc0ea8212a57309c495252b597662e6c1b08b88a56719b433984d6a55b18d410f874d26260bba0eec6dd03b7076c0ee868ea5571f9c3fc856ca54b073410952a381fe127294ec26d033a4be294bc1c303c54a160d08166a5071a84377527d88c2126a93dc0311d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4013801703964134828916883973fec9ae8dc50aee15e485a8573135e00dc7e684df099a2204374888d0d221a7443180e900d2019c03280590c5a21b48d0903b222a0f141cc839509a21adc41e88350e2607240e582650cc6222a436c62d0d3a01a41e183cd234a1adc41b8835100a1f7c959859d110e16b44364fcd81d200dc1dc806900ca008c00b812b056a05c437490b7218a0f0c81b8fcd21d543160748065207643b47e6c18d10a521b606980c3002e0094321864510f6222c058886d045211f47e69137047643b285bc027002e0e34321838aa16b00dc1dc8069004e005c826903da1660f0c85a4dc5806e0ee40348027002e371481e90b7209b1334752c38d1d4a0e2a81ec57f21893a9632185c09b8b26bc03480650046005c0748dc5234645d482284cd031a04ac15a817110a643c26e2c0e9135e0ee4033806500b20f0c1e2904d0afa15fc87a84df099a2204431888d207a3a948b5911707320e5434e84d10d6e20d40e481cb04da09948c88dc5229d43d601b80d5018643d48d7916b0d961ba48dfc49b2353190c30c50f5806e009c00b838d076e0e2a826c0e900ca008c00b91a9209a46fc266818d102604ac87a817110a7214c10249af806e0ee40348065004e008c00b89af099a0e341c5812b0c8647e42bf8579218a053482283c32099431686283c3217d26be034806526de0f0c4d7536fa6de40ec0a690b4a6df15dc81e814d216d3aa635b8ea910691e3615a812e83970634279878d0eca246c0c68209057204dc1718325037d07260e581c90e194d961dc933ea6bb158c7fd52b7877a3cf2380c5870c62167a2e1c58b0b691706011801723f204aa097c6190c2e162c2dc410981a6030c30c86450531041e132805927461e3499d87011236170c2e0810702120804386812f106a1adc446525381aa030c24f90b48bdb16142ce400f84da003a2f4c5ed0cfa17a282ac18d20a94906814814d214545968b990df877e45a2409c027002e204a49fd0df007608140e1893e9ff70ee442584ec935f40dc0a690b2927f1c743b381e692771a64376455d8a0e1572497c6470156113a44ec52f0dd122668288f269097219c9ab889d10961b2c45d88c1113206dc46e489980ca3fcc09b88d490ef01a40318f2707823cb2425c86722ca212c43b81371132138449f48999096219c43b81372482053444c847500d2018c27383f706ba24ec4d79357125d26be25284bf129f1f643fc892492774d5c49d49258a3e15b243bd24110ce212c0a69165113211d4034806312d626bc27083f7132a0d7428f856d24a61302425d165113a219c44c847500d2018c4928ffb10ee13841fb894f06ba4d7435584a5109612fa7fdc0d501a201947fd492581a2227443380d500ca24947fdc55f1ff54906920806500c6034406a855f1db5490644e8867248204dc4a989af26ca4dda920c0d101aa018c920855f1de5490644e8867124b4d5c492516581a2226406a855f271d43ee823814d218125b601e806f12870da43b4871c927f4d5c495489d90ce4d5c49f86cb113243ec4a1889d07860f2403484cd22c9227687d84e1127e1b2c495896b026e049c4b68065113a06c47f94943a1f6138449f894312564adc4b54943927e1b2c44c9241090226ec4a192b7826e1b2c03280631da5490649d89af00ca018c09b8ed2a1f7235446884a511ba147c87d88ba82671f6474f412f826604bc95b505187860f248b249cf8e364af41cf49a18c6e186a49fc6f7113211d403480632242414427083f706ba0b8436686970d5a4d949b7937f127e16fc8c3493f927e26844e789b70a3e129409b9240a2431abc16f891ca0a34484828538f80d2018c9c791b7079a3d229c7c3c307823d6a890c89900d20b849b29121078645d2828c6f700d2019c032892b271e0b8436686ad26ca25cc80b90450b7e41429c9c6450dd14e3e09b896aa71b380443341ff840a1c6c0ff87c0a6af1abc16e93569bfb0d0c6fe5389829a219a9bcc76906cd4dde03181b71de522669b28898a553018c774414184124aa40a0536581aa03442af504b829a42a244cc89920964dda890c0631e55412e44c886700c6035406186cb2096127c7aa504b85c201a4825814d219642fc1e288c6a09701a40329051208a3fec1e288769c0323740db88c09133219c06880d50abe4de403291211c024d949b8893f113226da700c0d101aa157c9bc912109c2018c39480c300d2019401180170d924e2476d9051208a41341f1849d207a00f47fd80e91c02412c095843523f14e2616e9358a6ff019c03280631e12405c0a69096a2430354069806900ce16f43299121237216fc8e153798d960fbc8c05377a67e46029bacea90fed4dc606a80d300d2019c35686510bd94dbe0349174a6cb034c068806700ca0b3c357891d063d4d7e19593438f462182492c93b036e24924a4d343247921de4b68877036e25229aec9af036e254a4cec0d301860a724a7c87d133a06dc4a7524189b2490425d535b80d20194031902b1e4e05348524889911221dc1cc8880a6b3219c46a8137117539ee32281f31cf60ada9abc06700ca0a9c16a535580ca018c8168f29029a429a9a5c58b0bd54d0e3ef87f6a67f0354061849e8f6f0fd403f40078e421edc1e1839f000e01ba99dc2650ea14cde92b832ca65b1a2434681de9077) (ReplayFast.packedGroup 6 0x9c01186cf0ab24f5c93584d50fc626b2424c6e30dce218c2c045c1802a00dc00784d5076e0ee40318f41083221dc1dd8f570afe1ba431689bf1376041e0839368876f018c01180170d961bd426f8f4108322654095836306be14e44d983b712f9134e1dc806500c6156476a83bb077a3b6476e857d0afe1b2c42444c9806e00541dc806900ce018c7828f011e060eec1de8f071e1615f42bf86cb00c6019c32a8848806f0ee40348067006e132426983c907961704882911b223a1b2c99f88770afe212643186e88b832124429887b0afe15f42e0487ba6ca214e42484d307960f242648015077201a48b991b3056a214a14ac2bb052921de0118017099604ac29c84ee90a71b2c09748499092134c01e83c90992005400783b901aa034c061806900ca016401291652056214c0cd849b22e2429420a86470886116c07482291f66449c1348143046e0a6489e484989a60f2c264806900ca212482393892181212600783b90d962124431c0d5018646fa424c6e70dc615042c084ec9027090404e44d380d200542648065206e4e2485944cf8b1616ca264c01500ca0efc267924107860efc007801500ca1324441903a8993134c2bf84c90a6e0f141df8037002a204c37483bf002a0f14267814d21721b2c26483b92351204e1dc8065207e1b2c8d486e889a7133c1e183bf002a0ee40329253029a4cfc81d44cf802a0efc1e183c50772003c26484cf09aa2202267c45d01aa030c0338065205240ec6fb9011207e1b2c431888d093e222c9b485370afe20f441a8ff70e2603a40c888890b7a220426984cf039200dc374862d26761992264c3b9002a0efc1e180d501860194264849b20751326441800e802b0ee40138017002a13341c541079c1220f200ac0150772009c00b84cd10f60e3415a8107109216d2083c4cd0d06041a1cac1c303cd080e0e18200820f041c36484ea83ff087c8e4413f8e2a4da2036c30d2505005603683b90406018c05f80d50186127c00a8dd680db1334031800f0772019c0328059072a11742648f29205a44241e2819b09aa460c40990e126aa429c01d80e900da1c6c95e9293027e1fc4004801103fe0e92264c00f072a0ee41018541078621dc26485810d8e13aa264c063017e42dc26486e8872b01a41ca917289931b1c277439580c601a4793935b072a4292101c3b900c602fc26486e50405220e26a88d490db26ec30289be802b035406180148b8300dc37443978e324da2101c027002e3a920e5c265038609040a1809d072e1cac9928202826326ec4a98287121d042606980d1063e018c08489e112c2087c1858f0e8213018c143895d043e3c5a00ac43d0935003e7fd83b900d2018c0138017001e00542bb857d0afe1ca47958f491de604247ad83bd209a3cfa084c0630e521b2c0988f1f02121ba2098c06500c63b6c0c680ef01aa030c24d80630e52041c79f86e9082a018c0338f0904ca01a47a480d300b20094429864708863d441148ecd08b23c5402082370285041e2668130802b003c7fd83b900c6072c44180151eaa3cac7ad83bb0d96376c79f40159ff6003c0e58883077215cc2bc80150776018c01380170b82041c05f904d1e4917060338063004e005c32a904d1e0504c643d85c0820f03540698063004e005c0128107110e24fc266838b0b820ad49eb886d0c4208bc03a82590262251e72186ea927f018c38386e8910f030c031801710f63d0436586190c8619142d680b11df200fc762410780ca018c083887b1e823b54776818d01e21b2c22a806300b2221c788808904d21f04393861901aa030c0318027002e190c32285ad0162103477c8ec51e7608ec20e809c910f034c01282290c8a186243dc4cd216d041e0698063004a1ba420c822f0d961bac083813110da1ba2083c1c70112115406a80d100ca018c013802301e61ba41fe855927ae1c2c9358deb068e041a436c0d500c6009c9eb81388263018c37f86e8802b3fec2bc857300c61c7c37481cb001e018c7fd8f2911063d5c36583b92352072c00780631ff63ca44418f57110e133479e80651db2019c78380d50186009c00b886d09e2049c15a80af1df63b2c02181c3002a10347a74015810a0d0c02c8459084221ec4be83ff02620052457cf4f08423b2a443c6cb077213aa441c3b900c6009c00b83c1077a3cf438f8f55099a0e2c85b85790b81072e0078ffb077201a40318027002e1c247a38f490af2072c1e3904d1e7121f628c92f690db035406885608397003c03180691e4e3d2c36581cb137e198e34c8ea88397018c007806900ca3b5c7938eef1e961b2c33183b909d604dc0e5894710da25940d78127115d21b6031806905b63c9a331c88d1102072e34e8ea8801f3fec9ae83b900d2019c03281cb07920f2c1df866309be14d4262886d2236410c85e80e9029a063444688810d3a1adc41a91db001e1bc2436c03700d201942bb857f208a42fc0a6888d11021a7435b88350fbe135c25488830a161ba4429c0d5018610d424d4663877e0f241ae803707720354061806900ca198c2bb857d0afe411485f814d10fa1ba41b1849b0c86221a331c06900ca008c00b9165208604ac85e82b502e203a40a6818d10a643ba1cac027002e0ee41c6859701d201a403383c3079a45dc8828813127d072e7fd935d1b8a15e42bb80370772)) (q (ReplayFast.packedGroup 6 0x46e60178031045e036c9ea513181ae036489851a984f246960d0831ea347055c0c351a1892603728c8d39d24a138863188e20a2e31dec41251658d4a0c34377514f86b24f5289ec7bb10153bd6235827b2261398673086690cd618a489484fe9cc31d3473087e51de944de1ac834b0b6544c6117803327a938ae34d8e2b1e2540ae2fc90ef2056216a893c37d127144768e392471c2d445e2c285f30c6e4b92267c609099d43d694d90f1904e197a875c55121d543be35086eca1db1ab42f250eb873246e2870c1372065135e25d84d7077615aa85fc4a7217e386a862d1db26a542fe92384ba9acb15446b250b78aa2457a724ce490981009601280d3045d1c6638c92508b8b0e642e2462b8b1218aa85ac5ff0cc524969a98e99124942ce1be85b8a09b1ec442e86eea08b0e140fa85b8a05720e49b44ffb8b7e198a7fbc1b310f53f362c38f749037206c2cf4f758d3247c27b4c8370d6d28ee0d88a3a9e931a4c7a44f558c023a0a7a8c3ef07b217a27a7d3870ddd3d2631885871cc103d607680f49e8b14e49634ead8d4a3ab2326c0e90c99243e2f9890e911717d44454f3f8d421712003c0ed000d26ae31889aa9e3f3dd49934f1780be4a723f9c19b0fe5372e2378dca9bef18c46fb4ced88ea33b20bec2fd02f9204e01f88128feb0f143fa4e838c623a0a759c62f1d653c5601d929699ef17d467b485181ce2142727c4a52261140625485009b63145c727493f81ce36c2497c453127d15760d1855c82d3068c0b4483b8a7e24ba2d0c6310b41044e089883a9e2718bc4cf4f0f8be649d270fc30d24b1385e28f8e9e905f03e441747ed81c21fb2705c0870116385c0448e0b277e387a77dc6cf02da00c40b580d927aa068403a485381a2018c03487090d9e035442985610e51046e0d1811a830b01340c24ef58ce613fa779c46d1c1d3bbe23f856a9ddb022c4dc91c7138d3b86141833c8e2b1c548ec4edf8c121b342f385e504fa0b042368e0f0b6e25c60e6821092d3138c26f897106ca25a276dc06b06ba0fda76cc271042d3b4e0e682149d9b038404d939500e138ae71592509d4b1a2c2f54e9d8cca37ec9b44e43838e4c02704c2f905fa2b726ebc5191bad37de1b285a09bd737ac6fb86390c6e348a6fbcdeb1b3e18f46964deb8c5e18cc3188d249baf149c2928afa9b8b2a4452e836514cd26b630089ac9b5b1ac41d94d9d8c6e49d42cf85871a5133e630085fb0c0a3672676c3c300292786358858b0bc926ce5cc85f9172526be5c889ad8c0a2f9a4cac36506c62e1a4bec5f30c0217fc67c496599e649cc676411b82364caa4b0c1cf03f12576255850c82fb14740be49538b2600d24a5c349109d24fe1a2841707fd0ec62e883b08e6f075439b474182361424934464d832605346d687408087010c1e3859906d11576234855c8c97192c06d864c921f161474e927482870d0c22a8427008237840a1872b026a4bd41cf47b781f61eda483c07f00fa032400f9220913f18f42ce488b8d3616147b486b68ed718f48f841e58e561dac0f248898a32129c25d48878dda477492847118e224da243dd2050ae105a6283816890db15dc2af4849896a1a3a39dc32f0ae21f1c3d0472f8c8647e22e0c305072d134e2bf857d0dd113260cd84d5027904c612081310e561dac94b41318482026201bc28705fe0cba00ac01507920f2c8d94015a3420f348d2400f87720354061800f093e00dc00a806900c604c47938f2507763ca2098c015006e04c400783b90d9613b21dbc0d501a6194a1d2ceed1de20eec777413180d2018c0988f391e8e0f1c7a541318fea3d041dd8f56801f00dc00a800f00d2018c09883a51dde018c7768063076e0ef477a86cb0afe214c43d83b90dd2150442443b78776018c77843a5826200dc9544131899200dc00a800f077201a40318191026202fc7938f2508ba0eec1a18f290afa0e941db85c11d850ede39780d50186018c02c8023010a038c020873b04da126c7918415013605c40b992851dc10e9603180691e4e019476984d508ba035406993ab074a16f43298f2e8263132401b8015001e0ee4034806310f604c479c84d31e9601a40318f3910da3b1c02080e30e1206442a088870afe0eda443c06300d23b1c79c85811e8e1b8c37c8427056a113c4ce898d1296097c78d8287120d21b6365806300d21c242a085c10b021b8c3c645c18afe1702269c06900c61c241dc83c71e8e15fc2698ec70b83221c37444d380c601a41e38f470afe1c240c883b901c601041dbc6e901aa034c061806900c60164012849b082a191c21a82291e8a3c4c22d8269028608dc14c8f1a8263005401b800f076e137c09884d309aa21b2098c03700ca018c09885c11db9221e06a80c30886126a098c3b709be003c2a0887b02620ee442443b7806e0054007806500c60edc1de88831da90ede01b800f0772019403183b709aa13ac3658edc876f0ee400a8037076e13aa43dc023002e14d429c812a8263003c4298015006e1ba42bf887b09aa04c243dc06500c63b5443bc3bb1db11fd61e092b68263005401b800f10a61324374857f0df21b2422e89bf13761a649288605107a1c4c43b920912a6034c0618063110206bc0da889f125e060c608829b02621fd476f4877937618144be886388fa18e432f48538a820354068806500c6) (q (ReplayFast.packedGroup 6 0x45341df9152a8d314cc259816528d24fec28854698a6651a4286840d02ca4862a48c1630a19523e08e91faa91b1ac4406868e98c30c2c630548b86220c2c5ac548985aa045e08b868e9e4f0f041e68f26a90f16d42c6858f290b047401a548385520aac01a480d855a520a028c0511019520e15780349dbb3b7426a8f4aa903003c46351df8d32477a443c699110d51fe33784ba98c30c44630547d86160be4378938705e551ee0f9825e922b02ac48a54798d1a0b42a18d43114f2154453654778a9a151c5de54758d661a3aa39c31118a551c629c8e70a8df043c088868ea88b1a64a22546d8c121ab42f5546b8a7e37b24d9c9b3172d51a6299850aa8cf0c2c9414e8188fa3a02942c51b2509519623e8e38a8c712cc2864e818c723a02a30c6390d71517e29291fc90ff1a4443f545d8962103290ac69924c5100e9078e070806485281dc4350dd140de2538519281d3b5681d8ed5078640da9e0c6ab09520fec28d855124764f0427c545b843651661fc8628a8af0d241d954558b0e188a6d2c5f71b49514e30185ff172d48ee2a8923aa8a312945de4ee198224f7c1828ee0a89f1ac42f3544d894e129465e523b895248eaa1fc365287d43c640290f0a8931a941869448a81f503c3a6544b8d4613643765449850e4d7aa23c2e3056d511635186a51911510e170833a869f1b64186834f22c91f469f387d0a8830c349829282a87f0d8c66d543da0521b2c81f543b8be608d28f4c495091a0372894d12923d1254e2c88952a8734ecc01a4c2b8aa230aa9a2c6a3026e387c26cd34509b11c6634c8718a86f099c0799288a723147c5d75309a6a64c2442d531b826e3fca8f7c63123dd244e25489129bef0d9497b8df6a3a715346b04727a702120a11cc7a50e4d08d631f8693046a1d3c3a691d3104e1dec3308233285d08d611a8827100a4a6c98d8239285d47be35b91ef26354e2696686b692271aac09b8543122544f689e8df692274e4427d482592262092955c6310c024e228e3c6ed1d3704cc42c4c419d361bc243dc5172556471a40dc053063908fe23f887a846b161c3308235047e206ca174c3f987e18bc31a863118814dd635193750ad950d62a3854d1abd50ce35186a5190105be2a3816ea863151c2a68a6aa09b4134a17c5870c49074e0e98e58a85b147c28b8d3ea847147c28b8d3aa3970a1c8e59423065550ae09b9022a7234f0426c51a1891646829aad1290c45306e60d93548fd312a42a187e9272150a634991d2a84f0d94444913d0b4522961b288a48f3b1e7426051dfa3be4942a12c7bb107e3912a11c7130f3d3b7e2c58edea843045c0a34949929215aaa0fc0d9093950761438b74a8374f048e3526d87f249b2a0cc28716f1505e09384e8a82b11a4207541388be103aa08c3f906ba1112414c2871051503e3f284faa81b049c273523d8952150c91e540b86be4d6aa04c9990b65501e1438660a80b0e042db5403969a0a1c5bd54018dc60cfa9ffc0c90abd4ff635286eca7f711a420653f986be48ba9fbc28727bd4fd62c585b6a46748cc92853f3803a00cc1c54ebb8b163aea09fc13f097d4fc628f85191b054fbe28f851919814fb6234855ea7d7145c6a053e3a7c6113a9f4c145059d4f962c48624a0bb1a4482e53e38806127a939d273089930861378228983f307c31986350c5e308261acc351b1618d461b4c358c5e18ec61a4da79b4e18d43178c4c9897312c31986351845312e62586411a5d4d7e9af86eea7c3154449d53dfa43e4da29eec5f90cbd4f6e10693d98bd6179c2379220a24f190c89353d3a2ca0c349af53d18c464f3e33686ee885711fc04b842aa79b4a041fb4da79b4e18ec62553cb8a3e145c69e53c98a9a49929e3c3991e7d307e60f8d2d0c8231229e2c5230a422bfa3f4c7e90faa48f29e1c34b0821307e31c863b183d4f063ea87e8987f4f0431d8637187d4f066cf863f18914efe02680aca777148c28b8b249ab3151c6ac53b38d62164c34753ad81ee02b29d5c5510a8e35aa9d4d3a91b06147459953a98a2e148c59453a58d1219fc9d253a78a2e2a92570cadf0a2e2b829d2c20d0bdd4e8e2a88d62a743332c2918aeaa6171a44985539da73a2c0c2908b32a73b14a42918d20a73714a45535397861a47f29cad23326d1498e31892631cb14e3e31f874ea17f146485f538986c6229672c880b914a202a9bfc4a7094a358285fc365217d4dde1b2836319b14dbe28c851f1afd4d961b28e6aa5ef4bdc405534d8a9a1bb23bac775106939462c2869b26991efe2dd85b5070a394226bc7c70f7e1eec35184a50a9a135a9aec6b105a924962a68924a6b71a5473c531586ae4c5260dc63118354d569aa863f0c7a307a9aacc3f0c82348a60dc6350c66306a682c4a309792c1e23585ee95fb2bf46828af70a422c1a682c5230a52341257ec5250a3e149c57e533f961e14a4685533b8366201a995c30d06594c9e1418258a60303e405752f78f761302963c45f0819253e2a6894f1c2d4ade2a6861aa5670d44233840c869f0d3c43051d38b0e18c47f1c1d30b3d3f7e2c3863123a53eb67ef8fad0cba3f8a954c6ad0bdd4a760d981af15094a163518551260d49d674c856aa4e74f5422f844e947728ec571525381b20c82923c5511acd35662a68d58839703940e552058f260bd28dfc69d20b9) (ReplayFast.packedGroup 6 0x13ea7a6c5bf1e993fde2918ff69d5f0234048912292630c2c04882871d5e24c48a34ea58d023a9230ec093011e19fc30e957d8a5a1442abdc3bd1e0555e60b981baaaef13341c655758dc6096a3dfc6430f7d55ce34082b6aae3190c2d9556f8c6614a43a754e3a9c63fcaa8ec6030d3a498a6f6c03109623844a8e850a9393113c225835d07f22722570cae10a461474660437586ea101c6f6556d880a1554285556b84ba03dc05753bba7762cbc28e8d7eaad318bc82e55678606148c3a7556586ca3962ab1d2d1067d55861fc921caabf536c19e555d886e03e422f849aa5434a842ce421d843a01ca3d3d2bd0f4d556e21f8e0c800f03b400341d38c62074aaacc6b105b1555e352831105fa4ab2981c6ef26061c0289bd13708194c9e8869031057645828e4c2f9060e4724195821b264d47f617c91fca95f0a0ca57450386ae140c9ea5555a8de00d2aa9c2d105aa0694a448144aaa339ac7b4554f8d1e17bc0eb827d05960842aa6c04d0165552e0198210aa931ce49b682a9056d551e32281f30b85551632285b48b8b17ec2e250f780b643da778c0eb1de148d636f8259128d3bc607780f31de143de02e80611dad43ce879845521ed13ce02d80eb04c613ca44ec6cf11391bc634e85432469136635184d90de1550e25286a326a6153426c5541809e39faa9fd499069601d2921d22f094a490a97dc4a925f554f62389332aa77190c2dd5463821a518aa9cd15b0b7e4402a3cc67f28f1316e1888c5a928700f41a284211286038403853d184f608ba982c62f2a721ec431193d10cd24c12a9cc85d0e8e199c377553788c20ed2a9ac67709b554ce34a85270e9d37eea988be717e617cc5f646659bf61992a98d53117ca17e45f055318bea17fc5f541e5807e09040f280e4aa5f0ad419f42c9842e084c16481d6827b00e401f8efc820b041409e552d820a0582205c4690a0e102aa95c6f906793fb60c78fecaa533bec2955527868e11641d05525807201ba607c63b0c6e303aa91c0c501b2126aa90c3f90a15547e15182f0aa3b068c0b3551b834e4c72a8cc089010e3dda888ca5f1a2604dc6384ae58c8a16ca56ecadd0b7e43942cc918c93fb2cb44fe81b715c92b768688599222125c62c586090b6909de0ea827704211ee6085937302951d464b88049018e4832233c46706a20712006c7b9074200340098750946f28dc0db81b313e928de51b81b115b90b5e1f482d6aa0f541c288850d0b6e545e1a593faaa2b197c497921caa271b8c12c55118a4e4172a87c2830cc939be2a18e6eaa1b114c242461b8a46186aa85c6810d161b3437185b4aa131a4c35c866d1fc5541e344850d0a220d649fd532b86024caaa82c5f920c9540e49d93fd193154067539283100a261e1828827130d4eae60893ab27bd53fe37793ab860a4eaaa7ec53b089d50de22b819d286d53ee18b833683f70c140fd82d0a5074a0c9818f0ea9f30bf43a748958d220bf42948894a9ef0b6c6de54f581e6115c94454af8b0e1df43d894af0b3d493e367924ea1eb43d431154f380ae527a743c4371d0d53c63c984faa8ab515472254ef8c722e9aa76c62f0c662ea2922c6a5248a4962a75c647052d1c1602d8704a9d3024404682571171539e22c8347073d2576297895c8f7b1f643de54e581d601c2a71c6cb1ff95386351924526a5537e9a19152a64314843a7504ba05e412c7954eef8a423bba0dcc0e903724c8403751ab877e46aa4b5c00f12d522062a6888092d715344b549338a9a24ca6fdcdfb0d6d537626a8002a95f41140f0821b04b151b6262868ea8d714949175455906e1f64917542f8b1601a4033946ca7570a0c19c493986fe24e2487c6a1121d49ee055946aa43b18c4a2a50458c6250ba76fc6f91c79396e32390449cb318c472c48138c86396a072c0e51025268629994ae8fe319149d54449a44e01d20e5c03324f504c60708130828701740a1410980c2072a012c0250211088e34989a080ef088c03b44478d5a3b7a0aec4490dce111a003c3c9007a01ba001c14d000e0f0c90e87f10022000c0ae538f8d264e3a74cc56b1d321bc2a6dc29305220372a6cc51b0e8948b602a922d0255535e34e86b6a7f314949fc54d580aa0e2aa30c5f928c1534e12f825d052208baa68c54724b1384e0478e12a99f0c2c9af54cd811a024c22654cb8b1a0de42d954c98d1619f416954c783520c7aa62c6b10bd5530e72081a1030d4eae2c781ed0b69474e2df8b929b074eac8e98d82a9831a0c2d954bf93ca35daa5bc187023a52daa5ec2a71d7d52ee10f8e648de71bfc3798552a9730e0c22754b7811e00d2690cd211a9214846854d218a3e149469051239e3e448c7ca824121a9527e049949e928f1bfc03a89470c4152d6601851f180d52ce6e6850e994f147c2908ca6a9631cc42f454af82ca518aa56c26f04554e163749385030d52ae10f82ee8097012c03e54a9a2763ebc12090dca55f035c9574dc7909a371aa53c2ff26bd1bce94a86f3046e1baaa52d28710a3010442854a3834249a2a50c853030e023c3c0810d2662015403a949f869600d2a4ec4110b1a0d2c2dc549b84f208ba4a3d295128d1e06019802f0d9e49a43c080d929334f5c03a549785aa3754168549584fa084a9f6d3ed0a21524e3488894a2a70be4185832ca29b101c2224f1d9e3a)))) (q (q (ReplayFast.packedGroup 6 0x37de2928df6a29b14c48a64e3b8a4238ea674c2ad2765338637c92d2929733842a68ce888971cc44a5844aa4bb014c92e557981c655e2082c19302094a6612792989c5f116c20b8569125e1f443fe427b84f638ba44cc89922e5586e33e868b0d063692b0cc5370c861244b0bc37d0889585613e8216aaa314841b29550a6f7454c9bd8e44ac270a1433056118a9a3a62b07c3072c114d0e2a69342a81704dca05560d826e5832250c4a123b104ce0e793d082031a7428f9251026620da050c0a10201431e306893ca14f431c36590a6ac1b0c4415194e089af147c26b534383664d0aae1c6392b85582e10681deac130a8c9264e478d2a391ab03c8050b061672a07c51d02b6503a90fd21f0d6d08663988218ac0b06bc8a953658a4a4d927c4c6951f11543e36b950f067d580e181863b0e89580618087448e2b149c38a8e9eabff06bc8ec937b22a54d0e70f9343265557f604b817eabf718bc9ef48c5918a3c8aafcd0ad2066053479755f78a62190c2038377089957d69f4814a99bb1a4c34a8cdca1e318dc8788e58abe7209432f557780aa55da27ec51b09f9563e16982d504fa563aaf8c2730532031475555efa11e403c0a68f00abdb0c6c89d55eb85ba36f298dc32926353a260be8e891cdd44a61fd91290c4557a636386e88e7b0a8c39e545988aa12120a9c05d00b6054a45cc30b2616391438c88410ace22e233ac67528b1579e1859352a60f149498355e587de1262001c4550005578e0c681baa8871bdca2155e186fa54eaaefc2fb05f22ad21c8c69507213cf60b3816d0346142a79dcf3d083a3cea4cac995256a2e8a77cc039007e010477c55dd86aa4882aedc01d005e04aaaecc02f00664fcc3df838ca56b4ad44ca835f1721575e091811d12a5575602a8c28932b265495a55d389c63a5a909c44f0a624f540ae49cf88b6484a0a0c14108aa273aae8c21f2b4d573e31292e705dd50e615394bd2871573671b81f32b49395617e8e5502f94c060269300815f01340574da586aa0eca6cdc4b3096247ea62ac30b18a933e667c85f30bf62e4267ccb930c022f822fbc5f717c925964b28cf91b4a180c2fe8d9a9b4b33e46d28da0a6ab155c9aa55918cf656426d2c59719f23692ae5c02f003607e2ae4c04900f9571e17e905cab8b38dc2db55c388fe197aae0cbd10b0e2f32adfc365113d50162c5860b280956f6372844eab77014ca7b55b98cde3e22a05d369029e1d2c41f4faba2c244ac175907a9f4318e4a054f898a4e391a626cc4d187a11fc611487b8a8621ea67bccf71f563e241198fa0ab6f1b8c19c55b5892248226adcd5b0a9a35f2ad9d4351b0156c60d19268ab5f035c10955ad8b1a0d541a486df0b713ace323849a89fb0fec75984fcab5754f40ac559580ce5652ad4c46d1ba5569e31793e4ab4b19142dc55a38aa2221aad0c31123bd567e1ae83f924f5567618882a3026e4b5aacdc21f05460c4417d82ee8b4307842d053f1894a4fae1b28525097535269f893eb1a91566637286e3088a1134acbc0f9015940de34a9036922b191c48a51258d1619f416850db88ae06743e050d788724f0a513c311144d36ee0238dba99ef33dc892823b21b533de120823721ad25f621b8e7f003e4b1a4b2c96519ee25f467f54dd81d25372acac1cd1f51564e1a49220ab1b126cac6849f2b23191c70e558f83ae084a418c455077620c21eac34907a9563624d8537093d4cf607f933c87471c841d1558ba9ca001410045e38bba178c3475201832248029d2c2ad274a4eca99ec275267956263b88482ab0f0eec619440183b608ba075c0eb040905061e19582822f114c1a28400801300240058140822b045408b520188ae48020c7c18f04ce1f02ac2c08904d64be2436c46510d93ea61a68fa8ab0703b4038558181e61974243450388d2140a040c3d701014bae12780508b9f173c975557f8c16191409743d587aa0ec2abac2b72a1b014c095549186160c4462c4c5b8616316a5fac30b06222fd298bc0e9262d4d562999490a59f12a427c5237a4823c92869d23721a6099c86a523784c609ac86c514784ce1c1285bc0e1259d3fde20b950c9eef09ac112439f86023fda008c011073d289e1858a2693bf2adc4ef4e638a3e148c5504ab7956e06dc0d88a9a956f2dec0d78aa693bf285450481b313d523be07e807e90ff0bfc1808ab686330f0c1dd8f40847f1a7443f40218a4208fa00cc01900424b7418c48e38c86238a474c08d0122023c04b815b1eed238e29d83832999233e36d88b98f46454a18cc3190d22236c47788f71172087c474860505f6232489388cf07f6146c731402191c6277c18c4019a5e60084046802d00520064015812b0a6652da27cc3fb0c664d5427c4fdf8dca384a757c695125925063498fde9263191c8fc48d98c7648da462d0a1029a409a00ac5f1078a005218cc31911fd187635780cd0182023404882dd053a55d436643199282448c4a083190d5e17c416e89310d990c6630e82b5019a25040658319118a22fc18380c1053a3abca74461d819603344a085f1064224c4366861d0196033c2b080cd0642231445f88db11b20c1c85b4931819e033406580c101260234048808f0dc61b9437a86510abe0a74287825b0182033414e88c5117224c447b49418be244844a05123819a032c18f44fb8952) (q (ReplayFast.packedGroup 6 0x520426e88dd09c2219c46a8e0111f6223c291854d0941231e00788c711d626444d4942f11c1264619088c1132221644d482dd22ca22ea4d4d11711f52646318869300d2003c88b91f500c61f6490988dd09c613744df89a9094a4fc44c8849107ee0d7425f5213a22e484c3a7851f11f61384468521385f2230288bc3210d6a445c8ef456f836e15ba8fac8fb0c1a231a4bcc62f23e924ae055864704bd2236322947090e718f4aa8432192560c84446892b1182019c03291df060a0b3c186887292e7476441b88410fb21e8c92f8e9e8537092414d496f832206ea499c30523bd24ae032806301aa034c32895f89103149474f4321a6ae520445d88c11102183406980d106420354329830d22c5220646080d301a2019c0328063064224ac27188dd109624cc44081b72bde231415d8ff29257034c06883211182003c4bc806900ce24ac4b7830d285e25cc9094979a5f6003c4bc4973aa7225ca97dd371001e24ac4b985f32427019c0329326a36718bc32f51ab8a3a53e289fc2b905c5445e182806700ca0b8c1539558a17f1a4c88b4fe785f60bf45614f7d86323d5c8d591b299db036c191431999da0c647a54e0586fa55c26ffd6390cbd367e20e87ec9627461c8bb845d22ee42ac8c1903129ba3cb24d7cb1f0aa22c4a4d6c9ad28a626bc5f249ad97e626b45cc4af9871a0e2c32185c2921304b4ae447a7884e01041dd834310621e9c1b447f39c0a20c23a8c08501163df2096c909025a07341f583f50092483406392a5056a1d4435887f305660f849688af905a6367c18e8413237e08c406483b9266616f42f28591081a45fc8bc95270f664a1c8b7913f1bfe3ef23f9c04907d61d4490680c7254a0fd415982b507c21ac4484812d05a616f406480c105724dcc20983f100c63f9c85f93330bca16444a981030fe6484c20647f38abe45fc3f99188a17f4ccc8bc4fe780921d4490680c7254a0acc15a92d10d62242409682d30dc60cfc4264d9f81820fd46f48fe69a4b367c6b78d8525f63492827c3fb217d40ee34986951a990276229841d09064e0404e5039811202140458f9aa06b150444350258bfe2e0a811c6b509d13ff67fe9035064e408a219c43320753fd62548cb29fdb1b3c34784b3896612c401a49099fea24221abc3572979242615a8049241a031c997902512121d44024920d018e4a9435882a705a605647f68591245217927f6c7510092483406392a50d6203040e695550b9a414a484c7510092483406392a50d6203f406480c108260fac03185f1204a1794827859112a6242408e8fec92131054484840d2072109c7b650258ea2012490680c7254a1ac406081cd00c617741d4880d05a60564aaa4fed8be21d44024920d018e4a9435880fd0192104c96883eb2c7a179418e8591209e3fb4812864724253fb620992d11fd940967f990250cba2e0c52e81af160146fe32395b495f348340638683265e179257bcaf716062be46eb91bea0b30c341808806a0ab2fcc5ab828717093fd6085937302893fb619f86e3273e096a7f3c6b113c2162c1aa95548c4b56ac03a42338d6e20dc94d921f046618927f2c5212735089e6c8854d1add071e0e38269044d3b7676e8f5a83273f940c581931fe13f9682a8fe683333f940c9818d033241627f2cfe5031606547fa4fe59fda3f92b15c5770931347eb158b010a46347ab1ec60b13c138167028de0ac77031406c849eac73109420b8622a3bb47548ee9164833706440cd8ffcac6f017402f9018aaab018c0239554ac6b14a42928aeea67f4cfc2938525160558ce25584b3025558c629685550a1d58be1b8914c843b0efc10e55618112098c97c51e781fe127a10ecc33007a08727ccc089010a3e627bbc52506ca4bdcadf4e55834611a4935803127ad310e340868b0bcd1ef63de8d270c82310a3dec63f0c7a308a3c9c63d16891d6691787bd079d1d26aee85ee8a934a6cab045458d2618dca7c441b84360bca0e9c69303a50bc63c787e705e219dc8f3417d8f2636c20a9c1b10d22056c0be8e550eb21d543ae88390e921f94989880124a24da40a9815524ca15c433786710cae0f3407685490a8a13fc17882f50116106c7bb562d8c16170a718c30b1c610e7e240839ea9e3023412b464d82e6193240ed4f12a3d015e02b85af103936ce0708db2a677148c99d562b8a4214a45985629836e454ab13c1b322a54326864865d213d502634582af2811589664e863119453346666863119a1588eb118a910c622a52b11c6370c5e2a3a135c26d04d643e2b10c30b0e31587e34586810d0e1a340ed939f27a2179ab0ecf3d0a2156461889352aaf3062cabc54078c76501a9b2c63d26c9561e0db937a8bef17ec2fb486d835221b29a6c6a326990f0617092de86330f0418c43758a5e0dd26f6c4071bd94bee28d92faa62f063498b44f3811213ca9d9c02f2765045e20b8116aadb14dcac852cb88aa561a92dc24b24b51bce96586f2aab714b4ab6552581c25492743c45f1d0d546623593b699c314dc6704e338a5e38ca946c0852a31067e0cf928ca91319ec341864b0bd611bc3679227266601d2a34c0f92ab5072e01681caa8c31a6ca3051bf8d2a46fa0a1c3bb0285509e1579488a09b18c482651cb85fe472a452c631114910ae291842aa767006ca34523b8d4648ea969c63d284d) (ReplayFast.packedGroup 6 0x1bc23a4c6890d1a1d22000c0011fd912ce00084b29333000492e4991800250224c6c0012b8925ce0008d9a92d70004ae649538002576247dc00112a523ce00095d691d70004a1c48e580023ea2470c00129e52376000933c91ab0004aaf48d180025232465c0011c6d231e00094da91830004a4348bb8002527a45ac001296d227e000948e911f0004a414883800247a2406c001101921fe00091a08f7f00043df4873800226620e5c001039521c60008c0490cf00048fd40dd80020372429c00123c900d60008034909700048e8480f8002475a405d29b101d1cfe18081af065d150e2a184a08e0b1a74711466f90fe2b641818bfe8cdb18f43188cd88c9f149c2928aec8beb078438045c59bbe143a2e0d5231c79121e22b84828853191c74843b78a4a0d94439866d0cde202c44f439da6ca3da21cac63f0c62304a199c64701560972190c7130c6e52bc330429b836e201a100d36510e107f623a85411dbd078e17c90be839318e431e8cf0836b337ca1f8cf2829f0a1c5a14115a4c215c206ac64324110346160827680c70004091948480b30834a274027822a051200bcf3b1d89000603180170002034437b8059067d005e000806305c2005c46a40238be6540200bc01700c6137c27080d4802f005c01188dd00c61534425402389c6018a00bc00100c61bdc0118017029e04ac29c8026835b0bf47c44153877e44520a7c06301ab212c4b588dc81a3018c170800080e316242e2406586860d9a031c8fb10ce01c446e80631176475441b883f0fb21d2c46a93591c2e053c46881b1024e223a031c07111ba219c00080d501a2019403182db0abe23542a6904a80e35204038800110ce23ec0a982db1176567446a41538002008c00b84b7025614e447d86f91cae009c18282b729ee0a8445d935925ad04d62528e46826307cc322893481eb3acc14c40d38c860bb2061c33d013315042e0407189ba2342034c63d29b1019e37c833e804f000442980d30186009c3744059800203446de8eab067500ee7748f2b0ad23ca2013d2d9067d009617e8152801f0ccc37440058c86585a000c86711aa520401384dd11a20004002814d118e2644a408027007620dc3ec88e101aa034c0348063094a3a7c25f852506ba232c248883b07ee22d4475864f11e617c401295fa800b520401384dd11a2000446a81371322231c460803b10821e8c41f874b106e1f6441a8005001e1a740aa869112e63a7c252826d0db2072425f8201065e00f439f871b29c900ee92891d90d3626da013c9910d6a505c470400593221ad4470941700022644a4088c700d2019c00283ef0aee009c0a6909100e2425a013c06900ce018c7828f0b1e1213544db85f9137500160008005029a019c03188c7076e3c32002c001000a238429c856313220c8400788c110a6019c02c80710132425484b80ed056a15e4374908b0c5a00ec07a9583082a1c6c39292bd0ee2121c013909329ce04d404595270e0a1a6c2fc8285243d026603380631dcd01c6441800080b301a40339090800b01a40338063000a016422a8f05029a424202cc06700c63c1c0a69094800b01a40338577000a0534848845d212d0016034806700c63c2422e8f0480032304034806700ca00048098059036e2374002845d08aa405c2bb9014800b019c032806300023b44190800f118201640da9481036e237415a9001007601c439287710e3a1d9c38d92bd035a2644002869b24a220f438988370fb2026480a8487090617e431c9613133a1c14806800b050e078a04cc4dd00d2019c032901307de0f8c2489019202217e461989a51102263202cc06700ca00047f84005918e2392000c8c711ca264434d9251107e1d2c0a888c1135206dc0d681b5064201a40328001000a00ec02c82b5200d01661ce88d4800b52044c888c10d36494441b88e102e2003c038871d0e4a4a1c3b3877103fa0264002813100b20c840348065056a4a5c8034131a90223744c888c10d36494441e8713001e030c0348065002e08c405884150922016482194070911026604c8131013507f64c8832100d201942fa85bf056a0e5480341318c820bfc348806900ca0164823874f07de10a4821405988ba3fea002c06900ca3dac2df84551ee20fbc7b74001a9022644460869b24a221043d1883d0e2623840b8800f00d20194000800500e21c7439292870ece1dc402c81fd02623dac2df8f711e2a0fbca0384871edd04c6038871d250e021409880990e0a0bfc136832a83fb2644460869b24a220f438988e102e25204007806900ca401c7b085bf013226fca03848680b30ad419040058642019401d8039056a3d82000c8dd290213744c888c10d36494442087a3106e1f640fe8001000a00f402c826d04ca0cac36c84c111a101664c886b50642016497c9325227e08020fec29b0b7e2644460800f00e21c6c38e87250e7e1d9c3b881fd0e0a002c8ee820083fb5204190899111821a6c92888410f4620f4389800f00ca09b413281fd06561b5c17f961303c6121c15a89bfa0120fbc805429b91c20c8400780d3018601a403282b50306401c7f7803b010e1c14132826920420a6c80e402781aa009c20649a9918e035406980650ca63ffa4c8c8c711ca23eca4084e309c24e34190806900ce019427482dd26b23fc47fc85bf29c5238601180170256))) (q (ReplayFast.packedGroup 6 0x1c14444c2fb0e89170e012858b0d620a9c00c85f10b8607bc0fb800111122eb4ad18bae9113009490f85f10b8607dc0f791270d620a9c00c858b000216cc1ae942511122ef4a358b9ea43f1ac401285f10b8607bc15380190b1607dc00085b306ba48fc3028b89171a487c5c5523f97a62ee45e3921f8a325152909cbb50bf22ee2013c58b0d624d2c2f383ab004d425e5cd8529154117f62928a9e855f009415784ef20460dfc90282b5055e13bc012902306fe48148fd85fd25a2192c0939097156e42b284bc0190be2425c19f86e3299524ce322947a8bfb0abc277802520460dfc90282b5004a408c15784ef06fe48140f985f103de07dc85f81270242445437185fd055e192c34891fb1266484a8fad1f51705484e60f93e9018a0364971833b093a2adc80e90c917ba2f1c68f92b68bfb009481182af09de0dfc90281ef03ee048488a812703e617c485f80b30c964ae410994952b6e17f41fb846723f62adc4d290c91751481600c85f10b6e42462c69090a17f55c433e868b0d061a24ac7810b028a035c0d290bea3f728642fc8a1ca3eb17e45bf51e997de17e45f451e5818e38328efc21304e209628ebc2711ba147468d085f9239f2f6428f8bb4a3432f7428f8bb8a2f7473c5aa4c479b4618d462345fd818e036c24e44ef89de1ad44d944ef8c0a17f45f542af804a17c4358858b2342408c1bf85b723a2009427791a1204624e436f85f10b160dfc2db86b107ee0eac1d491d70bce009c34682af22f5475e8d0802520460dfc27785f107ee0ea42c585b712721b7c00c820d03ee23d2013c6b10e5a4ccc0139558a3a3012490689091bd2179a096c12d0b6d23c620888f0a3431ad42765191934a2e1a1c3c58b0d6200642f885b527ea1b7c1c3837927b623d28bdc0190be216cc36f8998a2e3162c1c388f4a2cf083c32844ef8be200948b386b509de449c24e8de907b227828b3c46108ca278289fd2a3067d13be2c585f1093255c41c184eea12b006c1c39095224b17c4a6580190b661a24341867d1331445e2f895469ee33dc403a5115803217c443988cb0b653ffe7ff851f0a422e6a7ffcfff176142fe2c7821322490f5e1eb890926952a1e4fe81af03662a1a411c1a11045425ea7b812110cd425600c85f10b7616d41c388caa127572402585baa123163c3ab42c984e20b22845c14505a540d691f946e8c3706c4181861aa04b18f499050218a36161c967501d85fa577a80dc033003e07e280cd0351dbd405e9d18d7aa02b25742349008a0270a9c16d94f710360b42808d4f72b7607e2806c2a727054026255852f200f58740868510a007206c800c85505a93ffe28f852517413fee28d8b049fdb03149ff4f898d9e12ac3474f7182721bca744d247265123d642588d0825b04b41fb41cb803e072a478c075058202fa3abc1291fd91c562af8571834614422a1c4612bb908960d480dc804b1ad46fd80250bfe089435a89ad0a9600942ff8bc7094a08942a180191ee22abc17e8f890a9f18c45f7454b89ba2ee22a1c0250bfe2e0c5e3869923b2128641a91db05170c2c37742258d6a37ec35880250bfe180c00c8ffb02e22f745e38a1d0a461a740d88225204a0a9c16d94f72b7615346208e89060a2f4c16986cf2c66042c0e58998844b06c434e852311ea23c438a830123b22ee441b883f108212842a191910eae1f1c3d185410a9e152c5e98571065a2574079826702ae0a2cafe82249ff700942ff8aaf178e00942ff8ffb024e2ee27fdc0250bfe04045ee4ff98fb2385a7f8ce3716a919660d783010a4e19627f7c2750bd13fb609080349edf12947c44025804a2f0232cd1910cb24172012c6b5135a3dbc0128aa91e771c5479d4fb78d12179a7d4c5270a322c827b7c6b51bf6009400c8f6f1ee31be435882a705b653dcadd833b067e04744798317028a0b54106881b0002093c7a24f6f8cae2df279dc4dd176536162aa850b2ab63b7c20492c6804b00945eb4ccd841a5312012c025024e1cee34c8bb31782147c2a691c68caf0c2c8ef456d8cae196439d44b3896623aa012cbd715523cec7b78c3f1bd633342919531003253dcadd81eb152206c47228025107e36143e386cf0a6212cc2b688eb0a82518a7b7caa90a461a447b74f3b9552148c3488f3b1edf53e441b8e449ed7042c16a4f69862e03727b2c54d110d333666681b326f53d860d985429e7718bc5f14f2b860254ca78ac10d0255335654e8529170d193e327963519a93c2618286ee85e30bf418894d10a8e056c17888589dcf07c401a4ed18d9e14b470e4e3785f64e3a671c94b0a8e15446714e01815614fc0c34cf1826e0a8c1888cf12499336618891db2626336492c4d9b826e5382678c787248a1e3c66cc54119b2547a66fc1370aa24912619cc33173133660ab895c99af056c28e92f0989f087c8224c33935a41945ad4c0f8df647e2602c6f91dc10e561ca8c0f19e12ffe1858311189d26fe10f89be95db076c1164ad98d264b924dfc3fb0952056c90284fe9377148c35c491382b6244a4dbc4c5024223ec347466d852e426a2e4c5d30b92554a0e4c1c90cda335a4d4cf65200608ec80d49a5934a22be457841d082e3ec2457d167084e3ed200bc017115e105c2138ec8934b3edc8bd842122d1267610f95a722e2501a183c307036e4cdcb0446f18a2e) (q (ReplayFast.packedGroup 6 0x304e34f8c12a22f246488b8d04853f0a7c63d4d05804e00946828e4905f656745a44e4985f62812682c2fb167d321e89f956307ed31a629c810d030d304e36c8e488a97476441b87d91206152a48ccc13248e304c48c4abb85f60bf455d4c1398262874ace8bc6982717fc50b959d17812d86682868e8cb3129439e8836844f0be417e8ae2804f009401382270bf22da401284ef044e009c60985f90cb22d8426e912716be2d74292929696c3009401382270bf22da40128c87004e304c277912718d2089c2fc86590d221d143828b609db7162ca09840f025a11ac2f44c87982613bc11385f90cb2009c0128691024e2d9454c8b69140e06c4893802116b9304e0138227123317fc0128b66804f304c0938c871232089c0138eda9ac7358c2918b14a033148c59a4edb8bfe2f5c2918aa8990f13bc26e8c139826009c11385ff12322ecc2ff851f17ad304e013822718262462612ca630a4e27ea609c5ff09de2ecc293852515522e8c24891dd20322df248cc0270d3e089c2ff956917c5009e48c84ef1826449c11385f90cb2009c0938ba1004a4a5a48cc4ef1826449c0138fff09de089c2fc86591231304e11385f909de19640138bd90d3e321c82e8523024e48fa32cc62f17d2449c92e4027804e13bc26e869f044e13bc48c8659224e304c5d6959d141d304e2928a0d2b3a2e7232cc5f909de17c49098a190a3214945e78ba52bc2190c32c429f9aa2566c6124227844e049c14f44db93c638b44ee429f98262ee4923829f17ba147c8ea92cd094a2f1a14fcbc7143a491c27791d5107e1d2c41a87df106e1f6434f85f1094a04dc26d8393053e124425f8edb02a10a7e6f5823f1751093e127829e98271a642778c13224e009c82e8ba90a4a2ee2609cc132425321e8e8905c9827491c34f822709de00642f8802720ba14945d4837d2ae257842c6889e901f00cc1a9880e910f0f8c76f454f86fa55c429b86430d061ba2113c2270a9e13bc1bf920509ba221c0128c87004e4172443cd1f0c86304a2a7c227004e13bc34c854f247e449c711905c8a9f1a6411380270a9e5444909454f844e009c27791271c464c2a013c4ef0be2153c013888703e657822a7d1272a8e307a113ca1d155e4a8c11384dd09dd089e923869f17ba148c8ea905d107e153c3e3822724c94b66ace8b1a905b20b419d52d789521544a0752cf8c5a355c6f552a38d322abc5dc852720ba153c5f252978d221d1441c91d920ba1a7c5b051fb83ee501257bcdd715ee14a428e8d029ff73fec585852515fd3fee29385291a0d2bde36c8dd71ff62bda711ce2323f54986649852315a1497e55485291745497631794eea4b30bf466b5247804a2db2922d245161a148c6a352458a3e149c598521f8d3a1a7c6404c878d3a1a7c64351fb9a1214a45865173835e416280bcd59202d3596171813099071a6c6414d5b9ab6151c6b2512588ce4f3255ec2fb05fa2af284bc1a11d1531ce2928c5098d3425c634852518e5425e290851f18c928a62f492b314513ede15b8123111d28a6285867f1f6d27be514852713dd3f96562852718a52e867f28ba10a462a7a849c30d2611398e15b95cb2a19368e9e28b2e9597368c63285291595368e2938525159117f684b85270bf91fd66d18e63176113be3fa84ee99071a7434f8c8298270484892439186be0e423fac0250d6a17c43fa8c132a8e30ca609cc1319ab049c67d4c138be233ec3fa80250d6a30cc2e18cd50fea45cc849869f182641728b9cb4306062a72849d0930feb45cc2f895470fe947d63238d56a3d347a4580851b164d47a6294851d1a3145ce67d812722e6307c3028ba9182a2abc8efc529261545ce302860319f617c45f285c38b16170a7a3c3791e730aa43ab47f58c0a180c5f24015802a1fd479c83c71e8d3c9e7938f29078a45ca8b8c5290a3a319a84ac6990ddd33ee35a84ea98170be417d8c0a982b2abc1818b549827304c67d86351829424e0128b5a982718bc31d8c129c47149c2928b009b47149c28f8aa6937f0a8c4df4d2b85f6087c9ad867325b534a65ed8aad05e22f42656c2fd05f62a5a623c8fb0bcd31163228aab83e616ea4cfc3772ae125ce12e825901ee02ba478d2bf23bd2226a37812a910f0abc2fc917a855f0abc6234027804e17e4a768bee804f009c6d186331a5520361bc91708b870e0cab844af995a190460543878c8a3872157c62f0c763112013c62f0c7234a2012c2af0b86009426e84ee804b00942e1858b003217c440686df054e3aec2568129095e23d4433820d004e0e1a406c0250b161ac400c85f11272532c84a85b321264f644068383041a3e2447891708b87170c34c8025110e1914321862d0d22484c90f85f916a22e942928e231111221e2e18699055e00948fd9213248a1a6432c88870bf22f3cad18bc2910f2f1cad18bd28cb347a40fb84ef03de44540f980190d9e14b44b98e1d23ea494441b929b133e17e432c8aab110e15044d0499f97d645ec443899f0a825482922c4ef004a00642f895e10b7653dc8f494ed070247d44609251106e3cac91fcaaf0bf22aaa2e1c5c3054e009415786b50dbe13ac75d80190d6217c4013820d247e25cc2d8924507524842922c20f0b162784096848f0ca148fe2c580190be24fd4a02834d0002484290fc69116aa2ee45e38ba90a4a) (ReplayFast.packedGroup 6 0x29365db900d0dee2bd45268bb695eb18b431b8deb2c46326c9278d6d1ab2393a526c1ad094a2f124dbcf27162525de5c0803b17e11df602a9577006204aa3acd3570c3100ee5f782e1007629346728759127a4484325832921c2318a3acc9771a461bdc17085f10eb253dcadd82a703c248a42628121099602fc8b886e9136e33d42d6802319dd1d6657a875919d629340d88ce50652318c09b94e280770b8437b8d23007653dc35791212452131426580bf03a21ba42d6901104a20cfa01dc2e10dee348c3ac803b0d9a19ec34082b70996133459792072b9212643be8c65a3063ca41e59168965f0b8437b8d98936f4b3c9ab8d5687b70bf4556403b85c21bdc69183291d2a00ec64d8637259e588c1ed8d6c8f6f04a44db403b9d2a1d64691803b165e0bf46bf403b9a4617c417086f706521d64240833f06761edc7559097035258ec4ae803b214e4604632902c9aff363c5978a89192a359c34992d719e235fa74ac2e10dee348c9ab8d989aaf18b46ab8c1e9cd731746cc4d238eb2139a3bec48108fa34722cec6950e8e1df41b1859d0ce64d6a3accbef09be2edc1708e6b1d2a137c7fd92410eb2403437b8d230262366619f95f10675348e735864b05c2137c80683290dee0cfc3db95f914351d666cc8d231ada33bc94e85fb08fa0d7c3ac52418b2e4ddc30a838919f245b274ac4df05c214dc92086431c3a192c74a52418dee0b8430a86cd0d0255b47314e6b89be2edc170893d0c124dc46f58be305c224f430484df26e20e247fd900d06521bdc2f893771cd6209c19f87b71e4a49045398a4d14b6129423e950f26b54dc629b84df05c224f480686f7067e0cec3db80bf240e57c2806c2e129ee0a9c35792b5224248a4aed8111021602fc80682d50d1e1734a4a536f9a7e147458653658d9e14cc9c947758eea1ada7d4caa50a322a8269dc80525363964a08921c96133ea469d851d16114d66699852716294b36553851d179545c675f88fb11a12686495833304de1002470c92b133620ec48a81cf11c226848dc4acfa59a1ae2564d1711592146c56752e188ce11125fccbf70a3e2fe26a2cd450a3e149c59751dd8122023497050918b0e498c8488700a36f18d4a494af78daa2bda1c2c68b05560aa42dc8377070a00d26a1cd43284614646bd514d9af614745954fe5818e08ba7bbc0451bca097a65dc1f325ba39ec15b83730702223a592d44d164931ce4cf88670f7d317e321812f2a752b161bf896a917f22fc5628b6a98af2e9ca6c8bd0958b47745624c5397c618dc5f749298c860ddc8a648bf917e56840138929158b56845ac492996da2cfc14395fa917f1ad41718c5326b2009c4949369106e314cad086b505c60be464d8ac529264da441b8691117e2d9c54c85871eea55bc28e81e116ba2d8c15b8ded1e712b165af8f2b153124a662995a10d6a0b8c013869112522b1462f93690c5e20dc4028c73056e46dca49956f2356314462b8ded1e723f92639c1e103e61c0462c4c53804e3fd4ad086b505c6009c4949369197620dc62c87d9024e39ec44f8c5306ba0ddc63984c09977161c31893691eea20dc0f088052536049c72c8c5306ba3ddc65d4c078362301a9acd35718bb07cc62e8e7aa6af4b740f98e7b1e8e0ada99ec1ef288d21160778844a06b0e745064125907624540f588ba823f049408f88ca9a0318bcafd8c11127650dc32f4cbba546314259acd01166932de81a812a9807300c65d95d1196d4cde17d8c0091df23bc997c3bf1e594a766cc839919dd230696e8645118142460f0835d2545230609188c0998f18d4ab348139026238c84849219242307c848881292d70484094896a95c74b7432294cb0fe21d5a51dcae3253a28ec66353298d6a30ca183c2f9060d063e015818e801302e4004400381d2000a3dfc99f0f7d01662c980589bdb14c46f6532780624eca990c6e12941267e2c6899e8ea3021c3a8503b8d2240ea984c6df25f7097c978c73504b94b9631b9514a59b199cadc52b5854e55d230ed1210c3943d631790f48287039c0a14109807e0422894c633225105061e1814092a7105495a418f803a254a05bc2652b15002605b800881df03bc0c744f98a3613e2452c525114910ae320842a92d74b744b540718d4e01c244fc89f1f6d326eb1286370c5e326a951c33328b649ea571cae313f606dc5955297a2da45dc1dd918298bb015462e4abf85f60bf455f525d85f20bec60151b785fa2b12604c2f905f6302256dc2f905fa2b6a573c2f905fa2b9a8d7c67f0e9134060138aff073a2c2a632c14d286129461b1836118ca294409b8d009eb746bc8db83bf1eb549368cb8f37077e464a80ad009081a03647459014a48f4f442f4523fa6d20c8441e52138d1e0d3426394d4992f2b345698ac906c25472386c6910b0e498c25c870c95832cec56a959b158130ee61d8d952b36325a6a2cd450a462c2a8eac5170a462c8280cd0191b1d4746568851d191944fe63a851f1925368e9b78da2a22f0a1c9c54ff5861630426a1d4231a85368e9e58d449a0b0c44b044cb1904e2164a7f8660982704dca9a924c964b3fd465840218362008248cc919164a146c57f49198a3a14a468b44efa78a368c2948d1c804f13bc01389191a0a445c32285f103e616ec1ae837f227e491c6099212a27f00942fc8b69176a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e46eec4cb1d21369e88785bf22f136567a68f0c875f0f2c1df90c1210a0ebc7e9428f8936548c14784650bd135fe88283c3221135b617086f7067d35a617095731239359e39c91ff067934a602a88888cb319645a9858916a119665ab8b49167e2d1c3488c830cb21ada672cb4f16a62a5c6728b46958f3c2cabd8f04951f014c0e8868f133216340fc4a7f9a522daa134c26904da44d20a9c153158d06b664186b8807706b401d84ea94b729945478a7f25a6296a4d2c9a5174d3566227840e9aaf4db493b83389a4700c400f812a96c30ac45b04cff84e6548c19146bb89321aec6394cf5995a1ae2621cf5d23620efc8dd43ad98863a941d6865099e716442f493bd06b533be63b85ea99db0a9c35882d1062e0a9c35890009963175463bc35524325772612cc63067d2b1e5638f0695df0a0499c4ac79e060eec78249a98dee260e5638d9882a7054c1e483c32225054e0a9911a91333b1476583bb1d8d152678c83bb1e3506fe07481be802b00547be449587920efc82140f599fe18bc679864902ba1a8c2a48cb081a306b428984ed0df203d416d8e97113230942668aef08320ad40908147056212548f69523135203442308cec81a3048444985350df210648f6930105b6051c2bb84c51eb6034446388dd08be46ec8d88e331e7a0efc4c140d184ae0cf40688279268217a24d4d53718c912562668c251126048429a8129131a0ac416d81470df23a5c57784190dd218b43248495091a31dc4d48cedabba177c58c49a988ea1be44d4833d23ae3fbc14c49a993522fca63bc3b518c9224e16d889298cb287c5e48b6f18ca04dc8234c6597920e645f64c2585b6186426682b512d6317c6d38bf318c617c423a86f91849318e07f8ddc984b0cf44d4c305135122660d6851301ea3a5c16d8899099a2bbc20c8f7d0242051c1588b131efa106426285db16312fde32493ad02b92c6650f8bc916de04dc8294b1385b6586c359946c95df26b415a920493073d4c76e8ee509ee358244cc0f50c2e18642c584ed0df2133444c87310baa260c36f81392a5e04ba4c1c2b128d9226644c871f0e0e0eec384489981a6131415885cf17e62eac23e91b51eb20efc8d640f589da14d437c8e97017e1ba444c898308c20cfc19d80ff04e603d24c1ce97017e1be4266833f067603fc13982992b1a11944c148999d2e22642668acd98ca2b341e683c71e492b3679683c922d9226627686f90a6a3a5c05f86e90c2e186406993930b5616b42e482b71b7a1cc42e882a9065208b40949185016622bc6898a5f1846226463849ff9ae215446c349b79e4e2bba4d4d4452be5226609b89a88b93226458990df1e51144e26f89b709be0b8458c8e97017e144c17086ad127a182437b872d28860cfc56685c91d55144e26f944305c22c64356893d1d2e02fc30486f7159a425c2e4832913fe2b4c19f92b12a92032c3a48a2b0d1e144cafc8a469633192c5c59443158e0b841949033288627fc5699189076a2c5626a9178936f510c17089b70d5a24f474b80bf0c122b3458a85c9a9ee56ec15383170396215416a81eb098a04842e4921924421734aa74b1585c2425c19489ff15a6257499991892bf250c24dbc9b728852bbe7969183078645da4dbc2e1158e0ca437b89ff15a62c641da833f1b320a4c9ab807f0c2a26da4a5d43512952b3637b82e11b322b2ea7b82a7062e400a563c2e129ee0a9c3578315062e4a948004a2f8d160d6a515c5910b261d5a0d6c4e7035a13aa4fdcb6f026e2f224facd39026e31f24f7cbab07f62f52405c5fb17d906b6170900d101606b449e891d0c961a048c582b700a604ac01883b322f23b4c8e9910e835b202c5c5900d18c6202c5c484a50c5e27bc0d68ac693df1be4170900d18c6202c6768609171217c431786ab196233ac577480b85c2202c49e891d0c9619ec34082b72b92014c09580310766260c1c580d32aed202e170900d18c61be44058ced0c1227bc34a85f10c5e0ca44fa89fb196220147aa93591902555c58a49fb8d4a50cc6728acc93eb3a5c05f862f0df2129464d91ed17ee04dc56592ab035a2b424f7c5f10df218bc4f789f514561a9417e9533196127be25289fb145e27bc95549fb894a1a5431786ab18ee3094aab89fa99db1be4170900d1cd61852405c2e1201a0ca437c880b0c123a5c05f8a0f19da47b464d4ced97ee2d7c09b8bac99371be46cc480b8c2a326c62e8a0f175a04dc4054ceb8fb2240a672c52719c931de34a862f0b0e0d8c15192a097ef0e244ca9028901731dc5fb807110165742631cc63178d33961b192f71d05318e5578bb912061f5c3c29443060a40346318a1c9937192c8194c63ac122db2597ca771ad606c458e461192ca18448c54af3843e309a578c5270a322ca2577cac715e22bbc66e8af30d4a12942c3873d19612c668f3833e929735a42a895b28a271a34343868b2a9e1cc428991890a8e252a589d05107763c92569c0db262127fe0d48ced1ba525de5c089ff12ed2a2615b8053241529361bf860b056a4fd24ffcbf109c2138c80689ff152a365459d8ca31aea35442a68e4e93ff0b84863864b09c2403419484e31512293456989ff16322c2c09b84a50a9a512a526c2e1218e1bdc27184e1201a0ca43258a89149a32ec6cc4af5a2f2443c2df918a95132a246b390e11929) (ReplayFast.packedGroup 6 0x224c017898d135a10640b482db02da00cc1d9862d135a00bc0a38c6519061adc41e87af079e169c1b08ba517522e740388ba684d30ebc1df90fa82db125400b82e100ee0074449802f131a26b420c803b006605a427684c505b6051c154859328da1a5c0b681d50bc6005418c93010aee18b400b82e1135a0b6c01d826904ae034496382830d6e38cc289426998c633dc5a78b3f140a2d245a2813706c240fa0b6c03b00ee0aa424a801705c20074449802f131a26b420c859328da1a5c0ef803b002e0b6c03b802f028e0b844d69637083205a43168033064a1924118824d01a240540b686910d6e10443a88837107a20d441c8269051e1c4c8ed8d00892b005c170861901a200ec03b86172afe04bc37186df0b4a17c4154946d0bae077ca5684948bdb4a5419e45db949e290423f8a468b9f2a4464e959d1add01de01d84cd00ed169e41e87af106e20141e785ed1cb22fa21e7cbe117ca2f040388be284d30f6c62b41bd86f21d5a03bc01711260b8416d803b08f6048403b836d186601dc00b82e10076224c23d812106da26b420c82db037a0f3c0b484ed0c5a0e940688475086a15dc64186b71c6620dc13482831d3a0a3a1e7c077002e0b8401d889308f604841b689ad08320b6c0de84ed0a6a387431683a508ea54dc2bb83cf01fe0a0c6318eb308be03447198c830d6e144e74e8837051f0a3c55743cf828e09a463243a5802e00ec15882e1162600521b6c129131906f600b847b00ee0b6c17093f5135a30cc27680d104d200ec00b889305b60b8423d812100ee4fd461981bd056226b420c8205025223ec347869701a21adc41b878f02d2191c3168757050637b434084751d3a2b04147c69123562f4a134c6f90929030e37c80150e62057405680c319c106f603b801705c211ec9fa89ad083200ec449820505b6048427681bd0df214d439c8dc10c5a04a4158875711f633bc34b826905220a4c0688cf3051e1cc42c0961d0a820db47568ac92b8e325a1b6c6b7106e1f9c7708d2484d34fd432441bd80ee005c170847b27ea26b420c803b1126081416d812109da1be429a812905621d5c47d946d0d2e034435b833d1ace0c1413483930bb60e5c2a08581145211d40de426999e60a042f44205895a1d5a0dec83d106a1e5c3c287df079e06f41028361141a2e7c91d8b9c840b2f046098a16837b2d9c1b08b5c83330c441518cde82d3005c1708e83007501de01d847b002e224c17082db0be2186430b812f102655fc2d286df0dc61b9c09482b11096173c34784ed0d2e01dc5ad81530662318c61085810a823aa467e890d182d054e24a8b9881332e6404c84ec80ef005c17086170076224c30c847b025e1b9c15886df0b4a04a4425868f0bae13b40908cb10eae0d6c2e78341102655fc05986e30c5a16f42cb85f105b6051c25b80d10a2601dc04cc33d0132160203bc07702a6158c87b8325066230842c0826902d2066410285a711323bfc1d28ef90386038c30882bb04121dbc3b987690eca0db444a81bc8c233ccc1dd8f348b4f0efc1e491951fa2420c85e82bb0c990816946815304d208147988ee305d63c42102d03d01d205340df87630ebe4c7c3e0820521e5144e6318495a4de0cf2068c32501a225da23dc2b5002f3a5c00b4023949e292c0118a48875b11ec545847d14ad005e1d68513002e53dc64d40f59afe3c0203bced5092a1d6200bc03b099a244c01d801712ca144c29a84c509be0eb437c891d0566355c03b80f5159a26cc20c8e1d0b4e51d207ac3ad0a261be401d853500ee035456680f523224ef413a8281067103d6a58918b230a22bc0138cda80ef1be44d684191c3a19240ae8731002a4ca467e80f519cd005e4b2803b0a26131426f83ad0df2247415983250572244c30881ef01aa2fdc3258c3919c60ed475a873101b603247198229053226948c88077002e3d740138baa80ef380c03b802707960f344f791a680ef46c41e49155223e01dc89c4ce38c9600544d9918a987349c495c833897ef162c75d86df0b65184626f881b19da192c3084913875a244c28949658076144c26f83ad0df214d448e89131b3218642cb85ad0c2e38742de8ced0e0e1c7c2a987a70bb21c2248ed2ff067d244e37c833f067609cc6e84877a752289461c8bfd187a30bc4898ac28eb321dc76b46819bba2fda1d6c03b123a53dc15b8687075a1a0437c853523da4e4c30a8d6918660cfc26686f906761be467f85811d6a0052340d35709da18546b443ad8076247415b82a929ee144c37c84df0eb20cfc345868105221ce41d693d88a2713b4289803a923b00ec48e8ce303e6185426f896508323a3412880669bbb1cc400a491d99c607ac0f981e1007618546ee80930e621d5c1a584ed123a1bdc3168647093200545c88b9300462e5a6eece4f1d2924762768ddd0cf62472727c03b04a204e46eecddd09d9338e01d8e4f0e62338c0f881eb01261d5c018834b1096137c37c81f30eb226b420c8e8d11d60944adb8d5729620a046794ce39c9e00ec0f580930eae0d2c74a92ff052609440f580930eae3a9424c83f909da132c37b8e91113a1ccc383871f282a0eec67187289d4b14ec9f1447b88f6120452e4e4f9c9e019c7278e959ada13b2727c1f300760944727893d135a1064741ce8d09d939ae29d844c9c9f00ec12881f30c32)) (q (ReplayFast.packedGroup 6 0x338c2da477781b2103212dc41325a2096a0e3c777038d33ce5588bab012e2d5a677ca1d08fe2832676c3012675339e180813499c742cc30b4ce185524cf232ccd37026e31ea0d6cfff004e06b417d865899bf13740114c6b968e2e6c6358bb8826332ec30b813099b71a7c15192d499972b1430b8ae2822b120408a451b99962ca428d8b02999714a428e8d1a9963182caa34ca185fa2cc264ecb5317b6559c5564c9b9912240c56b4c9782b612a48944be18b0e16245f04c73894e51424bccc7317e22fb45b78bc917762fcc2c482a3094a1a544bc4c5d85c63172646c63d1a11320e15b81eb0ead31666288c5919262b446468f61190131ce6398c890d4e3282639c6a90d5635ca635c2fb28c1319661780971a2525965f98b5712ca2eea3f4c7e91b0e056c59b4c639db2085c13e833c98af4234805814d1df931567d4851d0a4e2eba4dfcfe716ae2f54558851d17aa2fc45588bc916de26fc5d54af795ee307c5754c51a3aa4532575c027195a06b22cec6010b3920a617c82fd15d5152631d882882db3c740b6854898732b0c2918c3c9507358409b8a8298674c542264c29966e148c6c948efa2ee45b4477929692cb18ec34a874d0ef604d46b995d11aed06d64b281b4984b4dfc73c464d8c9a34c2610d015262a40224fac69514d21a546a08d5313ea342c1fd8df8982f4b7446547e99b26361c6b88a930fd2327a2edc2b124250eb61d685da982749cc0269597015a1114064914e90930d34424490fa34a531c28641fba50607ec4874a3f836e28fa601c02529252fde8d9926d1c552fa62c285c6974b565c2224b67980632e2589c4751a752c3e9b785270a322c9a579c4ab0a5e049c8034af198ea14946354ab9a85a360428c8d46947f06bc55c49b399e22c72486c90d147e06dc59949139226303448989b2947f28fc4868aea95970deca7e4ac9aa661e6a563c2f90e9e1b6c3cd8795239120a617f882895832a4c64f96091ae12afe9cf9246957b02ac1b891be95234d5406e477d899a1df2547cf3723260f248cc48939126280a51ec2fb14792a369268a8d1e620f148c64a8d87960ef47994a57a15e0f2c7754a4f89be1df2525c31106163142524c3cb079a463a405cee91016428a523d0bb21860efc77b423ba25a438c11d8fbe9483036c9294a3d85f23032517caf31aa526a63468a2e913322644d48da094533f1c8cc8427232527ee17c933693df0c4462a49b386022b0a4d4c6370c7a34c24bbd56b04b125964b289771a9926965788d410a3a2c3a4c1c30b28e51d663ac8d5292ef0d7c1b18d2692cb0d841b18d0a927b087c491491da97e30ba489c30305fe2baa486c1b1035e332a457c6372881226631c86371a4d224e54681b3147d220e2cc87a690170efc85247978d263f8a3b9ca8714791dbe5878c271a1635044fa809702b63d7a3afcd970a9a35da3acc3651a5d1ce66f685311ef200d2360c0971f591a066178c3d17fa1aacb084665a7da1432326c3651aa9184637286e32502156c1f5844e8baf1b940c345a79e5a42ac0a690308b4b360c8e14559982a2aec55f943b1579144e93c833c8a073edc25ac1eb00c5125637086cf0dbe01d4a9f8d58849f1864127447b966e361c92c8c9e888f54ac5778158886b062c0c6852b251615621e7c11d02460ebe15888cb0d1d0e96266922c84d309c498c424f935a10620ebc80b17e505b61e483c3229505a6318862f17c90496018838c814742e47a0814d207d008e74b801702d20b840b6812709ce395c961811d0146008c0f98c730c1226a2011c01702d205b4170812709ce048c051811d1cae019c13992c300461abc18b8883024a2b2a011c01702d205b4170812709ce028c72b806704e64a6400b816902da1bdc170812709ce048c0518067065214fc72b82730566078408e92c3030e06849989385110647b431685812a7a075c49e8eb5136e57e401141d78d8230a4547850302b9028e1708e5700ce09cc96194f71f6e00cca4d8333258a028c14c416d802e05a437b82e102da14e472b824f03ae07cc61285812a7a111c4c141d7824653dc0eb424f802e05a4170816d00ce4b0c08e8123074a53dc1539121049e09a447d8614874b005c091816902da0b8472b806704e614e40eb824f26a2061a134c4df0dee1b0472b80670a72061c0d09331270a1a3c1288c252036160428284b483af0b8472b8067056e1a1ca388eb1258a4bba0b6d40d002d05a600b8153824e13aa068c5b70187163c2c680628133118424f40179d2e005a03bc9fb143d00ee0138b98802f005c266803a802f030c03b801701320ad400b82db005e007444982e1131a30ca04cc01705c2030c30b80770c3207bcabf803b1026163c2dc86e30be202646318152813301dc154801705c218640f7858f0c2e00ec2dc86df28da175c0ef957f01861b9c37185f1295a0262061c47b0076133401d801705c213b40b680d1082a125403b801d112600bc4c689ad083200cc0b4862d0996131416d81470552030c1d983a51906110c2bb84350d6e38cc41b883d0b4e1ebc1e786b303ae076c4028f5b03360c64017832503be160c79e859f04d20a3c7678f4b158e042433240c38c8e0074017898d0066030c221884f075e07548eb8cf720ca2cfa1d7c5930bd24ee40ef40c38c8e1a04061416d892a005c1708077003a) (q (ReplayFast.packedGroup 6 0x3002223c6411a31076602681d88857036c3c5433180ea0cc405f43cf8a72274a1c5c2ad2c150b5e3588737045602ec57680db0e910b06a4e8074834f069c4ae42bdaa46059a0f2c37f03c90abe18894d083cb182c9fa41df8aca197a062c9ef17fe0e6462d402180424b740d688c10186569406283e90045031601088bf054e36f40d6812325ba030cad286b5023a230409380c503be182c35893f31b860e2c45d80752b5a0c1416091e283bf00840d688bf1b7a4b7406195a505ae2302062c12325ba030cad2811d0a7e02ac49585b506664c840c3826f1b720a744758915018a1d020ecccff12ed06b635a8021035a25acad286830d1619f42c5858f03b21cd406984e883b319144788c5d0e6a076416c810b025601349788932835b00840d68023158a576c322838106fa25dca6991e5045d06b635a802100aa19140d686830d1619f42c58c170b1e332c08588bf11e21cd416c81d9909a526c63f82e6835b1ad401092dd2a8a06b43058e9703b2204c7a38379098e405445f93c31d7601d409c884d015e1bca0ecce9718ba576c91686b119fa4c2473e8075293604e417341ad8042551435a83e90c2d02ce1f78ede804302cc09380270042162c0ef94f71b7a1ac40ec85b90c5a1b7c3219369106e1f640f281ad16c107965dc8b7527ee2d1a0ecc35d0166077c153811d004253dc14b8123024e009c2cb81d909463aec36f86cf2c5a3a5c23d86ff0c42527486b88bb082a154c0e081e483b304fc92e81d883bf00840ef93f5117e182c01141df804202cc0938027117e008c893835d26d220dc3c787d908560dca010c6b5055e02cc0938027004253dc0ef853f0c8616d4a6680c283bf0f3c0d68c1f26d220f4389883725361f6426084bd292619cc60489fb1bfe302a0d6c5251fea2dca010c0b30d6a0af406185b5055e16e437181ad004222fa0d6c6b50d32009c05986b7106a476c41b87d90f1e048c15e812706e621f422386b3035a0004a568ed903bd06b635a8c1f117e1a640d68f092a55111e5b18bd12b362d2a1e7d369106e4a6c32b8b66855f111c1be835d01660abc093802729ee4da441b87d9106a476c1e7444799aa02ca1e7c699079e10ae26084bf0a4a12945ce43cf85162dd21b9cb5f168e566c5db42af816622fc0938027057a008c1b9889f0d321adc41b929b0fb20df41ae8559055e221ca8b83cf088e4dac03a43cf80460dcc44f835d0d6a1acc1e784a3027e2d7cace8bac855f3ffc2608c6b1769076609f8b75168e0c2c5dc941d0e2102ce157858b08561ac40ec85ed016658b22f6c6b503b213aa2acca1b140a2864ae88a1c855f076421594f7004e40749b48837106a476c157865716ea54cc54d42af98a6519c15741d988560a9c26681d90d62162c2dc86df28d9076626686b50856076449094f71026009c80e897929250766094812129ee1564153867d1196076406591231fd5156630b85b688f701d46e3894688570af435a8027002e204c45f8023224e16d434180d3195a1fd4a49917b055e18eca828b3e857b08f445f42a18d324da435c88370ab24e3c3c940b3a3f61b7c4444077983e524a00bc42b016601dc00b82a11fce40ec3de933f0ea61eec36d8717288a240c64d8311057a2b0488893f112390aae296850c80ef02cc2158077004613743de8fe705561a4c5498c9f1ae233c43f442aba73a1d343a987c708f633644d98c8914664f2464c40778856005c1558c610636051c1718076816710ac00b80b3150515665a78641174510ae2ac842b0ab226fc45f4559802e22fc059c68b05560aa401188730b721b8c010c2b11b31005e00b80210ab2511c340801b0166042c62580230222043499f8fe7006217b4b16860b0dce4fd4a83835d08221dbc4fa8c248edf1dbc53445eda67e3f9c4b2455990ee008609080178ab200842f6812b002e1a063de903b267e3f9c3a287db0d01240e5348d391a0a31f2340cab11792240c5dd4017a80a005c54145ed804215640959447004647ec215c5fd183632b498540218ab217b44ff8aeb0f7a3f9c57983f91506337c9ce89b3004210ac1888c4d0d0126ce50189b315ad10ae0108cd90f921d343498d931a4e10ac6d04021994a31c464f8a3319321a4c0104a8386360b8c14b8af693ff27fc305801706360b8c14b8a8315ef4154630913a9507182c00b88be93ff4fd41bc90148bdb17b45758fe70f7a11ee28d847b166e2ca456b8b1d16061a4c188928488f7511423d86930e9a1e144ff8c8925ae32424ffc2a30622335c54182bc88f711ec64f8d8713fe19ac188815b10392bae2f69447137f008c6568c1b261625e626e8ba08bdb1564a238023149a0ada03bc077204d156635985590bda21dc7f3933f12f121de60f8699004e17f467a45ed8d9e3082178cb1d05e232222acc5ed1a4a306c5d08dfb10ee1564a4989be90ef2bac43b45ed8d662bdc09494471196008c1bf85b90dbe1b8c3478c6310964cb4a5685ec9a4b349457bcaf7137d349666f94469a37047415381eb00c623941ab927a9a130314a0f4ce39b72142448a4cb7969a147c5a34c53968218d45c0416982d2314a0ecc1d9119603341094973812200640468ce28e6b1914aed8cb70e6a25ca65bd5db126632dc67fcfe5015d33f6321858b1a5216e265bc25904ae19140268cb699c733dca7445b58c86) (ReplayFast.packedGroup 6 0x12ca3f4c0fd089d1e4e34389308f170a9c01480cb2246422a2e6c6b1054e4ad4544811126ba0b4c2e985d90b9a0564aa7476b841a525a3a4c5970c6e33422f3c52519690ede04894f0873b080445f429f9966145c65a4201804e0a7c00b839d076e17042cb8deb19be07849b48f75106e20d42c387d90fbe08022e0c6f91da20944a9742018b2e296c2e0820118da343c91d8d168b8331e469a923b1a790ede1508127053e005c0f09369106e201438083b6873b0a7c00b839d0df20ad46cc439d85420a7c2cb8c1b002e07847ba858707390a7e35a82a1053e505c1cbc0ab0c8e008c37c91ed264256d214fc5970542008c14f8491187e3b7c2a08397054214fc1888b6d0b822daa14fc2a1024e0a7a1b9c5ef07be179a14fd369106e1e3c1b9829f1876147c7f843738b2e30fc9b488370f1e105401183b9064a0dcc41b87491c6e147c28c876b17b51d2641a91db107a1c4c5a988b71166340239bc6ef2be62c4c42c45c1a6d2304418285c08d3f1cb446e93bd1229170641b88051cb20d7441e87132536487432f866107f211d414189c3088913be0d185c0854322fc01382a088ef0ea44d442a185421a7c34c847724c6008c39b84dd26d220dc402870103c220f432383210c624a6c34987490f1613bca7c478b8c8e0d7429d94cd0d9e37b48228f3904360adc6e082588e932b5496c8a008e6f0a8434f847726d220f432383210e6e4da441b86310d261d2492294f88e933b4458794f88e6f0a8434f847726d220f43238321155d11de150869f155a11dc39b8a7f26d220d43a482fd19b11d266a29369106e15145f7473788ee4da464a883f0f8e28c49e48c8488ef008c3239369106e1be48f68ed108ee13740ad8d8b1a7a149c2a2469fa6d220dc15084150d26165c61f869f00460ee439b874916aa46ac9b488370d261dac29194f88ed71a649319369107a1c4c41b929b216a4f7c32f92e501e6115c3d288168e932d4c39bc0230d3e165c61f9369106e201434983032ace54cc3a485870e021cdc5dc84dd17b91d269b488370b2e30fc3498c9d0d3e165c61f802309ba4da441b83032a662eda39bc69904651a7e9b488370f1e1a7c556959b15311a7e8328ab28bfb4b3429193a689df13bc28b851d166113be6c08523164d0a862fe8749044e078427786d70b2e17f4150869923e2161c68e8f651a1d13be2cb822703c20a8434f84ef2a111a7e2cb8dea89df089c0f08fcd09dd17f6013822703c218f434c876b0b0e225455645b58a9a2c42150c2a10e9222fc01184dd0542089c0f08deb0d3247c433985871a0e16d457f42a1917e009c150869f004618f411381e10ed61adc2c38837100a168c1b285fd2a12137417e8b0a8bfb13747fd42a18046089c0f0863d0d324da43b588370b0e20142d184dd06ca31e2113c2a1002e00842fe8226854300842fe925f0e6e17f4010925f004217f4150921f20b91cde01282a1292517f639b85fd002e2b6a39bc5fd0e6e1b5c01280171c12535c34e8837107a4a6c3898ae70b0e498c6ff8ae883b3076497d44c18aa213023b7c365097517f62fe8a9f0e6e17f400b802516e638c40d78a0c8bfb17f45d087e88bfb1cdc2fe8793054e18f40129369106e20f494d87130ede24643c585871bfe47a23b7c5290c7a1dbc26e8361153917f62fe87368fd31e4c39b45fd8bfa1e4e31e8c028f17485448c476f9116009490a802516724da435888372c0e3e223a4c5ff17511cde00b88be8e6b16149e343ed87da008a1c5c59307151c5e0f988c08e231a5469546f3870642fa119c63504651a063058eda8cb31a4c95045ed8c5e3b822dac5272711154e17c88b88a9f03c490043ed8df2153a1ebc3ed07ad144e1928a86855b0ab44c842c985920b6227cc187021a528a260c4a909f10f6e96185391b0a2a42157ce1925dd005e01384c10042005c09382af07b64da441b8deb106a476c94d86991ffe195ca4943db8982005c157839d824e0eda157c127004237ac9b48837100a53dc37c82af1cb23b846e2839d2aca31bcace8d10873b31ec32c831119b50abe37c8127004237ac34c8ee11aa20e746964017804213046f59369106e4a6c41e94f7002e154c2f68121055e0f6c19093df208a1b8c141821b0a250f6e0108deb0aa613bc1ed9492855f4da441b929b0d22347c1579493095614bc650961d07f216d471086810a9a53e458d468185ca0e5a289c2570a2602ba2f6cdeb26d220d48ed883725361a6457e94930bda195e37782e5208917b657e86992b8e2cd21dbcbdb174e0edc5db4553804613742a945b599462a54ace8d748aa700846f58c0526d220dc40286911c46154c44a8b3b2aca2c32157d369106a476c41b86911a3e524c65094f915aa0abc5934553a9f22c02260c02729ee00845d184c126d220f438980210aa6419464944c185421be40108ee10b9d0a860108dea840314941b2947f0739005ea7b8027002e13042da8fff00420a8417d82008b6b13047ff8021169e0bec15044c1804613740108c1b0df2130410085b51dc22ea22dac02126d220dc60d8e370df214947708bb884032d141008b46898300845a78021098231d4531959d1a65130601084c10a4a2bc452c959d1a19130626082fb2925005e11e81270d6a005a2a9d5c317c913060108c1a85030a0419e409d81ce027223dc63b0c72)))) (q (q (ReplayFast.packedGroup 6 0x2dc2134d0ad04fe11c4134427f84d2158c396855e84d31534854422d878a181a108c453082e1ff20cdc3bb28b1004694992bd09aa117400884c880e3008c17180710d5a0334341831b00ea1cc436590ed0bd611ac13f954b27ad046e5478a491e6a0f1c7984109835e282a07bd2fb04b203dc63f40cd80460b8c03882b1056a042436586c90246049c356819b019a1a3c4078af909ce4fd4356819b019a046c2a190ed04fe4d0208dc0230d5a048ca38819b0236049caea80cd0d1e203c908826921da08b413f93bd0ca208440ae4269abba11b471e422d824e203c90886ad019a09dca3890ed04fe192412b93bd0ca208460c19630819b1a2447980cd2631046ea75826904e23ac414e80ff023638f20cdc023033623cc96f897283371a3c40793d88237046c9774109856a008c171822d06520ad4158802305c601c435686cb0d920a543db877d1d2e008c69184e702120c1c108884f0335084669195db1d2e008c00a87312442036c064846d148208442c086e70a6e14b44ca80af04be08bc5788a9701460c640d78b5916ee2dcc5c093c116f10c66a458a56860f008c0629221002a07242694295856a163c9fa41c9852e36e407f82948213139c0118109042a0e52084c64f19ba008c0e48109146a29145218ce713e1031606d92c080e3008c0388e97063601d41fc8473018a1cca038c02305c601c415a822d8d960f044b94229969a2d2459f83071681066e18d948b1519042654e8b5b22e62dc2038c071045a042401182e30562049c36295d4821301c411682b500460b8c0938e970452139c1588329021208543628da50c96066a14ac0db1d65066e30a85f706362a345138c5b13de5244051839914a24122084c2290bee3a5c093861500460b8c15883290d8a139c6d29471021258545468a27130652441b180a2821317dc09384e71d2e185400a85771eb6066c18c8023052e0a544ca895312f2110c18d8a8d0212289a114c229024e008c171832909ce3a5c09382150c2a2e5c505899519f2028a114ca0b00460a5c1948b430c2a2e5c5ad8b71171633e4143942a80e308b43be8070842b1bd48f6412580360492038c2b50d8208b4273802305c61b14364861505620ca474b8d232bb6369410a85b7002a15dc2be807123da548c2ca92c70d1e1714908407189ce369430a801509a618b42bb847500460a5c2fb8f5b03360a544ca89530886165446e868f19ee128c0388979148e08a413c81091519291e4f58527141d042662b8a47021125e64bc8b7c948f3ff4193814d1e4101c6337901d0e8a391c3ee8bb5175a2edc0388bb88cdf1a4c34a8bb282134274860909902123e0a14ac2972172028ca1e8f4122a2446414a8af28b6f139c0118cdd072a47b432785b6872b19bc1ca8a9d17123dbc5c545f78bee33e45f546c180460b8c26f86c50d9208b41588e9709963694374862d0c961b044ef8a468d832e4454e8b7117262e2c5c786930602148c35345db96ca04dc5df45b7804637ac54e8b5b16e22e4c1809440845b08b401182e30b6e1b24362872f0186176a2dbc22d00460b8c364858f899a0e9457b84e6845b008c17182b5045a1b2c068422d856a3a5c158802305c61b2c36285bb0b6e54ec6d286e70c8a1a242c1858d0b1e553432582970d8258ac963850b14fe08b418d8a99151a2fd462d85fb19ed1b06325954d002a2d0c54e8b970d822e1a57bc64323d52bce5028a0923962872578caf114152a7e5ac813716ed2a665c38b8b172a2a7464b8b8c952f2ab45528a97153e407c54c4af1941228445098a1d141a283c17c84a913512bae7d98ec3077e3ec2574c64b07ce360c8c44ad5a20a117488549e7804a304249ec93d13cd2b0e906890924620b42560c6131bf61062559c6090d992a566dc899a95274324866412da68204b2260cbed17e216242604a91943a28141438a08950f07cc6de4a83854e1abc28c8121124236f24d4c5251f41227632581888a7b14f444e89a88b6b151c2da49bf8c1e4482257d4fb066e4b2418a89be88531b3c298842888f711ec25744c197922eac5ea84c117e129fe5e38beb172e43ac5e94a698d5e1bd43664a63a24e1244b0c864306fa44949044565a7ba15948774a5b8d6e20f43898bf694b3162496d4a33ac36515c2d94a318a7e190c9c24a25a2f618ec3178b52940737ec3099055052e2806325915690ef1ac443b49ff85fa2ac24fdca1f17be2ac49e48bc893a71a4c812496597be148c55848f197be147c5dd478b8056274c357878a800307ac0004519854e259447881eb1b79145e28b8bb10a322f2a28bc517272127d6878959f21e9274e15386af2242008c30688f0937f029406e49b38d421a8c5e149a987ce1ca24c8cb750a3e2dea4bccb7506c62dc24b2c2a7123a240a4a3d5cb1243525c93892a505a6035c0a2491d854e36f4091811d063a525a481d5db11e323c4a4a8f6b292d23c616982d12b5e215246ecce5168523065068365141d22ee017801b006223d427348b9987a28940d88ac291670dc493d4825862e0cea332c30b1049069e08981a70cc91dbe89e876e904b2094a03459d8c6e1672353c6a711651136027959688971cc4225844c9167153449646658a5e1992445c53b174a39aa332c4ab0cc922264f5851d142521de9ae810b292d0a7e9f7829e909b47bc9dd44b38d9e) (ReplayFast.packedGroup 6 0x1a0c33d86850c8a163c1be83771eee54a4052825f02723bd40c440a5a73e195402f80910d9e105486b80a5087e092403a870b0e3e1bfc22980f304ca06241d888710e121ca41a389cf032e499a137c6831cb61b3c061864503e6097475c82e721ae379409c419b886a187a08cd0db102d030e05580c11c020434061893126ca28c4a51878101ae036424a822f1529030e2df80c30dba3804086808f015609bc0cd83772bee49ec98a9131023109be700810d018224ac2e9892b04de380406186dd0182338c20040c39c02043404785c50f7e1af406145d3a76a49a22e2c5bf1c02043404780ab03360ddcafb927b226249a22dfce01021a023c06080ab0666266c0cd93b52bee49a20ead13124d5030638b80c10186183c01140c18126030406792c3122a49ec1be849e818702ac32281f3023a1c5c4998333018616e4091837d06ee008c30b8035018a33840ea93b7264246bc46845bb9bf61e5a2dbce7723f915be43f891484531a9411441cf85b653dc0e7824729360cda29ec2dd0d5e008c86384e10a31135e5eb8bc10a9a135c5548a170a7a499226bcbd71782135c29ec7f723b64d3226bcbd71782135c9a68be717821c1442d44d797ca2f5c5e0854d09ae3bbc5d144d797ae2f042a685b71722135c5d9853d0dee2f945be8481269a217c3e3856f142d14f63238e970a79135e2db8b9109ae217c9a645b789c24d345d98ff910b116568c48b152065163e2dc86df0d1d15d689391368a9f153493a934c84730d1421089cf0472026a112c4630449150e46595708a2713c41f344c9a5c60cf2177c2ef0f2a21849e795ce85d7007c07e80310066132457793d10e5a11cc375926b05d614aa264c01f031203f6022807b019203f493c849487431ab455942c9a9be579a13fc1f3004109de16e80708483078400b423b8622573a114d59b06223d3a110c0271ee9080e317802727bd07d603886cc833707d40f68034828719f434582c9299103ee01182e281bf0c2c5c24049882e3fdc1a28e3e80870534003403f84ca080a006c00d07ea3a5a006c00d00860b6c01f800d0086156c8cc802500324a448c78049170a0ad40d790e7156216640688be6807f012401f929108ea003407d8ea1082628a4608828308262eac06f833d170a06dc5ef91ed20a903ee32e802517e500fe209855b25223a5c1dc83f507c200fc9688909228a3e948a09149228643fc07884550b7e09fc41881b1294a1eca01fce97007e4d8c86c403f8ab600fc9b19144807f0f841fa83b92522010c2ad800d0826050c9b18fa52282450c01f8599084e0d0c3d383690b7a16fc3d590ff0e560b1c95f80fb1bc1050e9b1914881bf1b8cade400d8086012420982e300464d8c19e86e30dca0ad405a80fd001a43648a28fa525220fd422785bb2282452400b8599084e349a006c04300920ad417180230336049c05a80fd01be4d8c19e86e30826097c3dc86e507724a441fa83e1089e005c5ab80fb04ee08840a18fc71f823f147b382650019088612090e921ce439487190d10cba16fc32687a68337010c05a80fd01be01241719363067a1b8c20982b504be1ee437c802307724a441fa83e10c22089c45c80fb04ee050c0cd8cf31f49066e132819b1f8e3f047e28f67001b16fc22a818d0019066e1138cf2828743447c6824121fd03ee78f91e10285010e2098faf01c6156c8ae84131f5e4a448ac84271d2e011c1dc83f507c248348b0915b018e03ec22a8343227619740cd87d325ea1eac1d080430b7a54e495290dc8093088405a80fd22ba104c02480fb29523ebc86e929122b23784213872b0f563a5c1fa83e122c2456c1a180428093088420992d100922424ae4920d077203f411484e31fda457489d8faf2202457c32e8085047508a6110922922c10886110822900924834ae4860d12120f846f485e88477017c132854e84530b743dc8221099217c4948855b0d921ab42de84132ba63a5c05a936307c2031c28985eb0b2608bc12b814304760cf41144513aba616f4209827704ae050c289822904773c7c11d9133225e220c7ca44c98d9608842de84131f8e43a49b19149048213248cb83e1120d13262098fc70ab64a448cc87f32325088626486cb0ab64a4416e95d31d2e0f8415a8047016a0474060898d018e085c7f68221233e466c8ce856917b22b745eb45138dee0cf2264d5d328862ada0a1d0e721aa43947c2900521c6434c78f814288e327f428981b11991117663e851f1931074e318869303a650a43a3835d03c21ec495143c79962008a1e2c695260d0f0625289a8872b147c74d934c860f190c85942b18e6254dca2b8444852b0c6c03a421184221f444974255aa8209542ba427f884e480c4184269860e2e5413f85f104d22e642de8b970c5e4da49ef883d215a198c60882670e2617442e9819d0cbe4294847845701e6003213fc2691732009c855426984fe2e3c14a8a9d0a4609a45c5854d0d463104158912106162dc214ac2950633049c5c44295896e139c13fc26914d20ac2134ce29063209a437a84df04fe293c8518023132a47b414a427f84d22e2c26f8b89094a0c645c885f11c520e5413f832505290e5637a8931172a22945c34269971e09a45c543198c120c1a14acb71052a2e5a183c64b21590ac65ad8a0b26362e2a14ac29716860a1c84d427f8046)) (q (ReplayFast.packedGroup 6 0x4ebc8858569142909861a183d3220a0fac78080f10772069400184d522160e8c1f384f1031a05c40d287030eca54b498b9063064a04340d1925527d2289c880419386860f4c88283eb1e02015484780f107720264205812b1e2a040c088810b20c6064c807800309aa442c1f384f104c21c0c0b081731f16383421c8e1084c33c040d283a2822f1e941a28117125e0da41b386fd0b0e129c43e82a50cf106e607881a508163c0402d803d000e06e438d8721064a1d940dd84790f820984142829d21f90d0e04c84e6821f044408783491c9a486c1d9427ba0be015413d8808831f063c1ea910e84f70d244478867056d08de6e4900e8133026488484b708161334262910304f608dc20a840500cb0d0c0d28e4d007a001c38e876900ca0d9c1b7910506820d141ef9107221a024c2338599221e433c6e585df133109ee04c91090792105413d43c9813244242669103068612dc0d2840b00fe3c0401e80070e3a1da40328367220a0d141d6c731220d0d0e20583bb079244146dd8f0084f71334881840b04f508de11b84cd2206026488481a50816294c13dc4271f16049c0574237899a440c04c9109096e069411b83b9075a44141a18423084a3c0401e827b000d109620580b48847133488183ad220a0ee42058423084e105c2128f8b009a02bc84781710306418c24a920d1e0112560c580f1034a392c01e800703721c6c39080bd0eca06ec2b4910b1b92403c268952d05f247da1d6c4e10772133488184b7034a0f841ef8f01221a00f4003871d0ed20eb420b8494875b069452f836f0bfe297211bc099046e442213dd3790e3908de0d283ac8133026426284cb046e09ec719409981321176205845c846f06941f3823688bb117c24e427b8ae2373204cc415096e1334881855b1e02102c84780e904f6117404c897a88bb03a413d803d034a01bc38e876900ca0d9c8828341109d09ee01e81a507720f6403791050e3a1da40324237a862442a0d2c1a5211d0396213872b0fda03941188237219e09ec88741a588160694202c0b51e0109ae205920c834b01acaf7810b08ba442c28c81a5028e0514089887701b2418c4218467076a440c88383d909ee38bc88441a58a3201ac22e910b2bde2b542b284050ade2a24266910312f600f40d2910120c6021c0c880e900b60adc2df92ff25c6091c7c5823104d605cc95d45bf807a021c0c880e9228e43f22b7c1a501ae2b548858191021603a402d82b7024e15bc0a384e90d5e0b422b7c1712202418c04385630a72395c0c3937d21fa0c9c422440580d610122b2c06b022657ba28cc06b2bde0a9c194451780b6064422b9561263e1d0a272c173211d12e6213872710a1102e6f4910e828300f41a1814082f7418c205910682f3549438e87690e364af401c8455084e24fc6f092cb090a01940bc817b0c7604d2257c3df06a2488224ad2b3220d09ee13d90f888bb3724af7440590aa57ba1f9c6930c6e1d32177c5870156272423a89f48183030420286d50db246844c883f3050e0c2c10f82ef0ce24d7a21ac6a9061a4d7a202cfff08ba10d420286b10fea0304118844f85b62472202c44f04021174202913e88bb10d48938022886b113c21a91a12a0a473a21ac435089e009406086d52342473c34d86b7106e20f441a929b0e26476cae8856517b510160608311089e425442c84050f1e566a227c8f11ffe145428b86cf1d22190c170853d07e6030410f8023218e145428b86cf1d22190c36a86d9086a2f8415195cf060a510a214c6d50db20bba202cd8f0a3e352a1f9cbdb0a3e2eda14fc6f70c1e2052060c7f5053e3ffc1f98cb70182191c21484051a92350c01285d2880b14543fa8cb71ffe3de41f9844f01b60364202856f09c9113e28a87f5053e32dc7ff842905b63de43238e01095e058c463442987e60a7c36c8429040211743528311089e055c7a79346889f1fd47ff8e01196d10a614f87f51ffe32dc06083f30db2146489f80270d321adc41b878f268e055c70041df8daa077c49d43f387e632da200c2e1218e008a1f9cfff053e10a428b429f8802113c25c829f092a20d48ed83f31a421a641454495a6d2348214fc401089e191c3fa84950802113c2df85c5053d174e55c923f1b4517163678647181e1fd22dfc401089e1b643fa84b908374da4185883710821e3c3d18e0106560a0c0ab841b133516863238c0e8a33353428f8d9289731fd40138d210c8e12566a486cf181d113e200844f296a0c2c23889e717f111c615c88be889f309c28f8c3c880332dc28b87f51ffe030c200844f0a3e2eca227c0c317ad100622787f51ffe14547bc84010daa1b4436c948b08e2147c15186a517b6161c37782ef10b2086c402873d066612e42d044718fea3ffc28a8f790802522c8d0844f023a191c36a86d90d4a0a8c0998bb70e6e0bbc2f885f30436473c199899b0d5a07c49b68c46889f1fd47ff85151ef2100421acb5f0a3e2d92200c11d0d9e1abcaf582a705ba07ac4728503080e49ea1f9cca70bce32aa1d8c5870daa1b6482686712b9d04ce09982750d3d04ce495813313350dde343867b05ba57ac56180be84df0a0c173424990ce06b20f6c6af05ba14620cbc4710ee5029634180a503e65512052c6e10c8a09bc05281ed0b5e092c9e8844f07e60622052c26f01863bec70586cf0d0e) (q (ReplayFast.packedGroup 6 0x38400881a507720f641e9806f2212440c98f80e521fa36a4887405d80ae3e2c008840b016a3c040d2823100ba442403283b907a642dc213910280cb019488387310021019602e91090462102c0098051016a3c0402b8f8b007200442b18453013a001c1dc83cd22064434266810f04f5017620580130022393423083d91d66134a02bc40b0026014472693bf015e191c02b84d32211015e009840b00a202bc29b93bf002211d402b84dd099a086202bc013081601440578537277e02d47808e4d00ae440c0038457221615e4903405780ae0144026801106920f4c13d9457021e2be202bc0130816014405793bf0c8e004405a8f01034a393497f824b00e643f487c84d322163bc48848457211e001c28b9103079a133402b910c8023102c00980b51e02158c882805d0022442407a845501da001c88184cd00ca105424181030fa501ce2b9857908810196003910301da01440098563034a102c70694d51f160d2ca9291070e4a1074ac4401180ba0044881805128d23e2c2668055002615dc885908f0afa06941d28f15025610c48319463220e05cc27b89f68023004c84785772216064420580b51e0203a456a805d220a01842b181a5077e00f4037871b0e424c7c0088765201e06fc42b887922020c3c97c405da20a102c00980b51e02069402e910907c615dc1f7908f22062b5488680e91bfa16f43258da680bb004c26e80511a460ee420580b51e02158c22a80ed000e440c02a83e9221a040c3e984832b02105487e838f221e09d465d8298800f01440098563034a02f4003928f0ff901460098563034a05c402e8f8b009a060c8479063031601448818065221203c40dd8763263e001c1358f0080cb0144881805d1f16423c0c190630316004c0b88563034a102c726855b1e0200f407481bb0ec64c7c03783b912f6118424d844309a5014602e8f8b211e060c831818b009a05c4009840b00ca10fc04c805100f23c02028c563034a393407481bb0ec61d9498f8051219e03ac87e882f09a50146028843f1c9a4bac125825521fa43e456a84f280cb01747c5908f0306418c0c581710026158c0d2910901e206ec3b1931f00ca4a4478080f50e850196205806501023c02032c05d1f16423c0c190630316004c2b181a502e2442407881bb0ec64c7c3a1834900ba3e2c884804d011a0ee41e6910d099a015c087818f0069017600981710ac6017488180651e02423c0399063011e026c88480e3077203d41a4889f2aed038e07081a52a4a0414390910b0eca25ba04dd08f00ca3c04070805d2206004c0b88563034a102c72684cd07c615dc269910b087a064404c8389037644142cb85ab0ec6126c88680270f9611946d3822c81330f4493e4073812a004c29c91a280cb0174948910280bb0174071908e80bb05c4009856308160194807805d0ab636ec03f9109220a0ee422a84b880bb01041ae81710ac606942058f01127e4424847805d2bc50196020835d002605c42b181a50816042c9d7910b0fc23c0449f9109211e06440dd805d8ec61d8498f92872a4a4a9c04d897b221a1054230929e802706941a183b900ca0444881805d002605c40398415086e3e2c02080990ab63c0204cd52501c236ba039c06508ba0172009c05d00ca102c0098437015d004e205840500260d0c1f7806480273e2c009810d20c60d0c1dc81a52a4a1c7494380e10222440c020806500ba117c205849d082a139404d4013a21a3e2c1a183b9034a549438e876701c204448818041013204ac02990cf13d616640f481e7012e004c4b6405d8222440c032834307720264205910700ba042c3f08f0107de4434077812b009a014c0398f8a81df0444881840b00ba1f84780803d220e0d0c1dc81a502e203bc7c5952501c210846d740ef80ba042c9d7910b220e01940d281850306418c28784f714250176032834307de403c02e910680e7433c2cc894280bb04448818065068606942ad83d91e02441422c821d00ca0d0c1ec910500ba1354885806506860f6488284590222440c2ad8f01007a443404583b900e61c6c95e95270b7a369c4369101211e03bc6fa90fc80e73c040d28072822301941f18342820b03c40d280392a4a1c7439092870eca026c90b9579082a05ea081cf01034a2042032d109081610140c99103211e03c41a183b9034a001c3928771020a02f4032910b0ad2121a032c065046d02f62058415084e02bc7c540658132348c0d29103000e1c6c95e834309d201949658a6d146e44148638db680cb02640c681a52206001c39287710e421d9407883430772030420580bd02063e2c9df80af00ca39ec20a8a61037e2a1424483010c6e04d2081c1a5000e1c943b8871d250e03c41dc817902e64414831846d0346157a032c1b30132417c69181a52206001c391878301e20d0c060840b009a4efc057812b1e2a223c1188e7b082a044483182b724b601940ba92ff21f204d487e865b04c60a3205ec1a5000e1c743b4871b017a4a4c01e805b06860ee404c840b1c9627cc43289f9127e3e2c02680af02563c5420a810320c604ec0b086ab022e4472082c1a50326440c00387250ee21c843b2871b017a4a4c035908f01e20d0c1dc809902e224fc7c5818320c6021c0c581bb0ad2442c6e4900f020a54b40dc8a671fee44720c9d08f034a064c130900f0216) (ReplayFast.packedGroup 6 0x23dc0938dbd1772030450e8123023a06dc74f949712421f640e687f9096639bc5e941938d6a06b40c688370fb22f1c09f8bdd1c2e2ee40938192835b2f1c5b6821d043208045f28027024e1a640d686b6843b04fc5ee9093170508665dc813f17ba04045e341bfa24e06fa0fdc6430709075636781d483eb039c90b41ed8a5a36120ddc2ff037507a62c98ccc83cf0ee447741dd8b861bca0dfd2270d0106ee31d824282d318bcaf9413f943a06ec5c1813f155e05a40d78bc722a6137c3cd8ceb1771064e0b48a1c827f04fc3eb91db178e1a8c0dd828b170504fe09f8bf3024e2ee4271803b178e129437a887d097e4fe45e9836317521b3c3978be4827f049c67d81bb170628740938bb903262db49b08bd3031a20dc94d87d90f1e009429c8bc7094a22045d484911d3e04fc36a835d10762fbc0df8b548347068c50e41bf85fe5884185821f29761504a5581570cea143a0ddc1b917e606ec37c8023143a2f1c0df802505b653dc4128e572ac6215418285a70e32150405941bfab3a2db20ddca1d02d206e6271802282d32fcc55781b91772391441b880503762f94150802517de05a43808f2b03c253dc5c141b997e62abc0df8be5054200940c6883f0f8e2f1c9e48bdd03722e0c0d783011c6106fe5f98e45035b09fc5aa81ad03de07dc3488aaf11ee20dc41c80e91752190c1c187571116101c8e6828e83772abc293827f004e30545128ace83732fcc5e38aaf0a96008a0d1cbc703262ee40dd8e1f10b620e40dc81b717ba47640d14193864a0ae45e388bf03262fca0ddcbc70aa22f4c17c8cf083732f1c0dad15324ae583a0d1c4df17e5064e0a78b83061a0ae42528137268a550c2a88bdd17a614b403284e300e20c6c81341918fae476c8b2414f978e008c271839517b9017617d805c82130b7427180708077064c03881090632282c0118b71061600ec5c781b7124a2e2a01dc03b032207840a78b971722008c5b8819306164a0c5c986ad16b61a9437a86cd0be24c0c5ca4193972e06440f0814f1722042401d88c90d5e049c16e82a72b922e240fd8123023a02fc5c991710946247468d8b870a4a1dbc5ca4191972e00ecaf581a3170e06440a78b910c6e2d6c352802316e20c2c0c981a585f24ab20d1c1a31686053c084803b2bd62d6c352802316e20c2c5c88333043641345ca41a3807657ac5ad802316e20bfca244191807614942908b8909be2e3a0c7c2ff0869053e01d814f2bd601c4084803b029e57ac5ad88c9172e049c0118b7103263edc175818f1686030c4468645170e030431c8ac6831f053c01d82b72a1617c4af5818f17262e5c0118b71133a2e520a7c03b0212049c0118b71032607cc5a181a3032217c42d68b97029e0a5c73a9471018215220c8c8c903de0424031802316e207cc5a182ff024e2e240c9899f170e149432086db0f4606420d1c2770075064e08486950631042654e803b021209dc1344109804604245b8403b973200ec5c3802316e22e543198193153a0c048ef419380762e1c5ca86331732009c01188bf032607840c68837100a1c045c8827f029e4f7c5cb419380762e545cc802700422e4434c9263024e265201dc0231732064c01d8b43172e053c0d1419396e2069454e8301173209fc0c98b90834b2e640d2864701862e441ce8025031a20f45cb8321172906965a18b99029e009c5cb81a38c764f7a0cac6312121064e0118b710b2e26b45cc8193153a2e2caff8a0a83272dc49b488410f46106c0c8c14f2715063e30486ad031e25c437181f4831f2d6c352802303e62dc40a78b43061a529a08cc0f308ae04620c6c02526d1062e35782dd123905ee26f8a690b9a07b20bcc311015d053e5cb814f16e105ce1c481b523610116022807f00961fa2074c30301d105ae304954682c326640ee825c82770b7435782a7009602fcaea412b8bf24f7a08bcc651639044626e82bd12b903561be80d4821f506c91e40f590b24d32078c0f109c2287a078c0f114ea3d9407a410784364112082c025073903d607884dd151503c626e8a150d3203c401386b7106a476c07a934d06fe294c539853b0c86449c52d8a7081eb009c07a8f6514e61a6435b883523b620f438988372536411437781df05ca55a2081cce90ead03d634c80270d6e20d48ed934d14dd03c623f8521004e4e5404d854d14e503be59e8b2907f62c0a075c58d0b7103a629486410e8903961858c0c81c714fc32382ee81c315349ba40bd8d46153475740af843e10a44f2409d83520c8a04dc62f020d026610f83b0810329dc0d78cbe80f31a6c3ba85c680e714dc738406f85be1abc01194f7054e10044df894680bb162402e40659d6e546ca10850c80bb18d410f82a30475015e0ca958480a31b8ca008de7067500e663090a0802716f432540118e2a0f9a003c0130022015c03280072206015426683491012535429b86430895001e02e840b002602d478080571f1600e40708563034a001c8848577211e442c0c8806f220e116c1a2842100e6418c04081bf00a201e43e24051864a441c02883ff09e205ac0d09101064e4abc87e4081834a1d8c03cd31f1b6501ce0b9823880df001c884801108c2102c05a8f0100de0f2c257910c80df01940d28a0a800f0194008840b016a3c0400384530759019602e840b016a3c0402b8f8b0072))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3a155d413258e12c415541e38dea0754498888d273e081c2839519022638f426f845f2566021420683592552239c7f081e31ee6021426a8fd483c725544da897f137a265c1b2852503c5081e89891b924d10756045808501121b3c70582071bb207546f142079c161e0436780ab040e526c117807501b6103a103ce0b2516022c0448def1cd2081c72a8e6c85931bd4045808501120b24705934f1bb239a43878e551c790b26157812728e218b427182c9007622dc46688d311860bfc29283908593138c74b811d28e21bd4043808b29d609dc164930f087641da164c18302260b242198e3d0a0e56c2164c08b010a3e047648fa71eda053454842bd92021a94a3e42af855e06e447e41d5a3720752158cefb1c150abe47e802309c2237c469839511ad0a969738e6685331e54430935313790a3e0458085011238ec7298e66851b23ac309428b87ce356c8c34285805200c464195ca84f70a2c100827b0c7e08c42cb828529ee0b6c15381e11036394443b8b171eca2cb2145c28b050b049c142428b84f62a6c13d863f0aa62a9a142c39d05f60094060863f292509ee0b882a10c7e09ec181802503c2524c0b8852329ee277c5bd818d10821e8c01b814e84f705c41508025060618fca84852326d220dc402870117b509ae18a8f6884d31a940b44039863600e2133cac50c2501ee05f923100f5098e4868892845b242405f4091803202440478faa8287050c1164261a7320cfa12ecc2f040230b212ac0c72761092eadf867327d5090e2d79238847f097c157825684774ab43a78986847334f428e8b0a82df17f4013869126d220dc0b789af04720c0ca4986351d1108e66158c3082df16d42a6854702de331c6ae4237a0823d0c0a690ba846b07cc15b423389c209da116d5a5052d088611089ed144206cc5114221947e301c55a421d871201144ca923684332fec1008bfc81c306c407041ff8d2620aa0e9c60f0e2d07362928e80823307ac12f40f583e657aa04dc6cf244a112204cc62f004e4da434c8203261620f44dd8c110cc6099c29487130232197a022c045142e07340a780f50132086450f822101360b8437b8401056e286c50c8793046d026e0e68219143e0884af58a07013208740a780f5008a285c31b809b0d26282450d858703a61b6c502879503fd088604c821d008a285c04d81e12852286a10cc0990432053a04cc099039a049c060421d8132053c0228a170c0217fc01d8a1f043a1384060421d829e011450b8099142a18dc0e6809b142202f411d4099829e011450b821d045a053c10e81b9141203d40228a17039a286c071830b140a026411a421d808a285c50d858701ea053c31b81cd143e17fc34c80e3044208cc50240f5829e283411f8a1b01ea285411c84df0136011450b86370d261d143e68a0f1eaa087207aca110136011450b8a0d13a603d211cc239047f011450b814f0c6e073404d8693143e17fc9b488370e9e149411dc127141d08e629284df141d08dea1d8a04839b053c11b8a15008a285c31b809b039a283c52380bd142108de0228a17029e07345238a0f0136086450f84e30b3a00ea116c601043908660228a170c6e026c2ff9492839b27ac0228a170d2621ac078803b004628240e6860305420a9c9b4883d10721ebc0a786372c02222436784ab14221cd450c8ce91d7e1d5a0e6ca1f01e2008c50489eb008a285c0a7863700761a4c1cf84df1429026e10c809b01e2283a04dc09b008a285c0e68a190be6053a0e6c09b045a287c20081cc845b01140828a168137011450b809b143e1a6481a8e490136287c3238045142e053c91f8a1a8137073425b86d7008a285c37b853d08020b845088a07143226cc252858505f60bf41518a0513d61b4c32c81e111821e4c15b40458136011410cc023039b0be4504409b808a026c0a781cd143e09fc50282ff14121be450d80270bd90736271809a808b08645088045143e026c0a781cd141a18e411f84dd141d07365088045143e1a7404d814f0432190c29b912706fa286401381cc8433011450f814f04fe008c54882031435011610c8a0d0c86026c29b84e3008a00ec50886a30dea08b42f8860914320ac41cc87090136190c0a791ed05da28143328a08845b026c27186f5045a04241d0422d942200ec321814f143228cc1cc85fb0c9646ea10cc09b029e284410c8a0f07820876271803a8433137c04dc09b0432087430784e6843b286c1168237018628140a7821d0c86086450786950182026c17d87470f621564267835d0e2108de0a782370c5e286a11bc9eb0432283c34a80c1142a08dc50489df06024adc5084237845a086404d86f705c21b34273867d1c0908b650a8cef043203042a78a10843b18e431d8a0d0186281210cca11142a049c4f58523029e026c270803b142a12042a7409b943e391441b809b142a287c348827f024e27ac5028cc71435026e50f8a150182026c677869924661534508409b8c86287c50a814f013600ec893837d1432009c10c409b8c0a120404d8a1a84331a648158547142614c40e6ca5b1435068e16e8a82832706dc164414f829e2e0c09f81a316d9053e0c98bf30046053c2708bb8827f064c5f9813f035b008c4df853c827f2e0c5e3813f17ba06b455781b306020c2c19690c50f3106b609f8bdd03262fcc35782dd054e) (ReplayFast.packedGroup 6 0x1d543f285011361020e00580bb0172020c4e0851d055e25641808087010a05fc0d7888482bf137c469414b835e011205dc0830172021c04580890296208440f87950f86057c05d81650a3a14040be83011cc23d2431789dc82fb0abc4aa416581720abc04380891cca255a05dc0b9010623f437a814b10421d7400482b1055e05944ab80bb15ee26020b2c0b9010623f40a5881f0f86057c3bd82af010e022c28e8e1b09fe19ac26f8951134e0c04317874c829723f405c8087011602240a5815f1cce272c26f8e1b134d057e043808b138e14044dc414b811602243f2814b02be399c26d415f81720abc4af89c713b20c0428e83f313c5052e3f78795055e021c04482df11fa022c044862b0295020e004808b0112020c3f587b11152399c456408381720024451808701161404450400b8172002415780870116002c44d88a31b62020c3f588970f6223f400480f5114e38b4454400b81720abc043808b00160c044ab8db10fd61ec44af88fd055e022c0448e2d0c56256c0a5c16b11cd002e29180b9055e021c04580850016255c6d887ef0eba05fc0d888748017148c05c88fd010e022c0448e2703661d543ad87e50f4236c400580f5138a3d244e3400b80160cb205cc0b913c602e4157814b010e02247328962829702e404580890f221ec4716862b11ce23f40b589dc8173002404580890172052c45482a502f9052e04380890a46052c7138755262639920a5c2af11fa022c044895f05fa4c147a4831102ca03d44ad40b9811602240a58e6710421d743ca815f02fa02ec05c417d80120abc04380891cca226a0afc15f11fa002415882af129a08544ac415f8116022473388210f2a021c732414b855e23f400482b1010e0224454895f13a239943c887a909c625d40a582151311052e04580850a52519205dc087010a0c04294818081730abc004889b0a5218cc47e82b1011602140448e67051e207c4ac87b50dea14b471c842d272611f44b4400991fa0abc0ea800881070c34043808b1b624d9ca68400b861a24da004c00b05ba0024043808b010a3ed40c190768017002c00480830636021c0458085061641f40c18fc28107021c4828959124e0bec9a3879510c256444aa40098016021c05c85410012020c482892705f64d1c9c393fc8107002405c85410016021c042808901063994a3e87910d4a0c4c0dd89448107021c04482bc8013002405c855d0d5e382c0418087010a047416e82a72bd63dec98a886724b5002605c855d010e022400480bb05ba419a05dc08701120c6c493831120d1002605c855d0a82021c044947d06161a8435286a320d20c6c0d4831f04fa419c83082c300123fa205cc089017202ec0af808503063e7a05cc00b010e022405c8917120a39943c7879b2c5221ba05cc00b0172052c043808905f60bcc3c7879b0f221ec41898795033e05f4042808913c606ec4af419f811602242b3832d12c6399c4af417d8116022431a86290cd21b6a0a5c0bb02be060c188814b02cb0c2c493414b810a022416e8f928177057c0058085269e02ec8d4822b040e035c0b2850915da1abc356814b08ce060c7f08fc91faa3dcc26a89ee82bf002c0af80bb0016057c0439089252a021c84080b90a9a09320afc087011241cc005928d010e02244be9071017215a482b40b9810e022c0448959122e2744732863525ce189a005c08b03c602140be8fdb02fa021404581e30ea2208c7e1815f03a2067c7b682991fae08c412684d51f9e383c7e580b90016405c32284ce81730214045808907ca3e6a005c085011602247cd800b017216f42f085d11f1e3f6415d859904123e1c99282470efe3e9c1448f8082bf07440be81e3010a022c0448f9b01b61d4406c815e83c70a640e8817d0592078c94680850112208c7ca82e513364ed418442e581120214946819f1ec63e7c2bd8f9909aa09320f1c17d03c50b260e88ef5040e05f404380851efd0a660e883e684f357e402241e3810a02247d141d183c605f470080830d9e04cc08e893104f2142420385030d7e26840e88ee684f3022c0428fda849b0c2c4aa41e38592078a0bec24d02fa02ac13c89c1061e15444d8427981160bbc4c08819131105f60be89d4849b060c0f180ab0a660c641268963010e022414c424d8a6602ac043808b01120b94185824d210e41c483f82791c82243c06c945c849b021c045808908fe093218cce871a1252ca172c2e5129905f6043808b0112258c4e5817d1cc90c3e043898513a2275427e89c085df022c0428e3b051e1f243f28eec85930b24043808905ca258c14cce6506160a620f1c087011602244ac89d103c62752172c087011602140448e3b0f924c4c14782df9cca257a164c087011602244a6898f049b26240f1ce6710421e5473241d5855e021c045808905920754a3881e3049a0b7c0c1906e85bf075437a893105be505417242df8dea075449892b328e20934446808701120b94283951720da0224043906b09c6021c044955d20e20eec16f42e58dea38f4271955c83c71bd40ea8931111a022c042808903c64a3481c92b31f320b942838f9f02263d8c26a8955136a26f44dc82f906160ec498242e5a0724acc7cc808501124f0ca098f971f3a0eec27182df92d2259a0f1c1d50dea24c4446808b010a078c27184df071226547e541e383c6)) (q (ReplayFast.packedGroup 6 0x5ec025407b80aa02fc014801b0b9236f426985ad03ce29a44f0801c80eb00a400d80550b9202fc06380db00ea09542698eb3093600a400d80550b9215fc05f82a715ee398c26f804a80eb036c0638029003601542e4849f01b6031c014801b00aa172405f84d31d66126c014801b00aa17242bf80bf0e5e062c025c619135a012a02ad5c91b79012e8b6932f22ed00a6014801b054e008c02580550d6201ec2c5807d05ba0b0c163934b00ea16bc75d834d0042484c2638d29018623fc03182d7071501f62c586b1054e02fc75d82a7069a131c6948dbd113e16bc891809080eb1a0ca9f8b0700e901ee02a82a7009601ec358824f069a55da03dc6b100960a9c16e813b017e1e2c2618a2b0d1d015602a81a31bb5015602580550052376c00d82dd14d226dc08586ba80ab185c2d795ea8067098c017c22104f628ea014c4cd00f6012c1538023017e00a4358935d05a6083489182b72b2a00cc0178125048616a453488ba80670834358804b017e0a9caca84eb005f0a9c406828480530a9c01482d30d5e376a014c2a71bb61abc16a92712bd5007601281d6803700cc00e802f00360d24025807d1b5a0a9c02a8c7680370d24025807d1b5a0a9c01180290036564ca2b842b05b20b4c2ee82dd11ea13aa03ecdad054e008c05f809b05b210ac0af402f8066042c017401d803a00ca017d59301b2051200ec02f005600741a484cd071a219c6de807b85ba13aa019c143003e0a9c016803306a201ec03a803106a645c41da80db045e050c0198031054e00b41a9801f06a201ec03a9171076a036c10980d927d2032403f95371d6a0d54357802300fa046c27584ed0a6a049c15a8581053a544cacc822701bd01f60a182a706a201ec03a811706a901ee0a18353003e00c401682a700fa04e403d835522e254dc08b8acc82730d4401982a7058a0d5409c949b056a48d20b2c0590ead050e0a18023085648820a1d22101b221540a182dd09d61cc403a83b31b5a0a9c16c84c50bc5057e99a94988287213c0a1807f019248820a1c3b3159a02fc6d682a72436172c2ec942728f237549ae41178d5e175430b40ff8c8a029416040f981f206c40d78cc081f328e40d98a7881df2e7c1b28bae81cf50645a540378c7606ccab3803681770d441ac85ee81730114058cb6917862f6409b8d9b0a9a19dc26c408b9762340c23f8d3e810f3b7c66f80230922021c2758edf091e3b7c07c92c30df201340c180b90162395c46a82db065206aa043cd79008a3b7c37c80b9067a395c07f808b010e0ad43eb94f70f0a3414652408b9dbe1374262808b03da126a05cc3051af23b7c4f4802319be011404387d70f0a58246528317062a214a043cd791aaa13ac74f84910a4a34c2040c4f1010213746c1408189e2020426e83e68103056c022907905fa14740b8804120b606c404082db09ba2cbc64c84a906222072040c045035e056c17e851d199e020427d87e507e6334a020cac5024e010497988e3124622c44e68993127a23a2020c4c509ba01046c180410a820dfc26e8127158a14bc28581a7010e101c20483512a9a02e415a80bb1272182c3718c8704c6415433640bb8c963ef42ca811681731374020852f0a82142c043875f158a101c625812707f207945f685890c46207c3e389fa810f14bc02085410a160fe426e81210252049c5628867111e204c0f28c4b0ebe0adc0438bed0b1202ec311891302be38d2020c1210252232c1bf84dd024e2b1407786cf034e0104433888f03ca163c15b864b0d6602ec162814304c6415484f404186fe048407781291196049c562804110260db40f28c4b010e0fd43258bed0d4213740d38045024e2b14afc80bb1fce057c496404186fe13740d3852f008a049c5628597056a010405c835b074e004205cc4dd1fda102405c855e80830d0429784dd077212dc2858e8f22d6101c1a88c4b2a9a45d47dc804106d61eac39587d302ca4604626845501ce109c428861b090505961f8904a81df0dfc26e8127275204a44658ac507ce0594433888f10260db40f284111896192c2c795e5237a3af434b91c101de24b41818c4c82cb13741f3812727522b140be8bed02ca1a844098c4b0c963af47f3892c82fb0dfc1d481bf06b5059626e82b515d1057e0938ac509ba098c82a82971c4902ee16d802309564bcc3678a4d0d6604a409083ae8173011441981a70e5a57e2045c5390df2061c2778f44806f1e6c01b40898d2a3072043d33f09ba4e72042c64529820e1a005c63527c90026004800b064a22fc0438089031a20dc3c78e64810718bc3a7400b8012002c92886990011002e46188372536002c26d8009106e020c3bc8085011209fca7b81e1123e0bec122863513c5020e004827f0f1e022c04189008117021c04482fb05ea0a8c4a24083810e022417b400b906e4a6c04580891cce23b2004c2af1186020c005800910de06bc18088fd010e021405c891709be242c4888527094a12f4925817e8173002c004886f0106389c3ae880127922442004c083001206bc434400981060c0447e8087010a0024713817f11be149c0af40098eb61e8400488bd2656020a004c0830602002c47e8009055e021c04280890d5e053c14381bb052e0c4c3cf832b060a0b7415390751be20b4a041c0091121002e00580b9010e022c05d89c10106) (q (ReplayFast.packedGroup 6 0x191c13b8e9709be01141f38023002a00ec19483a50636412c4629237202e0d845254073802a01cc0f5875705d6132caf4407384660adc34380730d8e47d2039c2b705520762037c06f03e6191496e807315c62b144b5881300fa005401181291e8e06f42638c83082225dc07d82950d86076a039c14f00de07cc0be817b011201cc65895e10be2183c4d28d4117da363434a80830c5e2964413821b04de1982039c06f03e64b7404481fb056e0054039816b01f501ce0378089014a191404a80730182008c00a803b02f62de45b18bcb13be0c3408a40958046005430b8d64811301bc0d380890076005401181ab030202545d741ab8be217ecaa38bce812b1a540bd874f10b201bc0c2816b012a3454633806d1951025634a847d06be07342178283012a24ca0c2c17d17a902260c08089175d060631786391a2d022603781a702fa05ec34a87450fb602243078b291ede3582044c64515560d7463984ba80df05f45ea818502f6183c270806f224e298c61a80c101121a545d74089977a1d3c42c8089269a35f2044c6a7179501be0c284e102f601bc0448b27030234fc7b78d5e80df0b8437b806f1b3102260c284e102f6022423d8adf16ea3dbc65e408981ce061427081a702f6022460c8afb1a0618ec56481aa8113039c0c2817b154a18e42708baf01121e8c0d5c4e1175e1a54307873f272e0cbc0d98a2d05ba29a453c41a79bae340c2948b04830b05ec0c1c023002a053c5b18b7901ce4f4a0bec18302fa05ec0a78b4b0c764c2a0c1c5fd18aa13740884181888e30da0bec1830302061431b818d10821e8c0be8b272c0a2a020cfc2270bea24620c0c18302f6300c0c08c55033b137400a4185830600540c0827f02f6061460184dd1611061613f8b210306063442087a302a6330cb028a7a830709fc0c1418184fe06040c1c2a11799060613f8691031a20dc42087a303022c846288d7b29f2589c0a98cc283030604192818d10821e8c0c180f922a5060e58f958713ed0606012869902f605f46018ae129ee0784426417f8c260a2a0bec63702a633120bdc2fd154905ce01382fb236d054ea7b81f313b653dc0f595bb02a600d43168173039e0b6ca7b82a70396096c05f4173a9ee07cc29e82db02db192c0afcdfb0c26462a0a9d4f703e614f416d862d024237ac0e7825b017e0bb427441438082005209dcbe7177604e61b28baa825f070c6df8dce825b0e5c0558647092224542018e07018a2382095c2f9119d04960d781b480af1a843a292ad03fe4ba449687dd104e06745f4866104da015a08dce9708e5045e14394ce8223008c00a88be81e714743a740eb84ea0a02067cad104324744b0140cb869a30ca05bc37b02b9026e6ca8f5c81332c9472340978b6a26ba03cc0cb019e157a025c1c71c8500fe2f985850c6e0ae40c68079205604ac72889e7107a00fc3d78713264a3cfc9ee845501e6012a03fc6f504ee0e8203ec37901d501ee29b80a5070d01d60108015056a0072030c64329710026004809880af0024a7a404b80123c5a024c009251100766de858b0c1601242d986df003a0064358804b00ae0ea4a37886680af083c305858b025a2782025c60b0b16012400e85b30dbe36f400c86b1284e4d2c1d488668093182c1e9801d07021ac42c581e91b7a0f5c05f85b128de445200ecdbd0c16012c00e804908ca162c04840498b16182c02594c5121245dc0f4801d00920fda025c60b0052449c959917d0096460c2c583d30b6645b4371841707422eaa025c60b224e0ee42c5859707ba0f4479693f515ca45b4aa089431f7500a600e80290b16008430581e9298a45dc107812d0093182c4848f2d07c616c48c1804922fa11ac2ba404981da11543058061077216f4a9383470f664bd49f3928700920ab4b0f82cb011e44ac8b0805720f501261bf860b1d26162c358804910e6212404684f11f760ffc6cf809703e90126749946e8053182c00e858b224e0eac1d485e107b2001c8c183b90b2e0ae41e983e10b6645b4796862d081a00f4076917d00920d1420b936906d220f43d6876d0e26246c39280b70cc10076305918a8037047449040158076012c16e807b00fa0ad400a84d30afe006c00e80290c2e008c0e4857d00ea4e4c03f8153044d01fe32586170aee05cc09081270222130203ac6490042415450040298c5a008c23a8af723da280c9b4883d0e26197c0a7401b804601f4025807b002a134c0e4857f056a3a5c16e8029003601fc246844315ee47b403a82d7135a33dc621933309ea2a32048c6b1298a459c2f2407f8d6201f4025807b002a134c15a82dd00360a9c03f946d09d501fe01181c90b2616442c586490c320edc55f80632602095a00ac04b056a3a5c16e8029003600540118619025e00843229055052e05b203ece970dbe012c16e802900361c2438383bd0f1a106203dc04b05ba13b203acc5f0c31015613180210065012e014801b00aa202c6de80530052006c02a85c9017e01d4575818500f6012ca06844c809736f402a80bf0052006c2e4807515d601f4029818500f602ac12a804a80fb014c0c2849900f715fc269844123e501d603a807f00f6015405f807f00fa025429c8187024e044c275818b042a087203fd40d00fb01d4025c02313be012c03dc0550052006c2e4934100f5012e00d802900aa) (ReplayFast.packedGroup 6 0x192c8664019824e0154026806f003e1244026804f024e01540198493016a187c090812907ce0fbc262806111d6006403f88fe80c30f9c6fd807f1405015600f8055056a0dec1f7953a80ab007c1f781dc809f013400f848b09260dec094812129ee0b6c02788e307de150a027c1f9103600ac13593e925c60cda026c01f0922124c1bd853b0c8e5334093812902422b1490684e1009a53dc16d815303c207ac05f82050e7223ac1f783e71bf62ba40bf91871ca2405a026c6fb23ea277c30f401f803e191c565841306f6013403583f709c2099a026c01f0c8e2b2c05484130a760deca66883b224e01340ce84e107ce0484153800b098a45c49a480bf0e0e14ac1fe8729056a360c80b80970c42187c0c6859b02ea03cc41b404d803e191c29d837b299a1b3c255962f020500be25584671c6611b4008401f805e007c26e84e109564bcc36782a71026049ca7b812902420a5c01991710c96184c04a402f803e138425592f30d9e014c15382b5024245c4325815f1252219a00fc01f0a7600bc030800527aa0324026804f024e02b2026c64311c60dec29d8307023e304a017c01f005e138402684dd06f60154049922727aa0fdc06c861310aa01cc09380330c3e4e943ab4073854e56eca7b82db063a4d7202ac01f009a0dec29d8445016e1b7c02a807d011201cc1ef93a481130234081407d80aa02dc046801f009a0592039c08d040901561bd80b7003e00bc270861307ee07140648072803f0224078802f09c2137400f864300fa0ad4093814307ce49fc0b7802d90aa412a00fc4ad003e00c4016802f09c201341bd853b00aa1114913835907ee184c35880bb01160afc0c4868e811702fc4754055a036022425684e1009a13741bd86df0876022c30994f7052e049c02a80959526053a045c01f006200b423b9170811312b400f8031005a00bc270837b0a762b2c030815d0dbe489c14683f6805f138402684dd01120dec209815d27aa007c90692230a760fd48a7922700c202446fd918b005e1692044c0c901690136270804c81070a9c16d8876809b01341bd853b01062b2c030815d0dbe184c235835727a9020e6f48073824e4efa026c37b00e60fdc262922702ee02dca44808d009a372c475864a80e7011c6f4920c80d70dec29d83d925c100be20980730c8e137432182db00d6063441f874b01e20554093802e80ff05bc865407387e22b2a036c637191900fe35786cc806f0034850400b807e2de40118073001601fc4df84e1006e0a7c2718bbd018201b41ca808b0a9d01b606080831916002c170806c810729e45358a8114aa11fc2a7407f807e2de2039c00b09c600fc0398cbd198200dc093839516e901ce005853d05c201145de8b6300db002c37b83e7026e0224039403f807e2f3403f800b00da05ac5a582ff030501fe01b800b024e020c18686a500da01fc2c5860902d638145a58089175e2e7c60f82ff0789020e04c8b6280ff138c03f406d81322d8c04a8325179e053c036885d0e260294041818f16950296005803701861c5c0e98b9f0be2218c01d4099806e002c08e82dd002a0a9caf586af1242007404acbcd007f2f4401b800b012a1abc153803f2bd607c41bb812705ba02645d78b9f03c237da01fc03f16c600dc00585970315026629f86470156032c7098502812b2d8c01fc03f0d262d2c5e882a302f100fe0a7803f0c6e0c343528693034900fe01b81270a2a00fc005830d05720c9406086f5173e138c18d811b240d00fe01b803f0a4a049c5d7403f882a002c18686a5029e025401f86010076138c5e5808908fe3a6201fc63d0b2e0be4ae08ad8805317ec01d400b97aa00a413f8bcd007e2f445ea800b117e063441b8805004e396404ac037024e03ba01fcbd50d32002c01488bf031a20dc94d8805004e00dc0ca8bd080532f540a7800b004e020cafd8bd08017002c0148bd5040200fc0c68837100a009404a402997aa002c100818d106e20140128029012b53dc0f087011b1500a65ea800b0402165c01b8bcf00522f54005803717a208040c68837100a009438080e3048100a6358844e80172f3404c8bd5004e4da441b929b0f1e02540138c371b16087cacd80230016323c0148d8881332f54013809917a22f540139369106a476c41e8713012a2f2c5a581df02e500a616d802881331be42f68bd0812b09fc5ea4071802a01c2039c82d205d01be15382dd09c2398a01bc185006e01cc271840100de02545938c8f198a36049a18d5e812b061401b84e1012a18dc0c28073080200dc271806f0d26030455280f916f241645b14073812a061401b817b00e60b8437b814f09c2138c06081ff0ff202645918a7d1afa356c93240998c6e1a4c35085f3047501ce0c2806f012a00dc0bd807309c617f2037c1850d5e0a9c16e806f0a7a025401b817b09c613845448baf01820b4c18280a50e920262052c9df07ce1a4c40390a90c6e252a04ac06f179901ce349814f16f22d8c4578bce806f05f45ea80370046005401d806f154a2f345bc8baf18aa2d8c02281af06c61e74995403780e6008c14b8083046639cc5528b4b029e2de401b84df17950226a3b8bca8107039c5e94073808a3a5c0378073002a00ec26f823307ce022482590170c02252a039ce9700e6005404180898242051a041c2330b4d01ce46d806f00e6)))) (q (q (ReplayFast.packedGroup 6 0x63441b8805004a1a4411381e10e0200d47fd874e806b00ac1138025031a20dc40281e10e021b64023402b8056044400286b5000e348c0028abd09d100ae1ce805502220014003818d106e4a6c40280250c8e165c35a80390c62161c72c870106ba078495195db25f602a401a8107054e042c32392fb29ee001417380f71b6a031413895590c26071401540398d6a001c1ce8025031a20dc402811100aa00e400288410f46191c348806100963b4457380670daa2ab4a99805a80cf2b9c42087a3107220dc2cb874503fe3344b1196051675012e0888007000a1ad41ce8025031a20dc40280550072012a030c111000a408a02dca652c0a32e201cc3b90572191c20a82310b2e05c429f80ab0a06048c16d80390922483c8df835d025a1b3c08e8035056a070408c833324564ed4a61939f030e1d040a28ce90c26016c2d18c572c45016e0338061027a1ffc04f403985b6048c055805b00721682033cfdd1eae04f476640619f8e3b3c7c8826d01da04ba02dc0ab0a7e07ac45a4055822200140038647011e02340498dab1ee2417c2eb91f8809720dc3ec800b10fa08e4023cb0b0a8a3542015c4e909220fdc20991be800f011c100818d106e2014012800700aa1c02003c05b0056011c100818d106e201401282b90b2e1ad4a7b95bb05b6078440d89611e1e001c025912b0c26017e358807320260c5c42a405b8056011c100818d106e201401280550e02312202ac1e129ed00ae13d80470402063441a91db0b2e0444a7b95bb0092572c0fc8305062e0c5401588531cba013e16d8edf09ba4ad2024c6f929ee0b6c19c881b2b960b3c97195f4808f011c0248105073a063441e8713280e053a024c047073a063441b929b189e2e02023cb4106160414608403384fe2d42017c02f0dbe00cc12f8413005e1b7c0198259273e1b7411883250dfe195402f826503360cf4986815902920122019c02f00720a44055841300664d24367800b0fc64ef40c440398dc21b7c97d8781030d00be01792d10dc21b3c36e833d082613e2017c2b5017d007e01186f900324d9429c83870c8a007cb168e1501fd007e0f980198032011c2ad922b241a3b7ca958067018e0b6c04e4019803e54ac00c802309c60c141cb92c3005e17c40278017007211d4231849704d6053c5b7826917e1013e00f82b500cd00e600c80390aaa002c01184e3003e54ac033802f09ba0fa4a9e8541072e4c8c0228be7046e04e46a98d0b204234e201cc02309c6006400f952b00ce00bc26e80a107d2184c0d4953d072e4c8c18292c30ac209ac06e932704fa170411f8017014e01145f3944511f60dcc33f92fd2afa0fe411b86ef10b24a6c90e8758805f007ca9580190352008c271953d072e013c02a802f09ba00e42b085c1002e04ea02ac5770031013e00c85770046138c00f8397009e009c5d580192a5654f46fd80390352150496180a109ba09ac06e8bbb288a09f429285e90726490c5e4404f803e54ac00c81a9004654f40339323258615dc050802f0072037413e85e91de6028c0224039aa5606a437c80db075617a41308322805f007c033952b005e0b6c569402f803e0284a95801903524b0c2b0826b003e54ac01184e300ce4c8c1cb85c1002e00ba00cc02309c6007c03392c32a563b7c24b848f04d614e49998475110e13749918305072e0ad400b804517ce51140438237003205a43ac401f8046138c1cb8291003e19ec3418ac100663b7c05983d926821792019c6cf282a0cc200fc5391c3a094c01184dd05260a440c3801f0016055c128839709c6005c5f38bbb17e2413c5d5402f9bf6013200fd2c302c60f6c42985051dbd00662f8835d010a04ea008c015019900262708014800b138400c84dd00220e74093800500160dec29d8699003e31440179251106e20d43f391db0012191c019923308ea11141fc91c51d5a3202019d3fd1925002634c92511072173c00486911d5a033a00fc4dd000a0f9c008812700320dec47191270c86332c40986b303de07dc3ab884b11160d644cf82b302de0fd4394868e802313740938005001600641bd853b275201140208d8300660bc401c862d0c8e3f9c0088693003d00e6254803907f2111423a856b12921fe46528c9f0a8a2b5a01cc10f10f606c456b4033993206646b5402f9b060e7480b40118e8a1d3c3ea87f910b2540c9328ad724762c72004c47118b100160938005224e137407880190022002401782e3006600e2017c01f0d263f9c61f802f009e007a004c3b9073a2aec004404f92ca4e3c3fc89fa805f097445c8c39256e30f2004c02726d220fc3a58699187e1ae46b192612032502c09b815100b600bc6c88009165500be2b38662803f364c6b88b3718520382008c01909ba00148938011073a135a008c127000a449c0788019003e2dbc4ff8cf0800b00441f78005080e4bcc30981270242092402040058a760014309401189ba0dec29d804f0826004401783f680231374255853b091610dc0088e32809f137425592f30d9e006429d812702520484359804f0c8e1ba41ba81610e71013e1bd812925e604842a1853b024e006403284dd187e37ec026869126d20e7441b8b4f17ae559c554404d8c962c6200fcbc9073a2f0200cc01f09220134027805500321b3c97984ab09c20fbc1538127025204848b880331bf6) (q (ReplayFast.packedGroup 6 0xe2006c033005601a4006807b80aa1494010400d85460be418d808d00ba01141718e850e9e201c3c3800d0d4a4bb446240698636023402e806900f6025414b85b680f70be402e80c320761a9495640698636023406080690c8e030c8ee82e30a062af430c89ad22c101a604a82f927a501760a7862f0031013624880d48017013400540579386097a005c0cb27f6002a027d31d118901360868f3d0eee3a2a024c695004100a601480310c8a013426e801f00f6576c0ec4029815a185c0148048809b07cc018404980621fc401192dd0262311416d887302160132018c0490c2637ec01882cd0c963b02018cdfb0c2602b400c80310056017401c4049814200046fd8049003e053c034806504621a4c0568325014e015a024cdfb014202b400085850d26008c0a7805500720124adf84dd0041012640188050f9a476c41380e921de197c0fe8074806353dc02482db2b960c548c58df3108e013a003c6f9017a16042ad80c7047a02ec02280231c3a125c247885309220fbc1f183d901d64c740188007013603841058d66813702b46318dfb013643340a69052800f008c00380d0806302f40668ddf02ce00c420640cd817a0332063c0bd0df2031c2c0802309220274066c2ab01990146042959b00a103862c08f51093500a6014814e81bf0ee41b440dd87720d9a06dc3b9090900ee1e1803a819f13c4934400b8a1a002a066c50f0015032e288800a8193101c00540c78aae002a062c4b1001502fe297800a817b14b400540bb8d9e002a027c04f004500d6153803480df01bc00a40b58a460382057c01f079d01062708040814b147c05e409d83421322045c1170616199c33880ae81070054046407d9da2002a03bc3c70159019605a80750a5201f404580a5013a14540ce80450106019409b8cdf00ee0b8c0d78ff2816b02740028023002a011403a804b00660494015409d80ea149c010408b811603040028023002a02d404e834f00c2148c01240b5804602d2000c00117cd0136000804c816f00040a1408180020202020c001008102d600082628167000407240ad80022fb2054c00101bd029e00089fe814b000428d40a3800220a2050c0011131027e0008a2e813b00049d04099800228f204bc0011fcd02560009054812700043de408d80023182045c0012739022600088b0810f000469c408580023222041c00118e101fe0008c2280fb00046894077800232ba03ac001156101ce0008b3280db000463e406b80022f7a034c00111f1019e0008c2680c3000464c405b80022ff202ac001175501460008c2e809700045e4403980022d5a019c001170900ae0008b6e804f000458e402580022b5a010c001177500660008bf0802f12ac0054007892e0ad402840018002005c13f8127195a044400280070ac6049c5d0802704fe01da000c017024e00045548007022200145d185210d3237acae34017800e000439d827f000e005c17d8b4702022d2200bc69904fe001c2b180c1004e289435c40078002001c00b8bd704fe053ca01820317b5005e45f8111002e053c13f8691031a20dc94d80191682137431d82fb16ea1d3c2928b732c32449c5c083f91e262dfa00cc18d10821e8c0a7801900ea445c0194019831a20d48ed9466802f3914000869909422df2003c1110002053c0038bd704fe2d3431d8019002e2a9c5d083032615005e0a7800700022f5c13f8b4d0c76049c00b4019969a18ec002801781820bec985400782220004003827f003e2aa479d8bc0800f044426e8027029e001c5e286f90bd9001e0a786f90002001c2f68be2800f4da441a87df008a008400382b9247604dc0058ed10a5a01942d682b52061001e9b488370fb21be400383ed183e005c5af888116b9005e0a782db2755001e0109369106a476c2d68ed127c2002a000c007073a00940c68837100a00ac01c822703c21c0441c8019002e12ac00580010d222b9c0344007800218f41ce8025031a20dc402802b0072089c0f087010032005c256868d000e00d444a88aa806b0b6c6414017873a000431e80190056165c35a8025031a20dc402801702220a9c093822703c2167c753858309ba012c02a86b1006a21da02ac1970c2642aa025c019024e00ac15a8226802f006409380010c7a00940c68837100a00ac00b81e10e02167c2c18ea7004a011c44a8b38808f0a9c16d86b1010600d6116868e8003006409380350bfe0004100818d106e2014015822703c21c04023854515fd011e00082010032048401595bb006a089c00381eb0bfe063441b880503c21c046ce819f131612ca000c0350c6e17fc00c802b000e00e4150822715b606340f088372a1220142cf87010b0636740cf898b0d620a9c09480008073049c00c4035805634b40829369106e201400c802b0e020784093822680330e7400c818d106a476c41b929b107200ac2cb86911bd61a6401a8ba70072195c3a24039804a063441b8699106a476c94d870d0dde0ba48224035831a20dc3ec8805004a092a00cc01900562e6a00cc035005601b40c68837100a009401c8019008e53dc0f087011d4e353a00cc0070246063441b8805004a165c023801929ee04745d881e103d61c044d18d51096611fc69a86f10015011e17c8b74807300ac036818d106e4a6c40280250d221d3c5db8e59083e487201ac02b00da) (ReplayFast.packedGroup 5 0x1c006c1b90001001e005831b000e002e00084e30029001e00080450652138c74b88c4800b15442a38bbe8003001c000800525ba01044b58f4700e208d2002c0070002010405b800b012a0a5c17180192bd9000600280a10016000400780a28003001c000812700c90006000806b000e13740064001803e0c2c022801f00021a4c14d400d8016005418d8619135a006400640058042001c0028019002e26b430c801122c100860058007000a005418d401f801600ca00cc00b0105005e00a8473025203f2006c07122c1002e003802300820004006800b00be02b42c28127012e0014049806529ee07842dd400b801a0b6c00380230082002c256816d29ee1644023400b801a001c0938023000a00d4005808f01020222007c127000d00360038023000a0104050800d00021a4c022812700ca003c039955700c1003e0328025016a555c042400b817e005c005400d99be001e0078007012e01740138020800f13a40068023001e1be496180450052125c24880af013a044c42980eb0032007c2a0855b2bf20b6c00380cf024639fc6344029801a3b7c2a08019003f007c0158029009500ae00f800f001a0174033809f010e08a417d86a300da24b416d81cf1cbd00a635191c6804f012c7b78074803f003400780c100f600e401180650062017c00c84911dbe1504a2286ed10b21e3c028885b0f124a6c0228001189e341402d400f8096007c0078000803f00840068029072a01aa007c021094a009c015800f00aa01ec024800d00ba4fac3eb87bb23b61d4c053801f2b2201aa013c021001e015400694f703e600040f08df70031003e024800d001e191c013807d00ba01d401082fd00d602940254027804e0fe40078647001a008c01782cd09223bec31287e30826483a017c00f00ba01d4010815b05fa01ac2a39036804f053c0078065001a0174013801905fa1d1c4a087b100023c4c03b402780ea003e323800d0046053c00f802f126202ac29f800f004e140c026837124f60fe400c881900d5009e04785d6804b0094b068026809b0324459400f805e003c19a82b500ad00e601180d3009a449c209889c80530f1c014400d8042003403a803300ba3cac3cd80a90602052c196400d80660be401c807b00b200cc01c800d00ba008402a80150d2a1d3c3a988590f76519c0568cb100020d94917804a80b300cc02c803900ba019c03f80b3012a1a54a2f40598066006417f808b029d00e60a7800d0032016401c80c3000237ec071405980320054893800100d2191c05580e323ba17c409980a900b23a8c97d8c0f03c212448df891506ba0fe44d54069803200e604c80330116))) (q (ReplayFast.packedGroup 4 0x3c00480c0801f0004001813f000e003c5eb8637001a2dec0048bb1177e0be409a400f8002001c001800d16f604fc00a800b01ea138414b8b4d2806030473988d88007003c001800b000e011418d8001080202c2007c007001e000c00580b8801f000400580450802001c19490270bb62a7c0db90a08007000c008800f0016458c2de801308de194a009c00b1d2e3c8c2de915b007637cc8ae40038002000c00785bd042e001c27080c100260ca400b801b15ea0fd41f483ef1e5e16542a085131ba61144234903322f245bc8c2917f073600f40768211082e24bc3e287a5263e1eac3e7804301ba037c06d87fb0445005e00591628007004c194800f0b7a085c005800700323fb403c916320660894ad4918515ea45e41fa83e91e5e000c00b40198032006e1f082788033003c2de8217000e2bd48c48bbf07ea0fa41f78f2f002e15a48c24017a14a45bc0a09184801f000400782731ada0c6c007401180460c6a007c0d7008a002c01b804e80170004182800b0dee0cea006c1ad0001002e000830529161abc153801505a20b4c005820d0c1a138401f95eb1512014c42a811d1fbe018c47d80d907520242005c00129160a9c18286af05a600040d18001002a0a9c357801d0c1e138401f86e3126a006c5444007800e0034005948a800f) (q (ReplayFast.packedGroup 3 0x253c00580c1000e003c0a780050d2a06dc17c812b0ada42c2000c0010005001600289ee802b0014a454013800a2dda008c00516e9003e002831a801b00145bd40018d960002005c00109c201c4001400980020424001400780020b74001400580020b84001c00100060a9c00495eb00a60ddc08e8045002a1abc00389210ed6525c00e860d2492242430e84b51a3645c447283a9018a0fdc28980051a1200b2004c00f000604fc004800d0016001c0088a870cde011426b863700262ddc05a8a9a802733b455089d715450046000800900060a9c35789030002000c00a801d00dd002600080090005003e0008003000e) (ReplayFast.packedGroup 1 0x402280090016000c008800d000e00544eb80128007000c003800b176203045b28bbf03223a7a001c0030016064c5d64003836e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35913 : (runProg 6 (evenMask 217) (s35913,get4 s35913 0) p35913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35913 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7202,(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R (R Z4748 u76 76) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z5236,Z1894,Z1894⟩,⟨Z2678,(R Z6232 u55 55),Z2678,Z2678⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4014 u76 76) u107 107),(R Z7369 u55 55),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z4880 u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,(R Z5475 u107 107),Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z6524,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4195,(R Z7588 u28 28),(R Z386 u80 80)⟩,⟨(R u62 Z1516 62),(R Z5009 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2321 u61 61),(R Z5708 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,(R Z6808 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z677 u10 10),Z4523,(R Z7760 u28 28),(R Z677 u10 10)⟩,⟨Z1754,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1754,Z1754⟩,⟨(R Z2504 u80 80),(R Z5820 u120 120),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3548,(R Z6940 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3809,Z7241,(R u65 Z24 65)⟩,⟨(R u29 Z1034 29),(R Z4771 u76 76),(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨Z1931,(R Z5265 u120 120),Z1931,Z1931⟩,⟨Z2738,(R Z6296 u80 80),Z2738,Z2738⟩⟩,⟨⟨Z287,(R Z4087 u107 107),(R (R Z7444 u28 28) u80 80),Z287⟩,⟨Z1235,(R (R Z4911 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2082 u120 120),Z5501,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6596,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4244 u120 120),(R Z7631 u55 55),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1604 u127 127),Z5030,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2362 62),Z5736,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3355,Z6837,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4570,Z7798,(R u71 Z745 71)⟩,⟨Z1788,(R (R Z5141 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2585,(R Z5860 u120 120),Z2585,Z2585⟩,⟨Z3618,Z6980,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7271 u55 55),(R u1 Z42 1)⟩,⟨Z1088,(R Z4838 u76 76),Z1088,Z1088⟩,⟨Z1965,(R Z5300 u120 120),Z1965,Z1965⟩,⟨(R u62 Z2792 62),Z6380,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4138 u20 20) u84 84),(R Z7472 u80 80),(R u71 Z318 71)⟩,⟨Z1372,(R Z4934 u120 120),Z1372,Z1372⟩,⟨(R (R Z2162 u10 10) u44 44),Z5625,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u108 Z3105 108),(R Z6712 u55 55),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z519,(R Z4356 u117 117),Z7697,Z519⟩,⟨Z1659,(R (R Z5060 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2401,Z5766,Z2401,Z2401⟩,⟨Z3425,Z6861,Z3425,Z3425⟩⟩,⟨⟨Z811,Z4623,(R Z7847 u55 55),Z811⟩,⟨Z1824,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1824,Z1824⟩,⟨Z2629,(R Z5992 u28 28),Z2629,Z2629⟩,⟨Z3661,Z7002,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,Z7320,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z4861 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z5441,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2900 u55 55) u64 64),(R Z6456 u28 28),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4166 u20 20) u84 84),(R Z7526 u28 28),(R u7 Z335 7)⟩,⟨(R u90 Z1433 90),Z4984,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2282 108),(R Z5672 u107 107),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3198 126),(R Z6769 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,(R Z4458 u120 120),(R Z7739 u28 28),Z621⟩,⟨Z1724,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1724,Z1724⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5794 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3470,Z6903,Z3470,Z3470⟩⟩,⟨⟨Z864,(R (R Z4710 u117 117) u120 120),Z864,Z864⟩,⟨(R u108 Z1853 108),(R (R Z5178 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2658,Z6076,Z2658,Z2658⟩,⟨Z3719,(R Z7035 u55 55),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z7210,(R u1 Z12 1)⟩,⟨Z943,(R (R (R Z4755 u20 20) u76 76) u84 84),Z943,Z943⟩,⟨Z1908,(R Z5243 u117 117),Z1908,Z1908⟩,⟨Z2694,Z6245,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),(R Z7396 u55 55),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z4885 u76 76) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2056,(R Z5479 u107 107),Z2056,Z2056⟩,⟨(R u121 Z2961 121),(R Z6544 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4212,(R Z7592 u28 28),(R u1 Z402 1)⟩,⟨(R u29 Z1555 29),Z5015,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2339,(R Z5714 u120 120),Z2339,Z2339⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩,⟨⟨Z705,(R Z4539 u117 117),(R (R Z7767 u28 28) u55 55),Z705⟩,⟨Z1759,(R (R Z5128 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u57 Z2518 57),(R Z5829 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z6957,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7249 u28 28),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R Z4803 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1939,(R Z5277 u107 107),Z1939,Z1939⟩,⟨(R Z2744 u61 61),(R (R Z6312 u28 28) u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z292,(R Z4107 u117 117),(R (R Z7450 u28 28) u80 80),Z292⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4915 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2095 57),Z5600,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z6628 u55 55),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4320,(R Z7646 u28 28),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1620,Z5034,Z1620,Z1620⟩,⟨(R u62 Z2368 62),(R Z5743 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3373,(R Z6843 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z4582,Z7809,(R u71 Z751 71)⟩,⟨Z1794,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1794,Z1794⟩,⟨Z2596,Z5874,Z2596,Z2596⟩,⟨Z3633,Z6987,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7277 u55 55),(R u65 Z64 65)⟩,⟨Z1105,(R Z4843 u76 76),Z1105,Z1105⟩,⟨Z1973,(R (R Z5307 u117 117) u120 120),Z1973,Z1973⟩,⟨(R (R Z2821 u117 117) u120 120),Z6408,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4144 u20 20) u84 84),(R (R Z7482 u55 55) u80 80),(R u71 Z322 71)⟩,⟨Z1376,Z4955,Z1376,Z1376⟩,⟨(R u108 Z2173 108),Z5633,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3116 108),Z6725,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4422,Z7703,(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1689 65),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2405,Z5772,Z2405,Z2405⟩,⟨Z3434,Z6866,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z825 1),(R Z4636 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1831,Z1831⟩,⟨Z2640,Z6008,Z2640,Z2640⟩,⟨Z3671,(R Z7008 u55 55),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7334,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4866 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5457,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2935 57),Z6472,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4172 u20 20) u84 84),Z7537,(R u7 Z339 7)⟩,⟨(R u29 Z1458 29),(R Z4988 u120 120),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5680,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6783 u28 28) u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z647,Z4475,(R Z7743 u28 28),Z647⟩,⟨Z1735,(R (R Z5097 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2463,(R (R Z5799 u107 107) u120 120),Z2463,Z2463⟩,⟨Z3489,Z6909,Z3489,Z3489⟩⟩,⟨⟨(R (R Z890 u20 20) u26 26),(R Z4724 u120 120),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R u108 Z1858 108),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2662,Z6172,Z2662,Z2662⟩,⟨Z3737,Z7176,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,Z7219,(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u117 117),Z5253,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2713 u120 120),Z6260,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4051 u20 20) u84 84),(R Z7416 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R Z4891 u76 76) u120 120),Z1210,Z1210⟩,⟨Z2067,Z5486,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4219 u107 107),Z7597,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5021 u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2346,(R (R Z5722 u107 107) u120 120),Z2346,Z2346⟩,⟨Z3333,Z6821,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z714 7),Z4546,Z7773,(R u7 Z714 7)⟩,⟨Z1764,(R (R Z5132 u20 20) u84 84),Z1764,Z1764⟩,⟨(R u121 Z2547 121),(R Z5840 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z6969,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R Z7255 u28 28),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z4809 u76 76) u117 117),Z1076,Z1076⟩,⟨Z1951,Z5285,Z1951,Z1951⟩,⟨(R u62 Z2777 62),(R Z6332 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z296,Z4116,(R Z7459 u80 80),Z296⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z4919 u20 20) u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2126 121),(R Z5608 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),(R Z6652 u55 55),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z497,Z4332,Z7654,Z497⟩,⟨Z1637,(R Z5039 u120 120),Z1637,Z1637⟩,⟨(R u126 Z2382 126),(R Z5750 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,Z6848,Z3382,Z3382⟩⟩,⟨⟨Z771,(R Z4595 u107 107),(R Z7817 u55 55),Z771⟩,⟨Z1814,(R (R Z5150 u20 20) u84 84),Z1814,Z1814⟩,⟨Z2605,Z5956,Z2605,Z2605⟩,⟨Z3642,(R Z6993 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7290,(R u65 Z68 65)⟩,⟨Z1115,(R Z4849 u76 76),Z1115,Z1115⟩,⟨Z1977,Z5432,Z1977,Z1977⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6420,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4150 u20 20) u84 84),Z7492,(R u71 Z327 71)⟩,⟨Z1389,Z4960,Z1389,Z1389⟩,⟨Z2204,(R (R Z5647 u117 117) u120 120),Z2204,Z2204⟩,⟨(R u62 Z3189 62),Z6751,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4431,Z7710,(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u65 Z1698 65),(R (R Z5068 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2413 63),(R (R Z5783 u117 117) u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3445,Z6871,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R Z4659 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1845,Z1845⟩,⟨Z2645,(R Z6028 u55 55),Z2645,Z2645⟩,⟨Z3690,Z7017,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3984 u76 76),Z7338,(R Z164 u20 20)⟩,⟨(R u71 Z1161 71),(R (R Z4871 u76 76) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5462,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R Z6492 u55 55),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4177 u20 20) u84 84) u120 120),Z7549,(R u7 Z343 7)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z4993 u107 107),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2295,(R Z5695 u120 120),Z2295,Z2295⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6788 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4491,(R Z7748 u28 28),Z652⟩,⟨Z1739,(R (R Z5115 u20 20) u84 84),Z1739,Z1739⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5805 u107 107),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3501,Z6915,Z3501,Z3501⟩⟩,⟨⟨(R u90 Z907 90),(R Z4739 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u108 Z1862 108),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2666,Z6192,Z2666,Z2666⟩,⟨Z3742,(R Z7189 u80 80),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z7225,(R u65 Z20 65)⟩,⟨Z969,(R (R (R Z4763 u20 20) u76 76) u84 84),Z969,Z969⟩,⟨Z1926,Z5260,Z1926,Z1926⟩,⟨(R (R Z2718 u84 84) u120 120),Z6276,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z268,Z4064,(R Z7421 u80 80),Z268⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4906 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),Z5492,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6576,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4228,Z7610,(R u65 Z430 65)⟩,⟨(R Z1600 u93 93),(R (R Z5025 u107 107) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2354 62),(R Z5729 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,Z6831,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4556 u107 107),Z7789,(R u7 Z722 7)⟩,⟨Z1773,(R (R Z5136 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2576,(R Z5853 u117 117),Z2576,Z2576⟩,⟨Z3614,Z6975,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,Z7266,(R u1 Z36 1)⟩,⟨Z1081,(R Z4830 u76 76),Z1081,Z1081⟩,⟨Z1957,Z5290,Z1957,Z1957⟩,⟨(R u62 Z2786 62),Z6356,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4124 u20 20) u84 84),(R Z7466 u80 80),(R u7 Z309 7)⟩,⟨Z1341,Z4930,Z1341,Z1341⟩,⟨Z2141,(R Z5613 u117 117),Z2141,Z2141⟩,⟨(R (R Z3093 u28 28) u64 64),Z6680,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z509,Z4340,Z7680,Z509⟩,⟨(R Z1654 u94 94),(R Z5047 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2390 126),(R Z5759 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩,⟨⟨Z779,(R (R Z4607 u107 107) u117 117),(R Z7831 u55 55),Z779⟩,⟨Z1818,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1818,Z1818⟩,⟨(R Z2611 u122 122),Z5976,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3649,(R Z6998 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7298 u80 80),Z88⟩,⟨(R Z1124 u94 94),(R Z4853 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),Z5437,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2891,Z6440,Z2891,Z2891⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7513,(R u71 Z331 71)⟩,⟨Z1393,Z4979,Z1393,Z1393⟩,⟨(R Z2212 u44 44),(R Z5659 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3193 62),Z6759,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u29 Z605 29),Z4443,(R Z7733 u28 28),(R u29 Z605 29)⟩,⟨(R u65 Z1704 65),(R (R Z5089 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5790 u107 107),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3454,(R Z6877 u55 55),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),(R Z4679 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1849 108),(R (R Z5173 u20 20) u84 84),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2649,Z6056,Z2649,Z2649⟩,⟨Z3708,Z7025,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4003 u76 76),(R Z7359 u28 28),(R Z189 u76 76)⟩,⟨(R u71 Z1169 71),(R Z4876 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2038,(R Z5469 u117 117),Z2038,Z2038⟩,⟨(R (R u57 Z2948 57) u61 61),Z6500,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4181 u20 20) u84 84),(R Z7568 u28 28),(R u71 Z364 71)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5003 u107 107),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2316 u61 61),Z5700,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3306 126),Z6798,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z666,(R Z4502 u120 120),(R (R Z7753 u28 28) u55 55),Z666⟩,⟨Z1746,(R (R Z5119 u20 20) u84 84),Z1746,Z1746⟩,⟨(R u108 Z2486 108),(R (R Z5814 u107 107) u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3528,Z6921,Z3528,Z3528⟩⟩,⟨⟨(R Z913 u84 84),(R Z4744 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z5215,Z1871,Z1871⟩,⟨Z2671,Z6209,Z2671,Z2671⟩,⟨Z3759,(R Z7195 u80 80),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R Z7205 u28 28),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z4749 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,Z5237,Z1898,Z1898⟩,⟨Z2680,(R Z6236 u80 80),Z2680,Z2680⟩⟩,⟨⟨Z194,(R Z4018 u76 76),Z7378,Z194⟩,⟨Z1182,(R Z4881 u76 76),Z1182,Z1182⟩,⟨Z2052,(R Z5476 u107 107),Z2052,Z2052⟩,⟨(R u121 Z2958 121),(R Z6532 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z4196,(R Z7589 u28 28),Z387⟩,⟨(R u62 Z1520 62),Z5010,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2332,Z5709,Z2332,Z2332⟩,⟨Z3320,Z6810,Z3320,Z3320⟩⟩,⟨⟨(R u74 Z683 74),Z4524,(R Z7761 u28 28),(R u74 Z683 74)⟩,⟨Z1755,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1755,Z1755⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3550,(R Z6944 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,Z7246,(R u65 Z25 65)⟩,⟨(R u29 Z1038 29),(R Z4777 u76 76),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1935,Z5266,Z1935,Z1935⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6304 u80 80),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨Z288,Z4091,(R (R Z7445 u28 28) u80 80),Z288⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2083,(R (R Z5503 u117 117) u120 120),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6600 u55 55),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4248,Z7634,(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5031,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2364 62),(R Z5739 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3357,(R Z6839 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),(R Z4576 u117 117),Z7800,(R u71 Z746 71)⟩,⟨Z1789,(R (R Z5142 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2586,(R (R Z5863 u117 117) u120 120),Z2586,Z2586⟩,⟨Z3619,(R Z6981 u55 55),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7273,(R u1 Z45 1)⟩,⟨Z1100,(R Z4839 u76 76),Z1100,Z1100⟩,⟨Z1966,Z5301,Z1966,Z1966⟩,⟨(R u126 Z2815 126),Z6392,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4139 u20 20) u84 84),(R (R Z7473 u55 55) u80 80),(R u71 Z319 71)⟩,⟨Z1373,Z4935,Z1373,Z1373⟩,⟨(R u108 Z2164 108),Z5626,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3106,(R Z6721 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R Z540 u76 76),(R Z4358 u120 120),Z7698,(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5061 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z5768,Z2402,Z2402⟩,⟨Z3427,(R Z6862 u55 55),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z4624,(R Z7852 u55 55),(R u1 Z814 1)⟩,⟨Z1825,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1825,Z1825⟩,⟨Z2633,Z5996,Z2633,Z2633⟩,⟨Z3663,Z7003,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3895 u76 76),(R Z7322 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4862 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z5450 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2901 u55 55),Z6460,(R Z2901 u55 55),(R Z2901 u55 55)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4168 u20 20) u84 84),Z7531,(R u7 Z336 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z4985,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2285 108),(R Z5673 u107 107),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3201 126),Z6771,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z629,(R Z4459 u120 120),(R (R Z7740 u28 28) u55 55),Z629⟩,⟨Z1726,(R (R Z5094 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2454,(R Z5796 u107 107),Z2454,Z2454⟩,⟨Z3471,Z6905,Z3471,Z3471⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4711 u117 117) u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u108 Z1855 108),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2659,Z6080,Z2659,Z2659⟩,⟨Z3722,(R Z7036 u55 55),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,Z7213,(R u1 Z13 1)⟩,⟨Z956,(R (R (R Z4756 u20 20) u76 76) u84 84),Z956,Z956⟩,⟨Z1919,(R Z5244 u120 120),Z1919,Z1919⟩,⟨Z2695,Z6248,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4038 u76 76) u120 120),(R Z7398 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u20 20),(R (R Z4886 u76 76) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2057,Z5481,Z2057,Z2057⟩,⟨(R u121 Z2962 121),(R Z6548 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4215,(R Z7594 u28 28),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5017 u117 117),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2342,Z5715,Z2342,Z2342⟩,⟨Z3326,Z6816,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4540 u117 117),(R (R Z7768 u28 28) u55 55),(R u7 Z707 7)⟩,⟨Z1760,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1760,Z1760⟩,⟨(R u121 Z2535 121),(R (R Z5832 u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z6961 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7250 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4804 u76 76) u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1948,(R Z5278 u107 107),Z1948,Z1948⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z6316 u80 80),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨Z293,(R Z4108 u117 117),(R (R Z7451 u28 28) u80 80),Z293⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4916 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2115 121),Z5601,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z6632,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4322,(R Z7650 u28 28),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5036,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2370,(R Z5744 u120 120),Z2370,Z2370⟩,⟨Z3375,(R Z6845 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z754 u80 80),Z4584,Z7810,(R Z754 u80 80)⟩,⟨Z1797,(R (R Z5146 u20 20) u84 84),Z1797,Z1797⟩,⟨Z2598,Z5890,Z2598,Z2598⟩,⟨Z3635,Z6990,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7280,(R u65 Z65 65)⟩,⟨Z1108,(R Z4844 u76 76),Z1108,Z1108⟩,⟨Z1974,(R Z5308 u117 117),Z1974,Z1974⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6409 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4146 u20 20) u84 84),(R Z7486 u80 80),(R u71 Z324 71)⟩,⟨Z1378,Z4956,Z1378,Z1378⟩,⟨(R u108 (R u74 Z2175 74) 108),Z5636,(R u108 (R u74 Z2175 74) 108),(R u108 (R u74 Z2175 74) 108)⟩,⟨(R u108 Z3117 108),Z6726,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z545 u107 107),Z4426,Z7705,(R Z545 u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z5065 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2406,(R Z5775 u117 117),Z2406,Z2406⟩,⟨Z3437,Z6867,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z827 1),(R Z4639 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1834,(R (R Z5165 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2642,Z6012,Z2642,Z2642⟩,⟨Z3675,Z7010,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3980 u20 20) u76 76) u84 84),Z7335,Z141⟩,⟨(R u7 Z1143 7),(R (R Z4868 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5458,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2936 57),Z6476,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7539,(R u7 Z340 7)⟩,⟨(R u29 Z1461 29),Z4989,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5689 u117 117),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨(R u63 Z3230 63),(R Z6784 u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4478 u107 107),(R Z7745 u28 28),(R Z649 u93 93)⟩,⟨Z1736,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1736,Z1736⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5800 u107 107),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3491,Z6910,Z3491,Z3491⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u108 Z1859 108),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2663,(R Z6176 u80 80),Z2663,Z2663⟩,⟨Z3738,(R Z7178 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,Z7220,(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5254 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6264,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4052 u20 20) u84 84),(R Z7417 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z4892 u76 76),Z1222,Z1222⟩,⟨Z2069,Z5488,Z2069,Z2069⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6564 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4220 u107 107),Z7605,(R u65 Z424 65)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5022 u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2347,(R Z5723 u107 107),Z2347,Z2347⟩,⟨Z3335,Z6822,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),Z4548,Z7774,(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5133 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z5841,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R Z6972 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R (R Z7256 u28 28) u55 55),(R u65 Z33 65)⟩,⟨Z1077,(R Z4811 u76 76),Z1077,Z1077⟩,⟨Z1952,Z5287,Z1952,Z1952⟩,⟨(R u62 Z2780 62),(R Z6340 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z298,(R (R Z4121 u20 20) u84 84),(R Z7461 u80 80),Z298⟩,⟨(R u90 (R u74 Z1322 74) 90),Z4922,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 Z2128 121),Z5609,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6656,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z499,(R Z4334 u107 107),Z7655,Z499⟩,⟨Z1639,Z5040,Z1639,Z1639⟩,⟨(R u126 Z2384 126),(R Z5755 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z6849,Z3384,Z3384⟩⟩,⟨⟨Z774,(R Z4598 u107 107),Z7825,Z774⟩,⟨(R Z1815 u107 107),(R (R Z5151 u20 20) u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2607 u122 122),Z5964,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3644,(R Z6994 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3879,(R Z7292 u55 55),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1118,(R (R Z4850 u76 76) u107 107),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z5433,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6424,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4151 u20 20) u84 84),Z7501,(R u71 Z328 71)⟩,⟨Z1390,(R Z4962 u117 117),Z1390,Z1390⟩,⟨Z2206,(R Z5650 u120 120),Z2206,Z2206⟩,⟨(R u62 Z3190 62),(R Z6754 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4434 u107 107),Z7713,(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,(R Z5784 u117 117),Z2423,Z2423⟩,⟨Z3446,Z6872,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),(R Z4660 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1846 108),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2646,Z6040,Z2646,Z2646⟩,⟨Z3691,Z7020,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3990 u76 76),Z7340,(R Z165 u20 20)⟩,⟨(R u71 Z1163 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,Z5466,Z2024,Z2024⟩,⟨(R u57 Z2945 57),(R Z6493 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R Z7551 u55 55),(R u7 Z344 7)⟩,⟨(R (R u29 Z1471 29) u61 61),Z4996,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2297,Z5696,Z2297,Z2297⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z6790 u80 80),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,Z4494,(R Z7749 u28 28),Z654⟩,⟨Z1741,(R (R Z5116 u20 20) u84 84),Z1741,Z1741⟩,⟨(R u108 Z2481 108),(R Z5809 u107 107),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3503,(R Z6916 u55 55),Z3503,Z3503⟩⟩,⟨⟨(R u90 Z908 90),(R Z4741 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1863,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1863,Z1863⟩,⟨Z2667,(R Z6196 u28 28),Z2667,Z2667⟩,⟨Z3754,(R (R Z7192 u28 28) u80 80),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z7228 u28 28),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z1023,Z1023⟩,⟨Z1927,Z5262,Z1927,Z1927⟩,⟨Z2725,Z6284,Z2725,Z2725⟩⟩,⟨⟨Z269,Z4071,(R (R Z7434 u28 28) u80 80),Z269⟩,⟨(R Z1232 u120 120),(R (R Z4908 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2079 u120 120),(R Z5495 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3020 57),Z6580,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4236,Z7613,(R u65 Z431 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5026 u107 107) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),Z5730,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,Z6832,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4560,(R Z7790 u55 55),(R u7 Z723 7)⟩,⟨Z1779,(R (R Z5138 u20 20) u84 84),Z1779,Z1779⟩,⟨Z2579,(R Z5854 u120 120),Z2579,Z2579⟩,⟨Z3615,Z6976,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7267,(R u1 Z38 1)⟩,⟨Z1082,(R Z4832 u76 76),Z1082,Z1082⟩,⟨Z1960,(R Z5295 u120 120),Z1960,Z1960⟩,⟨(R u62 Z2787 62),Z6360,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4130 u20 20) u84 84),(R (R Z7467 u55 55) u80 80),(R u7 Z311 7)⟩,⟨Z1358,Z4931,Z1358,Z1358⟩,⟨(R Z2157 u44 44),(R Z5614 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6688 u55 55),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z514,Z4342,(R Z7688 u28 28),Z514⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5051 u117 117) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 Z2391 126),Z5762,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z6857,Z3390,Z3390⟩⟩,⟨⟨Z780,(R (R Z4610 u107 107) u120 120),(R Z7832 u55 55),Z780⟩,⟨Z1819,(R (R Z5155 u20 20) u84 84),Z1819,Z1819⟩,⟨(R Z2612 u122 122),Z5980,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3651,(R Z6999 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R Z7304 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z4855 u76 76) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z5438,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2894,(R Z6448 u55 55),Z2894,Z2894⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4160 u20 20) u84 84),Z7520,(R u71 Z332 71)⟩,⟨(R u90 Z1421 90),Z4980,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2213 u44 44),Z5661,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6761,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u29 Z609 29),Z4447,(R Z7734 u28 28),(R u29 Z609 29)⟩,⟨Z1706,(R (R Z5090 u20 20) u84 84),Z1706,Z1706⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5791 u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3456,Z6881,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),(R Z4680 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1850,Z1850⟩,⟨Z2651,Z6060,Z2651,Z2651⟩,⟨Z3710,(R Z7026 u55 55),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4006 u76 76),(R Z7360 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),(R Z4877 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R Z5470 u120 120),Z2041,Z2041⟩,⟨(R u121 Z2954 121),Z6508,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4182 u20 20) u84 84),Z7572,(R u71 Z366 71)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5004,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2318 u61 61),(R (R Z5702 u117 117) u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6801,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z667,Z4516,(R Z7754 u28 28),Z667⟩,⟨Z1749,(R (R Z5120 u20 20) u84 84),Z1749,Z1749⟩,⟨Z2488,Z5817,Z2488,Z2488⟩,⟨Z3531,(R Z6922 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z917,(R Z4745 u76 76),Z917,Z917⟩,⟨Z1879,Z5216,Z1879,Z1879⟩,⟨Z2672,Z6212,Z2672,Z2672⟩,⟨Z3760,(R Z7199 u80 80),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z7206,(R u1 Z6 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1899,Z5239,Z1899,Z1899⟩,⟨Z2683,Z6240,Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4023 u76 76),Z7381,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1191,(R Z4883 u76 76),Z1191,Z1191⟩,⟨Z2053,(R (R Z5477 u107 107) u117 117),Z2053,Z2053⟩,⟨(R u121 Z2959 121),(R Z6533 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4203,(R Z7590 u28 28),(R u1 Z398 1)⟩,⟨Z1553,Z5013,Z1553,Z1553⟩,⟨Z2334,Z5710,Z2334,Z2334⟩,⟨Z3321,Z6811,Z3321,Z3321⟩⟩,⟨⟨(R u74 Z696 74),Z4527,(R (R Z7762 u28 28) u55 55),(R u74 Z696 74)⟩,⟨Z1757,(R (R Z5125 u20 20) u84 84),Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R Z5825 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z6950,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7247 u55 55),(R u65 Z26 65)⟩,⟨(R u29 Z1041 29),(R Z4782 u76 76),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1936,(R Z5274 u120 120),Z1936,Z1936⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6305 u80 80),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨Z289,Z4092,(R (R Z7446 u28 28) u80 80),Z289⟩,⟨(R u57 Z1250 57),(R (R Z4913 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),(R Z5506 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6617,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u74 Z484 74),Z4318,Z7641,(R u74 Z484 74)⟩,⟨Z1606,(R Z5032 u117 117),Z1606,Z1606⟩,⟨(R u62 Z2365 62),(R Z5740 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3359,(R Z6840 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R Z4578 u120 120),Z7801,(R u71 Z748 71)⟩,⟨Z1791,(R (R Z5143 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2587,(R Z5866 u120 120),Z2587,Z2587⟩,⟨Z3620,Z6983,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7275,(R u65 Z62 65)⟩,⟨Z1101,(R (R Z4840 u76 76) u107 107),Z1101,Z1101⟩,⟨Z1971,(R Z5303 u117 117),Z1971,Z1971⟩,⟨(R u126 Z2816 126),(R Z6400 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4140 u20 20) u84 84),(R Z7480 u80 80),(R u71 Z320 71)⟩,⟨Z1374,Z4953,Z1374,Z1374⟩,⟨(R u108 (R u74 Z2166 74) 108),(R Z5629 u120 120),(R u108 (R u74 Z2166 74) 108),(R u108 (R u74 Z2166 74) 108)⟩,⟨(R u108 Z3107 108),Z6723,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4359 u120 120),Z7700,(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),(R (R Z5062 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2403,(R Z5770 u117 117),Z2403,Z2403⟩,⟨Z3428,Z6863,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),Z4627,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1828,Z1828⟩,⟨(R Z2634 u55 55),Z6000,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3665,Z7004,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3975 u76 76),Z7332,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4864 u76 76) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z5454,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2904 u64 64),Z6464,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4170 u20 20) u84 84),Z7532,(R u7 Z337 7)⟩,⟨(R u29 Z1449 29),Z4986,(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨(R u108 (R Z2289 u107 107) 108),(R (R Z5676 u107 107) u117 117),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨(R u126 Z3202 126),Z6777,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z632,Z4462,(R Z7741 u28 28),Z632⟩,⟨Z1729,(R (R Z5095 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2456,(R Z5797 u107 107),Z2456,Z2456⟩,⟨Z3472,(R Z6907 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4712 u117 117) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1856,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1856,Z1856⟩,⟨Z2660,Z6084,Z2660,Z2660⟩,⟨Z3733,(R Z7173 u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,Z7216,(R u1 Z14 1)⟩,⟨Z958,(R (R (R Z4757 u20 20) u76 76) u84 84),Z958,Z958⟩,⟨(R Z1920 u117 117),Z5245,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2700,Z6252,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4042 u76 76),(R Z7409 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1206,(R Z4887 u76 76),Z1206,Z1206⟩,⟨Z2058,Z5482,Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z6552 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4216,(R Z7595 u28 28),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u63 Z1560 63),(R Z5018 u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2344,(R Z5719 u107 107),Z2344,Z2344⟩,⟨Z3327,(R Z6817 u55 55),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z710 7),(R Z4542 u120 120),Z7769,(R u7 Z710 7)⟩,⟨Z1762,(R (R Z5130 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u121 Z2541 121),(R Z5833 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z6962,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R Z7252 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4805 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1949,(R Z5279 u107 107),Z1949,Z1949⟩,⟨Z2772,(R Z6324 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z294,(R Z4111 u120 120),(R (R (R Z7452 u28 28) u55 55) u80 80),Z294⟩,⟨(R u121 Z1276 121),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z5605 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6636,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4328,Z7652,Z493⟩,⟨(R (R Z1629 u28 28) u64 64),Z5037,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2377 126),(R (R Z5747 u117 117) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,(R Z6846 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z764,(R Z4590 u107 107),(R Z7811 u55 55),Z764⟩,⟨Z1803,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1803,Z1803⟩,⟨Z2599,Z5918,Z2599,Z2599⟩,⟨Z3639,(R Z6991 u55 55),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3876,Z7284,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1112,(R (R Z4845 u76 76) u117 117),Z1112,Z1112⟩,⟨Z1975,(R Z5310 u120 120),Z1975,Z1975⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6412 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4147 u20 20) u84 84),(R (R Z7488 u55 55) u80 80),(R u71 Z325 71)⟩,⟨Z1384,(R Z4957 u107 107),Z1384,Z1384⟩,⟨(R u108 (R u74 Z2177 74) 108),(R Z5640 u120 120),(R u108 (R u74 Z2177 74) 108),(R u108 (R u74 Z2177 74) 108)⟩,⟨(R Z3119 u122 122),Z6728,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z551,Z4427,Z7707,Z551⟩,⟨(R u65 Z1694 65),(R (R Z5066 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2407 63),Z5777,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3441,(R Z6868 u55 55),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),Z4644,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R (R Z5166 u20 20) u84 84),Z1837,Z1837⟩,⟨Z2643,Z6020,Z2643,Z2643⟩,⟨Z3677,Z7011,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3982 u76 76),Z7336,(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z4869 u76 76) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z5460 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7541,(R u7 Z341 7)⟩,⟨(R u29 Z1464 29),Z4991,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5693,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6785 u80 80),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),Z4486,(R Z7746 u28 28),(R Z650 u93 93)⟩,⟨Z1737,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1737,Z1737⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5803 u107 107) u117 117),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3498,Z6911,Z3498,Z3498⟩⟩,⟨⟨Z897,(R Z4734 u76 76),Z897,Z897⟩,⟨Z1860,(R (R Z5185 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2664,Z6184,Z2664,Z2664⟩,⟨Z3739,Z7179,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,Z7222,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z5255 u120 120),Z1924,Z1924⟩,⟨(R (R Z2715 u84 84) u120 120),Z6268,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z247,Z4056,(R Z7418 u80 80),Z247⟩,⟨(R Z1229 u84 84),(R (R (R Z4898 u76 76) u117 117) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2071,(R Z5490 u117 117),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6568 u28 28) u55 55),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4224,Z7607,(R u65 Z427 65)⟩,⟨Z1584,(R Z5023 u107 107),Z1584,Z1584⟩,⟨Z2348,Z5727,Z2348,Z2348⟩,⟨Z3337,Z6826,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R Z4554 u107 107),Z7777,(R u7 Z719 7)⟩,⟨Z1770,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1770,Z1770⟩,⟨(R Z2556 u117 117),(R (R Z5847 u117 117) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,Z6973,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,Z7263,(R u65 Z34 65)⟩,⟨Z1078,(R Z4826 u76 76),Z1078,Z1078⟩,⟨Z1953,(R Z5288 u117 117),Z1953,Z1953⟩,⟨(R u62 Z2781 62),(R (R Z6348 u55 55) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4122 u20 20) u84 84),(R Z7463 u80 80),(R u7 Z304 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z4924,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2131 u107 107),Z5610,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z6664,Z3071,Z3071⟩⟩,⟨⟨Z500,(R Z4336 u107 107),(R Z7659 u55 55),Z500⟩,⟨Z1650,(R Z5043 u117 117),Z1650,Z1650⟩,⟨(R u126 Z2386 126),(R (R Z5757 u107 107) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z6851,Z3385,Z3385⟩⟩,⟨⟨Z775,(R Z4599 u107 107),(R Z7826 u55 55),Z775⟩,⟨(R Z1816 u107 107),(R (R Z5152 u20 20) u84 84),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2608 u122 122),Z5968,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3645,(R Z6995 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3880,(R Z7294 u80 80),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1121,(R Z4851 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5434 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6428,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7503,(R u71 Z329 71)⟩,⟨Z1391,(R Z4963 u120 120),Z1391,Z1391⟩,⟨Z2207,Z5653,Z2207,Z2207⟩,⟨(R u62 Z3191 62),Z6756,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4435 u107 107),Z7725,(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,(R Z5786 u120 120),Z2429,Z2429⟩,⟨Z3451,Z6875,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),(R Z4663 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,(R (R Z5170 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2647,(R Z6044 u80 80),Z2647,Z2647⟩,⟨Z3696,(R Z7021 u55 55),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3999 u76 76),(R Z7343 u28 28),(R Z166 u20 20)⟩,⟨(R u71 Z1165 71),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z5467,Z2030,Z2030⟩,⟨(R u57 Z2946 57),(R Z6496 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4179 u20 20) u84 84) u120 120),Z7558,(R u71 Z361 71)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z4998 u117 117),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2306,(R Z5698 u117 117),Z2306,Z2306⟩,⟨(R u126 Z3302 126),(R Z6791 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z655,(R Z4499 u117 117),(R Z7751 u28 28),Z655⟩,⟨Z1743,(R (R Z5117 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2482,(R (R (R Z5811 u107 107) u117 117) u120 120),Z2482,Z2482⟩,⟨Z3505,Z6918,Z3505,Z3505⟩⟩,⟨⟨Z909,(R (R Z4742 u76 76) u107 107),Z909,Z909⟩,⟨(R u108 Z1864 108),Z5209,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2668,Z6200,Z2668,Z2668⟩,⟨Z3756,(R Z7193 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z7231,(R u65 Z22 65)⟩,⟨Z1027,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z1027,Z1027⟩,⟨Z1928,Z5263,Z1928,Z1928⟩,⟨Z2726,Z6288,Z2726,Z2726⟩⟩,⟨⟨Z270,Z4074,(R Z7442 u80 80),Z270⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4909 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),(R Z5496 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3021 57),Z6584,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4240 u117 117),Z7616,(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5027 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2358 62),(R Z5734 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3352,Z6834,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4562,(R Z7795 u55 55),(R u7 Z725 7)⟩,⟨Z1782,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1782,Z1782⟩,⟨Z2581,Z5855,Z2581,Z2581⟩,⟨Z3616,Z6977,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,Z7269,(R u1 Z39 1)⟩,⟨Z1086,(R Z4833 u76 76),Z1086,Z1086⟩,⟨Z1962,Z5296,Z1962,Z1962⟩,⟨(R u62 Z2789 62),Z6368,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4131 u20 20) u84 84),(R Z7469 u80 80),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),Z4932,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z5617 u107 107),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3102,(R Z6705 u55 55),Z3102,Z3102⟩⟩,⟨⟨Z515,Z4344,(R Z7690 u28 28),Z515⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5052 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u126 Z2393 126),(R Z5764 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,Z6858,Z3422,Z3422⟩⟩,⟨⟨Z782,(R (R Z4611 u107 107) u120 120),(R Z7841 u55 55),Z782⟩,⟨Z1821,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1821,Z1821⟩,⟨Z2613,Z5984,Z2613,Z2613⟩,⟨Z3653,(R (R Z7000 u28 28) u55 55),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,Z7308,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z4856 u76 76) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5439 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,Z6452,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4162 u20 20) u84 84),(R Z7522 u28 28),(R u71 Z333 71)⟩,⟨(R u90 Z1424 90),(R Z4982 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2279 108),Z5666,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3195 126),Z6762,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u29 Z615 29),(R Z4454 u117 117),(R Z7736 u28 28),(R u29 Z615 29)⟩,⟨Z1712,(R (R Z5091 u20 20) u84 84),Z1712,Z1712⟩,⟨(R Z2451 u127 127),(R (R Z5792 u107 107) u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3458,(R Z6883 u55 55),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z856 65),(R Z4683 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1851,Z1851⟩,⟨Z2655,(R Z6064 u28 28),Z2655,Z2655⟩,⟨Z3713,Z7029,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4010 u76 76),Z7364,(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R Z4878 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,Z5471,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z6512,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4183 u20 20) u84 84),(R Z7578 u28 28),(R u71 Z367 71)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5005,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2319 u61 61),(R Z5703 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3317,Z6804,Z3317,Z3317⟩⟩,⟨⟨(R Z675 u10 10),(R Z4518 u107 107),(R Z7757 u28 28),(R Z675 u10 10)⟩,⟨Z1750,(R (R Z5121 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u108 Z2491 108),Z5818,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3545,Z6926,Z3545,Z3545⟩⟩,⟨⟨Z930,(R Z4746 u76 76),Z930,Z930⟩,⟨Z1885,Z5220,Z1885,Z1885⟩,⟨Z2674,Z6216,Z2674,Z2674⟩,⟨Z3762,(R Z7200 u80 80),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z7208,(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,Z5240,Z1902,Z1902⟩,⟨(R Z2690 u20 20),Z6244,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4026 u76 76),Z7383,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z4884 u76 76),Z1197,Z1197⟩,⟨Z2055,(R (R Z5478 u107 107) u120 120),Z2055,Z2055⟩,⟨(R u121 Z2960 121),(R Z6536 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4210,(R Z7591 u28 28),(R u1 Z401 1)⟩,⟨(R u29 Z1554 29),Z5014,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2336,(R Z5713 u117 117),Z2336,Z2336⟩,⟨Z3322,Z6813,Z3322,Z3322⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4528,(R Z7766 u28 28),(R (R Z702 u80 80) u94 94)⟩,⟨Z1758,(R (R Z5127 u20 20) u84 84),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z5826,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z6953,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7248 u28 28),(R u65 Z27 65)⟩,⟨Z1046,(R Z4800 u76 76),Z1046,Z1046⟩,⟨Z1937,Z5275,Z1937,Z1937⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6308 u80 80),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨Z290,Z4099,(R (R Z7448 u28 28) u80 80),Z290⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4914 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2089 57),Z5598,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6620,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4319,(R Z7645 u28 28),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1614,(R Z5033 u120 120),Z1614,Z1614⟩,⟨(R u62 Z2367 62),Z5741,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3372,(R Z6841 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z4579 u120 120),Z7803,(R u71 Z749 71)⟩,⟨Z1792,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1792,Z1792⟩,⟨Z2593,(R (R Z5869 u117 117) u120 120),Z2593,Z2593⟩,⟨Z3632,Z6986,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3873,Z7276,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1103,(R Z4842 u76 76),Z1103,Z1103⟩,⟨Z1972,(R Z5304 u120 120),Z1972,Z1972⟩,⟨(R u126 Z2818 126),Z6404,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4142 u20 20) u84 84),(R Z7481 u80 80),(R u71 Z321 71)⟩,⟨Z1375,Z4954,Z1375,Z1375⟩,⟨(R u74 Z2171 74),Z5632,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u108 Z3114 108),Z6724,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4362,Z7702,(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5063 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2404 63),(R Z5771 u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3430,Z6864,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z823 1),(R Z4635 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),Z1830,Z1830⟩,⟨(R Z2635 u55 55),Z6004,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3670,Z7007,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7333 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4865 u76 76) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z5456,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2933 57),Z6468,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4171 u20 20) u84 84),Z7534,(R u7 Z338 7)⟩,⟨(R u29 Z1455 29),(R Z4987 u117 117),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5678 u107 107),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6780 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4471,(R Z7742 u28 28),(R Z646 u93 93)⟩,⟨Z1734,(R (R Z5096 u20 20) u84 84),Z1734,Z1734⟩,⟨Z2458,(R (R Z5798 u107 107) u117 117),Z2458,Z2458⟩,⟨Z3488,Z6908,Z3488,Z3488⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4716 u117 117),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1857,(R (R Z5181 u20 20) u84 84),Z1857,Z1857⟩,⟨Z2661,(R Z6100 u55 55),Z2661,Z2661⟩,⟨Z3735,Z7175,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R Z7217 u28 28),(R u1 Z15 1)⟩,⟨Z961,(R (R (R Z4758 u20 20) u76 76) u84 84),Z961,Z961⟩,⟨(R Z1921 u117 117),Z5252,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2706,(R Z6256 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4050 u20 20) u84 84),(R (R Z7413 u28 28) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u20 20),(R (R Z4890 u76 76) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2061,(R Z5485 u120 120),Z2061,Z2061⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6557 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4218 u107 107),(R (R Z7596 u28 28) u55 55),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u63 Z1562 63),Z5019,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2345,(R (R Z5721 u107 107) u117 117),Z2345,Z2345⟩,⟨Z3328,Z6820,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),(R Z4543 u120 120),Z7771,(R u7 Z713 7)⟩,⟨Z1763,(R (R Z5131 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R Z5839 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z6965,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R Z7254 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4807 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1950,(R Z5283 u107 107),Z1950,Z1950⟩,⟨(R u62 Z2774 62),(R Z6328 u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z295,Z4114,(R Z7453 u80 80),Z295⟩,⟨(R u121 Z1277 121),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z5606,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z6644,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z496,Z4330,Z7653,Z496⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5038 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),(R Z5748 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R (R Z6847 u28 28) u55 55),Z3380,Z3380⟩⟩,⟨⟨Z770,(R Z4594 u107 107),Z7815,Z770⟩,⟨(R Z1813 u107 107),(R (R Z5149 u20 20) u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2602,(R Z5950 u55 55),Z2602,Z2602⟩,⟨Z3641,(R Z6992 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R Z7286 u55 55),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z4846 u76 76) u120 120),Z1114,Z1114⟩,⟨Z1976,Z5431,Z1976,Z1976⟩,⟨(R (R Z2874 u117 117) u120 120),Z6416,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4148 u20 20) u84 84),(R Z7491 u28 28),(R u71 Z326 71)⟩,⟨Z1388,Z4958,Z1388,Z1388⟩,⟨Z2200,Z5641,Z2200,Z2200⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6729,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4430,Z7709,(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u65 Z1695 65),(R (R Z5067 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2408,(R Z5779 u117 117),Z2408,Z2408⟩,⟨Z3443,Z6869,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),Z4654,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u44 44),(R (R Z5167 u20 20) u84 84),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2644,Z6024,Z2644,Z2644⟩,⟨Z3689,Z7016,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,(R Z3983 u76 76),Z7337,Z163⟩,⟨(R u71 Z1158 71),(R (R Z4870 u76 76) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z5461 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),Z6488,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7547,(R u7 Z342 7)⟩,⟨(R (R u29 Z1469 29) u61 61),Z4992,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5694 u117 117),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6786 u80 80),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4490,(R (R Z7747 u28 28) u55 55),(R Z651 u93 93)⟩,⟨Z1738,(R (R Z5100 u20 20) u84 84),Z1738,Z1738⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5804 u107 107) u120 120),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3500,Z6912,Z3500,Z3500⟩⟩,⟨⟨(R u90 Z899 90),(R Z4736 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 Z1861 108),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2665,Z6188,Z2665,Z2665⟩,⟨Z3741,Z7181,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,Z7224,(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,Z5256,Z1925,Z1925⟩,⟨(R (R Z2717 u84 84) u120 120),Z6272,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z267,Z4063,(R Z7420 u80 80),Z267⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4904 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2074,(R Z5491 u120 120),Z2074,Z2074⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4227,Z7609,(R u65 Z428 65)⟩,⟨Z1585,(R Z5024 u107 107),Z1585,Z1585⟩,⟨(R u62 Z2351 62),(R Z5728 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,(R Z6828 u55 55),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R Z4555 u107 107),Z7780,(R u7 Z720 7)⟩,⟨Z1771,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1771,Z1771⟩,⟨Z2560,(R Z5848 u117 117),Z2560,Z2560⟩,⟨Z3613,Z6974,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z7265,Z35⟩,⟨Z1079,(R (R Z4829 u76 76) u107 107),Z1079,Z1079⟩,⟨Z1954,(R Z5289 u120 120),Z1954,Z1954⟩,⟨(R u62 Z2783 62),Z6352,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4123 u20 20) u84 84),(R Z7465 u80 80),(R u7 Z308 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4925,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6672 u55 55),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z503,Z4339,Z7662,Z503⟩,⟨(R (R Z1653 u80 80) u94 94),Z5045,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2388 126),(R (R Z5758 u107 107) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6854,Z3386,Z3386⟩⟩,⟨⟨Z777,(R Z4602 u107 107),Z7830,Z777⟩,⟨(R Z1817 u107 107),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2610 u122 122),(R Z5972 u80 80),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3647,(R Z6996 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7295 u80 80),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),(R Z4852 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z5435,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2890,Z6432,Z2890,Z2890⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7510,(R u71 Z330 71)⟩,⟨Z1392,Z4964,Z1392,Z1392⟩,⟨(R Z2210 u44 44),Z5657,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 Z3192 62),Z6757,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z599,Z4439,(R Z7732 u55 55),Z599⟩,⟨(R u65 Z1703 65),(R (R Z5071 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2431,(R Z5789 u107 107),Z2431,Z2431⟩,⟨Z3452,Z6876,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z851 65),Z4668,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R (R Z5172 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2648,Z6052,Z2648,Z2648⟩,⟨Z3707,Z7024,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4002 u76 76),(R Z7356 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z4874 u76 76) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2036,Z5468,Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z6497,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z7560 u55 55),(R u71 Z363 71)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5002,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2310,(R Z5699 u120 120),Z2310,Z2310⟩,⟨(R u126 Z3303 126),(R (R Z6792 u55 55) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z656,(R Z4500 u117 117),(R Z7752 u28 28),Z656⟩,⟨Z1744,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1744,Z1744⟩,⟨(R u108 Z2485 108),(R (R Z5812 u107 107) u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,Z6920,Z3519,Z3519⟩⟩,⟨⟨(R u90 Z910 90),(R Z4743 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1867,Z5212,Z1867,Z1867⟩,⟨Z2669,Z6201,Z2669,Z2669⟩,⟨Z3758,(R Z7194 u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,Z7232,(R u65 Z23 65)⟩,⟨(R u29 Z1032 29),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1929,(R Z5264 u117 117),Z1929,Z1929⟩,⟨Z2729,(R Z6292 u55 55),Z2729,Z2729⟩⟩,⟨⟨Z272,(R Z4086 u107 107),(R (R Z7443 u55 55) u80 80),Z272⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4910 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5497,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3022 57),Z6592,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4243 u120 120),Z7625,(R u74 Z473 74)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5029,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2360 62),(R Z5735 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,Z6836,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4564,(R Z7796 u55 55),(R u71 Z742 71)⟩,⟨Z1787,(R (R Z5140 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2582,(R (R Z5857 u117 117) u120 120),Z2582,Z2582⟩,⟨Z3617,Z6979,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7270,(R u1 Z41 1)⟩,⟨Z1087,(R Z4836 u76 76),Z1087,Z1087⟩,⟨Z1963,(R Z5299 u117 117),Z1963,Z1963⟩,⟨(R u62 Z2790 62),Z6376,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4132 u20 20) u84 84),(R Z7471 u80 80),(R u7 Z317 7)⟩,⟨Z1369,(R Z4933 u117 117),Z1369,Z1369⟩,⟨(R (R Z2160 u10 10) u44 44),(R Z5623 u107 107),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨Z3104,(R Z6708 u55 55),Z3104,Z3104⟩⟩,⟨⟨Z518,Z4350,(R (R Z7696 u28 28) u55 55),Z518⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5058 u20 20) u84 84),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2394 126),(R Z5765 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,Z6860,Z3424,Z3424⟩⟩,⟨⟨Z783,(R Z4614 u107 107),Z7846,Z783⟩,⟨Z1822,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1822,Z1822⟩,⟨Z2623,Z5988,Z2623,Z2623⟩,⟨Z3656,Z7001,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,Z7309,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R Z4857 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5440 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2899 u55 55) u64 64),(R Z6453 u28 28),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4163 u20 20) u84 84),(R Z7524 u28 28),Z334⟩,⟨Z1427,Z4983,Z1427,Z1427⟩,⟨(R u108 Z2280 108),Z5670,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3197 126),Z6768,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u29 Z618 29),(R Z4455 u117 117),(R Z7738 u28 28),(R u29 Z618 29)⟩,⟨Z1723,(R (R Z5092 u20 20) u84 84),Z1723,Z1723⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5793 u107 107) u120 120),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3469,Z6901,Z3469,Z3469⟩⟩,⟨⟨Z859,(R Z4684 u120 120),Z859,Z859⟩,⟨(R u108 Z1852 108),(R (R Z5176 u20 20) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2656,Z6068,Z2656,Z2656⟩,⟨Z3716,(R Z7030 u55 55),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4012 u76 76),Z7365,(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z4879 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,(R Z5473 u107 107),Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z6516,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4184 u20 20) u84 84),Z7579,(R u71 Z370 71)⟩,⟨(R u62 Z1515 62),(R Z5008 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2320 u61 61),(R Z5705 u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3318,(R Z6805 u55 55),Z3318,Z3318⟩⟩,⟨⟨Z676,(R Z4519 u107 107),(R (R Z7758 u28 28) u55 55),Z676⟩,⟨Z1752,(R (R Z5122 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u108 Z2497 108),(R Z5819 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3547,(R Z6931 u55 55),Z3547,Z3547⟩⟩,⟨⟨Z935,(R (R Z4747 u76 76) u117 117),Z935,Z935⟩,⟨Z1893,Z5235,Z1893,Z1893⟩,⟨Z2677,Z6224,Z2677,Z2677⟩,⟨Z3763,(R (R Z7201 u55 55) u80 80),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35913 ok35913)
