import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35374 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 7453250308979743342630) (lf 90117)) (node (lf 15235113123) (lf 475176) (lf 15235113123) (lf 15235113123)) (node (lf 128656686538946) (lf 9150593976835685220424) (lf 128656686538946) (lf 128656686538946)) (node (lf 136904835915977) (lf 1130534359763107882) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479126669) (lf 126452897726504) (lf 118759067680816) (lf 112710479126669)) (node (lf 12819226791) (lf 109955995090998) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 1053958868151517268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 6493920521460625080328) (lf 1974385) (lf 1974385))) (node (node (lf 1220741) (lf 16107233392) (lf 127557845188696) (lf 1220741)) (node (lf 35738356162593) (lf 16643981366) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820749) (lf 128657893703776) (lf 6241820749) (lf 6241820749)) (node (lf 1121531562716496056) (lf 7231871351402665394188) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88521223397525) (lf 8486421093999130017820) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 8633995066380284166208) (lf 1630279) (lf 1630279)) (node (lf 13134604255219359170628) (lf 1130512368053829652) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3162395) (lf 855785094336987158) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3359083) (lf 7305766428382346068006) (lf 1335431)) (node (lf 1035923583015338118) (lf 1117002666804314152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 136352864600136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609034) (lf 138002266783818) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433735) (lf 1105978) (lf 1071964475802632260) (lf 1433735)) (node (lf 1080969475564880016) (lf 1053947873035026486) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076770979996205891734) (lf 126458065109076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153054011731804336) (lf 8560036922513145774088) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10134659209) (lf 10469310492) (lf 10134659209) (lf 10134659209)) (node (lf 1153027619828400288) (lf 954875276826345530) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025162911) (lf 131956831289446) (lf 123710025162911) (lf 123710025162911)) (node (lf 2105565) (lf 7969903243938975268876) (lf 2105565) (lf 2105565))) (node (node (lf 4228112411) (lf 8412679153700431380508) (lf 4228112411) (lf 4228112411)) (node (lf 127008023060679) (lf 1026926274868363328) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214755541699262988326) (lf 1130534358420930582) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391789) (lf 122055857782806) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 909828291207708714) (lf 10000375941)) (node (lf 15704899755) (lf 1053958868151468072) (lf 15704899755) (lf 15704899755)) (node (lf 1728595) (lf 1026932871938129996) (lf 1728595) (lf 1728595)) (node (lf 7584194661) (lf 1130531062570352702) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715081) (lf 13422362635) (lf 107764890763326) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 1026932871938015286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384981) (lf 8634103164865969160278) (lf 14564384981) (lf 14564384981)) (node (lf 2023635) (lf 8560145008904202862600) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 918820090991296540) (lf 14563942537) (lf 14563942537)) (node (lf 1613893) (lf 128649974726714) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 792708309462679560) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260675) (lf 93468420816916) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 8634103132980131954716) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 9150666030031676768320) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266394310) (lf 1130500274231050272) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244351) (lf 7305766421785276301338) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740061023700435124228) (lf 126452897726475) (lf 12349472816) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 15033172008) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 126457528238156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856897103) (lf 1130531063375659082) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161240211) (lf 14362402902) (lf 111063828348996) (lf 14161240211)) (node (lf 4362575901) (lf 123151745499190) (lf 4362575901) (lf 4362575901)) (node (lf 52233044189259) (lf 1053968763756265562) (lf 52233044189259) (lf 52233044189259)) (node (lf 7986798647) (lf 6125012663782550487052) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421711769747) (lf 9150449837458353291292) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747322053) (lf 7527172407557188288576) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 1130496974353940492) (lf 15504023779) (lf 15504023779)) (node (lf 3162383) (lf 84672461881366) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 117653515976744) (lf 123708011454621) (lf 123708011454621)) (node (lf 8560262138234951729288) (lf 8855392028460266979400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 57731273269289) (lf 1130514568285077542) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342663) (lf 93469226123296) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 96768163708966) (lf 155659)) (node (lf 1368103) (lf 1008911876090232872) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 8855464086054305038408) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136905372803273) (lf 1130511270421233712) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112159850864772) (lf 327691) (lf 8560262124484747264048) (lf 112159850864772)) (node (lf 1450033) (lf 123151745237046) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8412724220483030745172) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792527921200) (lf 5903633718300100444168) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 117108525670533) (lf 85765531172892) (lf 130857453863016) (lf 117108525670533)) (node (lf 1441187618913386528) (lf 105559156588602) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305037) (lf 8855473108646722584676) (lf 15101305037) (lf 15101305037)) (node (lf 1007707) (lf 96766418878476) (lf 1007707) (lf 1007707))) (node (node (lf 121506572181645) (lf 112160655638556) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151028807) (lf 8265096213702441074752) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789637) (lf 1130488178931875862) (lf 15369789637) (lf 15369789637)) (node (lf 3178785) (lf 12349259798) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3285391) (lf 7305793449980110340134) (lf 1597603)) (node (lf 57727649128487) (lf 1008918473160097832) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 8634031101774372962380) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962027) (lf 138003206307928) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 918839882200645639) (lf 1071965575314260038) (lf 1695919)) (node (lf 3959873587) (lf 954873077803057206) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 9150666041026793046100) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007735) (lf 828759097586614280) (lf 1007735) (lf 1007735))) (node (node (lf 12416458903) (lf 918820090991263772) (lf 12416458903) (lf 12416458903)) (node (lf 5570617411) (lf 13690830906) (lf 5570617411) (lf 5570617411)) (node (lf 123160269275294) (lf 136355146301546) (lf 123160269275294) (lf 123160269275294)) (node (lf 17249018081) (lf 828747003763834900) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375858207) (lf 117658213859356) (lf 6375858207) (lf 6375858207)) (node (lf 7896134315035445444742) (lf 8412724209487914467392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726957799) (lf 1130500273828397082) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178801) (lf 828750302701420570) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 1071957877793341482) (lf 13221666949)) (node (lf 3288686605) (lf 1008923970718318632) (lf 3288686605) (lf 3288686605)) (node (lf 6107619411) (lf 13690945612) (lf 6107619411) (lf 6107619411)) (node (lf 893029) (lf 13154345028) (lf 893029) (lf 893029))) (node (node (lf 1204243) (lf 963886877550231636) (lf 7969885257028256448574) (lf 1204243)) (node (lf 16711688377) (lf 1008922871206674486) (lf 16711688377) (lf 16711688377)) (node (lf 136903762043081) (lf 8855473100950141190230) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056371) (lf 118756383326216) (lf 2056371) (lf 2056371))) (node (node (lf 972865490509791368) (lf 1026906483658801180) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 55530505183301) (lf 1080987063388209210) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441441) (lf 1130512367248523272) (lf 141302345441441) (lf 141302345441441)) (node (lf 3449251) (lf 12349243412) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225552) (lf 8855473069064303984668) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502125765) (lf 7896125307828606435400) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 16845635616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 107762474844186) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490069641) (lf 918820094950866972) (lf 7453340386469849055280) (lf 13490069641)) (node (lf 4228243499) (lf 1117018059967332392) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 9150666036628746534988) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192090831) (lf 16846225512) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1243008891726479364) (lf 737291) (lf 130855037943876) (lf 1243008891726479364)) (node (lf 96111964126363120197550110) (lf 1035951066443415606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 15704342618) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781975) (lf 7305604284502109274124) (lf 16577781975) (lf 16577781975))) (node (node (lf 10470252690) (lf 7896107269240841109532) (lf 10470252690) (lf 10470252690)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772475619) (lf 1130507969470382092) (lf 15772475619) (lf 15772475619)) (node (lf 3293455) (lf 7010483406417541988374) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454609) (lf 126450682740776) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829040083011) (lf 8265105225299742343240) (lf 58829040083011) (lf 58829040083011)) (node (lf 66527500738633) (lf 1044926381270302758) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375445) (lf 12349341728) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 855785095410728998) (lf 548883)) (node (lf 30239724199971) (lf 1080969471201902632) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 8855473093253559795784) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465800) (lf 11812167728) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 647199) (lf 117656804573238) (lf 891817192172601406) (lf 647199)) (node (lf 7583834161) (lf 131948912001078) (lf 7583834161) (lf 7583834161)) (node (lf 122609976631495) (lf 9150593983432754987092) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074417) (lf 5903651732698609958920) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256777031044682629126) (lf 954848888546983964) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288670369) (lf 1080969471201902650) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832738461) (lf 9150639028225121796196) (lf 14832738461) (lf 14832738461)) (node (lf 893021) (lf 12349177868) (lf 893021) (lf 893021))) (node (node (lf 990878240020267148) (lf 8412670146501176623132) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 9150539929242110165056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062977070778040516) (lf 1130500273559961622) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162407) (lf 7305766419586253045782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 8560181054193896308774) (lf 1409359877)) (node (lf 1333122667058085896) (lf 1080976068271767592) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449862223) (lf 963882476483821644) (lf 7449862223) (lf 7449862223)) (node (lf 9224444023324234301610) (lf 138004682702958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2214731789) (lf 1053947873035026439) (lf 14899675230) (lf 2214731789)) (node (lf 1466517) (lf 1026930672914726966) (lf 1466517) (lf 1466517)) (node (lf 66526963769431) (lf 1053959967663145046) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007715) (lf 972878683709308936) (lf 1007715) (lf 1007715))) (node (node (lf 14564139159) (lf 1008892084880850972) (lf 14564139159) (lf 14564139159)) (node (lf 14161584323) (lf 1053958868151468090) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 138002266234954) (lf 53332690018337) (lf 53332690018337)) (node (lf 17248821441) (lf 7969687075554907602964) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966595743) (lf 1080949679992815644) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489704943750) (lf 9150593972437638709312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 1130512368456482842) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 7969714100451206758426) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3416479) (lf 8781505956480817807402) (lf 188423)) (node (lf 7315267597) (lf 1117010363385823272) (lf 7315267597) (lf 7315267597)) (node (lf 14430134467) (lf 9150593979034708475980) (lf 14430134467) (lf 14430134467)) (node (lf 15906726093) (lf 1130534361507938372) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 1117009264881107028) (lf 111063425695806) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 1117009263874179126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 9150666042126304673878) (lf 15101272277) (lf 15101272277)) (node (lf 1126035161941164210) (lf 828743704692031500) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 972878685320413320) (lf 10469457948) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 97926090784102505085681668) (lf 15301640250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 1130525561388253192) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 108861583835156) (lf 3178761) (lf 3178761))) (node (node (lf 12953329823) (lf 9150666010240467468316) (lf 12953329823) (lf 12953329823)) (node (lf 119310502125705) (lf 8855355999663247949896) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755045) (lf 1130534359092019232) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522881) (lf 6272640670563140157472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 352267) (lf 1026906486007955484) (lf 7305793455477668479024) (lf 352267)) (node (lf 7449600047) (lf 1117019159478976552) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 8265105231896812109908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 131407411994831) (lf 1130534363252768862) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537312403) (lf 1035953267681312868) (lf 127556637229126) (lf 10537312403)) (node (lf 105565935485086) (lf 1053967664244621366) (lf 105565935485086) (lf 105565935485086)) (node (lf 1810525) (lf 8634103170363527299168) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583272) (lf 6125039685380314759180) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888236557) (lf 8633977032190565351452) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 9150485886046581620800) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 1130534357749841932) (lf 15772442787) (lf 15772442787)) (node (lf 3227925) (lf 828753600967917590) (lf 3227925) (lf 3227925))) (node (node (lf 1368227) (lf 442408) (lf 1368227) (lf 1368227)) (node (lf 113813212455107) (lf 9150548940839411433544) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642281) (lf 138001058709546) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490133) (lf 7305793446681575456800) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 972878685722574886) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1026930672914726952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 9150639012831959007304) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 59930564976683) (lf 1044931878828441648) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302673) (lf 442379) (lf 999903583229689918) (lf 1302673)) (node (lf 132504104607889) (lf 963875879145439286) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804116066455) (lf 8855464092651374805076) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153054011731837160) (lf 87970057289736) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 1035913683047612444) (lf 14429642899) (lf 14429642899)) (node (lf 869299194036617376) (lf 954873077803057210) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690001999) (lf 136354743648356) (lf 53332690001999) (lf 53332690001999)) (node (lf 2105595) (lf 8560145011103226118156) (lf 2105595) (lf 2105595))) (node (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 118210990497987) (lf 8855401031261475225664) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 1130514567211335702) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457321) (lf 107762206408726) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 130853024677926) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 116554273030184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 8855401037858544992332) (lf 14966972615) (lf 14966972615)) (node (lf 7584194667) (lf 1130514569895690302) (lf 7584194667) (lf 7584194667))) (node (node (lf 3288604689) (lf 963880280480464968) (lf 1071975470918910040) (lf 3288604689)) (node (lf 30239992635415) (lf 13422362678) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 8634085150467459645526) (lf 66526426865737) (lf 66526426865737)) (node (lf 679987) (lf 7231979435594699227144) (lf 679987) (lf 679987))) (node (node (lf 12416360585) (lf 1080949679992520732) (lf 12416360585) (lf 12416360585)) (node (lf 15235342531) (lf 1008923970718318650) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315872) (lf 1130488177992351752) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195139) (lf 87970862596116) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 8634085118581622439964) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 125357211287616) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 1130531060154433562) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391803) (lf 855785094605422618) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3539325) (lf 127554758180906) (lf 1237127)) (node (lf 1351139265865924620) (lf 1026943867054456872) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51133264076869) (lf 9150611993433217990732) (lf 51133264076869) (lf 51133264076869)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 1035945571099918422) (lf 130854635290686) (lf 10403111059)) (node (lf 4362575931) (lf 1026938369496236086) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 1053965465221333082) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 7969660049559096819724) (lf 2023543) (lf 2023543))) (node (node (lf 85231410240267290920763402) (lf 8265006121918684200988) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 1080992560946430010) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1130485979237498892) (lf 6913040483) (lf 6913040483)) (node (lf 3293449) (lf 5903651740395191353366) (lf 3293449) (lf 3293449))) (node (node (lf 12953329821) (lf 105557411676200) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906121) (lf 954873078205808712) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454243913) (lf 855775196517744678) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211591) (lf 8191102054232423186464) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5167521805) (lf 116557292929064) (lf 108863462883376) (lf 5167521805)) (node (lf 16040468655) (lf 1117024657037197352) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 9150548947436481200212) (lf 52232775721031) (lf 52232775721031)) (node (lf 8855513644349823500462) (lf 828739306377019400) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670547) (lf 15436144742) (lf 8781650087062056714310) (lf 117108525670547)) (node (lf 105565935485086) (lf 15435874358) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241869853) (lf 8855473106447699329120) (lf 6241869853) (lf 6241869853)) (node (lf 136904835801273) (lf 87970325725196) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025429) (lf 7822338307344378200092) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412634141899923931268) (lf 918839883140268096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162520133) (lf 1130494775867523092) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227927) (lf 93468555034646) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 117653516009512) (lf 11476983971) (lf 11476983971)) (node (lf 113263389532354) (lf 1053952271081750600) (lf 113263389532354) (lf 113263389532354)) (node (lf 136904835916005) (lf 1130514568553513002) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 8560181050895361425440) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 8560054953404329705510) (lf 155653)) (node (lf 1876131) (lf 918839882200645672) (lf 1876131) (lf 1876131)) (node (lf 1679437) (lf 123158724870216) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 101166881923120) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112710479093893) (lf 131950455947304) (lf 122057602613296) (lf 112710479093893)) (node (lf 16040452263) (lf 112155286782006) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1080980466318393428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913457) (lf 81372987424776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408773) (lf 16107044875) (lf 130856380121176) (lf 14295408773)) (node (lf 35738221944865) (lf 900825483422728250) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241820701) (lf 9150666047623862812768) (lf 6241820701) (lf 6241820701)) (node (lf 1153058409375531192) (lf 91268860657676) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 88521223397517) (lf 8633995046589074866204) (lf 88521223397517) (lf 88521223397517)) (node (lf 47833655337027) (lf 8855355995265201438784) (lf 47833655337027) (lf 47833655337027)) (node (lf 13134604257418382426180) (lf 1130514567077117972) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195163) (lf 882806692101259286) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3391851) (lf 7969849215037097885734) (lf 1597575)) (node (lf 126455045701766) (lf 13422362664) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062970472097415308) (lf 954875277229064268) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 109412288176133265261609002) (lf 1507445) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695879) (lf 475147) (lf 13289062470) (lf 1695879)) (node (lf 1080969475564880016) (lf 1080969471201902646) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061472918) (lf 8855491114249139077204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153054011597586608) (lf 828755799051681800) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12416376981) (lf 85765799723036) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 112156226453562) (lf 1597507) (lf 1597507)) (node (lf 123160269340878) (lf 136354877866086) (lf 123160269340878) (lf 123160269340878)) (node (lf 1941725) (lf 127552744914956) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 8634040082585348653084) (lf 6375596059) (lf 6375596059)) (node (lf 118211393151171) (lf 1035933474257322048) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777123) (lf 1130491477735243802) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440941) (lf 127553416003606) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155205) (lf 3473785) (lf 12349423658) (lf 1155205)) (node (lf 15704875170) (lf 1080980466318344232) (lf 15704875170) (lf 15704875170)) (node (lf 5839167571) (lf 1053954470105006156) (lf 5839167571) (lf 5839167571)) (node (lf 7584194637) (lf 1130534361105285182) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456905) (lf 954875280248963148) (lf 7969876249829001691198) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 1080976068271767606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 8855464093750886432854) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023603) (lf 107761266884616) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 954848888547131420) (lf 14564139169) (lf 14564139169)) (node (lf 42336097181763) (lf 737338) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025179297) (lf 1130500272620437512) (lf 123710025179297) (lf 123710025179297)) (node (lf 3285391) (lf 96766955749396) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293661) (lf 8855464061865049227292) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 131954281152576) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394278) (lf 1130507970812559392) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277119) (lf 104463939911706) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205138888510980100) (lf 131950455947275) (lf 972878686393663536) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 1035953265466703912) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 8855491109851092566092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 61030076833871) (lf 1130534361910591562) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7748434236364146507923) (lf 14362001419) (lf 118760409858116) (lf 7748434236364146507923)) (node (lf 499741) (lf 125351037190198) (lf 499741) (lf 499741)) (node (lf 52233044189211) (lf 15435874394) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986667575) (lf 6272586616372495335436) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871888846994) (lf 105563585773596) (lf 86871888846994) (lf 86871888846994)) (node (lf 125907840344261) (lf 7822320312737077985344) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 792710508083281932) (lf 15772459235) (lf 15772459235)) (node (lf 3211535) (lf 8191048005539336503318) (lf 3211535) (lf 3211535))) (node (node (lf 12953329809) (lf 6040240168) (lf 12953329809) (lf 12953329809)) (node (lf 1044953874296258696) (lf 9150539933640156676168) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642341) (lf 16845684774) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391821) (lf 96767761055776) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 7969786164642314584102) (lf 286731)) (node (lf 30239321546787) (lf 1026926274868150312) (lf 30239321546787) (lf 30239321546787)) (node (lf 12249124504285601153036) (lf 9150611991234194735176) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1117024664621465828) (lf 1130512369932877872) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112160656195725) (lf 3892756487) (lf 8781623053369664536624) (lf 112160656195725)) (node (lf 3288719401) (lf 125351036928054) (lf 3288719401) (lf 3288719401)) (node (lf 122610110881943) (lf 8486511196778003169364) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 6493929528659879837704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295474325) (lf 85765799608348) (lf 8781695136252470034526) (lf 14295474325)) (node (lf 106115691389105) (lf 1008911876090232890) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304989) (lf 9150621013826612281444) (lf 15101304989) (lf 15101304989)) (node (lf 1007675) (lf 8560081960708442816524) (lf 1007675) (lf 1007675))) (node (node (lf 720662262378037388) (lf 7896161312436369653788) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687899719) (lf 8486457142587358347328) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709733) (lf 1130491477466808342) (lf 15906709733) (lf 15906709733)) (node (lf 3211553) (lf 972878684648833046) (lf 3211553) (lf 3211553)))) (node (node (node (lf 873787397950718084) (lf 3408241) (lf 107763280150566) (lf 873787397950718084)) (node (lf 57727112241161) (lf 1026932871938015272) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 8855392030659290234956) (lf 7449731147) (lf 7449731147)) (node (lf 131407411765419) (lf 138003608961118) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 927837191354318982) (lf 918839882200645643) (lf 13557497930) (lf 927837191354318982)) (node (lf 1466531) (lf 963880277192015926) (lf 1466531) (lf 1466531)) (node (lf 48934106603593) (lf 131955623329876) (lf 48934106603593) (lf 48934106603593)) (node (lf 974947) (lf 96766150443016) (lf 974947) (lf 974947))) (node (node (lf 14563942551) (lf 954848888547098652) (lf 14563942551) (lf 14563942551)) (node (lf 6644359235) (lf 963886874261880890) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926440472734) (lf 136355548954736) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 17249018049) (lf 7010456383720266088468) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805829787) (lf 1008892084881145884) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 8486511185782886891584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 138001058578458) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260721) (lf 7010483408616565243930) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3219847) (lf 7453340383171314171946) (lf 1613957)) (node (lf 7315267627) (lf 1035945568885194792) (lf 7315267627) (lf 7315267627)) (node (lf 14430150867) (lf 8412724216084984234060) (lf 14430150867) (lf 14430150867)) (node (lf 893005) (lf 16845930564) (lf 893005) (lf 893005))) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 8191246185913173721150) (lf 1543675923)) (node (lf 2039993) (lf 1026937269984591926) (lf 2039993) (lf 2039993)) (node (lf 14564384969) (lf 126458199326806) (lf 14564384969) (lf 14564384969)) (node (lf 1859795) (lf 122054918258696) (lf 1859795) (lf 1859795))) (node (node (lf 972878685320429716) (lf 1053928081825677340) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 55531042054213) (lf 15033172026) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942040) (lf 1130514566271811592) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3482023) (lf 104463537258516) (lf 3482023) (lf 3482023))) (node (node (lf 10805829789) (lf 126454307012636) (lf 10805829789) (lf 10805829789)) (node (lf 128106595147973) (lf 918844281186779208) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870067985174806694) (lf 1130522264463933472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440961) (lf 108861986488346) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900799099506311300) (lf 954848891969896476) (lf 104465416306736) (lf 900799099506311300)) (node (lf 7449468971) (lf 15301640232) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 131955086458956) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192090799) (lf 16846274670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981046450943836164) (lf 1117015861950873696) (lf 111063962566726) (lf 10182981046450943836164)) (node (lf 11732417495893935505438) (lf 1080987063388209206) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357961290) (lf 16107044954) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136356019618006) (lf 7453178237092054122508) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10604470418) (lf 900805693421453340) (lf 10604470418) (lf 10604470418)) (node (lf 125907571875973) (lf 8412616123096857378880) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 1130514566540247052) (lf 15504007363) (lf 15504007363)) (node (lf 3326223) (lf 87970996813846) (lf 3326223) (lf 3326223))) (node (node (lf 8265006124671624773776) (lf 128649974431784) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 8412679177889687191624) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738601) (lf 1130531060959739942) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391829) (lf 972878685319921696) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 891813892429758502) (lf 548899)) (node (lf 56628003266595) (lf 12885426216) (lf 56628003266595) (lf 56628003266595)) (node (lf 121509793849485) (lf 9150620998433449492552) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621449416) (lf 16845766704) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 647215) (lf 131948911968267) (lf 909831590682116158) (lf 647215)) (node (lf 62126769446953) (lf 475190) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 123159530176596) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363505) (lf 6272586614173472079880) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256777044238822162438) (lf 963856087935942684) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 141300197695665) (lf 1116998268757737530) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008927826794610844) (lf 128658162139236) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 892989) (lf 999900281742016524) (lf 892989) (lf 892989))) (node (node (lf 990879889489035404) (lf 8486457122796149047324) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768226848774) (lf 116561118134336) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 138001058545686) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 104463671476246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 118758396592166) (lf 4630585349)) (node (lf 1333122667527872520) (lf 1117004865827602472) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 13893198023) (lf 8265105227498765598796) (lf 13893198023) (lf 13893198023)) (node (lf 9224435015574619766954) (lf 1130511271360757822) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473613) (lf 1116998269764829248) (lf 15570763880) (lf 3288473613)) (node (lf 1515669) (lf 1053952271081603126) (lf 1515669) (lf 1515669)) (node (lf 66526426882121) (lf 1117010363385856086) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007699) (lf 999900281473581064) (lf 1007699) (lf 1007699))) (node (node (lf 10805747849) (lf 1026906483658768412) (lf 10805747849) (lf 10805747849)) (node (lf 15235326147) (lf 1080980466318344250) (lf 15235326147) (lf 15235326147)) (node (lf 53332555800609) (lf 1130480481410842632) (lf 53332555800609) (lf 53332555800609)) (node (lf 1157561459784024256) (lf 828750302298767380) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10671579287) (lf 10469720092) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 1130514567479771162) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 7010510430214329516058) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3441021) (lf 107763548586026) (lf 319495)) (node (lf 1351112876781551628) (lf 14362001448) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 14430134419) (lf 123158993305676) (lf 14430134419) (lf 14430134419)) (node (lf 16175177957) (lf 1130514570432561222) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 14228185172) (lf 118760007204926) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 14227767350) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 131955757547606) (lf 14564368585) (lf 14564368585)) (node (lf 991349) (lf 7010429357724455305228) (lf 991349) (lf 991349))) (node (node (lf 1269787) (lf 7527136358968959959068) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1053968763756265530) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564909216) (lf 1130531058946473992) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211529) (lf 118757188632596) (lf 3211529) (lf 3211529))) (node (node (lf 15100813471) (lf 131951865233436) (lf 15100813471) (lf 15100813471)) (node (lf 128106595147913) (lf 9150503904843137646664) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498697) (lf 1130496976098770982) (lf 57731273498697) (lf 57731273498697)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 614411) (lf 1116978478555529244) (lf 107763951239216) (lf 614411)) (node (lf 11879702699) (lf 15435874344) (lf 11879702699) (lf 11879702699)) (node (lf 990909030104334484) (lf 8412679184486756958292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 131407411994799) (lf 1130534363923857512) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220755) (lf 15301640203) (lf 130855172161606) (lf 1220755)) (node (lf 12886466734) (lf 1080989262411497526) (lf 12886466734) (lf 12886466734)) (node (lf 6510321755) (lf 8855464099248444571744) (lf 6510321755) (lf 6510321755)) (node (lf 1693419988264583256) (lf 828750301761896460) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537319477275) (lf 8855337961075482624028) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377182341) (lf 109964048269376) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1130485979774369812) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 91269531746326) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 105557411708968) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 117661166649416) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129453998121) (lf 1130507971483648042) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359063) (lf 107762877497376) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 999900283486847014) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1035937872303685672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990904631520952460) (lf 128656283091016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61030076801067) (lf 1130531061630828592) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433745) (lf 116557292929082) (lf 1044939579503476798) (lf 1433745)) (node (lf 105564995960976) (lf 1008911876090232886) (lf 105564995960976) (lf 105564995960976)) (node (lf 9076798002144061571270) (lf 9150611997831264501844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445818464107210014896) (lf 6494001586253917896712) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429708439) (lf 1053928081825529884) (lf 14429708439) (lf 14429708439)) (node (lf 1153027620231119024) (lf 1035937872303685690) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690001951) (lf 8855491124144743727206) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056429) (lf 7305793435686459179020) (lf 2056429) (lf 2056429))) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 127007083520195) (lf 9150548936441364922432) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 16845553686) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522857) (lf 108861718052886) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 8560262118987189125158) (lf 10000343173)) (node (lf 129204361715875) (lf 1008922871206674472) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 9150548943038434689100) (lf 16040714439) (lf 16040714439)) (node (lf 7315742821) (lf 16845881406) (lf 7315742821) (lf 7315742821))) (node (node (lf 9731940489) (lf 1008916276754251848) (lf 1044957171689521246) (lf 9731940489)) (node (lf 34638307581975) (lf 954875276826345526) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 8855446079352376918102) (lf 66526963769417) (lf 66526963769417)) (node (lf 111830139851395718072385586) (lf 7305766411889671651336) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563844233) (lf 10469425180) (lf 14563844233) (lf 14563844233)) (node (lf 14161633475) (lf 1080981565829988410) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323098144) (lf 1130491476527284232) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3219847) (lf 7969714097152671875092) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 126456722931776) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941351) (lf 1130534358689366042) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440955) (lf 882806692369694746) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3383707) (lf 130853293113386) (lf 1368199)) (node (lf 1351139265865973772) (lf 1035951066443415592) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 48933972254741) (lf 125358016593996) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856929895) (lf 16845979722) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 1035945568885194763) (lf 8191327250706466537534) (lf 12013723795)) (node (lf 499771) (lf 1080981565829988406) (lf 499771) (lf 499771)) (node (lf 16711950553) (lf 15033172058) (lf 16711950553) (lf 16711950553)) (node (lf 8121147495) (lf 5682272791614206427148) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590831888008332066826) (lf 8412580074508629049372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 15704342586) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3178765) (lf 6125012669280108625942) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 109955995058216) (lf 15100813469) (lf 15100813469)) (node (lf 1044953874296258756) (lf 8265096218100487585864) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129454243881) (lf 1130507971215212582) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227975) (lf 8560036935707285307424) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5167620109) (lf 117656804573224) (lf 8560181059691454447664) (lf 5167620109)) (node (lf 11745452199) (lf 16107044904) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 117661971955796) (lf 52232775720983) (lf 52232775720983)) (node (lf 1080995317913600174) (lf 76974940848136) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14295408787) (lf 15435874315) (lf 122059347443786) (lf 14295408787)) (node (lf 12819218590) (lf 1080992560946430006) (lf 12819218590) (lf 12819218590)) (node (lf 6510321749) (lf 126458870415456) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315186392) (lf 7969714092754625363980) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 18143888187405) (lf 7896125283639350624284) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670170696942895236) (lf 8265060184905422045248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930430971973) (lf 1130496974890811412) (lf 59930430971973) (lf 59930430971973)) (node (lf 3277079) (lf 828759098526138390) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 6040272936) (lf 12013854883) (lf 12013854883)) (node (lf 1053955576194228418) (lf 1117002666804461640) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 128108608659657) (lf 16845717546) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391835) (lf 118757993938976) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 828759099599880230) (lf 286725)) (node (lf 1876101) (lf 954868679756480552) (lf 1876101) (lf 1876101)) (node (lf 42336231399437) (lf 8486529204579442917448) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 855780694075883568) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 85771571798148) (lf 136348502523944) (lf 127555160834096) (lf 85771571798148)) (node (lf 16040583343) (lf 116553870164022) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 1117009263874228308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1657386792662171752) (lf 8559955857719852957704) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1745045) (lf 16644104312) (lf 127558247841886) (lf 1745045)) (node (lf 1441187619047702576) (lf 918839882200645690) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241755165) (lf 131956428636256) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 8560036924712169029644) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 8855355975473992138780) (lf 86322065875085) (lf 86322065875085)) (node (lf 56629748359235) (lf 112163071557696) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604257418583777348) (lf 16845537300) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3244315) (lf 891813891356016662) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3457387) (lf 8560145025396877279270) (lf 1335443)) (node (lf 126455515504774) (lf 954875276826345512) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 109412288167125515646877738) (lf 1507451) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433759) (lf 900825483422728199) (lf 972886383511928902) (lf 1433759)) (node (lf 131954281685136) (lf 12885426230) (lf 131954281685136) (lf 131954281685136)) (node (lf 9076798001593970114710) (lf 9150639019429028773972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958563) (lf 93467615510536) (lf 958563) (lf 958563))) (node (node (lf 14563860629) (lf 864776894657511452) (lf 14563860629) (lf 14563860629)) (node (lf 4765294659) (lf 1008918473160097850) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 9150666053121420951658) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 140754267504860) (lf 8560262104693537964044) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 4228112407) (lf 8855401011470265925660) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 1053947873035239488) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643271) (lf 1130494776270176282) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457325) (lf 130851950936086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 999900283755282474) (lf 13221601413)) (node (lf 128654538793122) (lf 1117009263874179112) (lf 128654538793122) (lf 128654538793122)) (node (lf 6107603027) (lf 1080976068271882316) (lf 6107603027) (lf 6107603027)) (node (lf 925805) (lf 1130514570298343492) (lf 925805) (lf 925805))) (node (node (lf 11879587985) (lf 1035940073541779532) (lf 8781532989073698357310) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 13690830902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 9150611998930776129622) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056419) (lf 108860778528776) (lf 2056419) (lf 2056419))) (node (node (lf 14564139145) (lf 85767947239452) (lf 14564139145) (lf 14564139145)) (node (lf 46734143692867) (lf 1026943867054456890) (lf 46734143692867) (lf 46734143692867)) (node (lf 141302345490593) (lf 138001058430984) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 8560081965106489327636) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808796176) (lf 125354795368476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 136352327729216) (lf 57729259970569) (lf 57729259970569)) (node (lf 8781695141208057757862) (lf 1130512368859136032) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 85770967105564) (lf 1044936280431722544) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1053967664244621352) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 9150639015030982262860) (lf 119311307530437) (lf 119311307530437)) (node (lf 13503521126143398363182) (lf 16846094424) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 136348502523994) (lf 122058944790596) (lf 1220629)) (node (lf 1564735) (lf 737334) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 1080992560946430042) (lf 52232909905995) (lf 52232909905995)) (node (lf 16712130791) (lf 828747003226963980) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871888846994) (lf 7527172387765978988572) (lf 86871888846994) (lf 86871888846994)) (node (lf 112713432342661) (lf 7896107289032050409536) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 1130500272888872972) (lf 15369789635) (lf 15369789635)) (node (lf 3244303) (lf 6125039690877872898070) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 123151745204264) (lf 15100813457) (lf 15100813457)) (node (lf 1044953874296242312) (lf 116561655005256) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129454227529) (lf 1130522264866586662) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457357) (lf 855785095008075808) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 8560081975002093977638) (lf 548875)) (node (lf 30239724216359) (lf 1035933474257109032) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939107644646129676) (lf 125357748158536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110461640) (lf 1130514568956166192) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112160656171140) (lf 112155286749195) (lf 8781695110963702595632) (lf 112160656171140)) (node (lf 4362477609) (lf 126450682773558) (lf 4362477609) (lf 4362477609)) (node (lf 135804250415303) (lf 8634085149367948017748) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107185) (lf 828744803935240200) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 900805692213231644) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 1035933474257109050) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 126459138850916) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 855785093665898508) (lf 2056427) (lf 2056427))) (node (node (lf 990879889489084564) (lf 954848888949997596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98530627489893313900199942) (lf 8634031095177303195712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 1130494776001740822) (lf 15638241477) (lf 15638241477)) (node (lf 3244321) (lf 999900282413105174) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3441009) (lf 108862791794726) (lf 1089541)) (node (lf 57727649128457) (lf 1035940071326973992) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 9150539935839179931724) (lf 6375989319) (lf 6375989319)) (node (lf 9224444023324234498250) (lf 127555697860712) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187857) (lf 954868683179196480) (lf 1044946176573243466) (lf 1187857)) (node (lf 1466515) (lf 109957203165238) (lf 1466515) (lf 1466515)) (node (lf 66526426882133) (lf 136353669906516) (lf 66526426882133) (lf 66526426882133)) (node (lf 974931) (lf 855785093397463048) (lf 974931) (lf 974931))) (node (node (lf 12416376969) (lf 963856087936057372) (lf 12416376969) (lf 12416376969)) (node (lf 13356277955) (lf 116554273030202) (lf 13356277955) (lf 13356277955)) (node (lf 122609909481630) (lf 137999045009434) (lf 122609909481630) (lf 122609909481630)) (node (lf 17248952545) (lf 7305604288900155785236) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805829783) (lf 1026906483659063324) (lf 10805829783) (lf 10805829783)) (node (lf 8486466154191170060422) (lf 8634085138372831739968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 1130507970409906202) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326257) (lf 7305631313796454940698) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3375485) (lf 104465013653546) (lf 1105927)) (node (lf 4093992973) (lf 1053959967663112232) (lf 4093992973) (lf 4093992973)) (node (lf 14295916739) (lf 8634085144969901506636) (lf 14295916739) (lf 14295916739)) (node (lf 16175177963) (lf 1130522266879852612) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812111379) (lf 1035944471588290644) (lf 8560181067388035842110) (lf 1812111379)) (node (lf 16711688377) (lf 1035944469373550646) (lf 16711688377) (lf 16711688377)) (node (lf 16711885015) (lf 8855491115348650704982) (lf 16711885015) (lf 16711885015)) (node (lf 1859763) (lf 127552476479496) (lf 1859763) (lf 1859763))) (node (node (lf 972878684649324680) (lf 1080949679992553500) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 46734143692805) (lf 1053967664244621370) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976714764448) (lf 16845438984) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3514795) (lf 8560145015501272629268) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910173) (lf 8855491083462813499420) (lf 106113677910173) (lf 106113677910173)) (node (lf 110514274869385) (lf 8265060189303468556360) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1130525562998865952) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 118757591285786) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106507) (lf 963856091224653852) (lf 8191210149419573297200) (lf 106507)) (node (lf 4228243495) (lf 1053968763756265512) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573217476) (lf 136353133035596) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192058063) (lf 1130534362850115672) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678052057092) (lf 15033491552) (lf 118760544075846) (lf 1243039678052057092)) (node (lf 11732417495893667069982) (lf 1117015860944044086) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584825608357357961242) (lf 16643981402) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 84671790792716) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 8265042150715703230492) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 8486403099391829803072) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 16845471756) (lf 15504007331) (lf 15504007331)) (node (lf 3178773) (lf 8191075027137100775446) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 131948911968296) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8634040106774604464200) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731139051561) (lf 1130534359494672422) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424597) (lf 999900283084193824) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 909828290939273254) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 918844280247222312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 126457259802696) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1130522265537675312) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 136348502523958) (lf 12752191550) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 900825483422728246) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653068487) (lf 8486529211176512684116) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057856689) (lf 84671522357256) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777044239291965446) (lf 85767947091996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 141300197695649) (lf 12885426234) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826911) (lf 9150666049822886068324) (lf 1826911) (lf 1826911)) (node (lf 761917) (lf 1071957875780075532) (lf 761917) (lf 761917))) (node (node (lf 1302559) (lf 8634031075386093895708) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 8265105220901695832128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 1130507970141470742) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260711) (lf 7969849206241004863510) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 122056931524646) (lf 1409392645)) (node (lf 1400875) (lf 13690830888) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8412679180088710447180) (lf 14966972619) (lf 14966972619)) (node (lf 9224444022773874507946) (lf 891817187676307518) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 2214731785) (lf 12886007872) (lf 15973417070) (lf 2214731785)) (node (lf 12349489300) (lf 1080973869248479286) (lf 12349489300) (lf 12349489300)) (node (lf 53332287332425) (lf 14362034262) (lf 53332287332425) (lf 53332287332425)) (node (lf 811091) (lf 1044936277747367944) (lf 811091) (lf 811091))) (node (node (lf 12416458901) (lf 1035913683047727132) (lf 12416458901) (lf 12416458901)) (node (lf 13624729795) (lf 14227767354) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457348696) (lf 1130484879457419272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 7010483405318030360596) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 8412724189696705167388) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 8486529200181396406336) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 16845586458) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522871) (lf 828755800259641370) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3473789) (lf 8781541985277836836906) (lf 581639)) (node (lf 1351139265865973802) (lf 123151745499176) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 963886882651390098) (lf 8634103159368411021388) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16175177933) (lf 16845946950) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013707411) (lf 117656804606038) (lf 122058542137406) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 117653784674358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 136353804124246) (lf 16711885013) (lf 16711885013)) (node (lf 958565) (lf 7305577262904345001996) (lf 958565) (lf 958565))) (node (node (lf 50031738724379) (lf 7822284264148849655836) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342723) (lf 1080990361923141690) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214430691488) (lf 1130534357481406472) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3227913) (lf 127553281785876) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454623) (lf 136349911810076) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502109321) (lf 112163608428616) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273498665) (lf 1130500274633703462) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178821) (lf 7305658338692754096160) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 10470088732) (lf 8560172052492199690288) (lf 1155085)) (node (lf 11879702695) (lf 1080992560946429992) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573102740) (lf 8634040113371674230868) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1080995317913796814) (lf 6124949611188743929864) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408787) (lf 1053968765702455398) (lf 8191327255104513048646) (lf 14295408787)) (node (lf 12886466718) (lf 15301640246) (lf 12886466718) (lf 12886466718)) (node (lf 6241869909) (lf 9150612004428334268512) (lf 6241869909) (lf 6241869909)) (node (lf 1693419988130267224) (lf 7010483400919983849484) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 51129505521691) (lf 9150485866255372320796) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412670172896167502018) (lf 7822338327135587500096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930430972003) (lf 1130488178797658132) (lf 59930430972003) (lf 59930430972003)) (node (lf 3162391) (lf 8560036930209727168534) (lf 3162391) (lf 3162391))) (node (node (lf 1466531) (lf 112155286781992) (lf 1466531) (lf 1466531)) (node (lf 129206375243971) (lf 1008916274136957000) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500509225) (lf 1130511270018580522) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408215) (lf 8560172043696106668064) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1044936279760633894) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1053952271081603112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 9150666034429723279432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 117656804573242) (lf 1071961177267748926) (lf 1695889)) (node (lf 131954281685166) (lf 1026926274868150326) (lf 131954281685166) (lf 131954281685166)) (node (lf 8191327264458147414166) (lf 125358553464916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587504) (lf 828753600028393480) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963857191810515078) (lf 1080949679992406044) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1153027620231119008) (lf 1117002666804314170) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12913148743045081579550) (lf 128658296356966) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 2056413) (lf 107761535320076) (lf 2056413) (lf 2056413))) (node (node (lf 6375612447) (lf 963856088204754972) (lf 6375612447) (lf 6375612447)) (node (lf 118211393167559) (lf 117660629778496) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 1130522263792844822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195179) (lf 111060741341206) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122437) (lf 3408249) (lf 8560289140584953397286) (lf 1122437)) (node (lf 11678343330) (lf 1026937269984591912) (lf 11678343330) (lf 11678343330)) (node (lf 16040845519) (lf 117661435084876) (lf 16040845519) (lf 16040845519)) (node (lf 7315742797) (lf 1130525565012131902) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715085) (lf 1117002667811340360) (lf 1071984267011932264) (lf 10805715085)) (node (lf 65425170161703) (lf 112156226453558) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622509781) (lf 9150593984532266614870) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056439) (lf 104462731952136) (lf 2056439) (lf 2056439))) (node (node (lf 14564139157) (lf 864776894657544220) (lf 14564139157) (lf 14564139157)) (node (lf 15235375299) (lf 14362001466) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 1130494775062216712) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 8855491103254022799424) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 1130494776672829472) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506491) (lf 12349292570) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 8560262121186212380714) (lf 1630343)) (node (lf 1433647) (lf 1053965465221333032) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 8634112166567665778764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856929871) (lf 1130522267282505802) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161207443) (lf 1080981567373705302) (lf 8781695118660283990078) (lf 14161207443)) (node (lf 4094124061) (lf 1117010363385823286) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1053967664244621402) (lf 16711885001) (lf 16711885001)) (node (lf 8121147479) (lf 828744804203675660) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957989897477251082) (lf 8486367050803601473564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840311491) (lf 16107044922) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149))) (node (node (lf 106113677893777) (lf 112155286749224) (lf 106113677893777) (lf 106113677893777)) (node (lf 972888033719779464) (lf 8412670170690432434248) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755017) (lf 1130511269750145062) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260743) (lf 8781397864592202580000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 81000833945388945089052676) (lf 123154362794024) (lf 8781541988576371720240) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 16643981352) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1008922871206723668) (lf 48934106488855) (lf 48934106488855)) (node (lf 1080995317645164718) (lf 8559919828922833928200) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1286293) (lf 15704580202) (lf 130855440597066) (lf 1286293)) (node (lf 1581121) (lf 15704342582) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 8855491120846208843872) (lf 6510321741) (lf 6510321741)) (node (lf 1153058410315186360) (lf 6494001588452941152268) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477269) (lf 8265060165114212745244) (lf 33537319477269) (lf 33537319477269)) (node (lf 8412670172895966150788) (lf 8412634137495366893632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280644) (lf 1130500273425743892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 96767089967126) (lf 3293463) (lf 3293463))) (node (node (lf 15235080355) (lf 128649974464552) (lf 15235080355) (lf 15235080355)) (node (lf 128656686547147) (lf 13422510152) (lf 128656686547147) (lf 128656686547147)) (node (lf 136905372803303) (lf 1130525563669954602) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440987) (lf 127554087092256) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 7305703377987562766374) (lf 548869)) (node (lf 15302148228) (lf 963875879145439272) (lf 15302148228) (lf 15302148228)) (node (lf 59928551661581) (lf 8634103157169387765832) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 1130507971886301232) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918820095555379332) (lf 1105960) (lf 130853695766576) (lf 918820095555379332)) (node (lf 8781505959783715651750) (lf 6040272950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 14227816532) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510992432) (lf 5682272789415183171592) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10537312389) (lf 16643981323) (lf 130856782774366) (lf 10537312389)) (node (lf 1441187619047702560) (lf 954868679756480570) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305045) (lf 136354475212896) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 7453250294686092181516) (lf 1007723) (lf 1007723))) (node (node (lf 88521223348365) (lf 9150503880653881835548) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 7896161332227578953792) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241507) (lf 1130534358286712852) (lf 15638241507) (lf 15638241507)) (node (lf 3277083) (lf 909828289865531414) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3244399) (lf 8781505954281794551846) (lf 1597587)) (node (lf 26940786663433) (lf 963882476215304232) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 8412670172889455689804) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962059) (lf 2056376) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 900825483422728203) (lf 1044943977549987910) (lf 1695903)) (node (lf 1466419) (lf 918844280247222326) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 128657088397396) (lf 1777753) (lf 1777753)) (node (lf 958547) (lf 8781415865796572561416) (lf 958547) (lf 958547))) (node (node (lf 10805764233) (lf 900805692213346332) (lf 10805764233) (lf 10805764233)) (node (lf 5033746499) (lf 1053954470104891450) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340830) (lf 131957099724906) (lf 123160269340830) (lf 123160269340830)) (node (lf 17249018097) (lf 82473304375316) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375596055) (lf 9150548916650155622428) (lf 6375596055) (lf 6375596055)) (node (lf 127008023109831) (lf 12885639232) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643239) (lf 1130496975293464602) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522861) (lf 6125039693076896153626) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1220741) (lf 3539321) (lf 1044936280029069354) (lf 1220741)) (node (lf 4094042155) (lf 14227767336) (lf 4094042155) (lf 4094042155)) (node (lf 5704933395) (lf 1117004865827717196) (lf 5704933395) (lf 5704933395)) (node (lf 7315693645) (lf 13154295876) (lf 7315693645) (lf 7315693645))) (node (node (lf 792721505079361672) (lf 1117004866834595916) (lf 108864402407486) (lf 792721505079361672)) (node (lf 1581241) (lf 116554273030198) (lf 1581241) (lf 1581241)) (node (lf 15101272279) (lf 125358687682646) (lf 15101272279) (lf 15101272279)) (node (lf 2056403) (lf 111059801817096) (lf 2056403) (lf 2056403))) (node (node (lf 828750302433935496) (lf 1008892084880883740) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 46734412161093) (lf 1053965465221333050) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 1130507969201946632) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 8781442893991406600212) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884652048) (lf 8634112140179386712092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745161) (lf 7822338331533634011208) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076843046387410583718) (lf 1130514567882424352) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375425) (lf 8560145018799807512602) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083120300038) (lf 85770967138332) (lf 1071957878195994672) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 1080989262411497512) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 128656551526476) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090855) (lf 16846143582) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190509587) (lf 1106010) (lf 127556503011396) (lf 46731190509587)) (node (lf 35738356244535) (lf 1026943867054456886) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909905947) (lf 1117021358502264922) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712130775) (lf 7010456379322219577356) (lf 16712130775) (lf 16712130775))) (node (node (lf 10604478619) (lf 7822320292945868685340) (lf 10604478619) (lf 10604478619)) (node (lf 125908377215173) (lf 900825484630753344) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 138001058463756) (lf 15369789603) (lf 15369789603)) (node (lf 3260687) (lf 828750302432985110) (lf 3260687) (lf 3260687))) (node (node (lf 15101075617) (lf 125351036895272) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 963880277460566088) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 1130525563401519142) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490125) (lf 891813892027105312) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 8781442903887011250214) (lf 286739)) (node (lf 56628540153895) (lf 1053947873035026472) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124504285601103884) (lf 8634112164368642523208) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1117020816129425608) (lf 11812118576) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 253969) (lf 116557292929078) (lf 882809992917844030) (lf 253969)) (node (lf 7583703081) (lf 128649974464566) (lf 7583703081) (lf 7583703081)) (node (lf 119311441649815) (lf 8855446078252865290324) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363561) (lf 82472499068936) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256632915856606773254) (lf 918820090991149084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197744801) (lf 1053947873035026490) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832803997) (lf 8855491123045232099428) (lf 14832803997) (lf 14832803997)) (node (lf 1007725) (lf 909828289194442764) (lf 1007725) (lf 1007725))) (node (node (lf 990879889489084556) (lf 8265096193911231774748) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217785703672605851654) (lf 8855392024062220468288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 1130496975025029142) (lf 15906676933) (lf 15906676933)) (node (lf 3277089) (lf 1044936278686892054) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3457393) (lf 8191246172719034187814) (lf 872488965)) (node (lf 1333122667527872550) (lf 1053954470104891432) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 7449731143) (lf 116561923440716) (lf 7449731143) (lf 7449731143)) (node (lf 9224444023324234498218) (lf 130854232694894) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1140957193) (lf 963875882433953856) (lf 14497022040) (lf 1140957193)) (node (lf 1515699) (lf 1008916274136809526) (lf 1515699) (lf 1515699)) (node (lf 53332287348809) (lf 1026938369496268886) (lf 53332287348809) (lf 53332287348809)) (node (lf 974899) (lf 12349145096) (lf 974899) (lf 974899))) (node (node (lf 14563860617) (lf 85767947206684) (lf 14563860617) (lf 14563860617)) (node (lf 13624713411) (lf 1008922871206674490) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 138001460928574) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 84672327663636) (lf 17248952513) (lf 17248952513))) (node (node (lf 12819112095) (lf 1053928081825939484) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489772093574) (lf 8855446067257749012544) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288199) (lf 1130511268944838682) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359031) (lf 87971265249306) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73735) (lf 3391869) (lf 8191210146121038413866) (lf 73735)) (node (lf 4094042125) (lf 1080981565829988392) (lf 4094042125) (lf 4094042125)) (node (lf 14295916691) (lf 8855446073854818779212) (lf 14295916691) (lf 14295916691)) (node (lf 15906726117) (lf 1130525565414785092) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 1080980467862077524) (lf 8781541996272953114686) (lf 1812127763)) (node (lf 34638576050203) (lf 1080980466318344246) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493385) (lf 128657222615126) (lf 123709622493385) (lf 123709622493385)) (node (lf 1728691) (lf 130851011411976) (lf 1728691) (lf 1728691))) (node (node (lf 972878685320429704) (lf 1116978477548388380) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 55531042086981) (lf 1080989262411497530) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191840) (lf 1130522262853320712) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954589) (lf 128653330300956) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668906183) (lf 8633995070778330677320) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129454243941) (lf 1130531060557086752) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506497) (lf 127553684439066) (lf 3506497) (lf 3506497)))) (node (node (node (lf 221195) (lf 1008892087498440732) (lf 8560145030894435418160) (lf 221195)) (node (lf 7449468967) (lf 1080990361923141672) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217428) (lf 963886874530332756) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192058031) (lf 1130531064717836382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1243039678521843716) (lf 15033171979) (lf 122059079008326) (lf 1243039678521843716)) (node (lf 11732412989545260630046) (lf 15033172022) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584816600607743361050) (lf 8486529217773582450784) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164312) (lf 7969687071156861091852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888236565) (lf 8412616103305648078876) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 8855337980866691924032) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 1130525561656688652) (lf 15772442819) (lf 15772442819)) (node (lf 3195157) (lf 6494001593950499291158) (lf 3195157) (lf 3195157))) (node (node (lf 2886000675) (lf 136347495350312) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 8855401035659521736776) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642313) (lf 1130500274902138922) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473749) (lf 104464342564896) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 12349390886) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 954873077803057192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 8855491107652069310536) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030211084331) (lf 1130525564072607792) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187975) (lf 1105974) (lf 972881985465417790) (lf 1187975)) (node (lf 132504104607919) (lf 954868679756480566) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 8634103163766457532500) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419314353) (lf 828750301493461000) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517546408279781031942) (lf 1008892084880736284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197630113) (lf 918844280247222330) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690034775) (lf 131956697071716) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020074998952721350716) (lf 104463000387596) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2214846491) (lf 8855392004271011168284) (lf 2214846491) (lf 2214846491)) (node (lf 113812943986883) (lf 8412679173491640680512) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616103) (lf 1130512368188047382) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309863) (lf 8191210135125922136086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 127554489745446) (lf 4630683653)) (node (lf 7181131819) (lf 963886874261880872) (lf 7181131819) (lf 7181131819)) (node (lf 16040714443) (lf 8634040108973627719756) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 1130512370872401982) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 12885426187) (lf 1044953873154637912) (lf 3288473609)) (node (lf 34638307680295) (lf 1117002666804314166) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 8412724221582542372950) (lf 66526963769429) (lf 66526963769429)) (node (lf 811059) (lf 1071957875511640072) (lf 811059) (lf 811059))) (node (node (lf 14563942549) (lf 1053928081825644572) (lf 14563942549) (lf 14563942549)) (node (lf 14161600707) (lf 117653784674362) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 1130485978969063432) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 57729259987013) (lf 8855464081656258527296) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 1130525562596212762) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359035) (lf 7010555466210603302938) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3506557) (lf 118758665027626) (lf 1122439)) (node (lf 1351139265060618252) (lf 737320) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1744981) (lf 8855464088253328293964) (lf 1744981) (lf 1744981)) (node (lf 15906676941) (lf 1130525565549002822) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 1008923973335646294) (lf 127556100358206) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 1008923970718318646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930377) (lf 1026943867054456922) (lf 136904298930377) (lf 136904298930377)) (node (lf 958549) (lf 81373255860236) (lf 958549) (lf 958549))) (node (node (lf 50031738740763) (lf 864776896402423836) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853827) (lf 15435874362) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (node (lf 3260681) (lf 130851816718356) (lf 3260681) (lf 3260681))) (node (node (lf 10805813393) (lf 3892756520) (lf 10805813393) (lf 10805813393)) (node (lf 128106595131529) (lf 7896161336625625464904) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 138001058676774) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 91270202834976) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1140957189) (lf 112159246352424) (lf 8781532981377116962864) (lf 1140957189)) (node (lf 12819243183) (lf 15704342568) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 8855401042256591503444) (lf 1761367) (lf 1761367)) (node (lf 1080995317913796782) (lf 6493884492663606050824) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10537312403) (lf 1117019160485757030) (lf 8560289158177139441734) (lf 10537312403)) (node (lf 105565935485086) (lf 1080990361923141686) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241869901) (lf 125359358771296) (lf 6241869901) (lf 6241869901)) (node (lf 136905775456473) (lf 7305631306099873546252) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944730714125) (lf 109961632350236) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 7896125303430559924288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139264581) (lf 1130491477332590612) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211543) (lf 7453250300183650320406) (lf 3211543) (lf 3211543))) (node (node (lf 1859747) (lf 116553870164008) (lf 1859747) (lf 1859747)) (node (lf 129206509461699) (lf 1026930672914874440) (lf 129206509461699) (lf 129206509461699)) (node (lf 132506789404901) (lf 1130512369530224682) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424599) (lf 108862389141536) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 7231979452087373643814) (lf 1204359)) (node (lf 95668720124038) (lf 1080973869248479272) (lf 95668720124038) (lf 95668720124038)) (node (lf 1062970472097464460) (lf 131954818023496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 58830516477995) (lf 138001461477438) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302663) (lf 128651921014842) (lf 13154844740) (lf 1302663)) (node (lf 131953275027600) (lf 1035933474257109046) (lf 131953275027600) (lf 131953275027600)) (node (lf 9076798002144061571222) (lf 8855473099850629562452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731837104) (lf 91268592222216) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805764245) (lf 1116978477548240924) (lf 10805764245) (lf 10805764245)) (node (lf 1153027620231053472) (lf 13422362682) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025162959) (lf 9150666050922397696102) (lf 123710025162959) (lf 123710025162959)) (node (lf 2105581) (lf 108861046964236) (lf 2105581) (lf 2105581))) (node (node (lf 2080595991) (lf 8265105201110486532124) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 1008911876090445888) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 1130525562327777302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260715) (lf 118757322850326) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 8781650069469870669862) (lf 13221568645)) (node (lf 128654538793122) (lf 1035944469373550632) (lf 128654538793122) (lf 128654538793122)) (node (lf 1071978770998051014) (lf 1008918473160212556) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 893035) (lf 1044939575007182910) (lf 893035) (lf 893035))) (node (node (lf 11879456909) (lf 13422878792) (lf 7305793463174249873470) (lf 11879456909)) (node (lf 65424633159703) (lf 1008918473160097846) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764553) (lf 123159664394326) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023651) (lf 7969849198544423469064) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 900805692213379100) (lf 12416458889) (lf 12416458889)) (node (lf 8338874188302428700867) (lf 123151745499194) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 1130496974085505032) (lf 123710025212065) (lf 123710025212065)) (node (lf 3252619) (lf 8560036929110215540756) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104918) (lf 123155772080156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 128655746220096) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 1130496975696117792) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522875) (lf 999900282681540634) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 105562176487435) (lf 855785096081817648) (lf 1122313)) (node (lf 3288719403) (lf 1080987063388209192) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 8855473095452583051340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856929839) (lf 1130525565817438282) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013756563) (lf 1117010364392734806) (lf 108864805060676) (lf 12013756563)) (node (lf 532541) (lf 14362001462) (lf 532541) (lf 532541)) (node (lf 9150593986187843240136) (lf 15301640282) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8121147447) (lf 82472767504396) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 8633941003393546321948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 16643981370) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024035) (lf 1130494775330652172) (lf 6913024035) (lf 6913024035)) (node (lf 3244301) (lf 7010456384819777716246) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938193) (lf 116553870131240) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044945627757707400) (lf 8634031099575349706824) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500754985) (lf 1130512369261789222) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 828755800662294560) (lf 3293511) (lf 3293511)))) (node (node (node (lf 86321394720901) (lf 125353386082344) (lf 111062486171696) (lf 86321394720901)) (node (lf 16040452267) (lf 105557411708982) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1035944469373599828) (lf 52232641372183) (lf 52232641372183)) (node (lf 1076488969238724782) (lf 6124985639985762959368) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295474325) (lf 1117024658043895920) (lf 122060286967896) (lf 14295474325)) (node (lf 35738356260897) (lf 16107044918) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510321693) (lf 9150639026026098540640) (lf 6510321693) (lf 6510321693)) (node (lf 1153058410315055288) (lf 828753600296828940) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51129505521677) (lf 8412634117704157593628) (lf 51129505521677) (lf 51129505521677)) (node (lf 8412670172896167501956) (lf 8486421113790339317824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604257418583777378) (lf 1130507970007253012) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3326231) (lf 7969786155846221561878) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 131948912001064) (lf 12013887651) (lf 12013887651)) (node (lf 128656552321218) (lf 8634085142770878251080) (lf 128656552321218) (lf 128656552321218)) (node (lf 132506789404873) (lf 1130531061228175402) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473755) (lf 828755801064947750) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p35374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9146f952a385fa4a8c8ac52a78e1a4a8c58752a580a61c348ef82152466369a951c70d24aa0b9c5df52a18e321c6c34f529fa4be38e294ece390856390a94cc70d25314a6e0da82faa533090c1208025014a05aa94bc0d302d54a562e89138a527485419051dd836647726bfc02f006235a46bf818581a606140b45215817a48523b7c76f10961d4a948cda70c3a36ca293c5271a714a3e8f38e26a51b1c6438d870d087a1a8c33d528b887a14a2937c42d085249ba944c0bb247d475e06991ec9ab702648eb4d57a5124a2c6ab816f1ab54a2e0bd81711ae94a266bb8da302ee3572943c2b31a694a166e381991b31495e92b8d89032e362a941c10f019e032c6ba5281885e10ac92f8e5aa4ff1c346fc91891bed4846386921114ed49f613e927b8e1a090293cc1ef0b36087293bc10f1b1d49d63c6927390721d52929c053044e494a934c0b924d236f2938d1d11bc549be6f091891bbd49b60ed8528a4d7014404a9219022d49a605b813f1a79499e23b847f0a5a379a932c85b0f6d498e1978422a4c3029c17d525f8e1a49768c48e54a4b702e405b8d3aa4b31c345df52578332067c6d152558e1a2bf2929c03100c149460d782faa49f37842cd8e528ebb212c3ae524d8e1a36946d9859b231236c289fc6bb0e2e44fc419524b9caa48a473348238afe1aec411880ea493010c0425247a47a48fa922c1e10641490e0299230a45310e49145241808a022291fc039010948f638e81270242063291dc71d007200ec0c8476b885610bc72947478fc202543a3876a8e7f1cfc39bc7650129001e04a87610eca1cdc39f87510fb6001c0325239812a0e3c3b2923790721f6a91ac4350a5948ce0f68244a46307bc10b522f864e11fc1ca522d804a0912915d2091b8148a624b852ca44f1c34215842f1c1a46247055225a312395a911cdb1231236ca910c0610006043a90fc05b239d487690c80948e871d0c04a521b90721de290cc77910721d923a1c7430ecd001e003838ea42f01bc0388da6a42b061c8eb521390921dd28f7c05123dd4766030809523b21d42908c2371401483e17e81c4a41b0c2c17947438e861dec087520b833e043a904c18302cd1e464248790a40f212c3c1520583e60912901c8490fad48064258762a3ff06bc13b830d05ed47f63c481c68e77033c028873aa3f702e48fcc1c5012a47de8ec8788a3eb0bec13b8320a3e7026414d51f18e6e1d4403051ef819e025439dc7610ec61d9439b873b0e7e1e243c18779038e056c28b8110a3db06d40b551eb8ef620a43ca51e9821e01843ba88490ea1479e16382f2a3cb0714074878b23c7212c3b751e185e60b1c718482390b620ca3b4c85110451d163cb80950e8a1da28efc1ef0429477606c816aa3b71ea48ecc8490ec1475e0208084a3ab1c3421684291cb2462473151d38132026c17d51d180b60a048e7c1f1043d47360f88220905f1a1c3a5c74b105d0bd621c852c85e70bd405282f2a3971c34142867f014e0bda8cbc4bb0bde465a3dac3610e9f143423641fd8e9e1ed20fdc1fb03fa1b428e4c6010df51d363a68844a38f1f1c18351c58db6177437751a7a34e1eda8d2c7272349470e38a8306a38345d401551bf8a6e1b5c22188090fda117a8dec44b236546ee3e387af90b61eba8dcc2cb056946de07f818ca36b112c26091b38a1e03fc23746f38da61bca8d8c6e7099a46be39591ad85921bfa3f6c8410fd946ae02382068f7b200440687bca3531fa43fcc85b0ff1469e42d883aa34b17f437d51a3818a0a6a8d0c6090df51fce42d87f2a33f0a6414b80aa8d171a2c392519d8d8a450a8cdc27d04791d2638b88530e92204c2bf51998a1a195c1b68418a32f1bbc8cac535232720fc4208808a3231644391846ca31f1b5c255844308b9463600c802706ed462e0f9827d047d128e19a84a2a31310cc19a8400a30b461476451878e521c0a8c2cecd07763b128c1c79110921ea28c0c09d0a5145fe3ee917d90521dea2d2c3ab0b4a16bc368517b814600aa8bcc6d50b0a45de38b88131082214a8bac1f503ee1b428b9c05d08660ea28b8c435080145be3738522a2db1a64351827922d710f4055516981ae11528b3c509083d45963958702a2c71b94380516186620ccc15886d0a2bf1424211515d812e027c0f5515b89ae1c0a8acc70d16b5455e309860d0dca1bfc38c86d0a2ab015c061806aa2a7015c8a8c3d700d5453e06283110545453613c867c894710cc1fc449d89461b0424e514b8e321c742aa45279a9613a46a845238a4e029c291514988a2114c8a251478e2e0c1442788510f91451610282030055450e2888724a28313ac38b87f9227f216c426513d84fe090289dc1f9047944e636986f10afe44de41e881190a2204289ac25522671c5c3d2883110a944c62848724a25f1c2427b83eb09dd44b63678107056944ae27984eca253035c070818ca24f136c37f512581c20592891c6cb0d82171c2e08283043d32ee8918c8f095a32ea891c4b1096e31da890c6d30bea12ec37a511f8da61b7c379511d85be2e3a88dc44d089e00aa88cc63f14e9445e32282910d11445638582a905ce0b64168511389e61c2428b844909d5444688884b109662da2888cb6509762e5256bd111155612ec56b5111896212cc557510f8522191412a510d841e08ba377c6d30ddd) (ReplayFast.packedGroup 6 0x36946ed80cf24664b246af816d02de356c6bc5307859e0ba2907c1c1021a0fa40df93071b4a376c907816f1af20acc6eb520f87d2369405a8195014a013c386920ea4670fa46d280b5032a0294027870d02e2483e90782cf2465483e067806f262a05626dcc2fd1b720bcc983920ea553029438681ed03de4aa298ac7850f0620e442587790f1604440e384770a5e148a907c2fd1b720bcc05a81c107d20654027871d1b4a376c03780cf05ce375c907816d031a056407f813d0f0a1e0c59a8de51072212c3bc878b022212a40e3520f87d236940e0871d0e3225440b781c31af22d2c09e85549b730bf46f18219816a0fa40ca80a70132029438e871b0e1a086498493151b521edc9718da704ce003c11582a31b721a446dd920f25214c560ca9309016a013c03792dd0ef620a43b387950ff6489a984c0b5044e09840074219816a0654052804f261201bc96e87750ef6212441487510ece1e5410c82272586489e0ca80a7014a1c3497c81ef04ce025410e92270b2619fc70e4219816a065405380a5009e1c34007806104ce09bc002821924f6164c33f8e00a61302d41f48195014a4c24007826724f6369a984c3e9014a089c9618da8a60b01c46fd526fa3e637ea12fc26904be381a931c0a7014a1c34213842b1cae39c42dec5bd0cfd0fa66ac83e8a46748146e943e987d2378a910c02f0062357c0c28d78a3d31c349374dcf84e238026e2c30105293566052809f239d198e1dc838e87d3054c3db91dd07d2198c6ac92e31b1e35fe11b8a929ab347740da86630356054c3db8719063e35646c846638356017c6e28663016a496c6e046639b8a0fa40a987b7035606dc0ca80a7014a013c6bf82271c2e370497c8dcf0cc535fe1f481951afe09b400751d5814a1c348ef8215246636fa007c04f0efa20143cb8215001e00148f4477d809e1d643be92209cdf10c48ea4dc59b8a0fa44f84d7f87d206d40d581b7009e35fc6e18e3d016a01843ab8dcf90524c245724dc582a61edc0da822b260a37149318e409b8b029404c9305054606ac115930d07d2054c3db81b7032a029c02793130cc620a45728dcf258637126e7c1ab036e373c9848e710d2239ba6e7cdcf0d2237426e2c04f03564c340a987b7014a029c0ca81b707d24c4c331882903de01c438e871b0e1a18746e2920f1cbd371613683e903560654027870d08620254572876510721e4c10e859b2612371c8c48dc4a6131e3c3bd8195009e043c08a80c90a2e05a40b681c6a60b06ac98682fd260a4c24989d2e31bf54c4604a82ed0ece20a43e1530fa5c636fa986c0b51b914c2613683e902a61edc0db8195014e0294027866310521f0c176530587d2054c3db81ab036e06d40ca80a7014a013c6e180b525c637cc33188290ef61e3c08781c501924c121f4c1b507d24c1e15d8e3aa3ef02548fb81c8a4c74b8c6f980a70132029438e871b0e1a0a8c96186911c86187471c920f87fa498c20043e982a61edc0d581b523ba1c641f4831f260235668ee81ab1b1606d46ca83012532363c11b8b1487d347749078d59005e06dc6cf9307036a365413681ab1b1602d40ca804f014a4c2404a876310961ce43b088490f121d443ad81530f6e0264030820b07d205a40b681c526170bf414d43e9a3ba06ac6c580a70e1a009c06480d3080200546b98d9907d205ec03e520fa3ba06dc6cf9307036a365413681ab1b1602d40ca804f014a4c2404a876110921e2490792c0a61301c493d8d8ea60f1c34214842d1b3246246cb530582da05a2981c42901294a7e214842d253d4c0670382bb1b21483e0b681ab23ba06546c5920f0ff5198e13381ef00e21c343b38795012a08742c986630cfe475473852ff84ee4a6a97ed21b0f094bee9518b0ea403005404a92010e714be638692051bdd4bde13c867ea5c707cc97152f588023832979c7c50fc14bc6348867aa5df1d8c04a52ed84f21a62975c76f01d14a0e941810f019205a292bc19502ce495a974cdef059e381a973d2bf06114b960b681711acf4b046b352e38e1a4b2a970d27503894b7e939875ea5bb033c08752db89e6112428b84eca5b3145c67b515980b6456296bc1b525ab09dc17b52d3845e4b463cc8842a59f0b7c1468308a59b09d414d52cb84e609128f9c70d23e51ee642887b8a593013c05a8199038a043c90d878c8f3f20a43cf52c78e3a1c64962c5550a454b0e05f829aa58302fc92452bf907e1f2a8f9c1f904f609123dbc7b723e61c6495192a705ca070495552b584ea087a959c6f124ab1c5c41e8851109d1e664188798a3e71edc8f992a3254e0b9438c925525660c7c6d191dd1b160aec8ac8dbca5671edc95192a725664ad295ec6bd0d8e4ae6252812b09354ade00c8039032605a209ac31b026a0c7a95ac7b725464a9c1638daaa3e71c3447e51d78246047c18e474d8e9a1fc28acc275239d34be8c985368ff702948f947b78f6e45623e3c8510ff51ede3db870d177e0b1c36491d71c3d1ede95a870505fa0b641798d2f1c3e495415482d30f6e1eec42d88410f8e20ec3d992b705964ae295dc29306094ae63868d28a56f1b7c37882c104520c1295ac70d14ed471e3db885b238d4ace0d581d902cd20fe420883ea56336b48ee8d94a55f039415a47eb90a21faa956c0fd0569475e15a91d71b554aae163831ca553)) (q (ReplayFast.packedGroup 6 0x1c34033867f0b26065402786c50d7a02d400085cd0b8e0e048c484e303da00140f7824524fe10a48ec44e38e8a10a472d4001816a01bc30d800105de029c38680a500ce19ec3408195009e138c3aa851d012a0c048ed82948eab029c052870d0cfe10a42168663060235a40f681ef048a49fa331ce1b0b56382a30dc227045614760338e1309c71d54734400185de029c052870d00ce19fc2c987c1035a06e410c8001032a013c9588dc3255238f403780b5253e1d14113822b1c0e1d5472042ef8f8206e4177826d1c750bbe3e081b91bb609a41318dd325c63752033c7c10372019c138c2ef04de09c46ed42ef9bda09b472140679cd6359c3e081b904320fa438682ef1bce38f46db80671bfa0b3c271842b085e489472f44e380ce37f40f783e91b6e01bc0ca80a7009e1c3404a87630eca212c41c879d0fb608e430e8e5f2312100472b8323065e166c3318e4e85df359c3e081ad0372065402787190862186c18f82ef0f5601bc04a876510721f6c271851d1b7a376c6f088031ba914760528d310a3a089c97c4d318e3206e40d6831f014a1c340f692a9048a4be46df8df910070c042748ba68a3b10c40ca804f00de02543b3882910061c640dc81ad063e1d142cd851d1a62356c6e384e90e7514762c98431032a029c052809f0e1a38e471b8df309d2091401483b108ee1472698cd5b060234c439d4d5b80de10c45d38d791a6313a470647ab8e321f040dc81ad063e10c41f48195014a1c346d28dad1b4636a46d382270602091445b81ed1af10bbe38c87c1037206b430d831f08620fa40ca807105de36946d68da31b5207bc11383011af1186e2188d6707d20654053804f0e1a186c3db92e3242e369c94880950c3a46242008765249a36c4191832f107236bc3ed86628c370bbc98946179bf213a467144e3814e0294027870d07ce10040148323065e09146fa8dd309ce49fa177c4311ace0654027806f012a1d9c41487c30f8206b40dc86c50d7a1c3417791890b96138a273c59b0cc5138e3e081ad037210c40ca804f00de02543b388290f860bbc71d82cf16ae497c17fc59b1bc50bbe0ca870d1ab60bbc3d58e3885df1c1438682cf05d62d0c1778b5b05fe13a427384e30c36185c6f08d31057a0adc89f4d5b8e1a356c6e14d678f8206b49864d5b9b8e0b3c30e84e916811d163a282168f8300046cd47ab89d218746744755814e029438692f0843300040dd8d9a80030654052804f000208643aa87ab04da0aec6dc920f1ab6359c0579227036247543c9927b107236fc3e09306a44f0b9408683e9037e0aec13680a5009e1c3454982cf05da08540f6824525f2358496081cd15490bb60ca82ec9acf065415d826d1b72003a6adc00104321d543d582bb1b72483c1448d67244e0aec6dc920f05ca1c640d8831f1ab5489e0338dfd059e275a6b3c04f04da0aec6dc80b71ace483c03781951cd610c49884d67814e0294386867f0cf6164c3408d670435483e13683e9032a029495282ed8f2620e43e082ec9b730fa46da8227057636e46e0930f23070b3c5494db9844e0aec0528a93059e4be46dc8311154936e69718df09af309bc02780b7012a1d843b2884910721ea43c98295042e196c92c4d6984c2029c052870d0cfe19ec2c98681042e359e8c182948eab1d543d5c7ab1c75357e0858472906b214441a86ba8f57000405292511b911d5617e821900020fa43aa87ab1cce356e15d826d032a0264052804f03624b743bd88290f2a4754113829b1b811eae6db81b11b451d5615d8d5f05ca04341f48515037e2b945498155039624ea10cc001021a0fa405380a50d7a1c343638da51b7a49440d88ddb1bce086439d84e91bc246242008ddf094a00a423f82451ba60b3c59e473b95ca0b9c5a142e98622375a10cc0011b7a02949288ddb07d236940338dd3059e074458a4067814a49ea000c2e91b7249c40de80b507d20654053804f0e1a086439d8d5b0f1a1e3c41c88290e7a1d543bc87930ece1eac0008061044e08341058da91c2e01bc0678095002a10a419192f4800302d40ca804f0002000c0888067044e083470b809508fe10a4330d25f1c19019e23b80b5014e029404f804f00ce0ecc33092f91c2e099c918847f0b260ebc7054661800a000405a8195014e0294027870d04c20a5404a82170d02198433d8e6a9ab71cec05a8195009e07140b68d5b0eea1dec42488290ea21ea43b387951ace01840168001000a00bc7098195014e0264052870d04c20a5404a82170d021984042867b1ae1359e1138e129ab7065405a81c503921c6417981c10e760c840de83e91ab6089c6d48e1702de14c46be813d1c29356e0ca80b503921c6417981c10e760c840de83e9009e359c06781111ab6399a6b3cdb71ab6044406582b31ae9356e28b8a568e7706f49068e2b07d236ac03780b5032a013c97192e51be21cec1338095085210b492f8e2084330fa40ca93091ab636a46d5830b0431356e0ca9309016a013c03780cf25ba4b243bd816d02e220a410c87670f2a489c1858d6685d336e41f48195241e356c98482e91b5a381c06792c902da05c49608d6885d306549078d5b1b720704052804f0e321c3413682411abe033c96e92c90ef205b40b8883904321f0418f82e9059e4b046b04d5f87d236d26add20f038204341f481bf1b72) (q (ReplayFast.packedGroup 6 0x1cfa17fc2ff254b0c8c1938e5b1c371c3420042ff885e00042968477009e0bfc1ca4b1b85d6386c30d82eb087a390c21c86c50d7a38ec58d8e1323a2378c2e5859b24bf089c5394b1b800202a430d8e3b05ee0c2c713426584ca09bc6ea4755a5c637e230dc2eb0002186c05680b71c264c4c1678b1b1c36494492f8754a5470aec8eac61d151d1d5670d85150e1a395472d924b1bc6017415d8755151e18747354e1b8872395258dc2eb0c3602d40578d6d016e384c98982cf015a000402f86c50d7a1c341c08e1b0a52494473291d51cd6172c1fe8dc91bc610442a1859b1c9a0f7458d525180b609d40554e1b85d610d470d51d5870239946bcce5b1cd618746bc4e658d8a1af438692f89c37186c05b82eb0e1a4ac472d8e1325c637ec16785bc9af30e0436286bd0e1a386c6f1461b8c36497c6bc82eb0002186c21a8529254a1c6438d870d085e39ac928828323aa3992928c70d086a10041978323004600043aa92509c9b0ef41dc8e4ca4a301bc0278de31c26392c0f7822700660ee4032875110921cd400a80cd019e36146cd81231c4d35e617580010c3610d429684770e1a10041978323254a09a40d0806f009e02543b288390fb635e492f51d58e1a1004197802307fa1c6c13a80ab017e457a6bcc04f23aa0e3230dc61b1cb5057e141815e913f0aec549461b85d64a9430d9251084a0b3c21583ed113e39ac1418d78913f1c3444f8001084a14a4951875525e237b415d8a8ea5470b9438c870d25462c3c0f3831e8f530c0458747558d8a1af438682790cf619fc72b92f48c374a9413481a105d601bc000804f012a1d9441c87790f52186c6e18e53245210e43aa8d988c371ea4952826900de068402780950eca20e43bc82eb1b8a186c954870d050619fc98685ad2519186e0008dc50a5a11dc027861b25e14c3613a8d78a5530bac0008dc50a5a11dc952826900de068402780950eca20e43bc8515255238cc925d24b1b354c2602785930e8a089c1158662a5e339649148da09c6706840378e329b8b10e421e8e588f534a943d48dc31cb51ea617587190e361c3497887a91b8a398c21e92e58506399633d867f0b5a1a8a6e2d309050639aa3d4d2f1254a0b3c3d48de11c1a089c50047a9a54a09a403781a1009e02543b288390fb61d8c425879d0f061d8442487a9046a0b9417580010e1a004c95892e50a5a14a41438477071a0e541de85930cea1a046f18e131cca089c2a18dc51b914bc697882751cb64c26952826900de068402780950eca20e43ed876310961e743c182eb00264b92978c38105d61b1435e870d25e2398c21e92f984f219ec33f92f58d22171a978d2a504d201bc0d0804f012a1d9441c87db0ec6212c3ce878305d6004c97282791cd54b96000804f0e1a4ac42968477072a164c33f8e6aa56310f473552a5a54a37ea954c001009e377c91484391b1a1d563aa852ca54b1c342734e578e3a1c6421c852d1cae14a294fc0a904814a4611392598576003a928c4271cb5488e131826d1ba9478638c871b0e1a09fc33d867f0b561a8a72bc4890aaa03140554e33819e0aec93542eb85d6399a70dc5cb1bbb166c5a944e783e6090a175d2231bba139c1758d67a3a238ea39fce3b241a389a175c1a300de0b3c17580b722b2384a175c2691cde013c04a876710521f0c8ac82eb0e321c6c34f8e1316ba0a4c50044e7a446395c6ee91e124a2139c05b8e3b04ee384a273cddd1cae488c8f092511c861c340548401065e0c8c12e91891cde068c037804f012a1d9441c87db09ce09dc70d873f0b3649c2273cddd1c86013c6b38ddb09ce38ca928c70d0d7a462436285cb059e497c735923385fe2d5a913c0b5016e38ec70991ff1b91386e6ef8e1b1c1547868f0800105f638ea8f0cddd0d7a1c3472b91890d8a172c91182cf1cd647845ab5225865e02fc21151e19bc6166c72a4e43a3c2390a911ce570e1a393c05484010052090c6fd4e4f8e1a48146fd4e1b844e4842003c0b7084e001a6eece1b1ccd1cfe027842d0e7e3772704c0b7015e35926eec04f0fb61e4c1c783b91bba38240f78227042d386e727828304f2097405484e9034601bc027870d1cb64624200832f1bc6384c72a8e4b044e02dc21680330772386c04a520f83de476e1138744a3ab0ee47254e4f80021c7438c871b0e1a395c21b83fd080219ec33f8029004600741978e4f015535ae1248d6a9c9f393c2114e5789d2396a727c0bf0d4617dc1034e41850a38ea70dc76524e60192703c477022137d6738847f1b41373e1678b429b870b3c38685bc9b73367c2748d989b4736842158d989af3057c72a4d678e1a38dc71e918909d238e26add27f09d237f2698c47f1969200e05380990e3a1c6c386808501160074022840108311f0602781108f571edc9488dba8ed709a46e7475588ee186e06781108b7b18745ad415f8e1a16f2009c269059e0044009815f07de08e2003c22d077e013c003451d859e2c52271c28f0522284a000cd5900010fa63b58e59084e398a177c1710602258a10cc7610129019e12f82631be500066f182191cce0bbc05380a50e1a019c33f85930f8206b41f48195009e186c0008da3016a00142718245005207b4200874500e636ca271d2171b4e07bc3a240058e1a10a4216922280031f040d68dc900de186c17780a7014a) (ReplayFast.packedGroup 6 0x48cc252825f1c1a37846cc8e5f044e11fc15d89e084bf013c03984271bf6378c9078e12800f044c1328001009e1c3405180a9084a10f421d8e4f24664be40b5802501a6091403380071c16394c6c08073012a1d84424875124a6087c6ef4007822602a4386800125f205ac012824500ce099421e92330146111c11085930b5a001a033c25f00ce37ba003ce691bf6396c7098071000d111e054870d0002044c97c816b004a091406980c923ba099421e92331c9e10940279223243201c404a876110921d4415ece4f1bc636149298e12822738ec3e280010e3a1c6c386925d022647cc13a927d254a0ff4200922524a1044e92e826500021c3415e8113231210046d8821d804e05aa089c2bd0f8a09c492e82650f6e0004027930d23ba059c0b5927d02da007c01380c901a609cc223852d08ee1f543eb861d1bc2394c6cc8d8303de122415d80311cba044c3ba877b109220a43b6879501d6087422d85930b2e39141d583cb1cc11f5e8ee8df91b1e06941a947d5800214b40278da11b0e38046f68e59034a0aec01881ef091249bc73687750ef62124414876d0f2a03ac10e91df08b6164c1158e5107560f2c739444784e6477413287b724660d441a9927f1bc2366415d8d7e86a700040b580c923ba09943db804f00e610ac30e8dd31b1e0aec087877b10521d9c04a80b5015e36fc9048d6086a30994919800102d603248ee804f1c0239c493780711cde1dec41487672552025215ec7c504e249741328001009e1c34972852d08ee4c441f383fd0802100c014802706460cbc0b58daf1b7636949268033077210bc1ca87d70fb21f7c424884b100a1f5439c879706a60d4496582650f6e18ec2ad8d2d009e1c1490b8da703de48c493c801504560af415b844710454c4692e800125ca14b429483810f8a1af4363930d23ba4c3e26384a0a61b4b8c95252e58d7a1f1436283810b9609c492e82650002013c386923325ca0f9c200802706460cbc0b58daf1b7649341dc842f071e23ec3ed88390eca393c04a52e58d7a1f1436283810b9609c492e82650f6e000436383e925f2477493e84a504e648b4038930d0c3a493c72f92e51b314c36000816b0192477413292331b4237d46f682bb24d64aa605a80af255149f638e927ca54b09943d5525da4ba028c97c800125494be61328db4a4bb0994958923301521f14000870d04e24be46da91dd02d60094064824524ba393c93b52b1815209943db80010e1a4ac421a8db51cb605ac30e8025048a37ea97cc6bd0f8a1b141c085cb04ca1b1c7358db51bc6399c2cd91dd1b361294972c47f199548b635e86c50702172c94e922ca4ef109413287b7009e486403880950eca20e43bc926f0c3a37849728d98a4df013c6d092e51bd9486621280a9009e49bc6e98d8f00e60aec04a921924ed4bd60d28da11b324bc630e8d8ea5cb0aec08752a99ba248246b8529d9c02166c6e9522d9ba6363c698c2bb15f11f1671d827904ca000438e929d0f8a099435e86c7087a10ec9168db51c8247746988d9aa45b099421e9233087610940518e4f04f20004027922d1b6201c413491dd02d602546cb80c90eca20e43bc810f25520aec6ef4d31894a34c295ac26d1ba51f1671d8e4f04f20994000871d0f8a4a766da927d82ce05ac00f80d324fa02aa727c265000202d40578dc91ada48246da47c584ca10f4919843b084a028c727826900e2000402780950eca20e43bc87c5255236d472091dd02d64a746cd52a984ca00046d892a582d6009495a529d8192359a3e2ce4f00e209a4132843d2466109402780950ec6212c39c843b086e4a746f187c51cb54a7603882650f6e00040278db11bbe394c0b581ef07de032406980150062360293ec0bf018a064a938c38d245f480c3a84e4f84f2393a3e2c073084a09e4132804f012a1d9441c87db1b6a39043e291dd245e366a916c26500021c346d8922d1bed49be13280010e1a36cc6fc922da45a05aa919c1a50352367c8ee8db699c3376c72186c50d7a1c342e58e370b363382913c7d30fa20c22725ce0d0852385a3f0c30116110bae39d8ba684cb099417587e11c96295a3f0ce3b0fc249bc6f182eb04ca089c52b42eb85d6384a908c2cf05762a1a725c22724e1390621e8e669b9f38ec6e78dfa9acf11fc0884b1b8342068c71e47e184ca373a175c2eb1c7609945a182cf26251f1638685930b3219dc3488e688c3709cc0554391a5c6374a132c61b244e09948e887c484cb09941c88de31c26089c908927d1bf50e4613282eb80021eb2132c3910cb2099430d870d1c6e0bac8c4929c8723186c72183910f8b186c71d42eb84e20baa3d6c27705f50bae13282eb00022c6c29684770c3601bc0278e3724523654067819f0e7f025490c81108723000417fc28505f5099630d8d6704c90a5638c871b0e1a4b92132c73f1636186c175806f009e0a54721842f05fe09943ed88390eca02540ab86bd07021b142e59232852b1cfc58d870d0f8a1eb421382950772396c200832f1c950a5658d873f05d6000429684770c3639043e28001009e1c3433d867f0d02164c71d8de31c264a9417b822707220bf414a47c59bc6098470947ad8e7e0bac0008b1b0a5a11dc30d804f0e1a38ec14282f70cf619fc17e86810b264a946f18e13072a089c14ac7e1052a1f143d6473f8c36)))) (q (q (ReplayFast.packedGroup 6 0x15c06182bb079e185e21d80aa879f363c35e86c7001e37dc2528dfd08fe13a456a435186a20f3c3d544e1859e1c342de82711ce10f3e6fd8351079e1384272c12d1c41138635e83510d8a37ec1e784e12452172c28a870d09ca376c71b8e430b3618746708b5302aa48f44e344e5821a0b3c6bc924a89c3396c2708e3d1b8639c2270c4e91b9d0f3e00086c50d7a1c3469e8d471a963554167861d1682149c91485cb1bba35221a8cdb51bf60d441e78e6487d300046a8812d1c550f3e914827900b200041e783530a4d0f3e13c805900022d0c1678d4706a7030c05543519bf638ec15ece5b1c8209c6167826589d22d0a10ac0011a9907b636286bd1bee172c94e86168227044c13482671bb5044e95a8df281233884047c4e91c550006947800080cb20a43b9400f887a3992002c43d0529000671d811304ca1c340029189001e47cc0338001246610d43ec91dd1b69000638691891caa1c34000804f00ca4be40b587c5004e03242008425086a023c9828094811f013c3b288390ef2366c6b38e6680cb477497c400f8e1a00148c4811304ca0004027800f011e024491984350a5a386c3ec847706460cbc8ee848b1b5e36a46d88da51c9a00cc113927100c9003e08992230e1a00148c483e704ca003c3308db11bbe02dc8ee84e0801f0014386918900021af436392f923ba05ac0138401086a366c6f18e67094a0aec003c47f15bd001613287b7000a003c8f992a523ba4bd472d8005001e47cc952800102d6034c0648027004a044c3e291dd04ca1edc122876b000e013c03981ed048e02520f6c2650f6e47cc12f805b009e1d843b2884910721d443bc81ed0c3a37dc6bd803100c604441d98477043e02a41d441ed8eca20e43bc876110921d4402d804f1b0e3964018806100c6044411683b308ee39cc2d983ac801f001c002811304ca000413881ed23ba059c00781a5033648cc6cb8d8b087249b2007c113000a001c13881ed0f8a477400787df0cc1003e00282710226001c0f691dd0f8a00040b580250192003c94c8214848f10ac7354215800205ac06980c9004e007c0b3816d23ba0d4c3ea835083db09940008dbb254a36a46d98db11b4a01cc21581ed034a48cc9148d8883db089c05b8265009e1c3404a87610eca212441c87510f26091c6c482bb042a07b41214247844e02dc132824701a2494c6ba424780ba09940278061005a00cc0f9802b065a36ba003c005022609943db800723e64a948ee87c525ea4a943b5838107d2091c72d800102d603248ee876b04ca1edc027807304be02543b288390ef24ac4703852c856f0c040e24247a54a00040b580c923ba0e041f482650f6e013c1238073012a1d9441c877904be0adc30e8df502210ade0278d671bf9097e9788da0848f013c6fc8d991cbe01c423f873e848b38346f7861d1c39001e1c080050226099400391dd048a48cc95887d8848b044c0028271000e00040b580c9004a1af48ee87c507021b1c0078447000a09c4089800723ba1f14000816b004a0324007838107d2013c12380950eca20e43bc87d7000a044c138800725320912123c6c70d7a0e0425286c50b9601cc7318d991cbe493c23f88da848b001c8ee87c5000205ac01280c9001e0e041f4804f0f2a48b41a88e0d00e207bc92791da801f1c34054824524ed001e1c086bd0d8a172c1328dbb1b4a166c132925f1b5100160898007052a097c0008005034a06a492540058226001c12f800523ba00040b580d30192013c123852d08ee003c6c681110eea21243a882bc801f001c000811304be00148ee87c502d6007c0138019004a488c38c871b0e1a003c33a8e13044e187c1d586a30c0a081a007c0070002044c12f800523ba1f140b580d309ca09fc911804f0b26003c11382b724621e5c4028759057b044c15e400f82264c046c886630456003a123c113000e097c00291dd00021f140b5801f09ca09fc0139223009e091c6ea8dd31bbe48846f38071079e47a42d580951bd61d8411691f0848f044c003825f000a477400087c502d6007c272827f0192009c9118247044e0adc30f83cf0c3249646cc43cf8e1a0f3c33a461fa4b2365a1e7c6bd0e321c6c36383ab0762127c1e786a28c3307bc038804f0b264c2491884290f2e367c40282bb0ef9091e0898e0d1c164c046c88e4b00e649ac12384770761139691187190e361c3433f867b0d4617342d586631bbe1f64270d2911b2d0ade92c8d8e848f37bc72581ef261100169118265000236a46d98db11b4a02dc11380050a5a125c6c481a524b100161328db123c2369c0f787b70c32187c0398da9044e02dc696804f0e0a48cc6db80050e8a02543b288390f26477c12382370dc20adc5a184e509c244fa12fc00702260a54003838125f247743ec81130f8a488c12f827f0f2a38343efcde1252236623ecc26500021af436381a5033648cc6c5852d0a52150c25047c5800202d405b922b1c111e56193842700e6488c000816b0192477402780950ec21d8c3b28849109620e43a887390ef21e4c3ca87c50faf363493381108f8b00040b580d30192477402781ef002a00c46be8d73044e0aec8ef4795800205ac0698def1af6494c6e9425f800205ac00f802523ba0e0435e870d0d8e19fc05582450b2602b412f84478a5a4c3c294425fa4460e0413286bd0d8e) (ReplayFast.packedGroup 6 0x38346e38053060202e41778e5f03760e446cc415d80ee0294003802d02ba06ec93d8719063e488c386824505da36f46df8dd11b160aec0f642ed85d60684037830101724a9c1f6825f00a202543b388290f860bb430e8dd307230aec55242ed834237b470082bb260d0916386824525d24bea10dc70d16122c3c274861d1ce101de38c8007063e00b491181a100de01dc6f08e0d1cc6371c0298301017216f41778e5f043614a4176878f10521d9c940809485df371c0d0806f1cde02545d38b150ec205544248789038901de38c871d00ee057410d826485db14bc0e4421b8e1a4a7a0aec0070e320c7c2708e6680ef1c64003831f005a0a1c10d815d05d2015c03b80bb015610e46fd82cf05dd01de003802d0e320c7c10d871d031e0bb40ae8077059e10e4177cd791ca90bb66df82ef1ac10ba6000870d1aaa34fc69d861d059e1ea20aec0070e320c7c6fd8447079e488c0ae82711bcd086e386824525d22d6a016c02d04fe49ea016c007005a086c6f08df905d206b41c88d9885d337e40f780531c1a00046a5870d014e029433d867f0132027c6e383010172149c6b4861f0452398210dc70d005a029c052867b0cfe026404f80070e321c6c17481ad03620fa410d86610c31086e0d881ad0b26026404f9223000234fc6f78dd31bfa363c30f805309d20aec6ff873b05da08a410d43e9800e0fa41f7861885d31c3401680a7014a19ec33f8099013e001c38c871b063e198c0dd82e91bf60b3c33080011a7a350c69d8d3706020aec53f461f8072187a174c02d013e0264053870d014a19fc33d866303760ba2331c719000e0c7c38d83cf088e198601c86a30c3f17fc035402d800e00040168d4b0b7a04fc71045bd9bf20b3c7068719063e371c1808b148a4f37e46b58e0c89cb1c6409f831a87d337f427483e9000204fc69f44e189d20baa223c71d031e111c16784e109ca13a41248d6e89cb2c2418082491ab913866e08d651c2e05c42748944888f37bc6b08dbf1bfa05c418084e912ad0f3e0008d3f1a8634ec29382cf0fc100b610a802d079e04fc6eb43cf805a374c16780071baa1c7438c831f1b7a0c0458484e9079e379a016c215005a04fc71343ef9bf60fbc1248e1287df35bc274813f07d31c6418d82ea805b001c10a92230e3a1c64016815d079f10f4132c5290a5a131c2aa415d8176014c0d0806f1bf60b3c15e876310961e0c91f826502da05740ac80cf1b710af67098dc91cce02e498142658176491a016c719000e0c7c38e871b083e063c016843d00ef14a4296855509160ba2016c71d0e3215446fd82cf1cce13a44a28b23167e2c2403d81c31ab9001e0038db4801f351c09f8e1e800f38ec0038de1001e366415d91830ea9003e003800109ca352a003d2e3000e099403b800f0059055e30e92fa801f055c04c809f0e1a0ba401c800f1bf60b3c2de86c50d7a170c38c871b0d321c746f68da11ce60aec54682bd152210642ec83cd150101de03b8e5a87230aec8c14077a5c60994003802d00ee0ba46fd82cf1bc606c405280a70e1a19fc04c809f00021c7438c8391057634dc6c9803900d605141d092c487231c7438d82bd0832011410a83cd22a90d4626c855485d31c7438d841f1bf60b3c15e8d9b022f0aec6f140778d7a09940168381000e029c04f80010e3a1c6c36381bf022e0ba417585271ab601dc16782bd08320f341968141093e0ea2174c1cd1005045e38e871b1b36107c6fd82cf057a01dc15d811684cb4b8c0038dfb059e09940dd83e8857b1c345478a8707d62a0a016c007014e39940168e391c860af430e92e31be50af635e8ddb014e39947218e370b3600046a386c50b961c743868ce116a613a40aa8e3d138e387c0d88139031900b672d8007014e399435e86c50b9600b49718e6b057a0ba46e1839085d30aec33082cf1b1d0af638682bd03db0b3c8ea4157800234fc16783ce822f0ba4175402d800e029c73281bb09c24b8c0f68dfc801f0f4c0354007a5c61b1435e870d000e003c3d581a1033e2c6c71c8ddb1be6390c6ca92290c3a172c71b8ce10b36055c5a9400f805a36b40d29233001e3622016c1a1033e2c6c6ca800fa452003a003d21706a2001c3d58dfb088e38ec167802d1bc2227c6cc402d82260e0416783cf0186198c016407789d236e415d8de6805b0b3c386888b150e2a3c1f684e904be18741f780cf1bda39c46e281ef0a5a11dc71981170ef61de441488390e821e1400a8159005a01dc0b680851ae1111e6fd80070f561af41a880010d8e111c6a38e391c86187467084e91c7a387c0a2813f09424b1a223c6bd000e1b142e58dfb0f560d4416784471bc23664731924f05762a32223cdfb000e1eac1a884e10c3e1af436384468cc31c3415d8d971b42097c6ee461f859e1c3430f8b41150e18743308dec8c3f0b3c1e7861f0cc719846e18dec8cc30aec6cd461f813a028c35e86c50b961c7438d870d151e2a3430e83eb1bda39645418599083e1064739803922a10f3e000870d1a7a34dc9518d54857b1b1435e8df70b964a7457c400786a2000413c82bd1b5a34e402b80c30c2e36946c482bb0d7a1b1c0078db1094a001c6db42bd84f20d441e782bd00ba10ec72b827906a6186215ece3b057a399230cc0011a7a34dc6a3852724210f3e13c80011a7e37cc6fc8dd31b1e)) (q (ReplayFast.packedGroup 6 0xeba1d4c05d0751003e1f3800e888f1b948d243ed866a45ca1f4c03d22a90f3e0008d4e876300046a5439180023522177c0011a850bb60008d3c85d7000469b42bd8002354a15bc6570e4909c6970806084cb15bc015425f8e661c92123c0b725d6494a11cc8310f49086e05b9252830b1cc4898415f8992055e37386fa811f01c40d082cf011e056208bc1a100a60aec96e41138b1a0de204ac05d076102460d8852c811f08e43cf878680ef1c8418d4067a02a0aec7c3400f800a4bfc971800f0f6e001413b920d0e1a33a400282fb037a023a007c005241a36ac002800f241a37c411b8b42801f001413b82fb037a4834047400790921e02002c00f1c4200140078e1e800b001400780670356054c3db800723e605ac00f8025043e0a0c10d4007800a054c8ee800f0f6e1c64003831b00ce06ac904871d0e36044c20f811680cf003c70f8005000e003c14a806700ae054c8ee87b70e320c6c0ab807702d602948e7407784e2015c8ee86c50d7a0094069821f0446052c04d828300d60f641324067800a09c402b800f23ba1c7438d8077013201ac048818500ce052a048c71d0e36107a03bc00504e2015c00791dd0e3a1c6c0b3816b01a6064c0a580bb00d6019e1ea8418801f01dc71d8719000e0c7c00291dd00021c7435e86c7001e352c7068dc71b3204e405c8301028a397403381b71cbe153c24f847b0a622e52033ce5d23ba36646c180cb00a2371c942816702da07143c688390ef2044423b847b258e397a007c007012247cc0338719063e001404a8139028a057c02881a5048e02940db82bd001e35dc6e58dcd019611ec12f400f8d7a4774363849f0e321c742a781a5001e02e418082b6857b10a493142b780a201cc15b816902da47e2007ce15001e385a15bc05b004a087a123c005000e1c6418f91f300ce02540af81a500a21c740b3816b0326032405d8247056e0af412fc25f02210af66e5847708f64b1c6e6424780b610940558283048d0ade002816702da001c8f9806702be06940288073056e02e418091f8856f001c709425f8ef620a43b382ee82bf01cc00391f300ce1c6418f800523ba362c6c8830104be0bb42138da302be365a12fd1f30e1a01544588d9702be097a04ac07323ba00046a1925b1a6e34ec02881a506020adc69a80cb057a06dc6a88429012a1d843b2884910721e243bc81c90222145c17542bd8002477469b805100e6059c0b681c50f1a1e3c41c88290ef21d9c088809508ee1094214852d1aa10ade0008d3f1a8606141248d32812338ec72d8005000e1c6418f82eb02a61edc1f682bd027205148ee8091244601cc17681a505de1d9441c8779072206dc1e7816d056e032c6c243cf834a477404881692506032415d81111bca11ec6f34391a3ba02440b3816b02da032415b42ef80e6025470980b91b910ade0d287610eca212441c87890ef2043c15d8dd51b7a49a415b42eda3ba362c6c8819b01720c0404a876110921e240e481c51b3a14c40b68d9f05d306dc0b342bd85d6054c3db83ed00e6488c8ee8091000234f46a1925b1a6e0aec0d280950eca20e43bc9287048b032c0874007a2b2001a007c53108f632fa003c005000e000400781ab02ce060490481530f6e477436482450569045e08b82ea8227044c6c9429580023512122c311027e0bac000871d0e3634f46a58d3705760fac20f8ac4800f001c71d415782ae0baa10dcdf10c3a38c2003c005253200140038719048a0c7410d4271807609c210dc2150186054c3db91dd0e3a1c6438d803d054a1a648a9841904363882138c71d256d086e175825f07d6086c56242458e32085438e813901861c6c01e82c7054a1a648a9841905360224052819302cd086e15d8dd30c3a37b2003d2e3000d055e1f58d9302262b1208bc3eb1589044e15d8dd6800f001410a80c304f2044c6fd80710e32001c18e829a800f085413c81530f6e477438e8139058e0bac961819302d2032472d809107da001a048c05100a63632003c3910e3a064c92b8d9b012a1d9441c8779022e043a002cdb5000e387c00382450009001e10d83e9000a001c10a8271027e02440ab8e3081230a0c02d82eb044a16b4946809084e3001410a83e909c909961e885c082af055c710421b800e001400091f31a7e04fc6f840059c761c641f4831f000e47cc0028e0d1b8e37e4180851c802707c41034005800e0fa438c831f000a47cc0098dfb059e0a5410d805b0e3a099403582bd04e210e42aa85230a520e8405291cc84cb1c7438c8099013a099215ed1f30e320c7c6fd821b00b61c7435e86c700d609c42aa8523094204b40ab8e3084e313642658522843737ec13882cf1c2e3734180821a852b1c7438d870d007600e491d803f1aae10844a2894b07d62502009c00702be0a0c1f48719063e00140d091f300ce485c02d8295013a10f42238dfb05da00e415e87630eca212c41c87830f3a1f6c00991cd02be0bb402d859305d20ecc03542e985de0e3c72a4005a3e600046a183cf000a0ba21f7c3a109410fa68ac8006872337240588d6c85df109c72a42ed80aa39520afc43b02bd001e0038db4848b000409f8d46800f001c71d41ed84fe19fa0aec057007a01aa003ce2700ee001a0abc70d059e055a03bc13f042900b621c85ca800f00b400392230e320c7c03b815d1bc2) (q (ReplayFast.packedGroup 6 0x168c368482f905e1aea6f7c6bb0e8a15f23a0c2370c471d043114ded841e400a6e2c70b05b637126f5c72123ad37463858dc49b97372c7dc4dcf9ba2373c79a81771de91ec63dc87b09ba337447d54de783fa211a6f2c3e90641378e0f7862e9bc31d94422911e9bbf076418e4ddd8dce1bfa6edc17b02de3bb26ebc74b0d7534ce69986629aaf355c22e4dd58da61bbc41e8dd390221cd4358857e9ba33cac0bd8ee69b9f05bc0b88ed29b9b05dc77d4dcb9e1a05c47f241f984f607e41104dc984ea08926e3ca3d144a0d2450b4dc58c7e08dc382926505a107fe0ff82010da1209619688249b870314188829a9b8306d40b14dbf835e02aa6dec0c51b7706c40554db988760eba6dbc2731b6b07cc11e4db3835e4b526d8c6411af936be2ad91389b5b178c2c28daba26e1bc26d4c2df060d0ce6228849506721b426ccc0591b31369e2ad85829b4b1b7c3774da38da6368688f82df24a9367e3438d9d8e96210a6cdc4e50ca20fe26ccc05d0939365e13b829a9b2b1dac39c4d9384fa02aa6c8c6510b79363e140821e8edf0f0c22d80630ede03aa6c6c0df02d51cfe028873e82b3032c0bb819f02b24bf40884d8b809600aa1c7c42f0b2a0e3a6c4c0a9013a088400d806a9b0f06cc06c811c9b0b12246c1c439075d359e2198d66822b066490e8114854b02fc044429d854a026c14e4d8189b6461a6bfc715095246fa6bec5590afd35ee22184a908bd35e639e880e9aef0b2c18e4d7585964ab26b9c72b0e4935c628387249adf141c2364d6d81a6058a6b5c6c3237135a632687249acf0cd41d54d658e4e1c921bfc6530d450dd61ba801d06fd358635d874b0d11357602284111ab70cbc1bb4d578eca1ce26aac7290e49354e27985369aa31fac408857d0d6a11726a7c6050b2135361b38d4b889611c26a4c36708e9351e39685549a8b1aec3b086249a871b2c2c8804b06620dda69fc44b08dd34f639687249a77158c2704d39900e14d269bc367232134d63b288450de51ff63fe8d338fda117a696c72f0e49338640388090fd620fc22f86ad0de52d4e321840a968304242394b1b8ace159401547418e821c124a0c4f51281077e95f8306839f077c0e780aa961304f40c64a8fa4aa1bba546c61f0ffa2a1e41f86f295071cc43924941888a13ba10bc27d2535002e39b800b042d10ae039842b0431236e19683c9075122c61fe8401065e457a0d4c1a9033e22c20d4c1a91ebe069c7e241a9834a06840d48f629163068c0d08f96913f15a4270488b8a16064a42dc03307720e3c917806290b306cc06c81628aa713642a6c5530e42153242bc0df02c521568b2918703d509c6180819b04e1214e0d282bb021d214608e848b02a1060606981ab0302058a427c20705560ad23f3c64f0fcd213601e83d900d5212e0de852a84cb15c41324849a1f610b487548418a1e1c9241cc51101110cde19c83370da1019e0339092906f0ccc1bb4833862e1c92189c3130e4920c622284ea90530a7c397831c904b0f2c1d5482380b206e405548218d2e1c9240ec6510a4d206e8dd8304902b158c2c8481384f20a6a406c2790d220a7a405c6550e49201616781a102b11fc60de87f0900712fc22587b4900319a405547f781a204723f8c28522d5125e21c8497075d1f9e2b185268fcb15a42e347e3a3c603aa3f0c64d0a4d1f7e93a81c68fab1f540744015a2fa00523edc09b01320bda3ecc32d06ed1f5e8ba82068fab484c3b647d3843247f23e8c2850cf9056e08892fd02b51f1603280148f8710ec19683aa8c2f0a1430b47c18ca21c923dfd1770b051ede2c6837a8f671db407447ab865a0dea3d4c7170ef60c1a3d3c50903d50cce19983310da11e96021841701111e8614282f88f3f1c9c381479d888a0d1c22e479b834647ba2d2c05d0b49023e134808e8f2f17348c24245833209123cac1990f810186027806080c7013c03146258e0e1892311c7070c451886383862089d71c2427545818daa16022c1c6d50b050566037815882b701bc0ad438f80aa0e3a1c6c05507190e5602a8394872701541c9421780a6085a088c051022104560288114821f0144087407d80da01f2231c6d708c5118636b846088bf1b5c22f46f18da61bc2168c70b05a113be38484ee89db1c2427647938e1244aa16bc70b05ad0b5638582d485a71c2c16946f58da61bd222ec6d708b91e3e16f910e8b0b1b542c2457d8daa15f22bfc6d50afd1e1e42087f68f0b21043d947839082204a39ac8510e691e0642887e28efb21443d04633907218ca3b8c8390ee1086642482188c5f2124317477b8fa61f423bcc7d30f7d1dd63e987a68ee71f4c3cd476b901a202a3b3c80d10011d9640687f08ec720343f34761906220923acc83110391d5641887e48e8b20c440a463590b618d23a0c85b10411cf642d881a8e7720a43c74631909618c238bc8590e2d1ce642b87168e6b213c38b4705909a1c5a35dc8550e2d198e42987168cc320dc35d463590661aea00ac741002918ce39e80148c631ce400a462f8e6a0052138c0b5009e09c2316c0cf00a2482a30fc70925b5186639391a0843f016c10f45bd8e1a18ba111c05b0445088602d8220844b016c11245278e1a18ca1d5c05d0755047602c811c8a3b1c3431844e58e1a18d2270c70d0c5901ae02b806a875b01741d643af80ba) (ReplayFast.packedGroup 6 0x21ec3408293229e3aaa46acdff0f6d15168dd8057042a039402e805911be052424e8dff0a8a0ada0acc2a10f9e0ca423e80e5097205646ff88d282b3039404f809700b2015c00f801711aa05240ed886d02ca39cc74a8159010a39ea3eec2cb11bd1f3e02b8ec88b931724410475b861214ec3b587ce8c67015c3ee8eae821f00d403680cb03324834058875f0eb6486c31982190422043a741c023002e105490e47dd85420efc02e8017004243dc88790b28c6b01640a641a7834e11fc08842a18542412a185c0e502990a8618591ef00ba0a8483c8e830fba0ca48f7805d06563c7c0658031076618d4895c21b0ea6478c81ec7b708ae03b278fc05d00b23e6a741c14306151f7618591ef00ba050c3ee439185220b7c18442a187220c441d980a100ba172415087a7a1be0f1487842a18142025c81e82a0872301741c887a702860ecc02e8023002e044c3eed0ed0786437a1c8c31100ba015c1c88519104201743d3c1430655146604f80970a221e9a185c30b00ba3fda185c05d00b23c7c185851903323e6a28cd1ef065202d401883b300ba016c02c902d1f3641e4065821b044e09843a887dd242614bc3ca912b21da217428c430b9e3e47bc194805d00b60164851902d1f36032c90482fd06163a0c964473b8a1e0dda28cc199019602d4018804d0ea21d4c3ab92130432478c39d879501d6071c23b84570a5e14647bb84de9e3f0ca404b805d002e05b40bd80851e3d48762348376a433486c0658245041618ca90bd2df04354156137826720a948360bd920ca423025c00b8084a41f00d4906c0b100f947c60c18148a377008c00b8507237547be02b805d1d8946962c886cb08e544ae23d84af09663ddc47550f980ae3a62829c05d00ae3b148c38ecc8b931a548a743298b920ca27a2c05d00b61ba42e347df80b2015c74747dd8fbe01822e4cf450fba47bc2e44f4f8ac216423eec7dd21f13d161dc87dd1e8a01748958f4e8fbb414c7a2813d0fb945568aa88208fbb47c43ee83bf23fa3d52410c31310424692905c3132413028404b829aa3fb005c010910ea3f3050c0c951f180ba47c47a851f386161a448d251f1a0a647be09e8f44a3d308dc88a51e18a2e2382829cf4520a611ac7a4505380ae0ecc8258eaf077e414a8efc6c30949476e36e86f2a39f1d3422e4f459e8a0acc8e751d78142027c39882f8800702dc113826104321cfc3a8800300c1475623f822710f5473e02e87dd1ea20ef47a94f4580ba3d1485183bd215d461602e8057230a47361de83bf220146fe1339242915b22b414888ce86530ca41598f44a37714241bb51a58142025c15143b18146015c0118e1b001f003c1d851a19d8e101473d4df389ea37ca8bec023002e0dec32b8376856f008c00b837b056e0dda895c13d21ed3a0e15d90c68c6b017402d902c865743b41e390f0865301747a887dd077e3d5489587dc857f13443db42b98b3609bc39b9237072a0044195832924d60afc15c86ef0c6a20ea3eec0571d0500263ee923722fa1cdc0048110a32b14a424e408f83de023a8c3c3b71d85460e2ad863b0afd45ce36586bf094122ce43981c3116545ae02b813d1d5d455605080970d2a0a7a8a9c26d24b1172602e8f508b8b172435f85c4a2a3143469f512b802e00841dc8f4f221f16341034877910a21dc37a84fd2329442e0cc8fa6a1f700bc8ec50f980ba43de85190938772427a829c7b72165412e02e90a29f5b11dc26f4ee99dd23eb40bb8ef69dd305ec0b78ee8822b0aec1368114a07f11dc295503d8046005c32a865306f1357e2878d5e8f6f008c00b87b6a05f07040a350158ca61642800c6490b093f16051809f0a5523760cc821891b323742fe88d8919b233443c4f87888611727bdc2930611216e192885a919b2334107888e9eef0b2c7b190b091b32364448820f10f53d8e051809f0a513d1602b8eae9e6b3cd481e902f0b2a40fa79acf3521ee165c87c4f358b32166c8854e819e8a3a041158f3c9e6715842e34f2b864a0ed41c64efb934212c44da4ef5803a008c014911b08e13bb621d83aa9dcf19c42b485c09dc3027404d867e9db70cbc1fc4ed383f6087a768c4510d430cf4368469d8d3a1c7c3504e7382da05540b38e9482b7067c067816f02b51ffe05d806a8c4f10dc313833d07f51d863b087fe9ce3016402b81e7029139be2ad857c9cdb142c2a84e6b8c8213ec25a85e506963542734c82b0d11398e1718e629ccf063c0c68041011138f62b08e3c9ab716440258d5a9cc7192c03d8e618d761d542074e5f8cb639762ae86209cb70d641b5802a9cb3192416f828d04b5395e022808c9cab20643b9822e9ca71e0c4164e51841e4072727c6e51c9b1cac37e4e4b86ce0f82135c26b0e7d39167bd90050576417a721c6d3097613fc5434e418a121cc43e04e3d8bf6164271dc23720a538e636782b49b2b365429b4e37898a3772719c4d10aa938c60f383209c57079c18e46618cc238863b2845c9c3f14045434e1d8eca198270bc6530e4938561f591129c27199c34d4e0d9e663ca40b88ed09c17338429b4e09899e11b2703c6df2271380637483ee9bff141c25e8d3e9bfb1b4c6e24dfb9db63b8415d8ee6950f2a1c3314df78da637da6fcc55b0afd37de92a8df58be21bc26f9c44508bd37c611b83eb20963ddc15d90008b47))))) (q (q (q (ReplayFast.packedGroup 6 0x15c0268023002e084c03680351d8e3a7c74c8427064e06640bd80b10126100c1bb845709a2135407580030eda484c31782110489024e01a806d0196066405880932419084e10983b30286032c02d80571d8e3a7c74c8e7b084e0c9c0cc8e83056e3aac12381110efe4bcc1ca859922aa3b32123c057042611dc23f8ecb1f8a3a0c2688246856f0ecc741819900ae3b1c213807300b63a7c065804d0172098410b874308ee11fc15d8ecb1d7a3f1426891d7056d082e051802307f2056403080010c66050c19480cb0542016c02b804d0806104415c83871d3e3a640cc817b0162483c049c75f0eba486c105811101260e0c08743878002015c73d42b980ae01b473d4217833202e439f42138142027c0adc2fb00090186150800100c2015c0ad8eab04c20564319814321f202e40cc83290196013415c8387042e084c0e2816d02f6484473d421780ae01c4037885f1d4a3a543978217063d0e1e050809f00ae0bf418082f71d79082e3bb820b25dd0ae6150800100ae056c75581590c660ca415c806104c2050c87c80b90332032c04f8057003e0e1c429921b0f1a07140b6816f02c63a521c3c057028643e475e82c70332032c026885f04260ec40e242b980ae00040ad82a11d560564319814321f20bf4180838705723af21c3c0570002056c1508eab02b218cc194814321f20c0403082610172414c37c819901960ecc02b804d1d863af401b838704260ec40e3852f00050ec602b801f02da05bc6e08e94870f218c149885c8007032c39f821908ee1db400142b980ae027c21787a11d9d084e3c6878924360864105c3870221056e005805700023b0c150805700020ca4319815920a61a44767842f00c2166c34086f9230e050c87c83b101960c948aa820b0bee084c0ad847f034e45fc1ca415b8002056425380571d9614f40ad887d10fe21dc1a5850d10f1084e02b801700da01cc73d8ec708260a920adc329054201340ad420b85420004194863302b201840a190f900ae01342cd886111023b0c0adc26f0b3610bc19280372432209c332406180b6015c74f400b8142025c14f4003857203aa000c2a1077e0ee4194803100020564319814301960ecc051809f00b61504001815b016a084c00590372056082c03091552012151481e84c10eda484c0d3852b2069082e02d80cb0146027c3a89213034e1e5481f90348017013400583b9077e000404b820b21ce1e9490590848017066405a80cb0436089c130875124e6484c3c8879507160e1c005420b833202d41dc800101960134105915520e6086c11382610ea249cc42e873724260e1c3ca420b816a0ecc01880010196025c0268023002e40f43d2858d0eda0194410837924261d5c2088061043641fc039820a84270ecc1dc83bf00620004065805b04263c747818f23207a01943ab915504363c22109c3bf0772016c109903723fa40aa109c17b00da02d401880cb009a084c03087d50417066405a8031019609143ca820d04160e0c1c392008573115c26f421382f600c406592ea82b70ee41df8ff323fa3ff2001c329054218cc0ac8541077e0ee40a183b300063fcc7fe84690f6d000e15083bf02b20ca406583b3000611a4741815b034e1e547bb8fac82b7008c00b8377080600c43bb875d241a1edc791400389e20a841df83b902b2129c31983290766027c00f90e70df2000c288850d02ca137c7e4847702b605bc439886b0dea11148e741158fd61172001c1590c660a841dc83bf21ce1be402d902b033202d427883290062032c1d980a3009a008c001850f07f2137c870847700e6109c19387950e7e1ddc3bf863125e6084c1ca400382b218cc15083b9077e439c37c8e471c92016c8158199016a129c1948097009a005c0438f1d00da05ec43788730dea21143b58535085a11fc08a80030572430483991f321d115061dc81430766028c04f8023003e150428491bb0a1614f40b283f91fe643947e490e108fe13a40ad454189a214bc1d983b9077e00040a18541058e172439d915521cd1cee1d983bf00020284011801706ee100c8aa8ffd0e7605ec9618f228e77066405a80310142071c3c592c30eba483479145c9a10a1edc839454189a20efc1dc83b30a82151602d8227206e1edc8154541816e13441df83b90062000406583b300c21d4490981a70a82439c8828247a2fa091a2a0c0b7006201843a991e30ea2131c1dc814301960ecc02d804d207a217443d902b1fe60e1c13088dc848f150439241598652032c31982a101ca0ecc02d805900ae05641de80310772091c8c2903321c646ec0a48545225642022a2c0010142172229cc17b02de3bba123c2a10c6614e4123851508fe36643ee4247854214e41d98159077a0ee419480310002032c31980e5013e025c02d805900ae3ddc0a491852066438c39d81eb0a8a05b48aa824721011cee02d90330622420411388848a8b027c04b8023002e07ac28c873a8a7322bc1508159077a028c04f853908fe149487f45398652056415083bf00620ef406580e500b2015c46b86f5029221140e0876b0a7214ec0d384fb09fe1f8c3bb415985421f3c23e8159115e235c25d8544915f028c04f805d00b246522a2c7dd0c65056615087cf076a015c761805b1d3e4614194847d0c6603941d980a1237605642a287290aaa235473888af11b2) (ReplayFast.packedGroup 6 0x1f24184440b80f6102a92bd28907bd494e3228d24a4a31914693524f89f613cc6404c638c8a192c631524d89fe13f44c14c07a49a178c2f78c06a49b343c2f48c16a48f1914923524b8dbe2bf2923c6491a1d490e27e84f3188548fe27f84f3135d48f622484eaa47713f42798c408083010405f8084a46f1434041836f084548ce91984f309fa3122919cc5309ee336a918d23116f613dc5cf523189e613f45bc4cd7989613dc66b522f89e62452916c95709e62562547c6d3151d48ae1e083bb21bd48a669786f2a44b0d046d552238bd6248289bd1370ddd488632985610bee164290ec07b1709486e37486d0937b486c4c384fd1379486e28284ff18a1486621b869ca41f483c27e84ff12fd485e90b8b7b0a0a256290bc4fd09fe254a908c505122d483e6258505136948369068c530a0a26fa906c4fd09fe2622905c28d228d443e329910ea403321c27b8c2e8c4b18fc31251fda3fa13cc27c898ea3fb31f427f898c9b5718ec6d58e6ea3e7192439a51ef9cde38867108816a3af1114659c4431965473628191cc821f014c087513fa1d20ff22bbc577227d473e27a84fb19b1473627a84fb135546ee27a8501189146a636d8a86a32b11146ab4c3f89ea140427d8c3ea32713d427d8cdaa31f1c9c304870295cf12dc5735187886e1a628c2c5090a9545fe26e8702a2fb0a6c34e515b89f624c239ec73d107545562ac86db2529453e97686a2a2774bdc3514157899a055a6abc6d71aad44ae2ff8698a2271b8436a85d1256533d636d8cf4811b010c04646a186761a82887c7270c061a6287cc5f70b8a456434e50f7895a12dc65b50e98152027487450f585121a8a62ac6490c963152874c29b20fd103603d87390ec610324bec97d21d225e427e898ea1d313fc2828c2492fb140427d850312f943964cc8505185943862ff85c4a15b070c7b5507f886e1a7a67ac5d10de1331667a84a91989414e37485c0a0972e9c8898b9c933f12b44cf50478e0e156c31d8748a07f0a1434f503d8dca172a81ac09d080140262fa85dd14c53f2637485ca9f8b05544b74fb18a6e464c3774fad8bc6179460c4b418a1a0dbc5a04fa185ce366a45fc001117d22f600088bc9f3b1ef416b48cb8dba232a767c6411d9d3dce228802a9ed74b9c3794f4f8bd629da6a2c1cb01550cf619e84008d6b1ba424d46a788c21a963b288168c4b1ad435286a70c4a1d8427746b58e0a35143fc86b49e570cf419785909e3f114c0154f1d86c638f2784c4ad150d3c0e3b5853a9ddf178c3434edf907a1bc2767c5e31d8f1cd441e86f49d0717e42b08e829d2b17e47a74e838dca17025ebc4b109762f5a209c4530da10cae19584129ce711144a091a908b939c66768d23184233541c5851721e9398e6a8883c9cbf1cb42a84e51896e118a33ac675029d392631d8dae9c8f14ec8c986f49c6f196c6504e098696463a6e6c5cb0b8618041d44dc18096108a6d8c4b509522fb21b2c3650845369e0e18d9b83be447a6ccc60506c60f7a6bdc371084535163838d449a770d2c43048dd907a1bba46cc27f0d39235e2578c7491ab12d425b84a917e1232e2588a86915f1414731485183762142076c03701d9045621681149103177c7284311818a0c42242c6dd090921fe1df918690fb1cb4351487b8caa1a8a43bc5071c11091e0db824690df37fc4574863806a4832430c63b1b4d217e31c8e5e90bb173c6d847a1837a1e82413c4fb1af52086394915a8fff05a4013870d02ce029c20081b50009056e38680a1013e008c051840102b51f8e3278d3a8fbf06dc15047dd8e5238da3dbc0390ffd09ee13d913a8d6b1ad427747a5899e152a3cbc83f0de11e560f08e6c8f2312fc236475d899612723a3c5d50c9235f2076c45b01d90c4618881ea8e8707c4111473b8d9a171a39bcd9b0b7919de3448d9d0de919d63fb81508ccb10f40de85288c6742b485e861d208d18c631886330c86190462a46338c62343c3238c628c6318e431e863b18ad17263228ca2890b12b422184848a7314e46e68fb08a8b141c2374541818a15321cac5e50729124660a865b183511a623485d70be2286a234ca210bb6304a195c32b0f2d104e766832ba39a0caa1d8c395181617c450c43958be617bc5344387869e0d2c50a42f589220bd21c1c1f3040d0ca6368833305d715b401542bf89f612dc6ea42b98e5e1a7a15bc5ab1dd90a86070816a848f10d429442458e4e0b2c37e42138ca215bc1fa84e0842319d4054867682b30114042411580de015423c81a30e8e3caa089c6470af903ae07588cb09622322075c4b7095a235a026c6472271000602c82a1000201343ef83bd1f3d01360008633009a01640a18f6a809b045402c805700020bac31982a10652016c0ac8031077e044c201804d01d63dcc7d18edf22aa483490b8f7c81d714341d9805901d61edc7d1404d82260ecc0268e8301d5013605a83bf00b2015c17580a3013e016c02680eb1ee63e8c20b841110423e747be8073084e098410d8751043206742948fa082270ecc1df80590046005c07581131f45082e288819282b3015c00080591d1d045600087df07660a8400080eb00b20efc15f8fa281d701643ef83b91f31024e286847280c313d4222845c800720f427a8445022900060ac83290c660a8400080610416050c06583b300b6)) (q (ReplayFast.packedGroup 6 0x4df26d0c6d318ce2d6c5498b4b0e0e31f46d0538f93e228041738a12a71b194c12193810fc54d76728935d14fa1eec41f9334a5f30a341295193a5f2464a9c5c83d108e1fac3bd8305051a4e26523806114ad4e1e694823716bd4e1632985632707149c0f993818a4e19ac11e537f81ee00aa9bec2ab055a00aa8efc6d324fe2a1a837d06f028e046c0b540f181e2046422991df01c541be08c81469d8341bc760822720494dee1418220a397472c0024e619a52339c6568e6116bd4de627e853a82c300ac05581cb02c2063296bc00523fe4b5c0c653778c7a2dea9bac2d9151d398631e86d705b2398263ec4fb18f91d5631e8754a6e70b9c16c8d9aa3c323b48f088e69d6b3ad4832822720394dc60b0818aa6db143c88d802b01f211ba9aed36d142534f62858d3c9ce3064c0c881cb02d539469b993711ca12f8e9ae8b4a976339c46834b9198420d1c6564aed96e62e141a38b92837f2bb405581cb023606fa576c1d7018e04ec0c54ad195da2b425b4cb6916e22e4425a8bb096d32f8c25c84b716d14dce6108cad096a341a9b8c4b9096e300a001cbc517762dcc5c98ba7000647129b7d0971fd7418c1808feaa6db27c488a8a00a6d71bac3684b3788ba01842218b369aab142c6aa40d581aa035c36853698a1e47e4237535383ae01aa6a2c1d71a8940169a9900504563aa29b3ca21148a12ac528536582d6062a9b1c469143e30442ef8c1ca6c31c840c6535f957227c42f08af8a6bb2c7c594920116694d6e06d84a0a6b31be484f53579c1e35829aac6dd0db6332a9a9c229045a3a7270fc6d3095a387a900c347096a438a541c50b150546ee8dd9200a6a31cb4996c50b26594d3e00b802300ae01741be83dca69b076c2a9534b838215529a4d16711620fc48b85347a44a11d2637cc6f097212b45f64c6f97be12cc63a4b6396c612cc5c34be798de12e42568be698df31bc2598bd8a57f111427a92bea68b1ba42e1534381fa063403593419b0e052299fc6df15fd1ed66c3818c830f142c1b087b508ea113499f871f084610640c391710a994cfe28585550a96061c8b8841aa67b04cc1ee533b865a0eb299cc5e90bd6178c50f533783b6153299ad27f0ddd4cce27a850118854cc63838ca6942317ac508532f89b2351a996c1db0aa94cae22284f50a16054c27689410a2a0f9c2a6818308354afe95f8704a65333a427a8ca6a3931b948e451ef869617948f751c98e52135c8e453278e52135c2aa4c47813a14b2616cc4709ea13dc6164c47990a14046235325869217b48004c79888a112463c512f8a1e11ba3b0c761225d4c8e25b8c9ca6430b7c5dc531f896231ca465c6d311954c76397919f06414c6e253911ea63313dc62653178dd21b44175c56b05d54c5632a836108314c4e2568cbea62317ac530530f86b611ca986c04b06f24c26014820686531ba4194510d8c764432703c63b0ab617ac7034a8d89622a32983c4bf1a7d1ece31787b2a60b195421153038efa1f22980c7f90f254bfe2e885eb14b509c61138270a21b1bbc41e8df9902237e23b9c8190ee644328c9d1931925186626e8618a5fb041c041820aa5f71e0c42e52a5a54a341297cc4fb09e6321a97ac51125e94bde1a58c2e8993132438052478c7e491a97ac6551ac945de38391771cdd1f3614891170f9a0c12729ce530d113396384870719c94bc61079036a5df1574370865b25db083c2cf4123824604a40c652eb86c249b2350c4370d421002204c3eb0811315631f8c54a5d30cdc04a50478daa411a973c34f00c21a963528584a5cb0d3c8f752e3893e128421c8528a5c30a0c76947cd8e961f32546c6dd15194b7e146910c93b717c44ed52dd8f924b3a96dc2c725594b2e21a83fca58f0a3c34352c58be20a3c33b482f852220ba95fc7f909d94ade16f8b72a56b4a1c958c04503214aa614886869613050c58452a78a02313a952c65b19f54a8e0f885c6a53f158494a525d82a649726a7c6531a9d30fe3748c3ea53b0a0c10f529b87420f8a94cc1f325954a561d090529e131b747844c3f8742171a612cc3f18491d5622283eb096a0d1c22e84090eaa1fba948c34700c14a36325863f18511e4e2228792a50f06340c880bd01114a16222912e96f3006c014837696cf2d9c1a38b78984b309463ec4fd09e6308a612cc2509ee31f2941c6ad1aad497e383925ea50318fc3258c4c9ce7314c1a38c028b9318fc2e44d7b8a22195c0418d7a9ca3324c25d8be499230a3c12a4aed95da12d455b4be397c62e225f4c28d06092f8e25d8b6297af2b2425c8aae91ab2fa446a8bd717c531c627d8e50980313d47394be998e22fa46004c7198e232442598bda97d312b425c8be8997b0ea42e24c01980212ac65e4be398f212bc5f1527f8dbe1b6c57c527d8da62a1a86ac0bf053d3fbe04e85248a6343542988fee9543075c0c980bb02912a7e5518aa110be2a7a54cc6df0dba2a6293dc0a9013a0a7a673c7090e0e339a5d2c7090e0e2e9293cc4fd09e62af293bc36d065e0fea166c2cd0e05319e31f864b18cd494631f925098c718fc63152718c8a18fc67252538c7e494a937c63f0c963192936c50f01fe134c23a526b8ca63592934c5c70b86499e21d83a89e3b195c78e526395c213dc55f525f8e1233a292ec1c10319496e26e9162a32b1c248ca52598e6a) (q (ReplayFast.packedGroup 6 0x41fc3f14da18e5e023c6d04e3b9b6e194c2b18aed0b7a1a446ad4da1a5b603f416382ad031647b418e4c47865e00aa5f4c32f20fe0fe25ebc7550e331b4c38c4755995a1d546834a8781960442047c08f03b2010c3978653150e1c945c8c6c925b52a1e39785110112026c04c80bf05f60c7a424cb9118d91e7621488488eab34a46108c6d0eaa33b238ccc6724be49fc377883d0fd61ae416d8a868d732cd45a18b1f0f3a2ca20b0ce1b0009023e0b0808f0a1e042c239844d089e22fc8a2446b97ae12ec23546a185be2fa230aceb120c6089c80c408f8f6e194c04782151a790cf60dd8148848f026462341cb81fa05320d9c2850cfd03c621c83aa811f03c40d980810a22010c04781610ca622fc9be81cb0b221afc3628419067a1a84054917c8397023c45f9145036603c40b092210ca617342c38043117e4df492f91931ca2091c040851108320f9c6b3840122e202a421b829b0d721a7c38c93870da61bd441e88470ef63f7c89486d10db2394430a81532326072a5b4cb5f162b0b9c58041b3808603c40b0922100ea022405f8ee10d3a173472881b300052aa63698ec681e3023c0b092210ca61c342b185910086173457683e71ace2c5428883f30406450c34786970e6e08d411e80a1014a4df48a2852915522da48c98ba717262f145d984450dea20f43e384ef2096054c0784aa98b9a1ae607b82b51ca2464c35c8153031a2c240e080f126ba2aa437a88470ef64b3a35cc7b700ea1ae441e86f514fa30841468dec8d731f1c35c8b3512822d0a35cc7c70f721df416c82d70d7213bc97c8a56962b022404e83f895db158c32993830fc50a1e5df8aed1c762c520d9c1b31a0e31b463e8b911cc106ce16f927f1b421c2c63386f5151e20f463e877d1a0208dc12c408f9ca2194c3db802702c215942c880292442023c768851101020a1c121802308320fc419d81b2850f1a5c14d8725014a0a541e7816b161106ce92f9193048e0bcc0d94247977e2e4c5e28b1517760b6c31f86d7235106ce8c98d6707ce144492f85cd0f6e091c0d984df079e2aa436986f5107a211c3bd82871fbf070416f92cf0e6a189631f8a76850f137c8c9861526de054c15786d10db2072e16f8fde8367464c04085110b9a06cc30a81cb01564af43a191430d1e0a1a0d9d25f02a605ac0d984a50db20b7c7ef8ced1a524e1c3124fdfa4be1b4c3788a87107a18fc3e38ce91282329a123c529048e06c430a4ed1803a009c0448099017a02fc770816b0d3e1c8430ac0fd0319023e3298161011e062628883f50831023e3868029003a194c0b085650b22173401392210f6e05b4044809b013202f405f87db047a08840b585bd0fce1a3c3928189011e047426f8148811f359c3868615011e3b4436c8fdf00072bb40014fdf9e8a1bcc53e8d2316be31b4580820f17220b9c80f4f45984a20f442188450fd61e643b58c851ce6305451192df157139ce29d8ded060237c68608ebd0772431a6f6ceab1abb41cc1dc9078996720f43f58c85108a1dac6128534811f0abc7a4808f18f22bb484f408f9fbe3ea47f28fd3019a023a642ccdb192639cc0304c79a0c20c0484a4bb198f232cc642485b8b36216a554c5231761214683f83fc88d72aa455784b7156d11963258a3486630b7c325919482c3194c6f685f723e20114232939302c10ca6361937d1da60cb42e34161917e11940228ded1aba0ca41bb85110662158410180810bee45149be80f708d61b049348161259a1a720b0c5110cde19b40b0446b81ee0ad49a181830252038a198c5610bee194c7a286e9228a4df407b84530da21c6496b86a2865335742328ded0bee194c02287b70046009c196835d06620cac9208099017a02fc3ed86a3000a1c8419488d502d64a1c159936f16e50ca637484a10652126c15782b110a111966f685610bee194c02284a7270a143c1b6835f08d6119492080970136026404e80bf0fb61a7435186670e32090493b9287271600ac9be80d90da21b642dd939f16022d7c6948c6d1be233b29cfc6d30de620f492f8c6724661cd49cec2db05be2c529c9c36d06be490404b820326d93b068a2937d1d814e2e012816aa70b37b42b085f709be1ba49c280bf053619bc13a85c2a70b37b426f86e90ac217dc7a28d5d008a080c179869d000a19bc10f85c7065a121c9be86d09bdb194c2c68ded23e31cb4351914f25853b0607b82b49bdb01142c6858904063b046ae938d0fce37b43db9385017e0a6c04480a101520d749be802b075603dc195935f11aa114c08c91f101c54e16022858d0b12080c7608d5d271a1f9c6f687b70d3a3b84044835d1dda0cac728935f97ca4adc60d8c151446300c61084fb0e0e18fc36d85df151d3b061b6835f2482027405f869d1dc20fe49c24ded894e01142c682030b120d046ae84df271a1f9c1798743000a3b0405f829b011202841ae937d0056114c36886d92326000c9af8c211a4629f49c38b010bc237b2760c0450b1a1d0c6ae858904064e343f3869d1dc202241ae8d5d05e6001402283410f6e22fc9be802b08a61b4436c919300064d7c6108d2314fa2d7c58085e105ce3b029afc2df24be1b4c3798a8727264e2c31f935f27370b9c5ad53998c962f529cbc64b04b54e5660a85df14454e4e92f86f5150e20f431f87eb194e01846745391865a) (ReplayFast.packedGroup 6 0x4a3e27e8534a4ef0aa4160527588861202914c0b5038a49d403151fd8772439a8fcc3671a9d47ce27d84b7245136766ce86f0a3e30aa417382c0a36f194c8d4c3671c7923ae23b80eb11a212a4475519587fa195445844c58dce13123cec5150f390cc63268330a2fb142499351678a1a4c523cac7310f2939be8e691fc8f3718ec737441d80de1e6a004c0510011106e20e8723083544fe0cc8a86a27700f48e051298daa47ca6bad37d1ae9374e36a8dd2a1d3054c8db508989ee198a262c4c50df541764088584a0a70a4c8a3504b820a3b427a2c04906ed3c9608e82ad05693b46268854483bf077c3784ec784f236f2760c1c309fe14da739d13b0d31398605280a70cf538ee2de827b0b9536865eb829e997b0b9c1824cb3874e19b48294c858d821b0c0714c7d817602220ebc56506be164206cc09903ae0362600c4f523292b460c58d87028d16ee2dd86d088d711ac5684be389fa232a5b4c3ff000922f60d5816a91772da45e248b9835e062a34bc451067d008e1028ec08007000c25380230ca62f8c0858d3f08de1b1c69e8697117a000445d84b111712f8e00184a726a239440014b658cd62f5c34f4b63846e095258acb63095a12e45b2408f80d60522001c65300061cb46d0808f162a457c8b3835d21d2386c8a14b15962a194c001872d1b4234f489f8b27a51e0012591c38b19a92c5600186530e1a34f2001c8bf0d2e000a35cc7090e162d0a34bc02302161a5c210808f03260dcc1018ec102864db234bc42108e6113c8a2442186be1134239437186e22cfc27b8b248827192c31f8b2686e313cc27e8b228663199c2de43298c9618fc5c040039b42000c45e8bc5195a341c53e86d709f60dc407b8da1178a29f46108d070046023c69185e106620ca21b8c28d05be339c6948b5f0c7e2c548a343318ca6108c146835d06e24df4730858d21121d541f483ab06550ca665684fb06610a1e374841281ef158c32985f70cce2bb42de80d384f632f2001c023011e194c069800301ee0a1c07e841f0ca603dc6a1808f0046034c00182051b4222fc0c981c108421b2436685910d3a1a5c33783288d2f32cc34b86f48843023c01180d3000603dc6d08e61084248846598e3a8843023c0118193032206ac8c6816a85433b8434e42878ca60a1c90c8ed0850f356c2b283fe81ef000c6d08023011e194c2e686f5050e16342108c6701ee0ac40c981c10d2d03de6d0808f0b9a1bd4422876b1cc203f4329858d0842161c0c8819301ee06ac1504697908a1dac34b8c7c850f36842e686f50006008c04786530b1a161c27386b90562064c211828703821a5a35cce610846173437a88450ed6319c1ff833b01fa03de61285cd03260ad40e0813f18fa0f3c3688be30db21c2c9ba40d982d6063a001c0d3000617dc333869c8007158c011808f0ca622fc0018591040a080c5768341065e311c1f38d671ab64df407b8e610322082c0a980d906562f946008bfc8007368401186530e1a1c942b180d30da6023c2e6868f0dea16f43f1883d108a359c3f5876b0b1a080c211919b047a464c0018c8501361ae40ae870b05b239cc9cc8ec69cc303f48fc92ac9c774224792824909ce41724fac9f50a0227da34bc8470ef621143b592cf0d2e29826cbc4fb0a7531f65d9869798fa14ea069c0231b42023c32980d31b2e1d549048e3b000a1c9434b841f1cc21a4c91090f9231a0cb48a24e618ff6398410e92090eaa0eac10283e9228a3b0407b819302860cac9af4e6181fa064271dc6531c763984768c4010aca0d742c84e6187f615946ad4e3b8ca61a5c3928e1b07fa0d742114cbd8b8a4d141f64cb3a6be31e62fa85dd14e52fa69a28cbc8eab02a476840d38046368404786530ac61d545eb91a30536025c20f83f5031e034c0c94bd784e609e42de40d381a64512424c5630ca6199c6db85bc8eab158c38686530e4a1a5c34987199ab61f8a0dfc2730479008e287850b1ca2008c6d0850b0a22143c2788721037e1d547098330837f008c28585110a1e13c471d875480471c8432980231092194c3908511004606fc35185cd09e2143c38c4023837e008c6d085110a1e13c439086532346453c2e685f70e3106fe01181c10a22142c28784f10e42368432985631c76384c1028aed26a6128c5f48d5b0b9a1bd441e8845108e1fac3b5877b00061ae464282d9060e0b9473992cf1445036601f93528047142c2878e510a22008c285850f09e203640df875481b3194c06c87210b9a1a8a0dfc0d90e42194c0df88498bee1a8a0dfcda10dea20f43f586d30046497c288850f09e2000c63386b905b23b1a011c0d91b42142c288850f0e42023c32985631cc2384c5768be91ab6173434f866b1ca214441fc80270046128c288850f09e206fc198c00310920cc20dfc50b0a22143c37a80031966145463c82e517ae137c0df816b1e8a02640ae4c798a1e142c288800309e21bd441e87eb0d720b64423877b060e0bcc7a28bd7028a31e280fc04b0b21384e32985f71c252f5e869908106023fea06ccda1011e1fec06c92ad01fa0ab49b240d99b421fec28785111c76142c2788721011e194c159818b02d646349108fdf0d3217343fd816b07d203640a484a717ad365e3ed8d969fbf3b84409433198da32b41988cec9da3027414d4da183b23682730c6530cd2)))) (q (q (ReplayFast.packedGroup 6 0x26004838c8eff100c25143938efe4bcc1c94f9b83720472063c069018d362e1e985b31b120eaa1a9c05706a50cce1998d8a8cf710f433d4f3d8136027433e4f2384e60a6a2d4c43526b1168e2d485a29e170f2c15b4e0da1c60ee47644dd185b60aa46e84d159a2a383277ecbbb16ae0b9c57c4eb595ea2ee41738b509d1f123424386d09d0b447c57a4e8197262ecc25b8bc49cff144420c438f864a0e3a73ec01d07551d6e17084ff0eb539de3728e758cce4be2008c73f001200441c64d659b9209ec1984d3183a615323fec7fd1a6239dc1148e749a6308ac1168efc8ffb3c2c9d08e7c8f43401475a4495888a1ff4275448b9d02122c74282271e7d122e79e82291cfd10565698b3505ce2e4a1ddcb3d15be0b9c5ce4225889212020ddc64d17ae19ac34d403f8e4e06ec38182c90e4e1c34326914f0d32199c0dd86fb044a1b9c01f84950cd21e841dd8d550a5a06dc5b98c1515722c7c4bb8bfd05ce05547d98fc687771c9c0dd916f0df50c4e5b982e105b224fa0ddc64d0e1a35948a9403f8e4e193435183bb27be1c9c32686990cce12547cd803f037a06ec18983bf1d7a1a8c6e48e9f0b3234c201fc7270c9a1a6433384951f361a8c20a803e837706ec393864d0d32199c24a8f9b06260efc74741bb8e4e193435186990cce12547cd803f0cd21c340dd848b24550c4e45f864d0e4e1a64334914f0d46199c1dd8dbd1d9a3ff485993e122da1fc40dd81b721ae3e8c7e793e325923c8c0228312a593033c0b8930b25914f8e15d901d206d4f86393864d0d461a6433384951f3600fc04c8414a45714ac6b2c53d1ac90eee393864d0d32199c24a8f9b077621fc87383b91d990eee393864d0d461a6433384951f3600fc0a290b3076e427a01fc32b018601ac01f922b07760edc871522ba1ce0ed488044959b0a360c24a86fa9f373e6c87844158e1a1c9429e928a86274b0c326870d062610540444f9b8c9a1c9c3518f9b24564f7e06193dd807e01aa915d22b028a428a915d22b21d9454e26685229f370cac76288bf0c9a1c9c34c8669229e1a8c6de86670e1a3fdc05a87250a7a3724816822b0a5219940ca81bb218e454c7cd4ecb9d960efc8774f2187d601ec790521b8896486a9edc50b03b64cba9ecc6d3228d4f5e39186a29c3f1b7470f53d5888612b422f51a7a23e469c88a4d718e5a35c276cc5391db14f4e2678d468f230d9c3c853d18a0e133c6a453cf899e15128a8c4c1020a4542895c6552255496616584c89e7b08ac1168f3ca0fb1b0c36685c09f8301ec2074fb39f8216647d947a78b9a0efc3d34ee989fe0b7438581c324b136767748d9ca01f403c2cc907c8e771b0c39d53cd8cae16429e5c7070c7a141439a53c98bd21b7489b4947a792251c27d8942a79313fc2818b2ea78f2e2427f8954a26f44dc3cd531989fe13ec4c8522d936613fc66d4b9fa45a13fc27c8b9e99b3490c98c8cd8a47f48fc4dc84f919b14f16383863924f94f0e17184ff0e694f062a593bf8e461a629dec34f0f353bbe3208eeea777079c26f4dad8c8236b240fc1fd103d2a1e0d28a86a77315646f751778c7645da0efc6df03bd4ede07588de9d8f3b1c34c53b58cde1a6a9d9c7b702914ec61d3849c9f934d147e483a10c254ebe2b485bca5db1b84976501da6ca372434d4f8fa03a3e3c15d909aa75b0b9c9d5c70b05b2451a9d4c3ed20794d6619d84009b1f03540154b6385b62d8a6a8d35921c523766a888dc83f7172c0fd8d8ea4ef14341b6846c9d8f10f47634e539ca616127b6c20f24ed068e0cf819703463db2744c19f032e3a229d3c0b51fc5218e3258862a74b134423a4c7d8a16059201cc03918f93cde0b0832f0009347e36f8df4866315a41984d159e6e345468f513f8a1e11ca3c8c44b0f213cee333889e9e6f05ec68f4f3188fa44fa796c6e1041e47c2772c50d08e93b5636b85030e6936766ce8ed48fcb19ec3f2867c9db33b6479881711e75367679b81711e59347e779816f1dc934560bb8fa88b9f298c68a8a6914f2173c5384d099b3a1a22531cd091a3e299c2eb8a629a3f17442f18a6e9a13177c2f585f11a11345668f8d150bb6342a68fc5d50bce347a9d1c5ed1a294e861138f04a73f0acc1905399858e053a088c0cf02214e4e2f5891c83ff07fc11e538b886a3b6a914c19924514e160ff919aa7071bb43094f5f83363d7a017c02f00c54dd636f86dd1555037606e811c9c67141c719536d80324db2169c2a905a53b8e038806f1dc54db60138378a59b404c15d9090992b1ca42aa45318a62434a218ccef192a12dc685409588660cd404a42c5886214d2160c64f2599005616282c100a200529b2c2830449354e28b8d528e9b1d348ed44c58e5213126cac4ff1b29132637384c8a6bf4df49af802a8f4b141c39687a4a6bf03cc15a517f85961c9c8bf535d8ad60e942e34dd58daa375435586a90e914d4e08284d308e10b0616082c5034a04429a8c43507f14d0e36786c3093d4c9e07e8aa09ae71c343288d72a62b143421152f98ad2170a83fd07f0cd2138296bc4530941311e16e8734863f1cbc18f47bd8096311a276c7bd09d910a6214843121f928be3218a2e864f06ac0b14241884e0c9c1c64201848208f410084e08edf00c43b7430f861e1c92966c5630b794af680c82bb212d21a627f84fd10d1) (ReplayFast.packedGroup 6 0x3a4032875700be0ad415680631b1a42bca40909f0772428c247811d02562b4404c818d008620e2a40c1f5009628ac10390a30b1a0efc8594d8d87865204025909e848309048514191856a0ab4a428191290e3d24788803503ea1b3436186cf02da032ca448fe901620664a4191e51b1a418417e87faa91300f402b816d040e396c0ec8d4f29060a748304191a90a3c4415a81f50d861b3c7a4818b0322049c39187211f1200f40b6820703b2520c83091a3053a18148a754859e220ad436186cf02da3d24a4494850316049c7c454899e223d240b682b50d9e1b0ca429487a3ba3e22a42c3e920c2520e06580351c4e03a43b692130492410c13d9385202e214c84a5481877a0f0c8518a2b213d27be4f289ef096e277a77bc0b5015e3bda20fc72d0a121a8c20f80bf02b111e623c847b1f2151fe0db843502d6009c70d4159883e056420c547d8c92192c62c462188920554310547b8d220b02a3cc4371db551de26993e89e5b1b543208c4690370b9c40d8f2c8f634f1c3d88f2ca2ef1b548bb51c785ce471c9e354758cce44aaa39c363102951c6060815ca4471b6c2ef86f0a07f328c31e8c2a91cf488c4e248a1886e0fe2276c8a1112e234c43a88e705ce13b217bc2f704ee40faa37c673113d13b62818155088a13b416951eba3d6258aa36c44b1add51ae27e8505137551a66958a7d05262f129e3c2e705a547ae173893a964b4f1c28184fb12b12c8659084b7164946fe614863918553ffe31f8d2684d309b41348ffe85a30b4c168811123d646faa33c0db1f35037e06f8168a8cb1b7c56f480b8a1a202aa31c6e3160103d607a810300554aa632292a887df1ba41f7449589ea12525b1c63f16c541fe326907e830f133c0c3544589a651128d6c72b235915ae374856aa8c300f40094e778bfa39da987c50d261d4e9e05b93a6805f02bc017535d8dd24d726a6c4bf1a99205632788149e77193479d4ee380da3b8aa19cf77120944ee02b913a9e131b5c78446618dae19829c0c64d270147be31d91ee8f9b0b7c3e652e58c764b92205c4ff08154b1632592c49b9b1b946e6536981fe4da2973c64725cd2d963268b6486a314241a84b5389fa2d4a804c5e9201116d61f6841e8b4b10cc6b383ed090e16d42d28be8a383011c8e04111833e044287cc1d1063143b611e940d286602a45f483aa876f0114197841106f10e3e1db838ea1bf19b41cf90f89c1b437c70683bd076a3b0a86fd0ed21be0f0c76254178d7e1b343629416a8bf1424a2ec65728b70d8c20c51858e5a4612a2cc8550ce9237627e834f096e2372a2bc10527d551562698d489c8f0c0c7234e639cc61bd23adc1c30eb5514e39782990ca618143515451838234baa27c6db0ba219245474d2f9a5e476aa26c6e51d063ccca25c283243d512630f81731aa5511e3008e4e9ffb3ff437c8fe8a88b040c1b48470a887000c3074d338c861a1233dc5611e661704141867a8fef1b5c69940dd81ba1fdc23754418e62142c2aa543f86ae11b28d9c4d12365367e6cf86f0a52312e494851ad8dca46b2a1ec2e30c8a198a829c2e120a550ee39685090aa150e61a09220a06317841079030a86f10f4739525b8c02496a648c6451921419e01f8e72a09333ac0aa89d29e2b412478a824920cd50d66918d2b0cb634a287dc06d009e02bc87d44a18dd21282a19c243047a15a405483aaa2670b8c03d85052266096aa18c6d50dae2f72a17c56300064bbe1b18d4e8cfb149c270827f0cf93b1e76386a29c3b176c977476788863874413476184ee0a7c04c87ac8c430fac3b0862082fb1d9c3e38739100e05f429b542d85ca0b4aa15c0fd02a150a638582a91069509e25891daa72330849b2cc0309622fca18fd19f063d371e13287e08d271a4c34687249aef1cac6bb45ad8b5a4d9249ec2df05b624f2515c05d27210e1e1c38dc71455509619b83a89b8f371c1c3834714310e1e1c38dc6a1a310148685423817a022a623c70b188d5086200841aa83f128c1ee428183720a04178541d85ce2dcaa0dc45b01dd5066023804303213dce33186b10af9035e06b8f72a5db147c2a6481f9eda207c9765417866e0eb2a0aca230bd63032a09c2df04b60a441468a7aa8231cb46b4540fa6fa058436843ef89960fbaa06c029047a090c13f8212a81712dc5475409804a006410354078e160b7493e54058caa1cb48984d698e1a35a2a01c5f11bea0a4c96954018be237d49688230900319ac40053ff869e044a1b7c36f01254ff63589138a7f71c8421153f98dbe2b922b5c56b074a17029fbc3a11e654fd60f28552a7e7140c4b54dbb886a36ea9f8c68321054fbe0db816aa6f74dec2de53ed889649da9f5c4c11a7d1036171864b08194fa61b08ee4a7cf0d9c23886cb1a9d4f9635f86c11a6d4f8e32c82c0a7c317ac52453bf895a4efa9efc3410b094d869b08320a77f110c1a7850108b94e862f48584a6b30b7c8945311a62233da985c7210e3e106295fc7090dae4afa6dfc2851b7d4be605f804301124b0428892c31a5a0a7a979c721032522e60da88b8a593084433e84370a4d48ae1f9916f8ca2227a8a9c09b043d2e1e25884b7170d39f615783329b1301ac6c48e7c9f9f1cb49df4353886e0d4a785c32d1e153ece21e852c8b77037c07085b58b6e16fc368438d8b6a16ea1a9c27906a5)) (q (ReplayFast.packedGroup 6 0x4a7483e430b86161d0a1c9c0f508e10b3e7c98f9f1ec23e647bc8f2708b60b3c59a4343a2364d4a185c03d05e317ec009425d87de114478f41c5896e290a0d0c39b02c20e6c2dd802a81c3009c070940e806f00dc3a140b99ff602e47a94199895a12dc5244037807a00dc0094139858e0c6201bc3cd03e20f5c02b821f0506162472d85c1027203cc1eb8037190904e61eb83cd03e2048417840c982222a1c7e140b9838206848698f9f1f9a032c0b7915921020c0405c81c50f16481c402827b20ad00de1d9803706863c9c1e68f5107aa3d4c23e81f104f6456410f91d11e823d0c12e82831e9601c47ab81a5085e004405c8f39027e3d2201bc0c922b251841b18039068609ec09c813f006d04e67f08ef904923f8a064c34302720f541e683b303e2015c0e094610b12163c1b183671cb60324070814b22b209ec10f91d10e865134163825d0506164c250869d0b7a06641858c6324be0c041c9868319a62f045c18b11171e0b6c70f43939f4a416c88190f3019601c423e8217085a109c88390fd065e45c2185cf7d210241e48438f3108fa0c2a1c7cbb714222f020cccf9320d6431c86c904d21a6066405c842f00e211f439f4343879a07c4178c12d068504e609c82f11f450d0e15a821f0e860a0c83e42f1825a42ca09cc13907aa0f341d981f105e2087c8e8874305060d0c7fc813f214d0d0e2c98f552202435c884847d150e0c2e217839285e3066409c83d5079a07c47aa910121e2032c23e827b22b2087c82c908504ba0a0c03880b90e7e10bc8844139827242ca140c301140e2e6c5cc8a99280109c62aa81b10a95098e2b1946f0cf9090699e8d46844713f490842218e162d7a10dccbb1a0633442548ca883eb0e2c6ce419fa10611fc83c419783ea065c0cf8f6483eb442c7ad41ef9d123a440cc8e86834306840cf8199034a3eaa0d0c1ef032e06847b441ef9ebe3d620e3c607099106b6a35898509fe313a0d5c6d32565069e1e98d8b0b6600a46c4809b0441066e0da8856830747ac4a8412b80ee0c840f18dbe81d3145c5f940cda2a601aa05bc0570076363a059c5050a02259a03ed0e50a0614044c34051807a213a003cf4900a200dc42c8fbd019a016415a81f5055a01f483092c11b6e45647889043202e00d40bb81ef00a602cc0038eaf016e0c8c015804b213e0c9485180bb023a123c3b790ae8177029404c81b9035a20a43fd40b7819a01bc3d940079e9200dc02888591f7a033415a807d20c24b04788817722b2405c6db904300a60ab40fa86c30d9e0164713803d07d244ec097884f064642bc72d8007213d02ce05880af1d5e049c7f4407d856a01f484a86c30d9e389c05b9385017501f67a48051006e21647de80cd00de098c0d080b71e2200d40bb80b30492410c13d8db5202e09fc02990b501d21db43b8821908561d7c21790ab00fa1dfc8514037816e3d247888035006e3e240658051030641848ac901723fe4254429877723c603a40bb8fbd035604aa0c1cf491e2200d47c480bb03e609ec6da919b202e029484a82bb03063ef40bb80cb0faa18b20c1c0510257215c15a40bb9e22092482140b780a2010c05d8084806f3d247c48fe900a20ad436786c3016e3c4409590af006e051a05bc1990196388c712803502f602c407491e503361dc417e875f0f1a01f443181c7127a13f4a41914680a33d240b68051056a3fa415681831f1202dc7888117006a02c40cd9094816f060c7c480b700a23d2401b814a830701440c1818ba3ba062a0c1c051016e47740c68511007102de0288fe902da3d247578031016a060c84a819b1f12477405b419b8336032c07491e50eda0c04909906110a6456480b418380a20ad4156811703060bca08bd1ed0315014602881168307389c05d8183056a0ab40ec83210e4206468f6818c8307010c13b884f0112195c97c40bb9e92389c04d8099017e02f405d90611fd23abc018818302da0ad436786c31da6405c13882fb2129060e05e8fe91e9202ec7578031017e418405681831f1221647de80cd02de065c07491e500ca0bf41808757212a086c1409016830702f47f48f4901763abc01880bf20c202b404c809b03323d2406582b510ae3ef40b791e505fa0c041789094806f1edc05d81411fd2060c42690b300ae032c1ea83d1213e428c01b80e90eda480c909838f034e42d485887f1212a214ca259016830703940b6816f1f7a037c15a412ba512129c086830a80a33d2415a8191028242bc0938f8901960144060815d055a07d40c18fbd00de04aa003c06f006e03b43b680070c5e20e40f790168257015c01e802b0646081c01c8e5b1e3a503484f8223208600dc076901703de1f1208bceaf022e3d2401882b5055a07d40b68059016e361c0c1812b08ee3c448578d8d005e1d443a9920323c6506c84f87bd009628ac12090aa822f3d24757803102da3e24065834303b203a47de876d00ca484c00387571072405c08b821b212a36cc8304839a3a209ec84a880520850d0e7a4803102da032c07480650eae1dc43af876d009e0ad436186cf03063c4403680af005e01f4a41948120c2427c6db91590686410c6f19016816f01647a48fbd019a01bc018804f056a0ab40fa816d01d21db441c80af016e3c44830804322b236dc015901720860c8c6f148399e9200c40b68fbd019a) (q (ReplayFast.packedGroup 6 0xa8e14888b483d703ac45a82cb080623fa0cfc577112e021c48280eb00ba016402b86df033e07040a181db11da13ec25b91f30de6145441e875d0fd60f741a08f8711c1067e07e805900ae052426c84cb11c21b7c47684fb2412129c37988450ed623b40cf8534810f225c04381eb0a3221d402b805d0546129c45a86df05c2149418487cb107e1f143784525894e03ac02c805703821dba151c8b505c21b7c050809700b6016488f8f6b108e070c3bd88ed060a1364151900b05763dfa0cfc05d00b214540cf8f7c8a33021c44388b505262402203c8df0142025c02e805b00b22214151820f1ede401c23e900a88070a4c44241eb8aee2412043c577120a225c043840308ae056c0f584b711da501420341eb8f161b7c04f809700ba016402b85250b9a18142ff88f1118a0f741a0877f226e052447a81eb0a3250423c5c78b10e9149602e805707c5100e44b8875080614943c5c8b50a06129c26c911f11da21140e18f028a4b115c0ad809f012e017402c80570e9a0f741a0877f0a4a05223bfc15b01ca1e2ca0288ec880721d42bb8087112e03ac02c8057118e221410784030ede056c04f80970a4b50140f5440381d622d402d84d9028623b40e18fd6810f22d43ea84570806101c8ae86d7112e03ac02c8057010e14943b7c2b30291149625384dd120a21d488f883d2796017402d88fd11f2199c870440789b21d32043c89701d60b2c3d984a709b2132c0a188ed0a4a221c45a911f107a1fac3708017012e100c043850100b6083c2ef876f03861dfc43686051f0e37a4782840711951dbe3b7911e8a4b23b4051809f00ba016c02c88df116622141078f651faa11fc2928fd88f67100c22b874c8f1712dc6f08c708eff22d40e188b310e21d4632388dc8e9b017402b83e30c0a4d3a2ddc4ad0e9a140c2dd4577859603aa276c10502910c1e2bb8d5683970b649e340eb89da22d40e5875111da1ecc3c588c901d61b74a1388450ed60c1c43581c30efe3b02183c05900ae1ddc47688c9284e211c3bd81c1111e0c1c44d478b8ea222fc04f809709961e2c21580fd03d51ece45f809f012e016402b84d30856053c07f81ea8ea313b446988bf09b21d420e5c4ed117e072c468877189a61d46082842a89db072c482877111da22d422b88bf00b6016402b84d90856053c07280fd038213b425691db0f663e2c80c883d05761fac3a8886489db22fc26c842b01fa016402e880509da1d7447044ed916a1454276480581fa22d43eac2e105b2219a3e2c5cd07c51ece25691db107a211c3f5877b23864f523bfc05d22ba3f9c02c8f6708fe1f123b8c4b7116a22fc3b8877f0f6616c444886f3108e1dec44e830785b20b9c18347c5916a017402d805900ae45744368f671fce3f4c74b82e123aa3daa3d9c4b709f6017402c84cb0eba10ac28a80e51c151dfe3b888b5117e07040e1877f0f17016402b84cb029d1dfe02c805710da1dde07e81468ee312dc27d805900ae476c221883d0fd6117c072902f09f612dc8ed876f9e0621123b6c5b123e51d7e95e8f8a8ea7042c71c913e8ea3140c9ea41cb839622fa39fc6e50dfd072e05081cb0c12025c15188b5013e016c02c82f91202225c44382931c89072e45f84c9013e025c02c805709ba072ca2c4683a59a3e4232ec72d0d3d18d69578df28c5f141c2a5462d8c7637e22e9c6390cb61a122ddc4ad1f0d16de06d8f948b67141c9e9404980924ac22d8c6dd0dbe22422d3c1e3064115ae2b585a71a1617b460945a78bc21754605456b944229a42e98a7088f73b348fe90f088ef0fa48ff814688cf1b3436186c90d9e171c970907c885f184c2e3442b80ae18d2213c04b109d07fe270852704fe07fa1ecc2c7020a001a1e9c2e312450f4632b836d0a1a46921d8c36327990e5632e86848687143c23a432589a64f9a06ac0d508ce4702185c2e71eda379c91142f1898e34c20bbc2f102ee05c479c42f19dae05bc77c42cf980e34447d68d24819b235485b40378eea2d8a008c01126720ec460485f514cd00460088c1d274629e2008c3950762179c510400d807a07c401b80cc801300440068008843701b40398eea806f00f401b82f10e8500de01b8742816f3fb478981711f7d00de01e80b703e200dc079821b00ae00ac1cd83da850329ec12ec28d1785086e09d80b6834312b466440b7816e1d0a096c6d50dae326a088c6dd28c90436038806d00e63c1a076c4cf01c3141c23a40c9a23611ca05cccd3173a0a4c5294055864a015205bc057007a07c401b80e1000e087c1a180b7021a097414180a91ab2456416582c7028a474409f820900be0f6c34e81a1017214b4064855308f6086c88293f1220d038600381f1007a169c2ff86010b62069c8e8813f016e043401b820900be015c8ac821f1ab204e4054825d0a5a0384167812d019303243bb91e30222032c07690731fe60a0486041119e863d2c1408f38819303240888f2e81c303840b542cf800e474405b810d027e0f6405c412d88fa11ec87740db81b611fc23d90c881b7432c23e90da816f07c401e8057061602dc090812d0e860ad406d821f26be0294141856b023902de3a1803706160f4405b83da80ab01542179238816f07c401b91d100ae00f410f8343015209ec1e885bf0b6e0e6c0d08161016e0b3a1e8c1f106160f4409d8145056a) (ReplayFast.packedGroup 6 0x140c27c8bd890eb19c433980aa90e721cc43a8a94910b142c0ed888b110706343db8879a3ba052243ac873283a2c0a219c6711dce10cc44f4873963e0b9c55c44ef846e13ba064d36d01911dce3b9874690e313dc5e644ef87d611240aa8f9d09dd21be27f81aa8a6f12c429b486d8bbe3012435c64924f921a627c85051795219e27b896490cb249c27c8aac90c7218c28284ff1799218e4b684fd12c9214e287846f089e39c21bcd1a11d85028678890ab080a427a024c50f08de11d4227844d06f2012402280a0809301241bc484d855e109a41ccc0b16d6077c558454f8a1e46cc07f84d103b6153c3ef818c905325d42568968901307a42aa480583d202aa400c6dd0355035605f808a8003000406a40c9800203221c9c001072504ae000812a8ffb00048e040f5800203d23fbc0011d8d1fc60008dc68fab00046dd40d78002035a175c00105d51f3e0009316863f000418f47c58002200230bc0010c2d0cce00083328f7b000473e47b380021ef23c9c0011b7d1e2e0008b1a8eff00046ba477780024d7a3b8c0011a89008e00080228edb00049be475780024c723a8c0011cb5186e000861a8e9f00046de474d8002364a0e7c001039d1ab600087f08cc300048cf45b1800245b22bdc001229102ae00080aa8057000401545798002446a2bbc001224515d60e183908a6f145c6974535851a2d8a292c5030a022592245c50309f625b2241c23719210c1e36e84430552120c18385750af61982241c6dd08862a3c377883d0fd650a42bc8f868857355c356927c822714041a787510d561ab4710811281b3136c0ed8c948103144404080d8880f05641adc085003a45c218bc5691c7505f627a93f282f314446b941738a2e05e46f98d7f0fd205cc980417982f205f43c94037806e460a184d4290af20182168c2370f1d0b0e16c82a905ce1b7c8f88f0905a20b0a132c4f51d9d08b636f81aa806f00dc40c41eb8bd6174450d419f8e122ff20c2c0012289056e2ef92de820f000413240b7846a4f8a051c64d0d3d028645e8192813f19548af40978e12450202ec35b0e9d016e000810726fd002e39686988003000400582c9001607ac7bb80012362478202cc4430fed015e16387311c55008632b81848017002c443401f8e5e0dfa00bc7312489002e45f809f003e0004163830902c6005c265819f014614ac47091e1002e008409b800b0e4200041638321002e132c25387710612067c47683b300b6015c80d8eb304564b0405b84068043005c48284a700020b1c00584f1033e23b402c805728a2051a00bc19f00020b1c3b880170eae017402c8f630eb9005e00082c70856039402b8059029e07043b8819f11da005c468802111be209c3f588071aa62392010c001058e1dc400b88d1112a10ac072805700b2053c0e0800b09e2067c476805d0eba145429b88070fd6117c22083ef11ee083c2bb401780020b1c21580e500ae01640a781c10ee2002c278819f11da017400b875d0a2a14dc404883f223e338444740178b620704000805d00b6016402b8615214a40647588f8b061a08ac84b8fb1057611fc448400b89161dc40cf809f00b6149429a87570e9a002c00b822d0456008418881432015008602d8057200a406409b877e802f067c29a800b0a4a07043ab88ed0002016c02b80170042028418b83150f42081c2fd809710d2478429b8809107e4cd4a19409780ae016c000800b01420c5418b87a10a4a005c01082070b1a025c042871f0845028600082c70016056c02d8057002e008439280a10f42162c10340ef826e001a050c0a1012e1dfc09b80ef053d002e00082c70015101e00082fd10e621ac43686dd0dea110c3b6883d10761fac3f98827090600c4914400b8e9a101c3bb822720c20004397800a880f00040ad80a1012e005c01084068eef016c80b44078642101c14f474d8eee000402b82c70e9a3a5a3bbc535033e1ddc051809f00ae050c29591e11d651dfe000815b0142025c00b8317053e385c4274777833e14d43e7875791d64eda3a6c1c10002016402b874d058e051a3a6c1c122d6000402c8057273114d602e80590a6a1d722bbc05b203114d60cf8f628a4b000416383088a33195469644ed851e34220cfc19f09170b1c00044079c2e081a0cfc4d9033d100e1dc8ff68613000402c805703b21dda151c07b04b507ae26d819f8002016402b81e7029d03be32a874c81db0a4c77740eb8e421a7a032c5d700c9021e86e90270b32433a03cc10b0685019636d86390cb6367a000c001117d00d63849088800303ac44b80870806067c36986df0566000401a836701da0a8a01ac8b500ba016c43c88cf115a17c4a0186451b3e233432c85fb0b89000604b80a10536000445a805d00b6016402b80171b32194c30283251186022443e88790c961ff4476848b05be0a3401a807900f613f407780650eae018c7458d411d360aec8a3419f8806021c0cf85770c0a0c24468419f810e03ac0cf8403112e03ac26983090bf6181c47b81eb056621ba06dc0db1f2d100e00b8021040d03b693680ed22b90c2602e805709a6392a151c05900ae134c27641eb81d60b2c0f58406833f0b2c4684087810e03f407582a3033e0a2422b809700ba015c00b8021040e366430286530612022497986a28613050c3a642a3916a067c151828d1105)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14046224c4fa3120f6a51fca3f0bae290a525cc4f0bae28fc2568a4a989f290c2568a4e94b728942828910943714044874a07941e280c5028a1b140d25b662781c50bae25b452d41c5838a297a627c5f10bbe33e425b8c9e984f177c6904c118e0e29da537ca6f0be2177c64f84fb19f129be53785d714b613ec51f4a6f94be13ec5214a1f8c7e346a2eec5dd0dda11a450f85df182117762fa85ef0bba29ba468ccbb0be206660cc88d0981324842ef89ca980f130c94d46218aba1882602c0f51da120ce419855097ef00641b9889d8b9a075c2c886cb0d8a1afc44e4bdb8c7e1cd25ecc0f9227d236625b84ad186507e60fc937a847f08fc13988d8978f24841708a12978317343a8878b0b212ed61b3926c973719a476d4b9599f6177c530439386ce134c1c9498f8da612dc256898f226630ca5c3cca10bbe291a595cb2b09622cba5b5c6dd18f52cfe1e6800d1e652c6e64984b118f52c365c38b95095a2e224cfd281096e4a324c7c99f131d2c0e20d94210eaa4862150c08525820a8254cc1c326f10e4e2e681d70b221b2c2b38392952b0f6426f4a878b9a00ac3c5835d202929e6a109187083529c628b8cfa803f0fa400f4a698ace03d251ec4c127d928de63c939494371c1c70f4a19868e192c6ab4a1185b62c324dad28b0d3124163248662886312dc482843092df17442f592ff12db12dc51f4969976a177c505493d85c624f24b3c029003a081a491c505184d24162ef8a3c9203079c99748ff85b62d5a436c86d14b123f647c8a6b0bbe343247cc5d111ef17ac539486d8bbe33ba0f5d00903d640244368a188403080428e45a78e5e19842d380aa91eb19b41d385c091e31cbc2e68661276a02aa1adc65506b6107a448c72f0b9a15349e088b503aa19b444848ed89f6140451448eb81323fba472c66d0b81238632686670d31237e368871d08dd237652385eb1939233e46788d10bd6234e98f8c8891a328dc2588a3a919f43dc25684b727c1233650985eb1771232e32a841e91934f740a448c7921617ac4a448c597d612b45ee48bfa82a17d445f48c389ea13ec59f48bf8bd229aa45ec72d0caa1a6245ac72d0a824f5c2a548b38e5a17344564555a3461552456c655230a1fdc0ef489d8ffa11ca448c66f0155221e336839f0b89219e27b8c3290132024055453789e614da3c2c7850bd6178c53d44178e16105a42cc64b226520e628184f5135920d612393f48f771c1c68947859a2e17c45354757a632140c4da454f993217c451e452585c23b52245c4510f9d05d6245817512cd12f6434886712d502ce29280b3178d0c2616f81aa860f0124610417b897a51b20bac48b09fe2f6a024cab9009205d40bd8b1f11360f644bb8c0d0dbe1b4c5f28503060e39443799407107a1fac5fe844506110c1e5f28977181a0c1c25384ad17e6079c0ef837517aa0d3c41a81e700ae0b1c9768757036a3eea183c30705ca015a183c9770dbe0c1c41e854f0ddd0c1e3dc883505a505d60bd804910e60c1c55c8313163e30344bb8b7302ea300c0e1878482eb2dcc4bb86df033e05d425387850382077c5ea86470a0a153c0d54785906a471a0bacb7312ee1b7c88f8d9b107a070426887b903be0b4c5ea81750c8e501a0efc72d03bd0c1e55c86df060e05ec18986d30092067c58f8c0d17ca25dc5b984ad0a062fcc41a93c70f761de441f87850e2e216467a91f10c76173460a820918361ba473a483582aa2ff2183c17b062621cc0248ab9060e25dc5b98da718050c1e55c88730e5a1b7c18986d3033e2c7c6068be512ee2dcc2818d9b280e0c1c0e0864717e62f5426381df8a1215520bdc17b07b2077a2a7c5eb144501460ec80fd058e01440a841df83be153c55c470583b203f41638051028d153e36f819f163e30345f28e51180613ec379883d082f0b6c89441df82f601240ef872f0a9d077e0bd804915721b7c58f8c0d17ca0aa4382850b0e5e1b4c0cf8d691446306c2f5855b0dde20f441a844517f905ee43980491572077c58f8b7302f6105c8da9390882f0b64287911f1f4220f40e087b921d20b4a0efcab90092067c58f8c0d17ca2dcc16c81df1ca2300c88f84fb04cb44a441e41df8a161cb416c86d3033e35a460d863b03be08b488987170bd607f43bc82c283bf13d45fe417b8e5a153a024cc21002209941ec8ab900922c7c4488873082e129c0bd81df107a21620bdc87305e609944b78839020a184c0bd441790e62ae436f8049163e2244377883d0f720b4c44381df8f720b4c60f897716e63cb40ba81de8093004413283d9157209944488b1f0216143c439889d094e11bc1a1804910a61b1c20b8885113f1ccc8a1489d8dbe143c377883d0f720b4c0a9818d03823e845b9489184ca2c7c16c83d916e5223e3988e308e0b129c44b42659842004444e888f1122099458f817d2862067c6068ab9183e2ff472889770c8205543829265285a015a44ec88f11372c7c16e8976911f0044610889511220994163889a84cb223c5f29431033e307c1328bfc911f067c5ee8bf709ea223c554489b894e076407e815102960fa48ee9360912f0784a20489585b62c7a443cfc517ed05f60be888712cd216637886df157105ee0e08f4d02f605bc78c8fc70f6e21640a448918c26004443982f321ad223e3248645181120a64148966910f) (ReplayFast.packedGroup 6 0x24044be436b8a0614044bf435b8e5e1734895887b0cda0a64330835b1cdd07a61b5893d003e07a478e8c6706d60ccc08890df236e194c2e6925f0f521cb443e914f0ff60a6c45a927c8f5304443d4927d16360664146898e916b129c29688b486d707a400f922106d60d6416388cf84061dda463c2e7082a12dc5a548b3a4be447c41e93591ae5224620a84b715dd1ea63768aa50dbe3a0493e41e991ce007c2e681e90f521cb443e84d90d3a1c8c336866f265e09c40f280aa83d30a244b981e9003e1b4c49e88871122136445988cd18aa451a443ceb50bd6233431282e713e11ea60f4893d12e61b4c46693110c4a221c0e187a91dd20b9c14689f081230414048489183d20a2436988cd2622189477488878c92201631f8d128c4b28042f58b508b4f25cc37688bf0c7e2bd493e85eb13dd07a616383d90e5e17342d3862506360c8434e81e90cda1e4a312c805118e169c00f88051a8e25cc31288908b4f169c00f88050b9a456444386610176233c62288c785b6231a622c8051a8e189462289209a8f24242f58932900b0f641718a37100a0b1c312cc55003e1cbc895866d0c4a0b9469746258da618942f58b511ba2344a402c973146e007c36985cd0e6a20f46cd889110fa1a74391866d0cde4c6c3978d4704e22012448c6d30e6a20f439785cd058e4564443866103aa0c740de931b1121366e6cd82c70b4d367695185768b4f007c39785cd06360c848e881af110e1a7433785a69b3728dc36f8973003e0b1c8ac85cd110e198405d8d9a86b7195420f81d5232a0d6ca1d4d9ba4fa233e2e684a7119e1ba41d091730b8d364e4eb85eb1515239600e80848b6749344dc40918e5a16cc3d2850704e24f3c6ff809105ea1b0436588e49b1f1c1c57e4abb8c9218fc64b4a5b94b62aec282892a94b7140c28089289437296c2818a1a99131ba49fb4757a6321d5c6444d8986c2313c8b34d418b9a112c1d0944507de338623381190f9d311636f85eb0f7649f2578c4b711b928de4f885eb15e925ce3838f4f0f7522fe57885eb13d5007e00f8a36913b070c967487f8c7e2aca438c0fb1139218e17189188e83009c3bb46bd8cb21d02359c4fb24f9007e35e819f003e1bb42e688bf060e23d443f8d8910c6301425386b30dbe134443892b724f9218e2e6801f0d7a1bb445f830710fe25cc00f86bd117e362443186ed060e237c0cf88f506264dd493e8bf5894e2ad608285070a8a10845e848df8a0e515a431cd890d7a0c4c45f86ed0b9a007c183887f11ea067c36988630e721d8c55a86df24fa237c9b24b53840615e246fc4a70d7a1bb41838561003e1734374844b23220dcc6a0810511bd2ad65598ab5124e2a9c5a98aae90e333844388bf4980b143c085842108de2f46227818492e725cc2f88c4492e72f44282897296a701ec5a983eb155922fe35e801f0dda173445f86530006488443f81d706e6351410185791b120c4c1998c0526ea1bb4001819f10c64e4493e4d458c7e192c5e74c45921a141450a49b1833e300c9e18976930b31144c284f71361311628284f918891af635e8d4499df41245ae487f8ac233423d3c7a710fe3b124fdceaf077e428a35ec01f1b1e22fc39685070b9a194c0eb922104061c944fd80f50d7a37fc6774abd8a0a13e455e4d8f917e17d46c48d8f096612ec1998a489b1f22fc3768d89003e17342b08cd1000624f492f83330222319c906927c9b1b1d5434e4d8b935a13dc4bf4c4189f231026c4c3d9003f007c6c48c1f0be2288a588c2df05b62c426c4c01f1a8b17bc2fa8a7a99fb398417d49e399fa2ebc5758d591691276e22e842a91eb191431f8c168d67276c55a44638a0614044c2401f803e291c2fa8be4803f007c45f833308c612e42568bf288c722fc00f86ed0006118c18985f5178d118e45f801f066648841a086ed0006118c2fa89e288c70444379883d0fd6118c28189208667080c910804b0ac217343748d4111ea0bcc79b86d108a60cca231c46308bb1acc22e446388563e1c31f8a4c803f118c5f28463003e12b45f985cd117e194c397820313f64884025935d058e1dda00fc8bf08c648841a086ed0006007c4f144ef855213ba4f1cbf30b7625da00fc5cd117e194c397820313f6488400f804b0ac21ba44f1935d1a8a35040c2840108a61b44176800f04520bba231c4630bea291a600c50322b5118e2fa84b913c61cbc45f92210682194c2e6820313f633bc36186bd0e4a13c41bf8289058e0ad407284630fde08e453b8b63140127ee8ac93b5043d278e2e688bf0ac21ba447a922100960d04376800313c627ec6a08c01106e0ddc79b91d126b93006329835d0802107a4fdc8bf24be48841a086ed000639bc53b86df13f60b6c31f927c93f7242c4fd863f05c630024f1c9eb13ae18fc16d8c0113c535fe25984b918e535d6396887a9ae72ee46898b511ab308dc8d345c385d6170a6a2c66d074e1712697c72f1a5e0c6a6a0c5cd08ce0e943b64d2f863a07443304d25826e04f418e4d1186ba4f3251fca3f0bbe327a685ca1f0bbe175c88c4d03a37e190c81f4cf58086011c0c94cef8ac23ccc1969268943f191450f4b03a5de0d8c2b28b0299c313f42798bcb0bde3112668c36d279932563258b82990b0f7c04a92e91cfe106c04e808498f331e464784fd185531e627d92a698e3)) (q (ReplayFast.packedGroup 6 0x2a4435e929e8ef328c42ef8c5e88e7297c2ef8cf8835b014400f8367040608142bc8877035a173449184bf12de129c2ba877924fa1c1c3f641ad89e206b432b847292470d9c2388d370aca03d23f6c05114ea177c68d4779803e0d9c10282030af221dc2ba80510b9a158478e8d37035a129c4f6457580a2007c6858f1d18c50e3e51885eb18ad0b0e52785eb198507f62c98051003e1b4c19f838f1e3a318c2ba89130fda17c46088a1b0e2e1de450381fd13be29048f489f683fb1b4c38b877903fa3c244f082c313f11fb600f8051067e0e3c48985751e3a4cfc672846318c61b4c38b927d0ef21fb2489c5cd043d1fb63f684ad19462b3c2a78b8e8fdb2b6c6668b9923d22cea1c7c38f0eaf17c42f18a6a871f007c028833f0aea0e3c49185030aef32642f58a428aeb13642e682c703ce015c2ba8c0701a115d602b82c7111e09dc034829e81a3053c0688f9a871f014467289bb0b261bb4369838f248e1c5c0fe87791a2e17ac52182c313fd153e8f48b32867f007c2e6854f043e0cfa205c29114090cfe00f854f040a283c52585f11e3a01442e68c630ac21d5c3698575058e0ad407280f3040606143a8839b0aee0cfc1f38c110cc61ce43f6876308164f54523440b9226289c2058a48941f173451448d18da6198c41f91db24fa1b7c4f0457580a2007c2a788d1149617c478e8c630eae1b4c52c87cb0cc61c1c52e891b0aea283a52cc83f23b6447c4f04a4b803e153c2e68a4b043f4a7c64482830406087a525c05112de32ec00f854f1e3a318c3ab89ed99ca49f22a7c75700a228bc2f885e314b229942a789e7096e27b2517c75700a226ec36f8a370e0e0714517927c838b05440e284b70bd632620a8c15119e528de0288d0f0bd629d2517c051248d28a6233839b0ed924769ad86d0923324742eb85f1123128466c58a0d8a0a31024f7ccc90bbe293a4dbc73106a3079c1a8497395d612dc5674923a726270a3abc051003e25f449189731e3a178c3ab492392e6175c49184fb0a0626da491cc8b09fe264a231c463124527b636f93c4939318e4517491d923a177c4e4496992d227b24ddcaf30bd627b24c8c5eb1a2d25fe4bf85eb14be12c452745bb869e16ea4c7c05114c525fe67984b1198525ce4b9899709fe323a4b9c4fb0a0626ea0d0ca4b0bbe068464f496f8dba1b7c56d49698bbe2bda4adcc390c7a33320a8c5eb14bd03460a880d1029d248e6158505132d239e2bc84d308de134ca1f80f491a72c6c25b93128c4b1b1c39240c783c60a6406345a785be2842218c2031781073618d831d039a19821b5c36b0c490c7e87b88d280a301442e685a7063e194c491801f0b4e0c7c4ad88e718ce309492f80510862477c47f85df05b628024adc6530a1e47e41b38bf70d962f643c549238e5a002c43e8e73087a1e547ef490f8c7e3172480c6cd05560ab4478c7511a9d239e18f85a70ca6014400f85cd0a220d8c9778d7b28b61b1446ec6cd119b1afc438d2ad189e132c0a28c849007042c98345a78b9a007c02885a70e5a0c7c1bf865300163f7c396890103ce1c8c2a994370015189649189908b4f169c00f831f10e2129c2e6801f0b4e0144401920d0c49231e16f82e312b5200e32a88030a1a0d848b38423012a495a45fc9690ba217ac50648718b9a194c8fc81d714d24f9a239c87108e522d665084b719f522ce17182df12b921b657484b71599214e8f48b4a8e8335cc57a45a780a210c42d38051003e173418f874105422c0a3a0c97d0c490a8602182a088632e5425b8b8681bb25bc376843101b9169e00f831f058e169a312d27f0de620f492f86d31812319c17187348b4f194c10282030e822f0218fc05111f9066e0cd81b51ada0ad206ed2ff10d9014600f809127b6007c048831f236a143c2e68051094e362408588530b4e00e405e809901ba05222d3c3432482214a028c091063e143c00f91b70b4e042c983811100a21bcc41e87b918aa497c4599311146e2334312927d23d2490a448c2db1615014600f8091063e46dc02845a781220c7c975801e863f024400f93db0b4e007c78e8c25063d221e562850115a51ea620a8501158a2e141738b288e0b316c2808c9c8b4f007c04893db063e4c4427d88dc87df046c1f7435b81760c740de84a4863f024418f93db003d0cce57784b715a50c7e18f835b24be169c4cf87a906662c340cc82df051a4f6446388908b4f0c7c1ad85a706664e7408886f3107a497c3698c670e69169e92f8c55110e169c36f88b324f906e60de81b909390c7e1ad8091003e0c7c382865321be4884478835924820734101818500b64dc22b6c56d0b8d22ce16d86248e0b0244028801e863f026c04c809d03ba0bec18f40518e5e4b6c0ec82c70e0a014418e84cb28cd1ea657893108d5f0b7c16d8a7e86b70d6c00f8f1d110e169c46687a92621169e36988bf1b26371416d86af0b4d1ea646e84b711650d6e32a80910e5e2e448a142f985f2266c280898885f3140c2828c2e83d3300456484ff125502460f484f1003e0be48db835b0f52133c2e6809086b7173432a836122ce108c944918907bd0be61ad81e909e2007c2e688b50ca63c7486f922112fa1cb443e914f0ff60be479b8e16916b07a4473850311b90d6e1ec835a8f53483c2f58223844628a427f890e86b707a4278801f06b6) (q (ReplayFast.packedGroup 6 0xb14888853b1dbd0b16162851b072a1c1c36f863f246249f229dd26d068220443e3879b0c490b1629d8c050dbe007c377883d0f8e03fc29d8343068244dc31282c5175118969758bb516fa2ea45cb8e15174114ee2698bb3058b143c00f86ed0a36000c39982c506da195c3128d5e8a3729645dc439586da25ba162c6df0dde21143b588430e9620f43c087150e2605b416288a511562ddc4548b83072a465c34286890a76146c32f48a58a1e03fc9bc81c1032601d4207834112dd0b1645288a716de2d849bc8d33251e1a240ce82c50cbf197c8fd4a598dbe293e00f910c949745dc57a40fba4ee0db407d8ee4947f282451dd39b0d41282653a89fd052232f2502c6a105ce2cc2213c753084d087e2fd821e93e7282450289f3146f0b6c4b949e3971e2c444f147538ea60d7c0114a2f8c7e1492513c35f0ed90426302800281f3042407c878a944b089c82f44278216109c3a947b18f62072a507c4ff1551281e27c84f71311278e383801f13c627fe31f897293f318fc0d549f7846e2c1a4f7c01f264206aa4f6c2db1609276e3258501068e276a4f5cc29006a32024f4c63d158527963838a5b17b5278627e822c925f2af44948035125d277e31f93c28f6305bc9b9436f8d9e0dba024c6ed009115ae16c87b0822712dc08941eb83d615aa185c6db0615277636e946292bf1aa44af49d98bf64a7a4ebc5fb191127263868e4081b3142c06c42f18a420bc24e1c5651a21086e037821a825b1b4c09649bf889a4c3a2d2c3350b4926ee13d90ec8c471c1c31149918daa3dca40fc6e1103d263e02791d892ff1c54723440d8a0a10324b9c4fb281525a62fc944c92bf1c3c9fe495989664f224aac50125c9250e17182db1285254e17182db1295253616f82db160d25261718958926729fc16e892492570b7c16d8b0e92330b8c4aa491385be0b8c4a9490b85be0b8c4af48038dd21b34401876c91db33643cd923b19ad23760e7818c90ef2a3c1168ad686af0d5c43b48d9958a141449d48d192c614145c24839997620e2461caeb09f62b3a41cc9e309f62e3c5678ca31ab22cca35ec6bd17e612b45f24803874a172a3f6c9c509f2337a3c8cc8d09fe26523abc83919391af625984b918f51ace4a884f9168518c691684f309f226fa2d9c5b30a0613d449745b3958e13e4495457d926613e4571436f855603d41b7876c8aef15dc8e78237118515de2bb8237165a13cc5974577a49e32322b6c7b9038a3b544a8447388e626bc27b898288e713e42828c4288db49342d9850518990d5e1b4835701ea15e49e742c3822206aa114c6d30cc606ac3c186ab0dba1b7c2be8ad8844713c40d0c46d08ea113407a41518452418a00fc2c304460544028801f08e618c40d04473803e088c161815100a217c4318838f85b60b8c48542c382a2014458885f105be0b6c4f9422380a21bb42e78757044617ac0288a7a84471d5c0288151003e2d3c16c82dd176e1fb44e141fd85b60b8c4a441a185c60b6c4a6415182a2175c2f881a113d206842398d8f003e0e3c2e6805102a2175c2f8822305863c740fe856d13be277470f89e088e70e3c00f805102a2175c2f882230586068436989df13ca27a44f584fb03fa1c1c35d86310472275c16889d8871f088c1c7801e867f143c40141a18342088e3ab8150834305442f88c1108e6007c19f91a90e461e442e683671e3a05442eb85f105860684102896f040615e449184a7044617c4468447388e605442f88c108aeb140446c4473803e0cfc78e81510be2068423988ed147613f45124473803e0cfc2e681510bae17c416181a10dbe1b4c39a883d04061bcc0cc839399124a7494f433f803e0cfc1c7c39309a604143918d48867f05442f88051003e175c16181a114da1c1c36f88dc858718e45368f1d139107166538b3523d22e4a0d0c01f034206b61b393d110ee03ee07d844d030906860a885f10bae007c0d08a730a16076c07e818d111633d426c8f1d122602246c39326834305442f885d703fa29ca0a8c05102a226ec02881a102a2007c4b481ad176a25cc5758f1d158613f435e41ad834206b419f41518aea11cc0d08051003e28dc3838fff02a21b7c0e280ff236a51dc1618be3071d07160a881c50d6615da3f6c0fd0b9a0b1c96d81d908ce283c1d0803d00862b422bac4730dbe0684028801f0b9a15d45da87ed1e3a31e435e821f19751fb60d080510fda1c1c46eca6f12da49f2318c0fd058e4b6c0ec82ab055a08145e0871f0e460c74190819304ee4352239c6df0342014400f86d308e62374517810528ee33944c286310e6a20f4379897f28ae1c746a048dd931e11ce0d081ad067e1b4c2ba87ed0e0e014448c81a108e613fc39a883d0dbe25b4379467b89ea31c22b6c6e9074219ec9a641a18342237c0d08051003e1734376899103b6142c46e85cf0dd20e8467a8207002615b246ec0510342007c48988dc932307f402888dd984e29ea0d0c1a100a2264453d41a180a24cfc00f84d90aea068407e81db0a1630140c6888b19ea361c55088dd1e3a022246ec1db003e136402885cd13de28fc3f687071c3e1de41b193cd28be195c8a588dc834301443698575035a07f40d08919147e1fb437985030e0e49524b7c10b227e08145a946bd80a215d4672927d00a2339400f85cd0da61aac36f896f15f6) (ReplayFast.packedGroup 6 0xdc68f48b208333007c1278035236a0c9436f8198864b253425b82c585be2242111c7070c7a27820ccc7070de2066441e84b726ee088a127c0350e0e1b7c00f824f127a0b144be8c67151d0b1638386df003e515c278863f151d093e12780350e0e007c8da82df14d10956383863d0a0208b2127c7070dbe007c31f824f242e24f4547424f8c7e00d438386df003e46d4377883d049e2a3c1118b7509fa2e22127c01f0dbe1c1c01a91b50c7e146c4f986ef10861d6441e87810dda1c544a689ed04aa2c4470e85a7043e4adc1a3840f049e342212ac0030996087c30285a7041e1d0c81d42238da61cd44b9850116f506663838b8916ea18f427e81aa806b0b1412a84a7006a0664284822301f6096c04a86bc84b7076c07e888b031a361c45393b284470b1412a86df003e1bc441e870704b60b7c11184ad061228bc4d043098e0e18ec6d584590355088e1628255006a088c64e86df058a007c12a803504462aec6d7425b803e0b1412a80350332129c36f86f1107a1df40ed80fd1116077c03a92472825088e0cc84a70e0e1b7c00f81050a8a4fa477286c7068236ac3da82df13fe08b4a0292468333129c36f801f0de2211c3bd883d0f721c1c11180fb05be18fc8f48199045a4b3c2998b2f095a2ce2111c6df0446392418f4223894e1b7c08293e91dca48944f740358c7e0b1412a84a7006a1d0412d8bf505be26aa01ac2550dbe0b1400f86f1107a1ee43838035133e0b7c8f4822d0aea2caa01ac25b04aa129c36f82c5003e1c1c0828c0505be00d4531820306ce0c941118c630355096e12a84a70dbe0b1400f86f1107a1c1c62a825b06e21d041c8830906d6381c50d439190221c1c29283908e83076c28580fd0ea6222a1b8c707003e04144c58507268d096e62a86df003e1bc441e825b1b5e0dc21c8c4ad072225ea2b6cc9d095a331a1c8d3bd1341096e36f801f1b5e096a1b8c6d31df60b849e589e284b71b7c4f78877063d05fe4cd8cab0e221c541c8829102fe096a12ac7410e221c5412a83710dbe0b1400f86f1107a1c1c6ac856c838b1b7c00f86f1107a1ee40e24741858a1c1c31f8da28613007c94683088aef1ec49ea425584aa0dc436f82c5003e1bc441e87eb0f721c1c0ed850b01fa06340a981cb0aee22943a0865710be1ea441c83e71cfe0d0459b485f8e2215dc12a81db01fa142c0c688a5111601d436f82c5003e1bc441e877d282520e636f801f0de220f43e387070f5225049388da28f531b7c00f85c9061115de16286df003e1bc441e87b904aa076c07e850b031a054c0e58d8706e2211c3bd87070dda15dc453800318c6368c38a89f50cf60a4c3d483048aef09540ed80fd0a1606340a983710dbe007c378883d0f8e443462d8cdf250a327212ac37104aa15dc8e6801f0dbe1bc441e86d31336197c6494577803e095436f89de84ab217c1b886df058a007c378883d0efa1bb43a08a6f10e220e438887150aee0a4412a48718cae14440018f1d06c64bbc480860528ba1bac10286c510e129be00f82c50dbe1c1c16f89f894db319c0d5485f86e2007c383885f14d318fc612822c90bf0b7c1624371858a0dc40828a6928ee141c268847506da007c36f83411b563b443638707280a491c3da82df0fda06aa3dac507020a076c3da885e94d3007c36f81050a0e134423a83411b563b44227844d0e0e06144c5c8ed1422007c62a830891db141c268810503b6064c3a9c18d00724d021b8c1050e82024c16286df003e1d041b882df0e0e48344fc43718dbe007c378883d0f721c1c376875312de30142878bb516120db4001815318c6072c1b88da28e831b7c00f910d0e8121de00f86f1107a2044383926d068236ac476887690531bb44c584b3105126ae00f870705f208b201ac6df0de220fc41e87070da618f49e58035045a13f44d54a6394c612ec2598c3294c72f242588bcc94bf31dc2598be094bb076c0ef40958cae136478e836328be457c04a928907b919ee33d8c2b09ee320a52cd4391f0d23166bf88c493ff2844a3b80490966268427c8cae92ff25fc68449ef93de32dc25d8bea93df12cc60649e3989612c461a487798aa27ba162c6df058a21dc31689e30e0e007c378883d0c7e258c4ff8b9292af13d44ab49ff85c63b524f1c4d1156922ae329872d0c0a21f48a78835053521de45582c50dbe2e7c31f8707003e24f443b409386da26fc5e8809291570b144558b250dbe007c4efc7070c7e232649e81aa915718b4342c10509a60d9c2388ef517a1197e38389de858b0b1438386df003e1a14316865f0c7e06ac27a8ba69153270c0c248a781fa142c0ed818d032613640a4803928be154c0db9234914b1954a1d8d3d05e651fc002485f8a16076c268834315422322342c2c503b61b7c00f86f1107a1f1c3b4862d011e197c3428b1501fa2e7441e87c70fd61c547c3834110be195c285818d02a610641f38941174d217e38a883d0fd63e1c285818d02a61f1c5b3928517091a1628581db265e136407e8193031a361c0a4803906c6517c78e83e717864cac42f8ba28cbf2e4c047c50b03b603fc2689455031a0d0c6c383731542023a316c6df003e1bc441e862d1771189636f8e48858b0b145d9453b8e26007c37788430e961c1c4f18689051e27ca162c01f0dbe0b14383939d13fe2e4a162c6df003e)))) (q (q (ReplayFast.packedGroup 6 0x18fc5544161806a058410ed27924c50586383803502c2007c10e8aa90666007c01a821d0e0e058455484a7020a0b0c6a583411495087610e803504530b7c499421d838a007c01a80fd02c21c1c55483331552129c8da8343068208a20e2c0350d5d07065738aca82ff0ccc55441618c7618f4560403582c207040bf8093006a4ca20bfc161043a070401a86df003e1b4c378883f08e603f419487110e2a4ccc4f54161806a05fc0b081c51216494436f801f0de2210c3a5883f0da6198c88b8ce482c3070416280930dbe05fc00f86f1108e1dec10e80350dda14cc0b0809518de273c29d8a3b0dbe007c378883d0fd61ee44fe857714990b16633803506de242c162436f8dbe05fc00f86f1107a1fac10e81c1006a1bb407e840f06521d0425384d90006318c16f8da30e12067c64089db18850ca66ff808e843b070401a836f043a11b4049824b8f2213ec28189b8843b00d41b7890b03821b7c00f824b02fe1bc441e88470f721dec0498395045a0ca410e8b4686531b7c00f86f1108e1dec19484b7139e070c967937313f90ca64ca889d1481024e0828092849700d41b7890b0dbe007c19486f1107a211c3dc877b04960e5636f801f0de2211c3bd870b12962d1c0e192cf13f90dc60e18d9686530dbc01a832912161b7c00f8ba503550dbe01a86ed03821b7c00f892b038a0dbc3788843108e1d2c3bd8cd90a66282435082e7222e2d621b7cbad09f613f45c683951701071601a892b03821bb436f801f038a1bc4423877b06de14cc51f436f8dbe007c37888470ef620f43dc925f049708b4209821d85ce087488a41c5806a24ac0e086ed0dbe007c5d281ab065219142998bbc838300d436f801f0da605fc378883d108e1ee43bd836f121607044e081c5169a0b9c88a8c47043b092c18241c589f233720e0c03506de070436f817f003e1bc441e88110c92087427883710a8a140c0e2421d806a0dbc10e4371820a13449ef847486df070436f817f003e1bc441e87b9006a076c28580fd031a054c0e58b4d02fe1b7c00f86f1107a1ee407e81c103b6142c0c681530396222c03a877d006a14920e0c6df02fe007c37888470ef600d40e0836f138233c40e192cf14c9087648586df04390dbe48586df003e1bc441e8649247e007c6e941c18dbe05fc00f86f1108e1dec41e87b9006a03f416f836f169a1eec17381cb222a36a41828153049607040d584f103190dbe01a817f01fa1b7c00f86f1108e1dec41e87b906e214441b784830a8a13ec5a382e7039649746d445458dbe007c37888470ef614ee5028a40890705fc16f86df043a1c3c241421d803e08721b7c0fd06e2144436f801f0de220f43dc877d102226fc1b792ad2812257c24187110b0a0d04738847500ea2c240a981cb0a4b39644fe44838dbe007c378935910790dc662a82df19b20b1600f925f0459093e378883d107e20444c8421d92be06aa0e2c035139d066682e883c82ff2efc01ac6df003e1c1c01a8199043a1bc441e8371049e28f40e2817f058a18e429282df045a0c2627a89b2858b00d410e8371049e066451e81c502fe1b7c00f86f1107a1c1c4e992510a4905fe36f801f0de2211c3bd883d0efa1c1c16f85c902fe08b20e2c19906e21b7c10e801f0de220f43be81c503b6144407e819300ea4944a0941c5833200d41278a3d06e21b7c10e801f0de220f43dc8707038a0c2431c85450c721b7c192897f05890c2631f853a849f08741b89247003e153c36f86f105be093c41e84830612293a2a7c199006a144407e854f03b6146e28d818c8a9f00d410e86df003e1bc441e8371236a491c3dc8707038a0b7c2a2c97310a514ee36f801f0de220f43dc87071622153c4b991e91691120e38385251389093e0cc80350dbe007c378883d102245441274371843a007c0cc803506e228f4241893d07261b7c378883d0f721c1c31f91e9128e08b2241c19906e21bb42994371843a066401a87070dbe007c1b88393127a45444fc86df0de220f43dc91e9128d0dc631f803503320dc410e86df003e1bc441e87b90e0e120c312932112e647a45a24483806a46d40e243938caa0e4a10ec199006a454410e863f127a1c1c36f801f0356101e2038b92843b18b40cc80350a2203f424184c703b6063444292ed28be1004178821c89071bb40cc862d0a6618fc01a91510e0e1b7c00f89f30de220f43be85450a7625cc5858483175d14ee01a819922a21bb431685330dbe0c9429d4545971e25344fb8c908a670814288865700063c741b1860512024bbca2e86c51199058628484c70caa077c396918505e60794392851f269223940b0451b85e21166a04816a880f140c4ab4393898e14240ef918503ca101c9a44371898e297212ac5fb0725066601a8199081e0dc412a8c630e0e1b7c00f88c8881f131c0ed850b01fa222c1c8c18d007221e21b8c199006a237c1b8893d2376007c3838c6704590dc639684c72659095646f82f8849f460c64e4223a7b6000a0ccc0350e0e007c1278199044609544cf897d0459095600f825509764a0411684f128ad095600f810528ae13c41168c551a9a3512111c6df05be252425d84b706262464225810526a635341a08dab118d066612780350dbe007c8da832503321bc441e87b904460e4412a8370872347a459742238dbe1bc441e87b90446) (ReplayFast.packedGroup 6 0x80c163801f0da61ddc08880270dde047441e814d056215dc70688f5136119d6312863d858e034231dc88f00ae09dc2a68247053d0346068854f063118b607490fe8c4b0b1c010861d8dda137c2e4c88f0ec2015a2d9c45f217916be0f384df11aa0b1c85b45a7803e1bb4066457d80420b1c00f9383216511a62348c1c8273026c04c80c305f604e22bbc5af0aeb0cdc8bd94248a9f053c05d8674865f1ecc197820306f51516395853ba8e2379229ac28519f903a65fe80e9180514ce5f28c0d17aa4b9c5fe4525856a1246a33814688f74744427801d081a1e4c6e6445f8922307a0e4c0b5039110263d3847a86671b2c3608d9c8547428c8498eae847342d4855861d208503be5ea895518190086077851b0546308428d8021081232b2010c2c703ce223c02b851b0a4a117c1448e29004201f465689d519aa0ccc072823888bf32b4299840989563352151c0ef0a3630840778525094e146c29989d5094e146c02b82c7111e0a240f387070666039409d8295004201f465686d70472102461d42398886117c3f782390c7231b417182a28a6732b44ea850323ae47bc68c45259a56146e163888f09b60fa41c940ef858e03bc17ac4df026b235485740ef858e1cac07791af235a1b0c10882b505ea04d495290b91d6e300c1e183bd21424cec8544135858e1cac07791af0d860ad48d6821122ca173428d86390a4a1244717813505121a1c4d8882a826b04d4190921523163c52292d0af096a12bc63d451b983e0b1c85784b5095e31da241d1590b9511b6163800681df0b1c077846b8e560b1c161440d815249820b8cfbd02e23c42168cbbf081a0b42207c2790cf110362068d29081e0b1c209c1e7111e015c13b8553037a0bea207cd0107b246c465384a9199d103669482c709ba42ba168cbbf05a20e546944409868e22ba1cac4a707b20b1c39591b1235e1b0c15a82f507260dbe1b78bed17be12a45ff4393858e079c068805686df0dbc6d884ab19710dbe46b8c8c85a30b44694433383364b0468a42d187b246c439582c705a2393c8b28e4d0d860ad409b813b1a4a0c8413b8c1b053e02741d7832993f642ca168c2c705a242ba17ac1331bc90b4660d82d10b9a0b1c00384db0e560b1c072813706420a24693824b23620bd465c8c8d19e219041a586a51c110bd68d882f50c82325c660882719ba1fac28b8d3885eb1a2441587eb05ea209c65342f598ea39ac66042d1983617e426d85cd23620b4449b89b9139a268c4ca891b138e1b8c1c58645051e26bc3448517105a1e1c93a42d1858e001c3958d25058e04dc1908277027646c414a85f90dee1734158858d0b0e4b04368829f1e22026404e8d511d5e3ff40b89125075e0ee47e542c5a1663abc1e2909e85870c843b0831c84831cf4378421d986213e44bd420b86da143432b84210846010c042809d080246620e2c99b09f2321a0e0c50708ea35bc39687a5048209c417a4187922a13d4488417f8dba219c9fc4161922e13e452a40758dba12c4547403580ea00d457e4075806a07040c385b300ea0b0c0c384f102c2071426381db01fa220c105407582fe0b0c32b816106c6457c03a8f1d030e087493f945f07ce1c4401a801f0de220f43be876928262a7a161c187006a05840e281c1081e296a0c3c03503821c1c00f82c5030e08a431f82c2830f061c0bf82c5006a1c1c00f8f1d24fe08a44fc418785a200d410e8187058a0704383801f04520b0a168c035043a061c16281c502fe1c1c00f86d3045206ac99f927f154a276432c882e858b05840e284c701fa22140e2816102fe103c01a821d0c7e1c1c00f8f1d28be49fc1f381ab0de220f43b482df153d0b0e5548ad309722ae210ec6ed02c205fc0e28223038200d400f86d3072608a44f2883d0e0e1b4c378927f27f22b1449d922107d607a61a0840c838b07a40e080350b6607120f4c1c5006a07a427a8ae483d3007c0e284f102fe058412d84a70dea210c3a581e9038200d454b9117159d07a60e281c102fe058401a86ed1156000c2d941c5838a1c1c01a801f045218fc16141c582fe05843838035003e142c12d84a70c7e1abc55441c182fe05843838035003e023c114809311be18fc46c82c2830f18e44f4408fa36a023a0bfc03502c207040c3817f0b6613c40ed80fd0a3505fe01a8af50382007c2ad871102fd061e27887110e2a007c36984d111be041423a8341030e15f43cd8783125e51dc432895915aa13e4496418791be23b40c387b4838300d40e28af5003e411a0bfc111227105860e0817f02c200d400f86ed012607a429988c3058a1e8c41f86f5043a1bc2162c2c509f62a6c1688a88858b2a5c1688a848383058401a81c1003e00d437a883d0efa20448c18a9d13ce14d454541c186664544082947715ad05fe0b080350e0e007c376817f01261abc162846b1e3a21b436d89f882ff0dbc0e280350e0e007c19481c10c7605fa194c1c5006a1c1c00f832886df07140b080350e0e007c8a8810528ee2b5c194caa90c762bd210ec46b0db63c744364161806a08740b082c5006a0cca162c01f038a1c1c1624161838a058401a8707003e0ca4082863f1552129c1618d4d1a960d041b78aa709762afa1b7c7070da60dbc4988ae107d610321b7c7070da618f439c87630976102455643298e0e2ed48da8ad7058b)) (q (ReplayFast.packedGroup 6 0x3cc0598203102a0cbc3f387e3016b09fc11e40b380ea00bc04880110b5d01d616380d1005e024403a40b1820e16f2057c409060d024616491651c9a1b0c15a813708d500be163809101624eec309858d040a080c0048611015e1c340e881e70eee1a1c46a82b10aee02cc13d8615005d02ce38687e705820cec2d140b1812202bc00482c90e560c6c0d780b10dfe1b0436186bf0dca103417d91570fa209f42c585bc81631cac04880af05920c6c004870d0162080c2c3858b23360c3c2de8527086e04aa058c0af001218342b4872b05920c6c0f1813708f502be00480c51b6e02c430980c5015e04dc8d6860d0163203416040afa3724564366880d058213949d4860c813f0b24395832081230b1c06882c708d601d626f8731058500be7068a2280431634706400980420024163872f0a7500260108009005e0156163872f056a1b0c122805103a2079c26f868680a30b1c292831c805f0024163802f03a2078c0f3813710aa23541c9402f858e0344010872f273e0b1c18e802f00aa024432c868d00ea014421b81b280a3008428d82c70012107c6a290b300a22c746098c1917e225d45e9862117f501d6163809100aa36e403a409180421cbc017800900aa146c2538047117a3f3c34c85510ca6361433a81eb081214ca02ac02100120b1c397939f005e456428d82b1008e0154336800f1cca027ca0280b32166024455b8b1d18322fc44ba8bd317f60b74277400f87da499c2dc800f066d027e163807580120ca202ac5c51f9e1a642a886530872081c01483a8805f008439782c7273e002426f8e4f1b9200bc51190b31d5e014e1159016805f008439782c70012393c18e804700aa10340d98409221e19d2004c2c700421cbc29d8009058e0bd400482c700421cbc01782b5055a189402b831d09be0744343402f8042456434a80090b9a0b1c07980b1005e014c09a81250c79014e08f8052805f0b1c0178125023e0342031c04722ea1b443fe8565040d00be01080b1008e069414b920522b24b0434a80090b9a0b1c17e8053029e00bc26f83ed0a5e027c0078d2d0a7a018c1bc8bcf162e25945e5823702aa3a4a031cfe900c6068c7de4053833e079c186813711aa05d43af8ab7124e2abc555887f05c601d2017c0210162011c0d28297240a456496086910d2a002416382fd029e137c077802f015e14bc77188b1084a014a057c2c71162109406780af016a3bca067d09f216a216c851402f8a5e0bf41768d2d0a7a22c42128e9f032e3b8c0178fd51f4e3d947ec8fdd1de23f44067847f015e09aa077c02100120b1c0a784df013e14bc348869505fa003c696853d087e19840ca80ef06f208e45e740ef9fd2018e05a81c90f1a49cc0318033213d00be05a81c90f1a49cc017806300663c02058c02101e61a5400481a907da003c69680ef01620c9c09ac2c70e5e0c740a7818109bd03be7cd8dea816300240108691008e06940d483ed25820a5c90282c70162079c09b813481633c447f4841b213e42ac11c8171080a260a029c05303de03bc73d80b11d3106a602381a5058e0a8a0d2c58d0ce906063ff81b518fa34b2058c0b123ed03be133826f1d4d015620683ae8013002460d80210bfa180c1638009072a0154397832101de213c00e83ad2372213415140ef808e04dc009861514ed015600480210c0617f416380552372213c426801d075a0a8c60d40558042146c00486030bfa011c103867500520eb460d8603008e081c01494090d2a1cbc70686f71a4a0154077840d1c3503be8b487fc80ab4b04007841b0a2634b2004c0210c0617f4163872f01de129c8d785a70d8646e402380090642081c33a8383242a00a41d680551446405c83082271d46092473c4115844e3aba02ac4a71c19002625391af0d8646e402382c70e5e169c30185fd0b9a0a24348854f25820c3410386750706047c697802903020eb47718e0d05a200241368239086a06a402a82bb1f063b747c68f5d1f0a04540578e8c8013129c706842520223bfc7b88e9d202609a4057847d034a0022077c0ef07270b1c85740ef858e03bc0034055a13a3c348488ead211e02bc2cd805486df42647c682bb20350b465588037150109b6133826f04da4142077c2c700421cbc37b86030bfa17340238137056234941038675273e00a40fb92c1075a0a24206942107f6003c3688441054603bc5ee8037163100860108139a8e204e40ae42cf858e1512066d355151d008606683930041092e9258a8e80430b4416380cd0042092c33c80d103a21a1c158804701e60b3c10183cf06560dbca0b933b0d490f3e0cf8971182e2fb450e88f51566306417186e31bed0dbe2b0836f079e0cac2ba85bf0b721a94196917b17d11a961b79101279a007c6328ca5240233fa167c0cd058e034433c82d100420b3c2d74679819a0b1c06881d10cf21a1e792814c8cf3033416886130c221634102820300420dbc1e785771c1a306a168c02105fa1bb41684675a6120dea30ec2c705890336163861d019918ee21183fc8c4b3e6c23b4577856203cc2bb45a7a2b2474418d4077a2b2474403b40cd80420bf416840218042033416386ed0afb0fa417ac88f05e903361638021003e1bb4312857d0b4e079c06645a7858e18ec16385a68afb189401086ed0cea079c46a83cf03a215f4308858d040a) (q (ReplayFast.packedGroup 6 0xe9400b82b50d9a0ab4155826d0eda06140218613060e0e941d3841b024a123c0a381d103c6100443a89bb0e6d005e004805500ea0f641638047056206043d582b1008e184c00982070f4207dc00b8e8f024901d602a8053058e002403a82b522b24b0436682ad04da106c19a8d67030a184c183809f9f920314092407580a6015403a8d672582106c196927b075501d602a83d900a60b1c00482b1008e4b043748063281219d417587cf08363a3c2499189029e194403a405580a60b1c00480550e5e027c190831b023e195439786650d3d027e029809f00aa1cbc32a82c700120a5c14c92c101620ad436786c301a2103418e811f0faa1fdc20d858d0c1d034614b872f04d61982058c3d900aa014c04f80d10db203cc16380470162080c3bb88a9150e0d74348821324be0a8c60d863f04dd03461ec809f0012011c0588063856215ec07980628163183c0584055813e184402a804b040a02ba02ac09f0c220b1c0688053056a0ab44548611058e0152068c09f0c22014c06880f3115103461ec809f0c2202c64b3837b015d027e00486e900a60b1c058872f0a32034415a80470b4e027c01281f7050e171c348866d0255034639780090dd21b3406881d1023e169c94585ca81a3119c366872f06421a4424140b180121ba416380b1056a011c04f820303ee07c421740b1858e014c1ec80090d9e1b3415684670562184c102858d030a037c34b83f507e202c400486e901a207ec87c83190a52047a068c0090a6a398418c928b023d02c636684670c26163434b83f51cde195c153915925820a1c211880d0e42078c18e82e50546345449f89711bfa25d204fc2b101ae03cc3e74053801246c4134828900a60b1c1ec81ef0c22372404f82b51b6e0ab40588d6704da09f43f3927b081e034430882c4816336dc6e486110512052c102927b01620cbc3f3840f04ea03469b180d10c66303c60c8881156502c693d8611102a10249b1914d0b65027e13481ef00a618441ec82c70012011c15880b11ace03cc93d827d0f163a3c8a681350fc6027a058c0471b921844079814b24f64534058832f0fc609d404f40b18296184440a80b082970dd40a541ef83de11b2062c43b04f20b1c004848f028e03140e880aa83df00240f78561008e0ac4101817483df0f64134828900a6184c0f783750c3909f693d827c84eb18441944269858e001c02983d904d20b1c08086110e861e8413a82b101e600243c58a23026a3a3c194427580220dd41c390e684d30f6402982c7001203cc08082b10dd20bac3e781750af607c430987a10b8e005c243813484730e942334137830a075c391842080a700248d8872f058e00241ec823904d20c7413a83a7074604dc15a82ad04da06143078052826f04dc08080f31e8a45ec101860f024a0c1a08fc11f056a1b3c36192b8823f047c09b849c84d308e405387ad04d10a1e37482eb0b9508e61348299052e0b1c05580bb04720a1623b8d2e847309d413483d90e5e00242898e171a5a1a4c18383750d2a04942468487020203cc11c85c304fb259c1d5427584d20f6439785131c2e34b418383750d2a1022137c89b1842300c4b98be484db012c515426b81760d6c3a784a484d31cbc163832107b20c6c0d782fb050a1a7c3298375058e1cbc190831b035e0bec1428269000d003e007903284d31cbc34f8653026e0c1c13490ae822b099c08a800e84d33abc1e1909e84cf420475583c320e509262258d5e847309d476941ef833e0124605897517a61b5442c41b5865a1f0c1d5869924f506a6171807b272d068e290851f0cc1065e0fb8e8e826b0cac3ec8125826a04941e383c11d850656386856902e90606101856102eb0a1c245802a82e33aac73d82491d49052e0f5860f0812012400b8ab725e2304a09ac12521ce0f0c76640518caa1a8c785869e802f0124510400980a20b1c2a282c700a2002409a83e9002d04d60048a9501fa0b1c0288009056a0fa415681d906323e6c0a54051801204d43958050826b04d40048a950e62014209ac009058e0764a154125a1c63b241e2910080a3076407e805080130f6400440d38cce3cec069833081d309ec2d682c08163102404fc45f217a007c2344077a5824a4a02ac329060d014e1628306805f1cac39f400f9d3e0f0c815400980120b3c163857c801300bc04f805501e60404004864d001e078c0e887c500a5003e017809f00aa03cc08082c70e5e00243268321001e014c3348667075e36dc03b832f102a02ba03bc7e10fce15c4103405381620e0c08388a90e31003e017872f058e0c8404f8055056203cc08080091ad200fc28d8e4d00ee1afc092800f1b6e1f841978409144603a485d80531d6504963268698813f0024017809f058e1cbc326813503c607449dd8687008e03cc092831b02e2183c2c387c50b7a41fc3a641718c9a199c15c4125858e193434880b103e60e0c30d81250eed04d6163872f0c9a0144190804701e61a446db80b0824b0fdc3f1409f858e1cbc326809f03c6074409a81370dfe1afc09241358c9a46e436681258f8a16f46db82b8813f180c397864d013e0144348804701e603be1c180b0801f003c6dc40d1833e243450b8a15019f1b5c42c40b3a59216f2048c3ed0b561f8a017c2c7005d01d60628da0805f00bc0488075277600240e88687008e) (ReplayFast.packedGroup 6 0x144a026c04d0bd61e1400f8009076613920e0c4cf038101361ec86470a3a013436f86f1107a20442c2846305ba0d3c4a144638dbe0f6423184ed1435013628e86df0c8e0134378855b107a20442c2834f0a4a11cc4a982dc8a4b4554004870d0c9a0f4c6b88ca08a3b191c46c839705b90f162ff83c488c30d3c23044218da61f243e584210e69146e3238d088a27191c16e44ef820a0e9a275c5cd14f60f1447e44e591fa0f4c511424f8da6093c35586a91bdd098e3278262854f17fc153405d889a01720b9c70902e51296398883283ff1c340ff44938a162372247c2b110990f5e1eb8b3e84c702a4131448d851e2162245c6470c8231aa243c2c7111d0b764af82dc89070a3c344447f869e0d245f2447d8742130c250447b88120514859446d8a0212e41a3846c88d711ac2568d028817102c52144778ac6193c2938b9b058111be3838cce88db1b4c20f883d0dde1aa4941441f8fd6107a235c46b0c72190c61b40f98d9603e489f446b9a0612b44ad429f906a0a7a22fc45f096212ec5f9445f88be300a234c1e10a16399a0dac13b0369117e2598cbe88bb13f46b0445599d601846554441841e328221fc1e70aa510d63858a00885f1c2c4a241d383a607943e244258e5a2f5c2aa44218d521e5a20fc45d0e69019614980648297052c43944138e4a064c0ed873286af130c44b408b81163b841ab440f948e12b4529440d8c962622202c4b900c10dae1ec836a88070b6c171895085bb0b740d543fb837e51ea1fbc2c7082600221f8ca4714d6248451a85bb14a50f862e680d300210f4e32686670bfe002a1e7c3d900690f1e2ff88e0878b199c1988f3b04f6128c2e243c3924213e452b43c185821f8c11e80a91db50ef6a0481fb864239c402181fa876b194c302887c8757359c776851c874f13046a54257851e095a197c645065d0e961a3838b1e350c86a0c9286855b010c0444117a5b603f40ec82c7055a0c8418e8117054b010c15243a385b2471a162caa9058a06aa1cbc2db07a50e5614690ac872708142fd8a28812317ec0484387998a326a1bdc2e720a50de6323864115850d76101835486b719143258a30819f033c48f4187830e13e42818a3886af035434f43558f1623c219dc38b20610cde1b39352866b05542b540efa81203ba197c28f1b3d0ca62e68815003d0116738804525690c9e5918c208633173406b430fa5f6198a184c6d50f7d0bee325864518d106564018194817f021405f829485eb1f142de42858c920a12176cccf095a329a172ca5f095a12e45f742dd8d56035a168c43d0cf907160e2850306110b3e275923d088a31ca162c6db0dbe21b2022c04503f50a9e33382998ad24a5214bcefd0426513a14acee10cb90a163258c5a84fb1b549dc42759d32100c7f9426f8caa0d8498a426b869e1a9c9ff426584ca1bc2134cd670f861382109c18309f22e9c35982e715c903ce28880de81a3115407940c59ace0344014c029018902f61348213017909a685f8eb9077a430a121c373144d084e1e183b51d7507d60c18873077607d477e4201a1a643041da90c683f739c4044809902d506261aa8651031107be16d82df1625078e2ac859d1af215fa0eec5970b2a4082031c56f281a018a0e6cb4b17660b9c57741b5807205040c940c58ade03120d7c2df13d9065e3158242832332ac71b8ca683170cd41cb867c830308b457a414b917612e420a413989aa11bc39086fe82570b8c16f8960823f1c2c5ae41078af20d5a079c1070cce4daa06fc70d0f8102ce3b6940d0165035e36a874881a30eac7768d6701520802062c64d2702138205ecebf07724322059c6cd00c61db2058d2d919bd02be11e80b2813f0b6c5ad406387ea207202ac39907c1014e3858b5080a31914324864b18ad005e93f86f0801304e400b8b91002e0b1c004805100aa000c301805280ab00248d8801703b2005c16380510046009c02a831906421c8407e819080ab005c1638051004600740138055115203f40a382a50315015600b82c700a2008c00e800900aa0ad48ac858b0c22200c0a3827925f2062a02ac0fd002d01460288017058e00240ec80fd06421c84837818c80a3005c96d805112ce005c163872f05621db40218055081a377a02ac72f0cc222e40e64051802e014496d40538dce3932028c00900a246c418340518562213415582070086456436186cd055a014413e800923620024309809e80a3005c16380510c26183481e880d03ba045c6bb40519c9a02ba00bc017058e223c00b81e700a20a6414b80170e620b1c004831d098e053c976882280a3005c163888f0ec2015c00bc2c7052a005a020c71d0e361c340028f370c75005e00491b100a60b1c02a80170e5e1954020805106420c6c0d780631ace02c430b869e816302f420d407585b60b8c4a7406380a6005c39782c700820c6c32a8321035e0bec337869e8083015402982c700c6359c02082b5258201d2020c063002e014c32a872f00aa0f6402080471ace106c0d281b480eb09b420d4063802e01541638009074e198405d8285002e0b1c02a8009074e198405d86e9008e0ac4031820703a2065c0a7401780aa0f6402982c7002e359c03a82b50d9a09b420d80430c224f344274075858e011c6b38075065a233c3d54075858e106c9858076802f014c02a82c70012))))) (q (q (q (ReplayFast.packedGroup 6 0x116287912f0686113c02241ff8d1e1a2a0cbc287006903ae04183308147434478b408383e6028c075865501060e0c97786050ac608fa075c4e70c9a065c1c18047003207cc11e8db703f609fc07540b18162331a0cbc0a30c0a07cc6db81970d39028e2738273014607fc333944283ff028c00183830086012c051853309ce14d40018383008e00f432682730c1e259c0ff85691e764d4400484a307f21d5483f872125e604a40a193b108ea383446a862c83ff0e0c3078047056a44b436181fe8a6b139c326853501060e0a29ac0a3000514ce05180030a160e0c0ed8cf48a4b3bb434c427383e608fc292866b04e61a72292c1f3047e147439080a300060e0c67a872f23461a7433487708a3b07cc11e8db709ce19ac326869a81471474004872703e63c8c11e84e70cd6028a28ec09b1b690c3e320830e8a370d8c00142638fce098c6da426586c6158c9778f1d0cae19f404e82652492106a28cc5f30d11144e26793e889ff1b9c38044eb8b5636e223cc28f051a2e3a06dc47901b51396146828f1731037e28480de89c3195c898402d887a00b223fc5f90df911ee146829114cd118e2888518885f4d9c21740cf9466033c52244598dae116423184ab083310644ba44638832269a22ccc3b09562f4a1d2cb9317762e744b18b73243a0e945c2442f944228cc5228a51084b110c50c4419851a216207cc36701f216420bbc1771f5e05dc6ed8f2e8823191464a440f8ff61d54296440993a2216463444038e1a193c54143f3846a44d21f8cd29270e0fc469140f581ea159c66843f18aba188a0cbd13d0c52065c9c643d19d96441207ac9c301ea0f421f0ce1126ad07e63228dd7258d07c60f881f8878f0844a1a908c878719343e2869887571374004439f8e4e182437e41ff8ad207fc2518316872f194404e83f302b10d96636834f19590c9e23f92f6864b143420c42f5864e348a155c16f0c3d07ae32682f4837f338ca2489ca81a70294053867e81a307ac040c56901a501261558049050e006c2b980350b9a23f419886671e761a741f987fb0c3606fc012808080930aac14380350ca21c3400d8d3d050e00d403182ab0ca2006c288870d0ae60344024914301fa5024041838301de0cc41d587f10d1e39c43db841108110346143801b006a0aac03186ed0ca21c342b992eb05a2450c0599409070603bc198868f24fe03442659101064a464c1e340d18e1a034218ed1b50f69020e28880831b810b46288808306c90aae00d82ab05a2076c2a685110ae603f40c681b708b10b4615584d9267215cc376861300920a1c01a84d1098e006c0ed865105a24bf433a42f9836e14b2168ce7f07da11ea15fc2d109c10aae14380350ca21c3400d86ed113d0a5e8ba802a850f15cc00d828703b303f416381d9022e213c3908cf4850f006c2b9826f81fa0b1c0ec92fd109d099632883f31cfd084e8fa831c83170e6c0c541618c26182c1cf83dc81bb1954397919c81af074c34f404d8c92035a00dc57300361e1406e893d00361b5435c804d04261b7c378883d108e1ee43bd82650c82058439a426596ba33bc0e5421381ba24f400d8aff12762b9432084f905b9013600d80dd154a1b7c02641618786084c95d404d9786284c4b18ba70c8213e46fb401b80361bb402680dd006a19442b985cd0bd623e43338569117a0f8421a8161054e1a745eb92c304de27c4509840f0c92368a00dc0dd006a006c1328667066217fc6db869c84cb037493f86f1107a204413287131afa22ca132c28724fe0992143c0dd009a0be401a401b81ba00d40268297066209ec00d893d072e099200dc3311e7615a433386510e1a14243968b650d3e08f48d1829b084a006c01282ab1cbe16941438246852f49fc378883d10220a5c15f88470ef60fc4318881126b21d1c21a4353a19a166c81242bfa4fe037420182be852f15cc376860f009a037401a8651117a35d4465893d00920bcc06286b90ff60d4c19590d7094e0a5a201cbc70e8e22ca1f8c9cb14e6227467d42bf8c92284c3a3895f16da25747218baa81bb15cc15f8785057e007c02689c900121c342f585d10ae61cbca3a880b1cde10d493f80dd10c621aa15fc2bf07e20e5e35586a90dbe2bbc49d83970c9213fc06b43f187b20fc2132c2650c620b721f8c40307e10996387871104c90fc615f8e6f078f1bc441e86b922510d86384842e85f31424a0841c186c2070215fc04d136e00220b0c16109fe48ba026c57307e201342f58a34809b15cc1f8804d05f20afc48986490a350be62b98c55241a118c16e42bf87b215cc15f83c507e2257c1e382f8878b0f1400443c78012014439783c6857f0fc427283d9057d1396389915509d50afe93f83f1009a314c32482bf185d0fc628985e30bd6139400483d90a2617ac00f88fd0f0a0a9c1f8451ba41a0b72289c04d0a26191c906893d05b9144e323804d241a0b741cb86df0de220f44088585069e0f644a1422d8cda0e7c870404d809a08b400f85e30ba217a42f58a31142a0f4c516440586961012116c3f7009a244c4af8649158a262411684f918910be65628989146a31ac17c86df05c637da275c2e31301118e1718988809b013423185e30bd61396275803488c701342318647127a0b744c288d911a21b7c148851a88c7013401a864d0e1a35c402682f9127a) (ReplayFast.packedGroup 6 0xbcc5f983bb064901f6302800880531cb406f8205005100e61788a20805309d405f83b501ae01ac060872d0c06088c2b183d70072173470980bd20fe01f40048203048e003c72f84a7028a13c43bb8029127a058c1b0840d019901f605f83b504ea035c03580c10e5a38cc3018223001204ac03e819f0ac60f5c01c80bd20fe2bb4110842f195a058c4b089a7130e1164212416382c6009c1fc4163818202640b1824702ee04ec007419f84ea02fc1da80d70c06088c01c819f14420024178419f81ae180c39680bf1c260ed411185cd00120c4c0cf4275817e0ed413a8a2301ae1cb405f86530c06384c1da82750e1a34f40048313011a1734178819f92ee0c0441f86d3033e2f54282864b0cc50bc60cf8bd312ea2dc403d828d1ac6106213ac72d017e504406b83b5017a141c2858e130ac641fc1d7858d011a00241d282a305e609d210dc17704361f4a0f8c6530cb905a61da800881af02fc062c65310f902fe05f86911b6e0b0205fc0bf0ac6194c2c89479001502fe2b186531b6e149a05ec5630ca62bb405e8605001651e46a740bd95da0f9c329872d017e158c0f8870d1a7a02341bf8009018a113c2c6817b098e02f4a3882f10a9a059c28a80d702964e3c20a81831dfa14e48198495041e2b9206bc00905e60234100897728e2373c1598dca817b194c39680bf0012031457682f3089e163426380d7271e02f451140d786fe194c3868d3d011a158c39680bf03e22bb400480c505e6113c2c6820307f6131c83f817b073e0acc1fc802702d2035c1df814b06350efe05e8dcf12ed035e39680d6873f0bcc30a814b202e28947564399898e15321bfc603098902fe4248e12808719542c685f7260a010c05f436d978a341c0e189d4866b03f40ed850b19ea213a02ac203007a1d4402a8184864b435c86383bf1d79082e965879482070d041944085803e36aa02ec20b06da195c28684d1020601742118085206a0c92195c20f202d0bfe2b0859111b625a215fc7850de9090636d82410b3d08462ff83e2827f1d0c80b40e39d2a25a402587d8819f0f244b44069803e200201ec06906b200f40c240ab8db602aa034c03d09960f6c1cc8184807b496400689d7019e0d8c2c4858f00d200f409f83cd02321d749c582bf042200d400680e2827f0f34691803502321d749c582be81c750d4071813e807b00f4174c2c705fd04fe81b91090b3643c2071d0390b3243ca034c0cf07aa0f341b1811900d21d7496b86c30232163c229832b027e0acc07181b7248216c497982e8819f033c195c03d05ff009c0128776819f132c08c8453019e127c195839d102a009c012800d13ae00f419a86531a9e39cc39682b305fe4b8a1beca4708822b4a19ac00d13ae20541088453004a49641598923066a348ca1a82c7053a51a41e3908b20ee3d1c22d8ca90bb6291219ac2c70069033e09f8815001a275c92c86bf27ca40542c893cd0e460acc01c819324be0b1c01a829d1a4651a41e380cf1c1e176c204432b902a00344eb9259023245cc80a8211058e0a7401a8d2328d250d480783c686373b640c142ff836e1544015427987d20dfa133c6530c06443c01f8727087a11fc73941ed8596417a0f3c70d25ea50ba0eac28f0ee5074e72a8746834b0b24a23800882e31b9437d41358a0e4e92094c605285e11dc40a41279c0a4eaa092c00301f3181407c40478b1a0dd2007c72d0a96003c0238125088e00245b9850b12ee288c55c8bfd182a0cd458f4125808e003c2ae8c20808f1534023812504f2370a092c55d0e5a152c39186590d460ed42e686090bfe10fc68c88bb1a4615645808a7d103e2d7a055c6e11601011e055855d0e5a152c28584f10e4618bc8c2854d0a82049421f872d0d4618242e683b505e622ec09582b5008e508c4b381d306fa507c09441258e5a152c39185410d4617341da80ab0aba142c27891850a9a1b0c1cf812705e604ac45d81250096507c0e9942302531554051908e824f075417f831a824b1cb42a585410d861b3c1da871d0fad02ae2ae872d0a961c74391854d018204cca38803d027e049c15a81e71a624d0c36786c305e6186445d8125229e02ac21d80db19a9049630287d6801f1cb431791850a9a0ecc007947107660dd40948124801f0ecc2ae872d0a96142c31791850a9a508ca388205065604d40d285ad0bee0ecc09a8e0d08761a44133800f03a607b453e822702e104961d9845106ea04922aec55d087e00222aec55d0a9915062a0843f102515760e9803488a30ecc1ba860f0b563832195c44702520dd43e1858d065504a609281291c19036e06d85b6825313ac15b8ddd0dce1144094849e8aab31648238c648aa31b2c36680e2803b007410a87b700d602748e9804089ff002401a4239847205d223dc4cd09fd04e6082847b0271153e39491268a8b1914963453b8dca183229ac2cb0fb911fe372847e8a6715842fc86e524d2487c054828307523a0a251c5fd04890cbe2f8832e88f71b3c8dc447588f62edc1478a0a860311d437842759be238346f68143060209d223ac6db18290f0e3298f2b07fe0fe4054809d014e10dc1e1869d0e5e0a6a115cead202208ac84d444f8ca61cb434c84370c4e3b6c80a43d78c0a194c1f4869e8687194c393860320cd09fe38f93fa84e70f5c71e423f85be482a11ec0eb032d)) (q (ReplayFast.packedGroup 6 0x129c0928c9680bb071402e817f094e019436e84b301f605f40428341020a03820bec47302fa25c207dc4b309f203ec2398bf902fb041428940fb803e1b74724406580ba1c4400f81f10ab626a427c93f922710176253805d03da01944ce89a109ee03ec10e406583da141427c8c3101f632ba02ec05d02fe129c25684b30432141427c81ad02fa1d5c61189b71e3a0004203818718fe019464141ad842a21a40d68a0c843308644b589ad035a263210cc4f7043205f43ab8979136e3c740008407030e264c03289968433085425e81ad1421085607d87ec80bb05fc23981f1095a12cc10a84f9138201744ca421597f2025466e41f1934613e465841ed9352140c63d417f8c62117c8c981ed23264bac5da926d19b205fc1a0808519ad07b627e84f3097612c45f992eb186100b6175802c83c3069414e415582aa0e8a0e9c00702760a8a0e4cd810a76153a0dec6411cd639a20d1c4f12695067e1558d52833b175414681d2831719042f283491ca505de32f92dc81bf12e473140cfa442033c06f41738a120e5a0b8c50108c10456282811482d313d441841678ce248aa0b2c01f0495058e27a8172828f1c2c1bd413d8e62202209cc4b913b504a636b841e824b142c12d411d8c86120a08ac64b1f810436102835c821315bc0c540f98a0209aa071c64308b90076386801d16d10346068801081bf194c06f92210a660d7c07140f185e607b206fc5fd138614ca06bc29d20f5035637c86e50c9e10cc17f40cd8de220f4421877d0e9603163c780b7255102fe329812481770d6471e40b58006020c09440a3a6161382045c743065501f6302947280e71cac1d582cc809f1c9c2fe864d0cce39dc6b2869a80970b2c09c4043a5de1afc30c40398ca603e2019c56323f100a61b38328801f0d9c0074021816a0f02007c5fb1029002e2fc8170800300a401084ff00010016301810880030014301800b0bee0084000800f07320bd2005c00f0002001400580330a9a17dc01084c700960eba019c1f100420014000800f073213aa005c07d00160014021858d0002003c329872d1cda43bc01c879d0d3e16b4019907120523fc41138261033a43ec0468f1a80674e9c3ce8033205a41e48758ff7044e0984039819d131d00e600285f700521a4494c8dc9007241548164039801e3fdc00090ef033a003c7fb800f0016010c1528ef7009e01f40149299021a000404582190f1214bc0e482fd0016013c297807d00860a9400080050116003c77b854d0e5a39b42c6803900421fec06f813d02ce086a045c79d21dd01f602180210052194c396885107fa012e054809d00120a6a005c0391d89001602584d10086136c01484c70042194c00286bf0b2201f401a8c2d1762339c1a084a7000604ac937800a80fb008400440058116479c02584d100860084329807d0b2246340458b791ab600143de408b8ca601f4021804b09a200846ad8d43098e00e4007808b000a1b4415881470086194c2c8918d0e5a1a8c05d811c8117194c03e85910086012c2688021203e0ddc6ad8d43098e00e40078b270da24584248407d80421b1400486530ac200a439686a30e4a3f7c7e7404b8002003c2a6403980720084329872d07d21a8a01cc0210052194c2fb815d07d20a52010c001001e154a005cd5719590006014800b0002194c396840f004217dc01c80d30d3d00e67d9869e80430004005840f0189002e06b8001048e1ab4396800f2555000600081a302d10006005802900864b2c00080211fbe148428f86530e5a39cc1bf8109011602fc965858d25aa22ec63680a32189008602186530e5a00a496580010a3e39cc302829502ba147c02180292596000439686530d3e0dfc7398109011618142c6867f05064b2c8e581b3006a22ec01c8a7d1be20adc244833921a60abc08a40018dd248842b085f70a42010c329872d0b621a8c0618b27180e00846ff81d700010086025856106ee2de411c400b8cb2194c396807d0d32002c2fb8dc8801701f402181630a3e148432c80bf019a443c005800301aa008439686530d3217dc69180292596003c0bb80f1104a009c19c80a102ca0ac468a898682ef405c2cd90a282c7196439686530d3217dc0058d83004202fc066910f1a46308466a838b1c2e141c29e8cad09564292010c65900fa02fc066910f0e5a194c34c85f7001630840b18d83004214f470b4021804230820b1c72d0ca61a6400583e9098e17dc0b184970041058e00784c70edd035e005800880430fa401040cd8cb2002c02180292596194c3968005037a002417b40bf817e002e3298605001502fe01484fe80fb1cb432c86530d3d010e007943b008645f416582668087088c007943b0a1200a4329872d26924b0402186a2801f00a405f80cd0c0a003c28480030085003e03e80cd0ca6163439680d70a8e14fc007869f0052141c30280bf23fe00d445d8c6d184232b41a390c080fb01f406640df81420a8c5ea40d7819a1814a38872d042a385a066c6530e5a1a8c8a791a301ae1cb432980cd0d46151c2a1830d094a113c00240d78e5a194c0668699229e1a8c2a385432346078425292c101ae4c12066c6530e5a1fdc329872d001e1a6205fc6530c0603342c8872d221e1a8c06b80bf0fee003a06bd1ff000a10dc79b40cd8c061cb436286bf0df602fe2a3926a817b) (q (ReplayFast.packedGroup 6 0x13a047c001050e337a027c00b17fa35f48c18ce307a633a2005c08f19be295c0278ced0bea002c37a883d102201249928c48811f013c6768ae50dbe295c2fa800b0dea210c3cc83b300122e9c01a815b019a338c07b8cea809f00bc37284a3076600246758ba715ca023c26a8c87009e337c52b829309b617cc36b9193099a00bc06a8ce90c724eb45a140d58bf20354859408f80160b2c857402f8312295a005c00b19da12e425d84b3190e336c46f8cb48017295c253802f174e2b940058cdf011e33ac2238ce3041e0672047c4a70016337c0478cb5095e336c1d9868105960722047c02f174e013c0c88c868017002c64384b50956336c29a8cb48017295c253802f174e2b940c88cb5095e336c3948001011e002c67589b319c60a4c170881b1685021606c80850261013e06c8131009e021667680491892191c1a7811301be455465a8bfd19c60a9c67493f90109013e0d2804f17f9069609881998c1245fa027c13114ae03641a585ed033206943f787451a7616046748559009e338a0d2ce09099a32d20ccc4470313338c572820f028f0b2c09f40d988ae46ec0a38457038a03648c9413188ae04c46768189009246ea0c4c199031231220cccceb026233b42f18641069e0b7c12741898262051e0248cec826333ac52b85e7026233a41498037168504c66758a57052604c43868651028e26cc6aa8cdb037a2ff4328818905a21dfa0a3cceb14ae190436a85031686051c572413199d6295c2f3829318920d3c3208e52820f022c671407194ae041c67681a500e2083c67141078262041c0c5c2c7027d061e14792d31a3d041e1438cdf04061b7c0048f1d04aa041a098c28719be1b7c0048a570412083c6718f1d13ae041e65a8b431892192c101820514ae1c2c16d8be319b6041c00091bb1bee33aa038c2c9034a04fa037cf75026240ea036c2db03f1003e444806d107a06640c3922311f601bc44c86df223e1bc42f585f5120623cc46082a70002003c469406f830e01b441e8d1f113101b63be806f00da01c416f818b04a506660c3806f05fa00d2037c8b7030e0a1c47981ad111200040cc81bf030e01bc47488ef151a238a0dfc1870002488c47d85610bee23bc89088c1252a30fc337921e835b06640c388991112347c4814199916e06640d68187050e23ca0d6c83d0f721df4451800900de01b403882db05ae096412982a90c960a24449888d0e5e181443d4199907a1df4322888900da01c412b41918dce012a0c3c187114622dc9ce806f11320b9c16987b90f921a84444418b851a22220c3c90702ff0eac017417d8cae1c34a17889e81bf17a406f41138dba4efc2568d3480f3012400d811302fa05fc03c8c6109fa061c41e841716ad061ea1391b5199501e611e81130c9215cc3c280790682066437a86f1094e46f408840798ae61e14089810b02fe143c32480790492129c1909233057e37540a9883d05be0a1c3e38ba70c3e2e720bfc17d022619246298cfb047a34142f18a61051e062c601833f197e1b74684417d8c924552089c01b032e044c075817e82270a1c0be8049030e0b7c5d98287170a178c0898b92830f178c8c9864905b905fe14391930c9201240bf915511ee0b720bfc64905be45542b98bab17162dfc45f811282fb0a1c8c9864914f617ac02482dd05be44745d78113170505e600d8a6b19ee2ee44e281c3051a4b3c98181a8824b173c13e40ff8b7a228429340fb8ab2175402640b993ba3352017c2c9005d0256229891c805f1cac381802f0c120022017c0ff0e561c0c004860701f602e404a8ddd005e29ac42e88170eca0f640bc402f805e1d0c05c812506562bba092c72b0e060024303802f0e8602e4092872b005e03ec05c80951bba217440b808b0eca2b7c41383d915a505e65298a61104e291a092caf5065629aa07dc0fb0e561c0c00486071a2d03ee1ec80b90ab21cac37f80fb012a1b6409280ff1a09049636a8aff16ba32ac38582a90ecd03ee05c872b005e377456d8743065629ea05cc72b0dfe1b0c15a80b9005e041465040b98e5600bc6ee8ccb0e5600bc38185cd012a00243048607017203ea07fc72b0e0600243048ddd00ad03ee00484431a42343467d864101f6205c3b2817106a2318207dc58523060d3c68e89c918c102e625484fb104e1fbc3f487eb0e8a1fe44038d211a1a19042c291830afe0d3c68e86b118c201640bc81be812b1cac37f86c3255d01a60f28e3280bb0f3c02e81970ad9017602e806909722fcc07d809501fe0004369846f00ae26a461e80b910b1015e243805704ee0a7a034cc7b00bb03fc000809508d603ec02e84ad266201a42568942812b0bb40be80fb01fe025409286390e0e1b7425680fb02fe20a20bec0fb02fa31ea0bfc00900ba007c58a82e1035505f607f84b9012a2fca092c0fb01fe0004172809501fe000467280fb00ba11ac09284ad132e0b8c03441258002269461c80010da629ec42c8289090e139207dc0fb01ff0f3c46940fb894e0492070c1db236603fc032c18d0fbe4cda02ec3cf02fe01740328be7006a1cc44db811680cb065c02e817f094e0194092870480cb065c02e817f094e019409288c480cb05fc253805d03b6077c27a801f00ca2dac378406580ca13d40bf8711107a1da42b6945f1e3a0f9c65081911cb9019627a805d02fe) (ReplayFast.packedGroup 6 0x2e4c4b18bbb176601846f980e7041e067c1a6834504620ee42d086b70abe003a01cc0810196002449e927f0de221143b5816f007224841b88a6082730194004808102c204e409880050bee00042068017107a211c3c0877b022a192c0bb413982c201940048081027200142fb8001127a483493f84210de220f43c0811502de11b44c4817798a6227451a416f801224f401c8a46822b2e145c98963068e045209cc16100ca080c10284ff0e1a002437680810c2203b406c81110de2210c3a58139142614645e141398de220f43f58d09195631ac16f813882c3019410284ff0c9e158c3868009010220540188d5b106e0a7409880ed0fc61b6470c86591b3e32ac5e18aff0cf612e46d140658dda02040ab801b0bd201e40b781610c260124245806506ea05dc0ed80fd11163fd49d082a50e8a41d442183030de2093c36f888682ef0c9c04041758dbe2a920b7c08102ae17a4004800b00ca2e4c25c84050eca21146d28aa480cb055c00d810b02ae01e400d850b09a246cc0ed806482bf12ec2f78645052219da0abc0091772002401a86ed01a22bd475a86df0de2211c3bd86a114d5052e0198af481a3173406841478eda1b4206fc64f2896037a07fc5d90101008607f8021047636d209ec34b010100fe398803e82530414a3b41078c0a194c9778f1d06c6270c2b182a104fe29e2038d2a1280900ce00d8bb90066006c0388a6a8067006c01a81070b9a04a44e2813d0f0a15a41988667117a33dc01981c30a6e331c13d9344827b006c4e28c5b0a0a231c01a81290da60a1409e877500a61c5a09ec07b0352096414882350662345a094c01b1a19041e36f801b0de2211c3bd8107118e3ad4182410780360a3453540f5841e062a06fc27b275d036e18f8386808f0a1439a401d808e1bb404084a70196036c06f82f3006a052c00e8203040a0abc06c80910401036e37682f302964252069c13b02821edc68a408180122dcc06d80810dca128c5118c1f05260bf414e80d281b7036c60a40f18daa192411f40db8b26288c55c820f028e0202069c08110e603c2040c895184213fc0408306816f151405b8c90819f17c4066408180122dcc6108a23019e307c0008003006217dc01c40318012020401840cf944617c455c86df0199032e25c812880b31c2428b92bf00b205bc6ca40738e1213e439a406f8b9a0ec42ee4043831e4a5c0c9403f84e204f2018c031005e00fc001800105be00e2018c0310e4200045118043097612cc25c8a4928ae324a021ca73144600fc01a88150682158c000802f0006471441e88450fd61dac5308921153228d46689388807f00d440a85630ca609a43a1800114262eec5d98b73154a177c9118881041e12ec19d903110860acc79f903b07121e640378143045e032c7ed828b020d00c60008653203a00fc2b1881504d209e434c8659008649fc0398a1317762ecc5b98aa50bbe488c440820f09760cec818883b056609047508f3f070a1ebc03786b70abe00c4065800e80e7010c93f8001005e000c329893d00e6288c53089210976070c87a8f6a80e700bc001893d0086000401cd27f051a01cc9118071108e24ec01c8aee80e7305467d89cb097642b2038c15b25a2488a021c653007e158c0dd901d005e000c0008d2300860db453e8b011842083c14685e1202e3f6c6e1900c808700bc5e2403f805e00d45e28001007e1b5c0178003006a341c1b68a7d13aa05dc694403f8ca600d480e802f195a00bc01a8d23000604ac000865303ae03d4292926f137a0bcc45d817507e238fc6ec85991c6900be301872700e2010c067802f007e194c069807280e3033c01787270c06000406d910f087a01c40af852a81b7033c39386030ca60f0c57680d2819f00bc0678447091225a2069c0d30d3101ce01787270c06000432989b480e30d0c017c02f0c0601ca017c1890e4e180c0ab80cf033201c432983e9203a1fec96a802f064a288c165822a805f180c0c4872702ae033c0cc807107d21fec96a8001005e21ca05ec0db1996021e0ba8086805f02f41928873039a0f4428b802e8313180c32987270d45033e067844682eb07741a94161832e19343868d3d003504c6325864518d504a625d8c92822701e4991804180f233da00ac7db0081003e0078014820f003c10b40ed89c60a0206fc60f0002184206cc1750ac2081a02bc057001103562ea81e2811f0f7c0a083da810b4c341d34071875e36e46c6405f87ea0992027c6d50dae2b2a025c04b020a35aa00cc01905d100e60e192268017295c572803319da002c5fe82cb24b6041a019d3f9009e00cc03c8cde8067013c66d86d300162ff402f8ceb0066497c674801f0c7e1bc441e93c3136600e46438a37168500ce0058bfd0c0a013c66d80330ac62054643919325de0d0423b84b71892020c379864b136620f4171812880bf295c2f8864509d9013e52b93f9009e33ac0388ba7052637d441e877d00be023c6748b631685017e0388a57009e33ac2f88ba705264fe46fa88430f3208cc02f874b107a2044376800b17fa337c32080851b5a44e48c180ed190e0d042ab8ce90cb2133c2838d6f03420f940b0844d03e61cda047c071174e295c0278ceb0be24fe4066407180e22b92027ca570002337c2f593f90dda002c5fe808f174e02143788c87107a07044088c490c8e)))) (q (q (ReplayFast.packedGroup 6 0xacc249408d803a006c0ab81290226007c32886e9003a006c0ab83a1062e196415380cb1d0a210c3a580358f0a00d2032c01b18b64b1468b405d82f2316a01ac5451a2d007600f864f000e3c7405d801d1c79007e01a83d900ba019401a808d003e001c1018f1d12a6027c71e871f022d027e00c875080bb01940468115003e001c10f805d1e3a464c92f8c6702c9007e3838065011a027c31c8007003e087c02e401f803e045406580e923260b6c55440e9803e2d2c59a828f096e19da04fc707013e04548c9801f01d24cfc0ad40e980ca02342b08115000e4bbc2fb8c6701d24a54a2589d681d3464c00f805d1551027e04681152326019400f80070406095402e86f5107a1fac16d8b5d166a296459e408d822a464c01a8065003e497c04f808d01d2287c0b0408d813e045401a8065019603a492f927f2326007c0468b5b05b6056e92881aa811b49fc8c9863f011a0b1416d8b5c81d3001c07480dd25dd027e92f8115232600d4032801f01961d0c04f80070c0a514c273815b02da18fc16282db15260814107808920060934782416da326497c93f8b5b003e0b6c536415ba4be464c00f815b02c323fc162415b8c96243a04fd25f2326007c3698017107a318c39a801f002e210c3a5927f11fe056c046809e82b7007c69382db0ba62d7209cd43d1395005604e8014822b045400389b70069045608a850b00ca00d4398820b02b604e42c58b270e49056e28581b5112d04e608a8065006a007c15e8a830b1e225c00384c30f2a0f7c123843905f211a208ac00b140e04540328c6724be000400f80cb0da606ac36f933f12761234562411580ca24f4003820504060362046c65b065d01ee094800680cb006c08a89c50036344c09c815b089604543dd86d3001601940468c5b12ce01ec1f5800707fe3c3c25f82b303d211c2032c139025201920afc4f90015056e003805d02b604e408a896700361eec00f812918aa283c046800b07fe344c67b8c5b099e3c820adc139022a006c1ec88c68273045400d81fd0272006c3dd801f0302045400d87568273006c4024115806a038613781d88197032c0708685000d04462bc833681c3006c5358a010222248416d843501c214bc8c98a47096e040c31f86450c9629dc53d81e7146904460b6838f003629ac0708435022229ec52384b702da14bc8c98103000e041c2324111948e006c53580e1096e0444340852f2326040c1ad8f1d000d040e55481030855044653980e10db6175c322886e81d3041c00340e7806a1bb405a40e1803629ac0708035000e158c5308001142627c436f81610b9a0ca41d880a281c3001c06582050406298406cc01906aa0b1c2e440cb803629aa02bc00100ad01e627888e7232501261d683ed1e75006e03c804900350326287810b0779006e00d857300ca142c26c81db01fa0e440c9407380e6002a05ec50f09a20382059c94d08f20c145c940a386b20072048c01b0295022e255808080c3022c6914025804a0322022c10b008900e670683dd010100c65da800680430bcc05e83bb039a3bf428b8f34803b193c2b18020801f046424c8296800f007403284ff0ac61c34376800f0062163401c80f7040a080c2bc8105074e1bac36882af000d00e6032801d001e00c427f80090dda0204308803900c205d437888430e9620f43be858d12de284c49e80b680c30204032800909fe007400780310dda184401c858d019a057c36f811102f62bba01cc205040603a4048829d267e29ec37888430f3203b42c68d5d046500c600e800f00ca13fc00488150062090c01c80611786002414e828d21090186032800909fe00740078031102a090c01c870d040a080c03086f1053a028c14990848147210c3a5856319a20204208828f0a3100e6102820314261c340308160803b13fc03280810b9a17d42f7803114f5003e00780390dda42cc308806509fe081410180df0122163405180cb0012003c14e80e700720204151947100d61f6c84a801d0d7a02ca00ec009098e00747f540cb80ca0024007829d01ce00e4101820509fe1bb404080cb216603a42c6861101220a8ca38806b0fb602ce0e9936e812302442d581948147039c01c80650406081427f870d0dda02cc03086f1107a1fac051800301ee000409c816e8147019427f870d040a080c05980610de220f43f5803900120a7408a80a320ca11e420540a38dda019427f8039040a02cc004870d040602042c6861101b21ddc1fa80a30196056a073c039001202040ba8b9309721bbc41e87eb0272039a0adc29d09be03b4831413980ca045627f82050166020425c86350015039e0048175010201945c984b90dde210c3a5883d0fd61e043be86ed01ce000c08a40e789fe002404080e714062e0c0d780b681cf4a4400540c59252227455f403980ca13fc386820504060abc0308009010204e400780ed00721bc441e88431076211c3be87eb0f321d2c3f9877b01ce24f41828161046608bc0628cab15fe12e40ad82bb1a4203646698455077212120b0c0cd14f5039e376870d040a080c15780610de220f43dc82b30a2205f40ed818d02a6033457f81cb16b9018693f80d9022100e6076817517861914684400f80ca13fc00486ed0102000c07b800124fe032c378883d108620ec422800b0fd61f1c3cc87590f5e1dac01c8a13154a) (ReplayFast.packedGroup 6 0xe84233401d858e001a00dc7090196006c35d87390e8a1d9401180fb0039008e2ac857f088a17540b880228037156402e85d50036111407c82e300b5006e171801a801f003c0169151020a0212007c081022e012c016800f0012024414e9084810304141d3858906be0dcc9f5871d001e00b4025844b010202c43748146801f003c08bc58d09dd003e08283a709820dcc0828dff005a34fc390858904f2045c3748cb3001e14a40d8833c801f041432981d71a7e1c74225849f001e126a08bc1051a7e1c840168dff0ca6075c02582790006149408b8149029a12740d883110d45045e0828119026d02a63978212805b1a140828117005a17fc0544117809612fc8de811707b2029208bc04b097e46f406580b701621564094808d022e05ec00583410e120c2208bc4bf237a012c05b80b10ab204a4046844b07b2045c1a09352822f160c40c877b00a6014405992ce805b0414016405d85c60172016c02d097e002c384804b089644bc0658d4b0682353409480a307b2029405480b7024a02c2054c4bf1a7e1c746a5836908960e846708e00805b12fc69f871d0096112c6a583691a9a37fc1e5860b0d6a128437483ef023214a40548ed30059045601480530dae022411f40ff8c8a011a040c0ff010229ea089cf5d09d23e32088c0310a2e00fa02fc4f309ee017a086c02f00a502062f08080821317b404041038716020207ac4af010103ce25a808081db17cc04040eb8bca020201ec6050079037e06f874281d300bc0f040bf805e02fa073c02f0005036e36a830e81b3176c0ea405989e6058c02c40cf8082027c11b808905a9033608281348197057c01340c5801202ca05cd0691f6e13a483640618b9a0d0413e4007800e018205bc0071a3102d600380b88167001c1b640b1800e348a057c00706c90296003812a8147001c17d409f800e07ba03ac00700e9025600382208123001ca34408d800e51f2044c007117501ee003938680f3001c673406f800e494a032c00715b9017e0038c5080bb001c48f405b800e261a029c00714f901460038bc4808f001c6954043800e31b2020c00716bd00fe0038cd48063001c683402b800e2c02014c0071959009e00389d48047001c519401f800e294200ec0071489006e0038998802f34a4003c0170036001c029802b003a007c38680cb1a1a345c57a8b510c9a0c2c16d8bb924461cbc231883d1082011a00bc0cb051e001c00e80cb0036343401f8af4800f00ac00e801f01961bb42b18007016a098c1f380270a2201ec031806f01e6005c005883d0f8e080c011805b062a06340a9894106fa32ac0c38ad2804f00ac0188029003a009c00b88430e96032c16d8041023a2ca2020c02b003e0b6c37680b516b900a6015801f000e100c8c9801d004e005c421874b107a1df406580b7004e1bb4015801f016a007493f8131023e06aa013c6ed0056007c00380b50806007406585df0be217743bc802912da2d5464f8cf90c9613f438582db0205001e02e802b00a2142c00e801f01ce158c327870d0dda001c102820301461c94057809b014a022402f8023004e04240fd80410085017e159841280bb007c01580510062039c00e826307ce158c065806f002e002c41e88470f8e1dec02e81690a2a4d34003405d882a02ca028c01f00561bb40be802b01ce007400f927f000e00c4051919306521ae4098939d0355011e00d86d30e0a011a020c549267900d6013810d12cd00ce1468aa2805700cc00e927f000e007c065802b006a2be449d8aa50bbe488c14680cd107a211c57f877d0ef6000408381a9018900d60158033003a49fc00f80cb006a0004076803f1776033c690403f8bbe083c9699222806b00cc015893d003a007c3a18203040a158c93f8007019601e408880350bbe083c91188430f3208bc0768d4f020e181472b8de91e0a09440d54035927a00740658bbb139633ec45a83948057007c01982050c9e001c0158019086100ae0198203040a001c06c80330406081400f8007003a032c369807900320b1c015810d027e017c098800b002e1c2441e883f006a083c49d93c315dd00d609c8d2080670074065801b15ea343407a8032803b007c00d801d02ae00fc1e980350082024415785c88083007400d8157007e00d4367850b011a11f48ee8123066900d600e801f0036055c01f83d3006a01442b4870d0082019490d805d00a61c142e6818106ae4c82032c01d0036055c01f803500ca0102046c01d006a006c0ab803f00cb13643a04041803a006c01a809106d600d400e801f0036055c01f83d300a21e14032403f806a007400d8157003e00fc153805100ba1734020920f00cb006c02981fd0301010600e80e1008101761d085690e1a0a6461f846706660e32020c03f003a006c0ab91b5232600d400f82a700a2014c02087850301010600d9320807f00d400e801f0196006c01f8041198e12c4032403f80360f14075805c806b007400d8157003e032c3768129007e023406d8e85107a210c3e3874b012a45bc32c8f3b006902568c983e7001602c4167408d803a023400d8157136e4d340a5408d803e00fc0b3852d014a06dc00f801d02ce272404880fd092500fe00e801b02ae007c0b386510ad21c3437482a707420c5c339808d0a12130c04a803f1d6a0bcc048829d08ea073c82f854d27de)) (q (ReplayFast.packedGroup 6 0x2c15a813b025e1edc00482f30d9e215c769800d1b9e24ec1b78683085a248480b8fb91fca3e04106841c801b0024069818280170004475812f0dee129c06180c10f6e002400a809d01320bcc0d383ed284a0ebc46d83a909d6215c2fc85fd08360c8c005800d009e005c0e684151d6a0eec0c1837900b1003600482f306de019c21484e91bf6405c05081131e52043c7d440078002012c3db800905e6360423d9193000e004c36186cd048a1c0437e812f02821c7c390800d02ba0fa404d8099013a23ac42b800b002209b42da83ed0b2200647c7802d14f6042468b40198e1200241798229002e4e3c20a8eb5021204f41bc9178802f373c05c8909124a0a4c49c40118d861cec3f28010802746e4000401185e607d400580871b9e016c1b78934800f000423d8d810012048401d813b00d61e7c8b1809d11d63cf43a183af0042002a002ceb50baa4e3a001c2cb000300140038003001e1a1400880130002014401f8053004e00c414680f50eb5004e00180050126028c003829d0122004405280cb00060014342804700a603b41f040118006001434280070a1e02fc602842712de024414e831d028a163c177825e800b0014008801e800b004400180130006003c00b800b0222004402f8709000e001405b86d5011a009405a80a50cc600fc3c384490036120200bc00300224c3406640118006003c09480190022001c05b80a50c9200fc00b801b81ea00c200bc003001e02d4008800b02221c2400c80cb000a02dc36a8735007e1fd411240118032001c05280cb000604a405b8105209604d41a0801b002e0044268850d0039006e0018105137e13440948019001e05cc06883a900461cb400d860f1159008e00280070122184c06b401d8caa1cb48c280690b52056200cc019017a000a00cc01d00160064001800f0222148c00384e705e601ec827401d8016000c00781110a4600740948019000a001c031804905e6432a00ec6510e1a001c44f401389a60112002c003001e00140588023007d0016001801d0216109c2878381000a0094a0480290d821b1c36583330c2607fc32a85cb246e004a014c0b70006143c0038b411abe4da4897838305d60d041db8b09103a054c00b8861101e499406740258006109c085850f008a050c5848193055a026403f802502d5008e00e80050205007600e801f804e010c0038051016e1b5435c8859051a014a00ec019003a001c0018129016e014402380eb0f99007600e80170d7202dc2ad8007014a000c09480cb00a60424026401d800e02940018129019602dc007801d004602c40818747003d008e05b86490daa000c0078f3b00360f9c0058111012e112401f401d8f061ae400380a5019602dc36a890480371cb4001850d000e003c333856902ce2d9403887fb234614b472f4019800e0222008c01122ed001e1ec8002800b000c34281290191000e0298007000a176c05880030bce02dc3408018800b001401486d700a600f400d8006800b014c01486d7000e0a3c0018009000a007410f8f1d0bf60e4c02182c725b6015c716802700620b8c071401d8056014c00e8002800b00ac0298007016e001406c80b0800b02dc01486d700a6001c147803d000a025402082db006e005c2b483f3016e196401e80051b2202bc8bc401b812a01b40204019801217ec1638019040606143a880bb07361c7c04782c2800f011c02e8003001200d40038203040a1dda003c053008e0174032801b0056000c39785a70012001c1168d2e8037006c003802a8037006c001872f0b4e0024116884b0bfe00d4070819b0a3a0cc4200807b1f6a411482084e90015006e00180090032132c00d860500a9006e00180e100ea02dc00484cb003202548c9800512ce006c36786c90d86008c247913b0162156418c83e48037000c00480e10e5e0ad403b810101ca132c01c80a703a2046c697814f03720f341c083a1016202ac0058967025a02dc002801b0c9a03bc32c80d500a5006e00284010836006a01cc0030012038439782b500ee031c8d581f702020e0c0728075025a02dc2658095000a02a40f5813300720e841ce80b11a5e06cc33082b90caa006c0054039816e464c0018009000a08441f1803900c202c2032c3f70005008e2ff802280bb0b1c001c04100a20bcc0448003000a00f4048829d024d00f602e802880070144001809f00ca1424000872d025a014c1468029012a00146b4805d00790196032807900a2464c002811480cb464c028809f000a00a402986d7051a0194198800b046a1c2489a406580a6464c0288003013e02c403280b7012a03ea032c0290dae0014a178065004e01cc3e44065a85e01f402980c5259d017627a800a8007000c0298027008600a436b8051051a025442c400380a6001402180510052140414686d7000602dc0288095011203c2001c095013e000c01ec07b2269001632580050085000e2b1800301062bb46a79479058100160028649016d001607f8001000a041c004800b00a2009c059802b02aa0102002c03d01fe146c00280dd202900f602e808100ca18dc0be806f01ce146c01e8d99231239fa032c0650c7e005a040c001008d019602e8047000201f426f88d500c6012400480f70112037c08682f30162408c864820f0206019202ec68101fd016e5388cca805b03b40758a6a8047) (q (ReplayFast.packedGroup 4 0x158438f8203040a1e842c8944b0eee0cb42e0400780020014017829d271e000c0038743202e089c83040038002012c20a8005005e4e3c00481cd0006071c303800b09ba0a741dd87430952405c0a890b680170004372847f0e3e09ca003c001000a00bc9c7829d000e3aa2002c00100964e3c75a80050212105409e800b077600240e680f523263e1c3f787452001002e000800500120734007841501e61334857400580023ad49c78009000a173430086091dfa002c1dd800f232604fc10786d515262a9457f800d0e160b643208d608017000400286011dfa18249c78009039a012c26e841509521d0c80b820f053a00348314005800213241dd8009039a001402584dd082a12a485b40058002001492d8efc80130004005882123921d0c30384d7231e00241fb938f1dfa3ad480b820f053a1abc0068e03154a2bfc000874710321dec3948f7b0346036a006c28f0065002e000800907ee1f741dd804b09b6105404590ae801342541fb82f2800f0a3c12e400380061edc00380fd2909001e0ae80010096002417980c1000e1f74266800b000202643ee9180800f027404c852d0002001c060804b00120bcc2a6800b8016073484a400b80120bcc298841501e642ba003c00101821edc0048015015a026404d800700961bdc09d84db11d6) (ReplayFast.packedGroup 1 0x20b2c002800305e64252002c17f0001000e000817f00024e3c0028003000e1b9423f80e90bf2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35374 : (runProg 6 (evenMask 217) (s35374,get4 s35374 0) p35374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h40 h63 h64 h69 h76 h82 h84 h86 h90 h91 h93 h94 h104 h109 h127
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s35374 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7572,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5691,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2700,Z6492,Z2700,Z2700⟩⟩,⟨⟨Z288,(R Z4170 u84 84),(R (R Z7723 u40 40) u104 104),Z288⟩,⟨(R u71 Z1172 71),(R (R Z5419 u91 91) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,(R Z5764 u109 109),Z2210,Z2210⟩,⟨Z2878,Z6737,Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4726 u63 63) u127 127),(R (R Z7844 u40 40) u104 104),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1614,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1614,Z1614⟩,⟨(R u62 Z2365 62),(R (R Z5849 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3121 u122 122),Z6963,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z679,Z5007,Z679,Z679⟩,⟨Z1765,Z5604,Z1765,Z1765⟩,⟨(R Z2584 u18 18),Z6144,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3441,(R Z7248 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,Z7598,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z5136 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,(R (R Z5707 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2740,(R Z6548 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7747 u28 28),(R u71 Z328 71)⟩,⟨(R Z1232 u86 86),(R Z5439 u91 91),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2239,(R (R Z5782 u63 63) u127 127),Z2239,Z2239⟩,⟨(R Z2929 u104 104),Z6816,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1658 u94 94),(R Z5532 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2434,(R (R Z5867 u63 63) u127 127),Z2434,Z2434⟩,⟨(R u126 Z3202 126),Z7023,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z719 7),Z5023,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1799,(R Z5626 u109 109),Z1799,Z1799⟩,⟨Z2637,Z6232,Z2637,Z2637⟩,⟨Z3528,(R (R Z7284 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7646 u28 28),(R u65 Z66 65)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R Z5153 u84 84),(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨Z2083,(R Z5726 u109 109),Z2083,Z2083⟩,⟨(R u62 Z2783 62),Z6596,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4511 u63 63) u127 127),(R (R Z7771 u40 40) u104 104),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5458 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2272 76),Z5803,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z2956 121),Z6854,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4968 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1712,(R (R Z5562 u93 93) u109 109),Z1712,Z1712⟩,⟨Z2486,Z5987,Z2486,Z2486⟩,⟨Z3323,(R (R Z7113 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z758,Z5043,Z758,Z758⟩,⟨Z1832,Z5650,Z1832,Z1832⟩,⟨Z2660,Z6308,Z2660,Z2660⟩,⟨Z3609,Z7363,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3955,(R (R (R Z7692 u28 28) u40 40) u104 104),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R (R Z5746 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2831,Z6668,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4618 u63 63) u127 127),(R (R Z7803 u40 40) u104 104),(R u65 Z431 65)⟩,⟨(R u62 Z1516 62),(R (R Z5481 u91 91) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2297,(R Z5828 u109 109),Z2297,Z2297⟩,⟨(R u57 Z3033 57),Z6919,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z626,Z4989,Z626,Z626⟩,⟨Z1749,Z5587,Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z6056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3382,(R (R Z7183 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z800,(R (R Z5093 u84 84) u91 91),Z800,Z800⟩,⟨Z1868,Z5669,Z1868,Z1868⟩,⟨Z2676,Z6428,Z2676,Z2676⟩,⟨Z3651,(R (R Z7429 u40 40) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R (R Z7583 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z917,(R Z5120 u84 84),Z917,Z917⟩,⟨(R Z1945 u40 40),Z5695,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2709,Z6504,Z2709,Z2709⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7728,(R (R Z296 u69 69) u86 86)⟩,⟨Z1182,(R (R Z5424 u91 91) u93 93),Z1182,Z1182⟩,⟨Z2220,Z5768,Z2220,Z2220⟩,⟨(R (R Z2904 u40 40) u64 64),Z6749,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4906 u84 84) u91 91),(R (R Z7848 u40 40) u104 104),Z484⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5513 u93 93) u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),Z5854,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6987 u40 40) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z696,(R (R Z5011 u63 63) u127 127),Z696,Z696⟩,⟨Z1771,Z5610,Z1771,Z1771⟩,⟨(R u82 Z2596 82),Z6172,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3469,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7605,(R u65 Z33 65)⟩,⟨Z977,(R Z5141 u84 84),Z977,Z977⟩,⟨(R u7 Z1992 7),Z5713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2758,(R Z6556 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),Z4425,(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5444 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z5786,Z2243,Z2243⟩,⟨(R u57 Z2938 57),(R Z6829 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4955 u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u1 Z1674 1),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5871 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨(R u126 Z3302 126),(R Z7058 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5028 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1813,Z5632,Z1813,Z1813⟩,⟨Z2644,Z6252,Z2644,Z2644⟩,⟨Z3545,(R Z7297 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7651 u28 28),(R u65 Z70 65)⟩,⟨(R u22 Z1079 22),(R Z5158 u84 84),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u57 Z2095 57),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u22 Z2790 22) 62),(R (R Z6611 u40 40) u104 104),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨Z387,Z4554,Z7778,Z387⟩,⟨(R u90 Z1433 90),(R Z5466 u91 91),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2276,Z5808,Z2276,Z2276⟩,⟨(R u121 Z2960 121),(R (R Z6874 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4973 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1724,(R Z5569 u93 93),Z1724,Z1724⟩,⟨Z2499,Z6004,Z2499,Z2499⟩,⟨Z3333,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z783 u12 12),Z5048,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1846,Z5654,Z1846,Z1846⟩,⟨Z2664,(R (R Z6332 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3615,(R (R Z7372 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4078,Z7699,(R u76 Z185 76)⟩,⟨(R u7 Z1143 7),(R Z5181 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,Z5750,Z2173,Z2173⟩,⟨Z2854,(R (R Z6684 u40 40) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R Z7811 u40 40) u104 104),(R (R Z461 u12 12) u26 26)⟩,⟨Z1574,(R Z5489 u91 91),Z1574,Z1574⟩,⟨Z2310,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2310,Z2310⟩,⟨(R u121 Z3058 121),Z6925,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z4993,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1753,Z5591,Z1753,Z1753⟩,⟨(R u121 Z2544 121),Z6068,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3388,Z7193,Z3388,Z3388⟩⟩,⟨⟨Z804,(R (R Z5097 u84 84) u91 91),Z804,Z804⟩,⟨Z1877,Z5673,Z1877,Z1877⟩,⟨Z2680,Z6443,Z2680,Z2680⟩,⟨Z3707,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R Z7588 u28 28),(R u1 Z16 1)⟩,⟨Z928,(R Z5124 u84 84),Z928,Z928⟩,⟨Z1957,Z5699,Z1957,Z1957⟩,⟨(R Z2717 u84 84),(R (R Z6515 u40 40) u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4334 u91 91),(R Z7734 u28 28),(R u7 Z315 7)⟩,⟨(R u22 Z1197 22),(R (R Z5428 u91 91) u93 93),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2226,Z5772,Z2226,Z2226⟩,⟨Z2911,Z6764,Z2911,Z2911⟩⟩,⟨⟨(R Z515 u12 12),(R Z4911 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1649,(R Z5518 u93 93),Z1649,Z1649⟩,⟨(R u126 Z2394 126),Z5858,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u62 Z3191 62),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z703 u94 94),Z5015,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1789,Z5615,Z1789,Z1789⟩,⟨(R Z2607 u122 122),Z6192,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7616,(R u1 Z37 1)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5145 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1997 7),(R Z5717 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2769,(R Z6568 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z336 7),Z4453,(R (R (R Z7760 u28 28) u40 40) u104 104),(R u7 Z336 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5448 u91 91),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2248,(R Z5792 u109 109),Z2248,Z2248⟩,⟨(R u57 Z2942 57),(R Z6844 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4959 u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1694 65),(R Z5547 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z5930,Z2461,Z2461⟩,⟨(R u126 Z3306 126),Z7064,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5033 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1817,Z5636,Z1817,Z1817⟩,⟨Z2648,Z6268,Z2648,Z2648⟩,⟨Z3574,Z7303,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7659,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1092 22),(R Z5163 u84 84),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u121 Z2123 121),Z5736,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2806 126),Z6628,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4582,(R (R Z7782 u40 40) u104 104),(R u65 Z415 65)⟩,⟨Z1469,(R Z5471 u91 91),Z1469,Z1469⟩,⟨(R u76 Z2281 76),Z5814,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6891 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1734,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1734,Z1734⟩,⟨(R Z2504 u104 104),Z6020,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3351,(R (R Z7153 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z790 76),Z5054,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1853,Z5660,Z1853,Z1853⟩,⟨Z2668,Z6348,Z2668,Z2668⟩,⟨Z3619,Z7411,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,Z7705,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5185 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),Z5754,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2863,Z6708,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z467 76),Z4674,(R (R Z7825 u40 40) u104 104),(R u76 Z467 76)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5495 u91 91),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2348,Z5839,Z2348,Z2348⟩,⟨(R (R Z3093 u28 28) u64 64),Z6933,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z654,Z4998,Z654,Z654⟩,⟨Z1757,Z5596,Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6100,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3415,(R Z7217 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1898,Z5678,Z1898,Z1898⟩,⟨Z2684,(R Z6456 u28 28),Z2684,Z2684⟩,⟨Z3713,Z7461,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R Z7593 u28 28),(R u65 Z21 65)⟩,⟨Z941,(R Z5132 u84 84),Z941,Z941⟩,⟨(R Z1971 u104 104),Z5703,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2729,Z6527,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z7738 u28 28),(R u71 Z320 71)⟩,⟨Z1228,(R Z5434 u91 91),Z1228,Z1228⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨(R Z2925 u104 104),(R (R Z6788 u40 40) u104 104),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4916 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1653 u94 94),(R Z5522 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2406,(R (R Z5862 u63 63) u127 127),Z2406,Z2406⟩,⟨(R u126 Z3195 126),Z7007,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1793,Z5622,Z1793,Z1793⟩,⟨Z2623,Z6212,Z2623,Z2623⟩,⟨Z3512,(R (R Z7267 u40 40) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R (R Z7626 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z1049,(R (R Z5149 u84 84) u109 109),Z1049,Z1049⟩,⟨(R u71 Z2021 71),Z5722,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2774 62),Z6580,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4478,(R Z7765 u28 28),(R u7 Z342 7)⟩,⟨Z1355,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1355,Z1355⟩,⟨Z2256,Z5798,Z2256,Z2256⟩,⟨(R u57 Z2947 57),Z6848,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4963 u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1701 65),(R Z5552 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5968,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3319,(R (R Z7077 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),Z5038,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,(R (R Z5642 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2656,Z6288,Z2656,Z2656⟩,⟨Z3591,(R Z7353 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R (R Z7680 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u22 (R Z1101 u18 18) 22),(R Z5172 u84 84),(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨Z2147,Z5741,Z2147,Z2147⟩,⟨Z2825,Z6652,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4602,(R (R Z7790 u40 40) u104 104),(R u65 Z424 65)⟩,⟨(R u62 Z1504 62),(R Z5475 u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2286 76),(R Z5819 u109 109),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨Z620,Z4984,Z620,Z620⟩,⟨Z1741,(R Z5581 u93 93),Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6036,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3357,Z7173,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5089 u84 84) u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1864,(R Z5664 u109 109),Z1864,Z1864⟩,⟨Z2672,Z6413,Z2672,Z2672⟩,⟨Z3644,Z7420,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u22 Z263 22),(R Z4150 u84 84),(R (R Z7713 u40 40) u104 104),(R u22 Z263 22)⟩,⟨(R u71 Z1165 71),(R Z5190 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z5759,Z2194,Z2194⟩,⟨Z2874,(R Z6721 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z473,(R (R Z4706 u63 63) u127 127),Z7831,Z473⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5502 u63 63) u91 91) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u62 Z2358 62),Z5844,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3117,(R (R Z6941 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z658,Z5002,Z658,Z658⟩,⟨Z1761,(R Z5600 u109 109),Z1761,Z1761⟩,⟨Z2566,Z6120,Z2566,Z2566⟩,⟨Z3425,(R (R Z7233 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5106 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5683 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2694,Z6472,Z2694,Z2694⟩,⟨Z3733,Z7472,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,Z7576,(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5116 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1924,(R (R Z5692 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2703,(R Z6495 u28 28),Z2703,Z2703⟩⟩,⟨⟨Z291,(R Z4178 u84 84),(R (R Z7724 u40 40) u104 104),Z291⟩,⟨(R u71 Z1174 71),(R (R Z5420 u91 91) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z5765 u109 109),Z2212,Z2212⟩,⟨Z2885,(R (R Z6743 u40 40) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4727 u63 63) u127 127),(R (R Z7845 u40 40) u104 104),(R u76 Z481 76)⟩,⟨Z1620,(R Z5509 u93 93),Z1620,Z1620⟩,⟨(R u62 Z2367 62),Z5850,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3123 u122 122),(R (R Z6966 u40 40) u104 104),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z680,Z5008,Z680,Z680⟩,⟨Z1767,Z5605,Z1767,Z1767⟩,⟨(R Z2585 u18 18),Z6148,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3443,(R Z7249 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,Z7601,(R u65 Z27 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1976 u104 104),(R Z5709 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2741,(R (R (R Z6549 u28 28) u40 40) u104 104),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u71 Z329 71)⟩,⟨(R Z1233 u84 84),(R Z5440 u91 91),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2240,Z5783,Z2240,Z2240⟩,⟨(R Z2930 u104 104),(R Z6819 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4952 u91 91) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1659,(R (R Z5534 u93 93) u109 109),Z1659,Z1659⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5868 u63 63) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R u126 Z3207 126),(R (R Z7029 u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),Z5025,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1802,(R Z5627 u109 109),Z1802,Z1802⟩,⟨Z2640,Z6236,Z2640,Z2640⟩,⟨Z3530,(R (R Z7285 u40 40) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3862,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R Z5154 u84 84),(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,⟨(R u57 Z2086 57),(R Z5728 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2786 62),Z6600,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4514,Z7772,(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z5461 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2273,Z5804,Z2273,Z2273⟩,⟨(R u121 Z2957 121),(R (R Z6858 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4969 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1713,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1713,Z1713⟩,⟨Z2487,Z5988,Z2487,Z2487⟩,⟨Z3324,(R (R Z7123 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z774,Z5044,Z774,Z774⟩,⟨Z1833,(R (R Z5651 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2661,Z6316,Z2661,Z2661⟩,⟨Z3610,(R (R Z7365 u40 40) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3963,(R Z7693 u28 28),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5178 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,Z5747,Z2162,Z2162⟩,⟨Z2837,Z6672,Z2837,Z2837⟩⟩,⟨⟨Z436,(R (R Z4619 u63 63) u127 127),(R (R Z7808 u40 40) u104 104),Z436⟩,⟨(R u62 (R u22 Z1520 22) 62),(R (R Z5482 u91 91) u109 109),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨Z2299,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2299,Z2299⟩,⟨(R u57 Z3034 57),Z6920,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z4990 u63 63) u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1750,Z5588,Z1750,Z1750⟩,⟨(R u121 Z2538 121),Z6057,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3384,Z7185,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1869 u104 104),Z5670,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2677,(R (R Z6432 u40 40) u104 104),Z2677,Z2677⟩,⟨Z3672,(R (R Z7439 u40 40) u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7584,(R u1 Z13 1)⟩,⟨Z919,(R Z5121 u84 84),Z919,Z919⟩,⟨(R Z1948 u40 40),Z5696,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2714 u84 84),Z6508,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R (R Z4313 u91 91) u93 93),Z7729,(R (R Z297 u69 69) u86 86)⟩,⟨(R u22 Z1183 22),(R (R Z5425 u91 91) u93 93),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2222,Z5769,Z2222,Z2222⟩,⟨Z2905,Z6753,Z2905,Z2905⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4907 u84 84) u93 93),Z7852,(R u90 Z485 90)⟩,⟨Z1637,(R Z5514 u93 93),Z1637,Z1637⟩,⟨(R u126 Z2390 126),Z5855,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6990,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),Z5012,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1773,Z5612,Z1773,Z1773⟩,⟨(R u82 Z2599 82),Z6176,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3470,(R Z7253 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R Z7607 u40 40) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z980,(R Z5142 u84 84),Z980,Z980⟩,⟨(R u7 Z1993 7),Z5714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2761,(R Z6560 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4427,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5445 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2244,(R (R Z5787 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u57 Z2939 57),(R (R Z6834 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4956 u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1675 1),(R Z5542 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2452 u127 127),(R (R Z5872 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨(R u126 Z3303 126),Z7059,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5029 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,Z5633,Z1814,Z1814⟩,⟨Z2645,(R Z6256 u28 28),Z2645,Z2645⟩,⟨Z3548,Z7298,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3868,Z7654,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u22 Z1080 22),(R Z5160 u84 84),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u121 Z2112 121),Z5732,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u22 Z2792 22) 62),(R (R Z6612 u40 40) u104 104),(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4562,Z7779,(R u1 Z389 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5467 u91 91),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2277 76),(R (R Z5810 u63 63) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z2961 121),(R (R Z6875 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4975 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1726,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1726,Z1726⟩,⟨(R Z2501 u104 104),Z6008,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3335,(R (R Z7140 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5050 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1847,(R Z5655 u109 109),Z1847,Z1847⟩,⟨Z2665,Z6336,Z2665,Z2665⟩,⟨Z3616,(R (R Z7378 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4082,(R (R Z7700 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R (R Z5751 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2855,(R (R Z6688 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z462 u12 12),Z4666,(R (R Z7818 u40 40) u104 104),(R Z462 u12 12)⟩,⟨(R Z1577 u63 63),(R Z5491 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2316,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2316,Z2316⟩,⟨(R (R Z3069 u91 91) u127 127),Z6926,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z4994 u109 109),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1754,Z5592,Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z6080,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3390,(R (R Z7197 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z808,(R (R Z5098 u84 84) u91 91),Z808,Z808⟩,⟨Z1879,Z5674,Z1879,Z1879⟩,⟨Z2681,Z6444,Z2681,Z2681⟩,⟨Z3708,(R Z7449 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R Z7590 u28 28),(R u1 Z17 1)⟩,⟨Z930,(R (R (R Z5126 u63 63) u84 84) u127 127),Z930,Z930⟩,⟨Z1959,Z5700,Z1959,Z1959⟩,⟨(R Z2718 u84 84),(R (R Z6516 u40 40) u104 104),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4359 u91 91),(R Z7735 u28 28),(R u7 Z316 7)⟩,⟨Z1200,(R (R (R (R Z5430 u63 63) u91 91) u93 93) u127 127),Z1200,Z1200⟩,⟨Z2230,(R (R Z5773 u63 63) u127 127),Z2230,Z2230⟩,⟨Z2913,Z6767,Z2913,Z2913⟩⟩,⟨⟨(R Z517 u12 12),(R Z4912 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1650,(R Z5519 u93 93),Z1650,Z1650⟩,⟨(R Z2396 u109 109),(R (R Z5859 u63 63) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R u62 Z3192 62),(R Z6998 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z704 u94 94),Z5016,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1790,(R (R Z5616 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2613,(R Z6196 u28 28),Z2613,Z2613⟩,⟨Z3501,(R (R Z7260 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R (R Z7623 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z5146 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u71 Z2016 71),Z5718,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2770,Z6572,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z337 7),Z4462,(R (R (R Z7761 u28 28) u40 40) u104 104),(R u7 Z337 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5450 u91 91),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2250,(R Z5794 u109 109),Z2250,Z2250⟩,⟨(R u57 Z2943 57),(R Z6845 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4960 u91 91),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1695 65),(R Z5548 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2467,Z5956,Z2467,Z2467⟩,⟨(R Z3315 u127 127),(R Z7072 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R (R Z5637 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2649,Z6272,Z2649,Z2649⟩,⟨Z3575,Z7323,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R (R Z7662 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 (R Z1097 u18 18) 22),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u22 (R Z1097 u18 18) 22),(R u22 (R Z1097 u18 18) 22)⟩,⟨(R u121 Z2125 121),(R (R Z5737 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2809 126),Z6632,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4586 u63 63) u127 127),(R (R Z7787 u40 40) u104 104),(R u65 Z418 65)⟩,⟨Z1470,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1470,Z1470⟩,⟨(R u76 Z2283 76),(R (R Z5815 u63 63) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6892,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z599,Z4980,Z599,Z599⟩,⟨Z1735,(R Z5577 u93 93),Z1735,Z1735⟩,⟨(R Z2505 u104 104),Z6024,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3352,(R (R Z7163 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5055 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1854,Z5661,Z1854,Z1854⟩,⟨Z2669,Z6404,Z2669,Z2669⟩,⟨Z3620,(R Z7413 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R (R Z7707 u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u122 122),Z5755,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2864,Z6712,Z2864,Z2864⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4691 u63 63) u127 127),(R (R Z7826 u40 40) u104 104),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z5496 u91 91),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u62 Z2351 62),Z5840,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6936 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z655,Z4999,Z655,Z655⟩,⟨Z1758,(R (R Z5597 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2560,Z6104,Z2560,Z2560⟩,⟨Z3417,(R (R Z7222 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5102 u84 84) u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1900,(R (R Z5679 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2685,Z6460,Z2685,Z2685⟩,⟨Z3716,(R (R Z7463 u40 40) u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R Z7594 u28 28),(R u65 Z22 65)⟩,⟨Z942,(R Z5133 u84 84),Z942,Z942⟩,⟨(R Z1972 u104 104),(R (R Z5704 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2732,Z6528,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z321 71),(R Z4382 u93 93),(R Z7739 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5436 u91 91),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2236,Z5777,Z2236,Z2236⟩,⟨Z2926,Z6807,Z2926,Z2926⟩⟩,⟨⟨(R u76 Z526 76),(R Z4917 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1654 u94 94),(R Z5527 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2408,Z5863,Z2408,Z2408⟩,⟨(R u126 Z3197 126),Z7009,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5020 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1794,Z5623,Z1794,Z1794⟩,⟨Z2632,(R (R Z6216 u40 40) u104 104),Z2632,Z2632⟩,⟨Z3515,(R (R Z7273 u40 40) u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7628,(R u65 Z63 65)⟩,⟨Z1062,(R Z5150 u84 84),Z1062,Z1062⟩,⟨(R u71 Z2022 71),Z5723,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2777 62),(R (R Z6584 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4486,(R Z7766 u28 28),(R u71 Z361 71)⟩,⟨Z1358,(R Z5454 u91 91),Z1358,Z1358⟩,⟨Z2259,Z5799,Z2259,Z2259⟩,⟨(R u57 Z2948 57),Z6849,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1703 65),(R Z5556 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5972,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3320,Z7078,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,(R (R Z5646 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2657,Z6292,Z2657,Z2657⟩,⟨Z3593,(R Z7354 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R (R Z7681 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 (R Z1102 u18 18) 22),(R Z5173 u84 84),(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨Z2151,(R (R Z5742 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2826,(R (R Z6656 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),Z4603,Z7791,(R u65 Z427 65)⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z5478 u91 91),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨(R u76 Z2287 76),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3020 57),Z6901,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z621,Z4985,Z621,Z621⟩,⟨Z1743,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5090 u84 84) u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1865 u104 104),Z5665,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2673,Z6416,Z2673,Z2673⟩,⟨Z3645,Z7421,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z4154 u84 84),Z7716,(R u22 Z267 22)⟩,⟨(R u71 Z1167 71),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R (R Z5760 u63 63) u127 127),Z2196,Z2196⟩,⟨(R Z2875 u127 127),(R (R Z6726 u40 40) u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4707 u63 63) u127 127),(R (R Z7834 u40 40) u104 104),(R u90 Z476 90)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5503 u91 91),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u62 Z2360 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3118 u122 122),Z6942,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z663,Z5003,Z663,Z663⟩,⟨Z1762,Z5601,Z1762,Z1762⟩,⟨Z2572,Z6124,Z2572,Z2572⟩,⟨Z3427,(R Z7238 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u69 69),(R Z5685 u109 109),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2695,(R (R Z6476 u40 40) u104 104),Z2695,Z2695⟩,⟨Z3735,(R (R Z7479 u40 40) u104 104),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5117 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1931,Z5693,Z1931,Z1931⟩,⟨Z2704,Z6497,Z2704,Z2704⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z4182 u84 84),(R (R Z7725 u40 40) u104 104),(R (R Z294 u69 69) u86 86)⟩,⟨(R u71 Z1175 71),(R (R Z5421 u91 91) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,(R Z5766 u109 109),Z2213,Z2213⟩,⟨(R (R Z2899 u40 40) u64 64),Z6746,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4730 u63 63) u127 127),(R (R Z7846 u40 40) u104 104),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5510 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),(R (R Z5851 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3124,Z6969,Z3124,Z3124⟩⟩,⟨⟨Z683,Z5009,Z683,Z683⟩,⟨Z1768,(R (R Z5607 u63 63) u127 127),Z1768,Z1768⟩,⟨(R Z2586 u18 18),(R (R Z6152 u40 40) u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3445,(R Z7250 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7603,(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5138 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨Z2744,(R (R (R Z6551 u28 28) u40 40) u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z330 71),Z4421,(R Z7750 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R (R Z5442 u63 63) u91 91) u127 127),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2241,Z5784,Z2241,Z2241⟩,⟨(R u57 Z2935 57),(R (R Z6824 u40 40) u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4953 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1663 1),(R Z5535 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u109 109),Z5869,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7032,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z5026,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R Z5628 u109 109),Z1805,Z1805⟩,⟨Z2642,Z6244,Z2642,Z2642⟩,⟨Z3531,(R (R Z7286 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7649 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z5155 u84 84),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5729 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u22 Z2787 22) 62),Z6608,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4534,Z7775,(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2274,Z5805,Z2274,Z2274⟩,⟨(R u121 Z2958 121),(R (R Z6864 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4971 u93 93) u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1714,(R Z5566 u93 93),Z1714,Z1714⟩,⟨Z2490,(R Z5992 u28 28),Z2490,Z2490⟩,⟨Z3326,Z7126,Z3326,Z3326⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5046 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1834,(R (R Z5652 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2662,Z6324,Z2662,Z2662⟩,⟨Z3613,Z7367,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,(R Z4062 u91 91),(R Z7695 u28 28),Z164⟩,⟨(R u7 Z1139 7),(R Z5179 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z5748,Z2164,Z2164⟩,⟨(R Z2850 u63 63),(R (R Z6676 u40 40) u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z440,(R Z4642 u109 109),(R (R Z7809 u40 40) u104 104),Z440⟩,⟨Z1553,(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),Z1553,Z1553⟩,⟨Z2306,(R Z5832 u109 109),Z2306,Z2306⟩,⟨(R u121 Z3046 121),(R Z6922 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4991,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1751,Z5589,Z1751,Z1751⟩,⟨(R u121 Z2541 121),Z6060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3385,Z7189,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5095 u84 84) u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1870 u104 104),(R (R Z5671 u63 63) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2678,Z6436,Z2678,Z2678⟩,⟨Z3675,(R Z7444 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,Z7586,(R u1 Z14 1)⟩,⟨Z922,(R Z5122 u84 84),Z922,Z922⟩,⟨Z1949,(R (R Z5697 u63 63) u127 127),Z1949,Z1949⟩,⟨(R Z2715 u84 84),Z6512,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4327 u91 91),Z7732,(R (R Z298 u69 69) u86 86)⟩,⟨(R u22 Z1193 22),(R (R Z5426 u91 91) u93 93),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2223,Z5770,Z2223,Z2223⟩,⟨Z2908,(R Z6754 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4909 u84 84),Z493,Z493⟩,⟨Z1640,(R Z5516 u93 93),Z1640,Z1640⟩,⟨(R u126 Z2391 126),(R (R Z5856 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z5013 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1787,Z5613,Z1787,Z1787⟩,⟨(R u82 Z2602 82),Z6184,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3471,(R Z7254 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R (R Z7613 u40 40) u104 104),Z35⟩,⟨Z989,(R Z5143 u84 84),Z989,Z989⟩,⟨(R u7 Z1995 7),Z5715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2766,(R Z6563 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z334,Z4430,(R Z7757 u28 28),Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5446 u91 91) u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2245,(R (R Z5788 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u57 Z2940 57),(R Z6839 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4957 u91 91),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1689 65),(R (R Z5543 u93 93) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5890,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨(R u126 Z3304 126),Z7061,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5030 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1815,Z5634,Z1815,Z1815⟩,⟨Z2646,Z6260,Z2646,Z2646⟩,⟨Z3551,Z7300,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R (R Z7655 u40 40) u104 104),Z88⟩,⟨(R u22 Z1084 22),(R Z5161 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u121 Z2117 121),Z5734,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2800 126),Z6616,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4570,Z7780,(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),(R Z5468 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2278 76),Z5811,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z2962 121),(R (R Z6876 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4976 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1727,(R Z5573 u93 93),Z1727,Z1727⟩,⟨(R Z2502 u104 104),(R (R Z6012 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3337,Z7143,Z3337,Z3337⟩⟩,⟨⟨Z787,Z5051,Z787,Z787⟩,⟨Z1848,Z5656,Z1848,Z1848⟩,⟨Z2666,Z6340,Z2666,Z2666⟩,⟨Z3617,(R (R Z7388 u40 40) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4086,Z7702,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5183 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u122 122),(R (R Z5752 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2857,Z6700,Z2857,Z2857⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4670 u63 63) u127 127),(R (R Z7823 u40 40) u104 104),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1578 u63 63),(R Z5492 u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2318,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2318,Z2318⟩,⟨Z3071,(R (R Z6927 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z652,Z4995,Z652,Z652⟩,⟨Z1755,Z5593,Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R (R Z6084 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3412,Z7199,Z3412,Z3412⟩⟩,⟨⟨Z811,(R (R Z5099 u84 84) u91 91),Z811,Z811⟩,⟨Z1885,Z5676,Z1885,Z1885⟩,⟨Z2682,Z6448,Z2682,Z2682⟩,⟨Z3710,(R Z7450 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R Z7591 u28 28),(R u1 Z18 1)⟩,⟨Z938,(R Z5127 u84 84),Z938,Z938⟩,⟨Z1968,(R (R Z5701 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2719,Z6520,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R Z4362 u91 91),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u7 Z317 7)⟩,⟨Z1207,(R Z5431 u91 91),Z1207,Z1207⟩,⟨Z2232,Z5774,Z2232,Z2232⟩,⟨Z2917,(R (R Z6774 u40 40) u104 104),Z2917,Z2917⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4913 u84 84) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1651,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1651,Z1651⟩,⟨Z2401,Z5860,Z2401,Z2401⟩,⟨(R u62 Z3193 62),(R Z7000 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z705,Z5017,Z705,Z705⟩,⟨Z1791,Z5618,Z1791,Z1791⟩,⟨Z2619,Z6200,Z2619,Z2619⟩,⟨Z3503,Z7261,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R (R Z7624 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1023,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z5719,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2771,Z6573,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4466 u63 63) u127 127),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5451 u91 91),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2253,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2253,Z2253⟩,⟨(R u57 Z2945 57),(R Z6846 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4961 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5960,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z5036,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,Z5638,Z1820,Z1820⟩,⟨Z2652,(R (R Z6276 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3579,(R Z7333 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,Z7672,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u22 (R Z1098 u18 18) 22),(R (R Z5165 u84 84) u109 109),(R u22 (R Z1098 u18 18) 22),(R u22 (R Z1098 u18 18) 22)⟩,⟨(R Z2131 u109 109),Z5739,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z2812 126),(R (R Z6636 u40 40) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u109 109),(R (R Z7788 u40 40) u104 104),(R u65 Z421 65)⟩,⟨Z1471,(R (R Z5473 u91 91) u109 109),Z1471,Z1471⟩,⟨(R u76 Z2284 76),(R (R Z5816 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6894,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z609,Z4981,Z609,Z609⟩,⟨Z1739,(R Z5578 u93 93),Z1739,Z1739⟩,⟨(R Z2506 u104 104),Z6028,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3353,(R (R Z7165 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z794,(R (R Z5056 u63 63) u127 127),Z794,Z794⟩,⟨Z1859,(R (R Z5662 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2670,Z6408,Z2670,Z2670⟩,⟨Z3632,Z7416,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4118 u63 63) u127 127),Z7710,Z247⟩,⟨(R u71 Z1161 71),(R Z5187 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u122 122),Z5757,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2872 u127 127),Z6718,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4694,Z7827,(R u76 Z470 76)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z5498 u63 63) u91 91) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u62 Z2354 62),Z5841,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6937,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z656,Z5000,Z656,Z656⟩,⟨Z1759,Z5598,Z1759,Z1759⟩,⟨Z2561,Z6108,Z2561,Z2561⟩,⟨Z3422,Z7225,Z3422,Z3422⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5104 u84 84) u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1903,(R Z5680 u109 109),Z1903,Z1903⟩,⟨Z2686,Z6464,Z2686,Z2686⟩,⟨Z3718,Z7466,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R Z7595 u28 28),(R u65 Z23 65)⟩,⟨Z943,(R Z5134 u84 84),Z943,Z943⟩,⟨(R Z1973 u104 104),Z5705,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2735,Z6532,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R Z4386 u93 93),(R Z7740 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5437 u91 91),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2237,(R (R Z5778 u63 63) u127 127),Z2237,Z2237⟩,⟨(R Z2927 u104 104),(R Z6808 u28 28),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4918 u84 84),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1655 u94 94),(R Z5530 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2427 u63 63),(R (R Z5865 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R u126 Z3198 126),(R (R Z7011 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5021 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1796,(R (R Z5624 u63 63) u127 127),Z1796,Z1796⟩,⟨Z2634,Z6220,Z2634,Z2634⟩,⟨Z3519,(R (R Z7278 u40 40) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3859,Z7630,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R Z5151 u84 84),(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,⟨(R u71 Z2023 71),(R (R Z5724 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2780 62),Z6592,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4506,(R Z7768 u28 28),(R u71 Z362 71)⟩,⟨Z1359,(R (R Z5456 u91 91) u109 109),Z1359,Z1359⟩,⟨Z2269,Z5800,Z2269,Z2269⟩,⟨(R u121 Z2954 121),(R (R Z6851 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4966 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1704 65),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,Z5980,Z2481,Z2481⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z5647,Z1827,Z1827⟩,⟨Z2658,Z6300,Z2658,Z2658⟩,⟨Z3595,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),Z7683,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5174 u84 84),Z1129,Z1129⟩,⟨Z2157,Z5743,Z2157,Z2157⟩,⟨Z2828,Z6660,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z428 65),Z4610,Z7796,(R u65 Z428 65)⟩,⟨(R u62 Z1510 62),(R Z5479 u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u76 Z2288 76),(R Z5824 u109 109),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u57 Z3021 57),(R Z6907 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z623,Z4986,Z623,Z623⟩,⟨Z1744,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z798,(R (R Z5091 u84 84) u91 91),Z798,Z798⟩,⟨(R Z1866 u104 104),Z5666,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2674,Z6420,Z2674,Z2674⟩,⟨Z3647,Z7422,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z269,(R Z4162 u84 84),Z7717,Z269⟩,⟨(R u71 Z1169 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z5761 u109 109),Z2198,Z2198⟩,⟨(R Z2876 u127 127),Z6729,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4718 u63 63) u127 127),(R (R Z7836 u40 40) u104 104),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1606,(R (R (R Z5505 u63 63) u91 91) u127 127),Z1606,Z1606⟩,⟨(R u62 Z2362 62),Z5847,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3119 u122 122),Z6960,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z664,Z5005,Z664,Z664⟩,⟨Z1763,Z5602,Z1763,Z1763⟩,⟨Z2581,Z6128,Z2581,Z2581⟩,⟨Z3428,(R (R Z7243 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5111 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1921 u69 69) u109 109),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2697,Z6484,Z2697,Z2697⟩,⟨Z3737,(R (R Z7481 u40 40) u104 104),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7581,(R u1 Z7 1)⟩,⟨(R (R (R u82 Z913 82) u84 84) u86 86),(R Z5118 u84 84),(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,⟨Z1943,Z5694,Z1943,Z1943⟩,⟨Z2706,Z6500,Z2706,Z2706⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7726 u40 40) u104 104),(R Z295 u69 69)⟩,⟨Z1177,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1177,Z1177⟩,⟨Z2217,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2217,Z2217⟩,⟨(R Z2900 u64 64),Z6748,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4731 u63 63) u127 127),(R (R Z7847 u40 40) u104 104),(R u90 Z483 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5511 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),(R (R Z5852 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6976,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z689,Z5010,Z689,Z689⟩,⟨Z1770,Z5608,Z1770,Z1770⟩,⟨(R u82 Z2590 82),Z6168,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3446,(R Z7251 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7604,(R u65 Z32 65)⟩,⟨Z976,(R Z5139 u84 84),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5711,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2757,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),Z4423,(R Z7752 u28 28),(R u71 Z331 71)⟩,⟨Z1235,(R Z5443 u91 91),Z1235,Z1235⟩,⟨Z2242,(R (R Z5785 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u57 Z2936 57),Z6828,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4954 u91 91),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1672 1),(R Z5538 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5870 u63 63) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨(R u126 Z3301 126),(R (R Z7048 u40 40) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z723 7),Z5027,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1808,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1808,Z1808⟩,⟨Z2643,Z6248,Z2643,Z2643⟩,⟨Z3534,Z7294,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3864,(R Z7650 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u22 Z1078 22),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u57 Z2093 57),(R Z5730 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z2789 62),(R (R Z6609 u40 40) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z386 u104 104),Z4546,(R (R Z7777 u40 40) u104 104),(R Z386 u104 104)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5465 u91 91) u109 109),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2275 76),(R (R Z5806 u63 63) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z2959 121),(R (R Z6869 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4972 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1723,(R Z5568 u93 93),Z1723,Z1723⟩,⟨Z2493,Z5996,Z2493,Z2493⟩,⟨Z3328,Z7127,Z3328,Z3328⟩⟩,⟨⟨(R Z780 u12 12),Z5047,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1838,Z5653,Z1838,Z1838⟩,⟨Z2663,Z6328,Z2663,Z2663⟩,⟨Z3614,Z7368,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4066 u93 93),(R Z7696 u28 28),(R Z166 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5180 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R (R Z5749 u63 63) u127 127),Z2171,Z2171⟩,⟨Z2852,(R (R Z6680 u40 40) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z447,(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R Z7810 u40 40) u104 104),Z447⟩,⟨Z1554,(R Z5488 u91 91),Z1554,Z1554⟩,⟨Z2308,(R Z5833 u109 109),Z2308,Z2308⟩,⟨(R u121 Z3047 121),Z6923,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4992,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1752,(R Z5590 u109 109),Z1752,Z1752⟩,⟨(R u121 Z2542 121),(R Z6064 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3386,(R Z7192 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5096 u84 84) u91 91),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1871,(R Z5672 u109 109),Z1871,Z1871⟩,⟨Z2679,Z6440,Z2679,Z2679⟩,⟨Z3677,(R Z7446 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7587,(R u1 Z15 1)⟩,⟨Z926,(R Z5123 u84 84),Z926,Z926⟩,⟨(R Z1950 u40 40),Z5698,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2716 u84 84),(R (R Z6513 u40 40) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4330 u91 91),(R Z7733 u28 28),(R u7 Z304 7)⟩,⟨(R u22 Z1195 22),(R (R Z5427 u91 91) u93 93),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2224,Z5771,Z2224,Z2224⟩,⟨Z2909,(R (R Z6759 u40 40) u104 104),Z2909,Z2909⟩⟩,⟨⟨(R Z514 u12 12),(R Z4910 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1642,(R Z5517 u93 93),Z1642,Z1642⟩,⟨(R u126 Z2393 126),Z5857,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u62 Z3181 62),(R Z6995 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z702 u94 94),Z5014,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1788,Z5614,Z1788,Z1788⟩,⟨(R u82 Z2605 82),Z6188,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3472,(R Z7255 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z7615,(R u1 Z36 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5144 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2767,(R Z6565 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z335 7),Z4434,(R (R (R Z7759 u28 28) u40 40) u104 104),(R u7 Z335 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5447 u91 91),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2247,(R Z5790 u109 109),Z2247,Z2247⟩,⟨(R u57 Z2941 57),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4958 u91 91) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1692 65),(R Z5544 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5918,Z2454,Z2454⟩,⟨(R u126 Z3305 126),(R (R Z7063 u40 40) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5032 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1816,Z5635,Z1816,Z1816⟩,⟨Z2647,Z6264,Z2647,Z2647⟩,⟨Z3572,(R (R Z7302 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,Z7657,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1090 22),(R Z5162 u84 84),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u121 Z2119 121),Z5735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2803 126),Z6620,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4578,Z7781,(R u1 Z398 1)⟩,⟨Z1461,(R Z5470 u91 91),Z1461,Z1461⟩,⟨Z2279,(R (R Z5813 u63 63) u127 127),Z2279,Z2279⟩,⟨(R u121 Z2963 121),(R (R Z6877 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4977 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1729,(R Z5574 u93 93),Z1729,Z1729⟩,⟨Z2503,Z6016,Z2503,Z2503⟩,⟨Z3339,(R (R Z7147 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z788,(R (R Z5053 u63 63) u127 127),Z788,Z788⟩,⟨Z1852,Z5659,Z1852,Z1852⟩,⟨Z2667,Z6344,Z2667,Z2667⟩,⟨Z3618,(R (R Z7390 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,Z7703,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5184 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u122 122),(R Z5753 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2858,Z6704,Z2858,Z2858⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4671 u63 63) u127 127),(R (R Z7824 u40 40) u104 104),(R (R Z466 u12 12) u26 26)⟩,⟨(R Z1579 u63 63),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2320,Z5838,Z2320,Z2320⟩,⟨(R Z3092 u64 64),Z6928,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z653,Z4996,Z653,Z653⟩,⟨Z1756,Z5595,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6092,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3413,Z7216,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5100 u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z5677,Z1888,Z1888⟩,⟨Z2683,Z6452,Z2683,Z2683⟩,⟨Z3712,(R (R Z7456 u40 40) u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z940,(R Z5128 u84 84),Z940,Z940⟩,⟨Z1969,Z5702,Z1969,Z1969⟩,⟨Z2723,Z6524,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z7737 u28 28),(R u71 Z319 71)⟩,⟨Z1217,(R Z5433 u91 91),Z1217,Z1217⟩,⟨Z2233,Z5775,Z2233,Z2233⟩,⟨Z2922,(R Z6783 u28 28),Z2922,Z2922⟩⟩,⟨⟨Z519,(R Z4914 u84 84),Z519,Z519⟩,⟨Z1652,(R Z5521 u93 93),Z1652,Z1652⟩,⟨Z2402,(R (R Z5861 u63 63) u127 127),Z2402,Z2402⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7004 u40 40) u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z5018,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1792,Z5619,Z1792,Z1792⟩,⟨Z2620,Z6208,Z2620,Z2620⟩,⟨Z3505,Z7262,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R (R Z7625 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u22 Z1032 22),(R Z5148 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u71 Z2019 71),Z5721,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,Z6576,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4467 u63 63) u127 127),(R Z7764 u28 28),(R u7 Z340 7)⟩,⟨Z1352,(R Z5452 u91 91),Z1352,Z1352⟩,⟨Z2254,Z5796,Z2254,Z2254⟩,⟨(R u57 Z2946 57),(R Z6847 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4962 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1700 65),(R (R Z5551 u93 93) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),Z5964,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1821,Z5640,Z1821,Z1821⟩,⟨Z2655,Z6284,Z2655,Z2655⟩,⟨Z3589,Z7344,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R (R Z7678 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u22 (R Z1099 u18 18) 22),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u22 (R Z1099 u18 18) 22),(R u22 (R Z1099 u18 18) 22)⟩,⟨Z2136,Z5740,Z2136,Z2136⟩,⟨(R u126 Z2815 126),Z6644,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4594,(R (R Z7789 u40 40) u104 104),(R u65 Z422 65)⟩,⟨Z1472,(R Z5474 u91 91),Z1472,Z1472⟩,⟨Z2285,(R Z5817 u109 109),Z2285,Z2285⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6896 u40 40) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z615,(R Z4983 u109 109),Z615,Z615⟩,⟨Z1740,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1740,Z1740⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨Z3355,(R (R Z7166 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5088 u84 84) u91 91) u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1860,Z5663,Z1860,Z1860⟩,⟨Z2671,(R Z6412 u28 28),Z2671,Z2671⟩,⟨Z3642,(R (R Z7418 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u22 Z259 22),(R Z4146 u84 84),Z7711,(R u22 Z259 22)⟩,⟨(R u71 Z1163 71),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z5758,Z2189,Z2189⟩,⟨(R Z2873 u127 127),Z6720,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),Z4702,Z7830,(R u90 Z472 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5500 u91 91),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),(R (R Z5842 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3105,Z6939,Z3105,Z3105⟩⟩,⟨⟨Z657,(R (R Z5001 u63 63) u127 127),Z657,Z657⟩,⟨Z1760,Z5599,Z1760,Z1760⟩,⟨Z2563,Z6112,Z2563,Z2563⟩,⟨Z3424,Z7232,Z3424,Z3424⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5105 u84 84) u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1909,(R Z5681 u109 109),Z1909,Z1909⟩,⟨Z2693,Z6468,Z2693,Z2693⟩,⟨Z3719,(R (R Z7469 u40 40) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,Z7597,(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5135 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1974 u104 104),(R (R Z5706 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2738,(R Z6536 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z327 71),(R Z4406 u93 93),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5438 u91 91),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,⟨(R Z2928 u104 104),(R (R Z6813 u40 40) u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4919 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1656 u94 94),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2432,Z5866,Z2432,Z2432⟩,⟨(R u126 Z3201 126),(R (R Z7017 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z716 7),Z5022,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,(R Z5625 u109 109),Z1797,Z1797⟩,⟨Z2635,Z6224,Z2635,Z2635⟩,⟨Z3522,(R (R Z7283 u40 40) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7631,(R u65 Z65 65)⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z5152 u84 84),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R Z2024 u104 104),(R Z5725 u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6593,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4510 u63 63) u127 127),Z7769,(R u71 Z363 71)⟩,⟨Z1361,(R Z5457 u91 91),Z1361,Z1361⟩,⟨Z2270,(R (R Z5801 u63 63) u127 127),Z2270,Z2270⟩,⟨(R u121 Z2955 121),Z6852,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4967 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1706,(R (R Z5559 u93 93) u109 109),Z1706,Z1706⟩,⟨Z2484,Z5984,Z2484,Z2484⟩,⟨Z3322,Z7105,Z3322,Z3322⟩⟩,⟨⟨Z754,(R (R Z5041 u63 63) u127 127),Z754,Z754⟩,⟨Z1828,(R (R Z5649 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2659,Z6304,Z2659,Z2659⟩,⟨Z3596,(R Z7359 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3923,(R Z7688 u28 28),Z141⟩,⟨(R u7 Z1132 7),(R Z5175 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z5744,Z2159,Z2159⟩,⟨Z2829,Z6664,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z430 65),Z4614,(R (R Z7798 u40 40) u104 104),(R u65 Z430 65)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R (R (R Z5480 u63 63) u91 91) u127 127),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨Z2289,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2289,Z2289⟩,⟨(R u57 Z3022 57),(R (R Z6912 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,Z4987,Z625,Z625⟩,⟨Z1746,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1746,Z1746⟩,⟨(R u57 Z2522 57),Z6052,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3375,Z7179,Z3375,Z3375⟩⟩,⟨⟨Z799,(R (R Z5092 u84 84) u91 91),Z799,Z799⟩,⟨(R Z1867 u104 104),Z5668,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2675,Z6424,Z2675,Z2675⟩,⟨Z3649,(R Z7424 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z284,(R Z4166 u84 84),(R (R Z7718 u40 40) u104 104),Z284⟩,⟨(R u71 Z1171 71),(R (R Z5418 u91 91) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z5763 u109 109),Z2207,Z2207⟩,⟨(R Z2877 u127 127),Z6735,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4722,(R (R Z7843 u40 40) u104 104),(R u76 Z479 76)⟩,⟨Z1609,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1609,Z1609⟩,⟨(R u62 Z2364 62),Z5848,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3120 u122 122),(R Z6961 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z667,Z5006,Z667,Z667⟩,⟨Z1764,Z5603,Z1764,Z1764⟩,⟨(R Z2582 u18 18),Z6136,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3430,Z7244,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5112 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5689,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2698,Z6488,Z2698,Z2698⟩,⟨Z3738,(R Z7568 u28 28),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35374 ok35374)
