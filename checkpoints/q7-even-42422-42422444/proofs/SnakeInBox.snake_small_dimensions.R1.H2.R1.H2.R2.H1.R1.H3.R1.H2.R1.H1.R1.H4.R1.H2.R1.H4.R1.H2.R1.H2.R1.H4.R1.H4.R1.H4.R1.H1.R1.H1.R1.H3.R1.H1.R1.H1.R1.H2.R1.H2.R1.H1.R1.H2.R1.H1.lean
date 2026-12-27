import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28182 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102259682131979) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 8855473082258443518004) (lf 15100813471) (lf 15100813471)) (node (lf 14295801989) (lf 1103503965503078436) (lf 14295801989) (lf 14295801989)) (lf 62129789796432)) (node (node (lf 1663115) (lf 1053962168901124186) (lf 1663115) (lf 1663115)) (node (lf 12349472932) (lf 136355548954736) (lf 12349472932) (lf 12349472932)) (node (lf 14966972615) (lf 101165807435784) (lf 14966972615) (lf 14966972615)) (lf 3252619)) (node (node (lf 12013723795) (lf 9150539909450900865052) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 8412697198885266473044) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610379350219) (lf 909804097925365772) (lf 122610379350219) (lf 122610379350219)) (lf 3342667)) (node (node (lf 8043492070650799079562) (lf 9150611975841031946284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 134703328296968) (lf 105015911211163) (lf 105015911211163)) (lf 15772442787) (lf 1053936877918584843))) (node (node (node (lf 1138823) (lf 1035933474257109003) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 123158187999296) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065732) (lf 134701583761450) (lf 118761216065732) (lf 118761216065732)) (lf 64877763379250)) (node (node (lf 385041) (lf 1035953265466703883) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 954868679756578880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 7010429357724455305228) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 14295408787) (lf 9150620974244193681436) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607917) (lf 1117012562409111638) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008927827197329564) (lf 972878684648833046) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3285391)) (node (node (lf 86322065875085) (lf 8264979113515059462196) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084401006900703232156) (lf 1103492968776024076) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 57731273252903) (lf 98965375336500))) (node (node (node (lf 1409392645) (lf 131950724382796) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 125358553464916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509461699) (lf 16443179112) (lf 129206509461699) (lf 129206509461699)) (lf 2023543)) (node (node (lf 1302663) (lf 8486276978811053899804) (lf 1302663) (lf 1302663)) (node (lf 130304007577771) (lf 9150593972437638709312) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 6125012663782550487052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227941)) (node (node (lf 86871553228934) (lf 119858310889516) (lf 86871553228934) (lf 86871553228934)) (node (lf 1482805) (lf 8486529214475047567450) (lf 1482805) (lf 1482805)) (node (lf 53332690018385) (lf 7453250307880231714852) (lf 53332690018385) (lf 53332690018385)) (lf 954848892238331932)) (node (node (lf 4228112411) (lf 1080962874132234292) (lf 4228112411) (lf 4228112411)) (node (lf 4362469408) (lf 1103486372377247766) (lf 4362469408) (lf 4362469408)) (lf 1621361844068098150) (lf 12482723851))) (node (node (node (lf 1237127) (lf 123154362794070) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 131956025983066) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1103500669920936016) (lf 1695823) (lf 1695823)) (lf 2007261)) (node (node (lf 10805715085) (lf 125354795368476) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 1117012562409111628) (lf 4228259887) (lf 4228259887)) (node (lf 1549304248486510676) (lf 7453223273088327909388) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3309873)) (node (node (lf 50031738740763) (lf 1035922479140929580) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 9150621013826612281444) (lf 12953526453) (lf 12953526453)) (node (lf 1013431976714698912) (lf 8191264189316566958122) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 837764098019508268)) (node (node (lf 1318945) (lf 8265123228703135580212) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1103478676466827296) (lf 15235326147) (lf 15235326147)) (lf 15906726061) (lf 15033171979)))) (node (node (node (node (lf 155659) (lf 1008908580441292858) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 9150666023434607001652) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027664488512300269574) (lf 1103489671985922086) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507057660081)) (node (node (lf 80999653353768227677749252) (lf 1026943867054456843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 954865381355978810) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418129) (lf 111063023042568) (lf 62127843418129) (lf 62127843418129)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 1080949679992782876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 9150593983432754987092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245001371) (lf 693635713857699860) (lf 122610245001371) (lf 122610245001371)) (lf 3211609)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 134704670638088) (lf 846779546229620890) (lf 846779546229620890)) (lf 57181383442500) (lf 1116987274916986924))) (node (node (node (lf 1204363) (lf 1080969473014235200) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 131954281152576) (lf 11476983971) (lf 11476983971)) (node (lf 14497218758) (lf 1103490772168654896) (lf 14497218758) (lf 14497218758)) (lf 2007219)) (node (node (lf 647179) (lf 1117018061242564708) (lf 647179) (lf 647179)) (node (lf 8633913991695749628042) (lf 8265096213702441074752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916739) (lf 7674512144379207122956) (lf 14295916739) (lf 14295916739)) (lf 3211543)) (node (node (lf 14295474325) (lf 7822230229749414133804) (lf 14295474325) (lf 14295474325)) (node (lf 16174686353) (lf 1080987063388209238) (lf 16174686353) (lf 16174686353)) (node (lf 12913153249393756454942) (lf 7231844337501482516506) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 7822284277342989189172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1432179320012783646) (lf 1103472078591655956) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 135255434215622) (lf 1008905281906409524))) (node (node (node (lf 4630683653) (lf 116557561380948) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 136353669906516) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576127045770) (lf 1103500668712976446) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2040055)) (node (node (lf 1695919) (lf 810733700605444124) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 9150611986836148224064) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 7231817308207136849932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260711)) (node (node (lf 14564139159) (lf 128654404042796) (lf 14564139159) (lf 14564139159)) (node (lf 29140413874196) (lf 9150639022727563657306) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332622901328) (lf 891813892429758502) (lf 53332622901328) (lf 53332622901328)) (lf 1008892087766876188)) (node (node (lf 6375858207) (lf 8265096207105371308084) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 1103503964563554326) (lf 106115691323553) (lf 106115691323553)) (lf 60480320978986) (lf 12886040640))) (node (node (node (lf 1188959098322862084) (lf 126453166162006) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 128657893703776) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 134704670769240) (lf 7449747535) (lf 7449747535)) (lf 1810621)) (node (node (lf 14027071633) (lf 136349911810076) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1080989262411497548) (lf 7449468971) (lf 7449468971)) (node (lf 1777877) (lf 7453250294686092181516) (lf 1777877) (lf 1777877)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 8265096202707324796972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581241) (lf 9150666053121420951658) (lf 1581241) (lf 1581241)) (node (lf 6913040483) (lf 104465953521726) (lf 6913040483) (lf 6913040483)) (lf 94563100622859)) (node (node (lf 53328528777233) (lf 8855419039062914973748) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 1103490771094913056) (lf 14161633475) (lf 14161633475)) (lf 1080994218402152620) (lf 15301959780)))) (node (node (node (node (lf 548883) (lf 1053944576715079738) (lf 548883) (lf 548883)) (node (lf 15100813457) (lf 123157785346106) (lf 15100813457) (lf 15100813457)) (node (lf 13893165251) (lf 1103503965637296166) (lf 13893165251) (lf 13893165251)) (lf 16174940336)) (node (node (lf 95118293082253) (lf 1035951068926492768) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 1116994970223034426) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948559) (lf 5534689831825006821388) (lf 16174948559) (lf 16174948559)) (lf 3326217)) (node (node (lf 46732801122323) (lf 8634085118581622439964) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 9150611997831264501844) (lf 132503030849709) (lf 132503030849709)) (node (lf 990912328639266970) (lf 7453367392674450538516) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277151)) (node (node (lf 18143888187405) (lf 119858847760436) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 1103463281961631756) (lf 12685107373) (lf 12685107373)) (lf 1099008066820260036) (lf 837768496066019380))) (node (node (node (lf 1597587) (lf 119856096297036) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 15033172044) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 1103503966308384816) (lf 58829174317131) (lf 58829174317131)) (lf 1859795)) (node (node (lf 1187979) (lf 1117019159478976523) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 1026926274868330560) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 666609718046916620) (lf 1744981) (lf 1744981)) (lf 3162395)) (node (node (lf 117108525670533) (lf 8486313016404165951532) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 1080989262411497558) (lf 3959857203) (lf 3959857203)) (node (lf 15101321435) (lf 7453250302382673575962) (lf 15101321435) (lf 15101321435)) (lf 1138695)) (node (node (lf 8117414155484147122316) (lf 8855301945472603127860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325103) (lf 1103490770289606676) (lf 12819325103) (lf 12819325103)) (lf 135255433986214) (lf 1035926879670681652))) (node (node (node (lf 13221601413) (lf 1026937272601968724) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 15435874390) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921925) (lf 1103492972668338246) (lf 44535388921925) (lf 44535388921925)) (lf 66528373178456)) (node (node (lf 2214731789) (lf 8633886960198017777692) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 9150666030031676768320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 6272613637970259607564) (lf 52232641372183) (lf 52232641372183)) (lf 3195179)) (node (node (lf 14564139169) (lf 7822284272944942678060) (lf 14564139169) (lf 14564139169)) (node (lf 99517816152213) (lf 8855464099248444571744) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025212113) (lf 909818391173873702) (lf 123710025212113) (lf 123710025212113)) (lf 1053928084040663068)) (node (node (lf 14966595743) (lf 9150539922645040398388) (lf 14966595743) (lf 14966595743)) (node (lf 869298094524989600) (lf 134702523695130) (lf 869298094524989600) (lf 869298094524989600)) (lf 129207851638955) (lf 14227767303))) (node (node (node (lf 1138699) (lf 136347495612427) (lf 1138699) (lf 1138699)) (node (lf 12416508069) (lf 128658162139236) (lf 12416508069) (lf 12416508069)) (node (lf 6375989319) (lf 666609712007053320) (lf 6375989319) (lf 6375989319)) (lf 2015422)) (node (node (lf 1543675923) (lf 8265006121918684200988) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1117021358502264908) (lf 11879702699) (lf 11879702699)) (node (lf 16711950553) (lf 765688909446594572) (lf 16711950553) (lf 16711950553)) (lf 3211591)) (node (node (lf 102814874558611) (lf 1008900880974135340) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 134700509380616) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 108864000032838) (lf 15504023779) (lf 15504023779)) (lf 94567328825388)) (node (node (lf 10625756950164884652048) (lf 8634085131775761973300) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505150531) (lf 1103475378200330276) (lf 55530505150531) (lf 55530505150531)) (lf 13503521126143666995246) (lf 16107233392)))) (node (node (node (node (lf 1138821) (lf 105562445021248) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 12885524544) (lf 1335331) (lf 1335331)) (node (lf 14027382981) (lf 134702523826218) (lf 14027382981) (lf 14027382981)) (lf 974899)) (node (node (lf 774704907479523466) (lf 1117015860944044039) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816082649251) (lf 9150566947541339553850) (lf 102816082649251) (lf 102816082649251)) (node (lf 16174948497) (lf 6124985642184786214924) (lf 16174948497) (lf 16174948497)) (lf 3162383)) (node (node (lf 10182836931262867980292) (lf 8855464061865049227292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460909) (lf 9150639019429028773972) (lf 12953460909) (lf 12953460909)) (node (lf 14832853149) (lf 7674566193072293806102) (lf 14832853149) (lf 14832853149)) (lf 3342697)) (node (node (lf 17594132365324) (lf 128654940913716) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953559197) (lf 1103478675124649996) (lf 12953559197) (lf 12953559197)) (lf 1099008066820014244) (lf 954862082686615563))) (node (node (node (lf 872488965) (lf 126450682920971) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 16643981388) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829174300739) (lf 134703463465030) (lf 58829174300739) (lf 58829174300739)) (lf 2040053)) (node (node (lf 1695889) (lf 1117021359777448042) (lf 1695889) (lf 1695889)) (node (lf 24741830492172) (lf 1116998268757917760) (lf 24741830492172) (lf 24741830492172)) (node (lf 48384216547348) (lf 7305586270103599759372) (lf 48384216547348) (lf 48384216547348)) (lf 3293467)) (node (node (lf 1252017190627065862) (lf 105564659515436) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12148170899) (lf 1117021358502264918) (lf 12148170899) (lf 12148170899)) (node (lf 14967070927) (lf 909828290536620064) (lf 14967070927) (lf 14967070927)) (lf 10470088732)) (node (node (lf 2214846487) (lf 1008905279020564532) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1103472078725873686) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642343) (lf 1080962874132037643))) (node (node (node (lf 73735) (lf 1053958870366240852) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 123159932829786) (lf 125905692565637) (lf 125905692565637)) (node (lf 43985633099844) (lf 134703462858822) (lf 43985633099844) (lf 43985633099844)) (lf 136905708437720)) (node (node (lf 5435957257) (lf 116558702215196) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 123151745466444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882133) (lf 7453205258689818394636) (lf 66526426882133) (lf 66526426882133)) (lf 3178801)) (node (node (lf 118759605141654) (lf 954857684640301100) (lf 118759605141654) (lf 118759605141654)) (node (lf 9002839869819446395028) (lf 9150621011627589025888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025113761) (lf 909828291207708714) (lf 123710025113761) (lf 123710025113761)) (lf 810742494416699403)) (node (node (lf 12819095703) (lf 1035926877187522612) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1103503964831989786) (lf 5033746499) (lf 5033746499)) (lf 1062978719843958954) (lf 1106006))) (node (node (node (lf 614411) (lf 1026940571136852058) (lf 614411) (lf 614411)) (node (lf 101166882275492) (lf 131956831289446) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027448519) (lf 76973196017672) (lf 14027448519) (lf 14027448519)) (lf 3162371)) (node (node (lf 10403094675) (lf 954848888681562140) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 1035944469373567060) (lf 12819226795) (lf 12819226795)) (node (lf 51683154083866) (lf 7453340366678639755276) (lf 51683154083866) (lf 51683154083866)) (lf 3342663)) (node (node (lf 120407194820755) (lf 8486511174787770613804) (lf 120407194820755) (lf 120407194820755)) (node (lf 32438948806682) (lf 134701583253512) (lf 32438948806682) (lf 32438948806682)) (node (lf 15772475619) (lf 909835983359918150) (lf 15772475619) (lf 15772475619)) (lf 1008900883859898412)) (node (node (lf 10805829789) (lf 8634103146174271488052) (lf 10805829789) (lf 10805829789)) (node (lf 14295802051) (lf 1103490771363348516) (lf 14295802051) (lf 14295802051)) (lf 62129856913489) (lf 16644104312))))) (node (node (node (node (node (lf 155653) (lf 954865384912748602) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 9150620987438333214772) (lf 10805813393) (lf 10805813393)) (node (lf 15369543813) (lf 134701181108260) (lf 15369543813) (lf 15369543813)) (lf 62129789796400)) (node (node (lf 1155085) (lf 1080983766665396314) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 864793388808405050) (lf 1400875) (lf 1400875)) (node (lf 999913480378728646) (lf 909820588183601160) (lf 999913480378728646) (lf 999913480378728646)) (lf 3260675)) (node (node (lf 14161207443) (lf 1008892084881113116) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 9150566961834990714964) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510733373595) (lf 6272586620770541846548) (lf 121510733373595) (lf 121510733373595)) (lf 3178833)) (node (node (lf 8043618172539944263818) (lf 9150620983040286703660) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221098) (lf 134703462531080) (lf 855787295844221098) (lf 855787295844221098)) (lf 8634112179769926238370) (lf 1053936880133685292))) (node (node (node (lf 1204359) (lf 1035933476740448320) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 125357211287616) (lf 11476967587) (lf 11476967587)) (node (lf 118761216065732) (lf 134701583810602) (lf 118761216065732) (lf 118761216065732)) (lf 2023669)) (node (node (lf 647185) (lf 1053967664244621323) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 1053947873035124800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 117108525670547) (lf 9150638988642703196188) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 1026943867054456918) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 999900282413105174) (lf 1826911) (lf 1826911)) (lf 3309935)) (node (node (lf 88521223348365) (lf 8633913994989921583156) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 1103500665357533196) (lf 1564735) (lf 1564735)) (lf 61029808136231) (lf 981883680853491723))) (node (node (node (lf 2483134469) (lf 136347495530503) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 126458065109076) (lf 11611185315) (lf 11611185315)) (node (lf 129207314800843) (lf 16443179118) (lf 129207314800843) (lf 129207314800843)) (lf 8121147495)) (node (node (lf 1695879) (lf 9150359765465805717532) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 8486529200181396406336) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406036) (lf 6272586616372495335436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162407)) (node (node (lf 12416376981) (lf 123156845821996) (lf 12416376981) (lf 12416376981)) (node (lf 29140480991253) (lf 8855464095949909688410) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690018337) (lf 765702103586127908) (lf 53332690018337) (lf 53332690018337)) (lf 85770967367708)) (node (node (lf 6375596059) (lf 1116991671688069172) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 1103490770423824406) (lf 106115691421857) (lf 106115691421857)) (lf 1925227) (lf 12483387450))) (node (node (node (lf 1368199) (lf 123154631229526) (lf 1368199) (lf 1368199)) (node (lf 1324114368627269638) (lf 136354072559706) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5436465227) (lf 134704133898320) (lf 5436465227) (lf 5436465227)) (lf 2007229)) (node (node (lf 11879456909) (lf 126454307012636) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 1053965465221333068) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248956297300) (lf 738667311682322444) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326257)) (node (node (lf 50031738707987) (lf 1080958476085723180) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515701) (lf 9150639028225121796196) (lf 1515701) (lf 1515701)) (node (lf 1013431976446263456) (lf 909820590197129258) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 864785690750451723)) (node (node (lf 35736342749213) (lf 8412697181293080428596) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 134702523744288) (lf 13624729795) (lf 13624729795)) (lf 16175177957) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 1026922978950807610) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 116560715481146) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 1103490771497566246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175169744)) (node (node (lf 81000833945388945089052676) (lf 1026943869671735392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 8265096210403906191418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716465226540220432) (lf 114361557975048) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3227913)) (node (node (lf 1220629) (lf 1116978477548617756) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 8486529211176512684116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999920078253867210) (lf 6272613642368306118676) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227993)) (node (node (lf 18143888236565) (lf 12080218164) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 134705073340424) (lf 855786745484361882) (lf 855786745484361882)) (lf 57181383442468) (lf 12080701492))) (node (node (node (lf 1335435) (lf 1116998270033264704) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 136352327729216) (lf 12013854883) (lf 12013854883)) (node (lf 14497218756) (lf 1103492971191943216) (lf 14497218756) (lf 14497218756)) (lf 2023651)) (node (node (lf 647199) (lf 1053968763756265483) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 8486457142587358347328) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 7969660049559096819724) (lf 14295916691) (lf 14295916691)) (lf 3227927)) (node (node (lf 12147925125) (lf 810742496698466348) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607889) (lf 1117015860944044118) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913153249393488019486) (lf 7453205266386399789082) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3219847)) (node (node (lf 8117288054694580748428) (lf 864790090273521716) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575611) (lf 1103475377126588436) (lf 12953575611) (lf 12953575611)) (lf 135255434215590) (lf 1026919677798285323))) (node (node (node (lf 4630814725) (lf 981901276328181844) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 14630469718) (lf 12148121765) (lf 12148121765)) (node (lf 1053962173398212746) (lf 1103500669115629636) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16712130791)) (node (node (lf 7600842271574581133446) (lf 8264952078723155656732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 8855473088855513284672) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 7305604284502109274124) (lf 52232775721031) (lf 52232775721031)) (lf 3309863)) (node (node (lf 12416458901) (lf 131952938975276) (lf 12416458901) (lf 12416458901)) (node (lf 3557064724) (lf 9150666044325327929434) (lf 3557064724) (lf 3557064724)) (node (lf 53332622901280) (lf 101166210678822) (lf 53332622901280) (lf 53332622901280)) (lf 1026906486276390940)) (node (node (lf 10805829787) (lf 8486457135990288580660) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118384) (lf 134700241584150) (lf 869299194305118384) (lf 869299194305118384)) (lf 60480320782378) (lf 622599))) (node (node (node (lf 1188959098322862084) (lf 131950724382806) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 131956428636256) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 134704670818392) (lf 5302214727) (lf 5302214727)) (lf 134156258083004)) (node (node (lf 14027202705) (lf 9150422815860589019164) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1117018059967332428) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 7674611223571009454092) (lf 16711885013) (lf 16711885013)) (lf 3178821)) (node (node (lf 87421711769747) (lf 8486457131592242069548) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 134699569741832) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 936857586492899398) (lf 7181475939) (lf 7181475939)) (lf 94567328743468)) (node (node (lf 53330676293661) (lf 9150566944242804670516) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1103503965234642976) (lf 15235375299) (lf 15235375299)) (lf 62129856929895) (lf 15436177510)))) (node (node (node (node (lf 548899) (lf 1080966174479351866) (lf 548899) (lf 548899)) (node (lf 15101075617) (lf 125356808634426) (lf 15101075617) (lf 15101075617)) (node (lf 15503777987) (lf 134701315325990) (lf 15503777987) (lf 15503777987)) (lf 132506990543024)) (node (node (lf 95118293049477) (lf 1053965465221333003) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 8412697184591615311930) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353743) (lf 5682263784414951669772) (lf 132506252353743) (lf 132506252353743)) (lf 3178765)) (node (node (lf 46731190509573) (lf 9150593952646429409308) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460911) (lf 8634112170965712289876) (lf 12953460911) (lf 12953460911)) (node (lf 999919527894007962) (lf 7674728321559367811092) (lf 999919527894007962) (lf 999919527894007962)) (lf 3318163)) (node (node (lf 17594132414484) (lf 123157382692916) (lf 17594132414484) (lf 17594132414484)) (node (lf 12685107357) (lf 1103466580496564236) (lf 12685107357) (lf 12685107357)) (lf 1099008066820260004) (lf 864790093830291508))) (node (node (node (lf 1597603) (lf 123154631229516) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 15301640268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 134701986414640) (lf 50032947060803) (lf 50032947060803)) (lf 1859763)) (node (node (lf 1187975) (lf 1117019160754192486) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1035933474257289280) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 5682272791614206427148) (lf 46734814781461) (lf 46734814781461)) (lf 3195163)) (node (node (lf 117110136348821) (lf 8633886968994110799916) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 1117018059967332438) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195679) (lf 101165405372442) (lf 123710025195679) (lf 123710025195679)) (lf 126452897726475)) (node (node (lf 8117414157133615890572) (lf 9150449850652492824628) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325087) (lf 1103492969312894996) (lf 12819325087) (lf 12819325087)) (lf 1108012517094375590) (lf 1053941277911760948))) (node (node (node (lf 11074183301) (lf 1035944469373550603) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 15704342614) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 1103500669249847366) (lf 44535388921869) (lf 44535388921869)) (lf 8121139304)) (node (node (lf 3288473613) (lf 8855247889082935050268) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 116554004594764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4353827965996922093590) (lf 6493974566855176880140) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3244331)) (node (node (lf 101165808402580) (lf 864785692227010604) (lf 101165808402580) (lf 101165808402580)) (node (lf 103915996881045) (lf 9150612004428334268512) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025212065) (lf 909818391576526886) (lf 123710025212065) (lf 123710025212065)) (lf 1080949681804935196)) (node (node (lf 10671579287) (lf 981883680853770292) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1103486372645683226) (lf 1597507) (lf 1597507)) (lf 129758144512202) (lf 14228185172))) (node (node (node (lf 106507) (lf 136348770959446) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 131956697071716) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 765688905285599240) (lf 7449731143) (lf 7449731143)) (lf 16510599358)) (node (node (lf 1812111379) (lf 8486367050803601473564) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1117024657037197388) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 7453277316283856453644) (lf 1794139) (lf 1794139)) (lf 3227975)) (node (node (lf 120407060603027) (lf 1116987273641639980) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820293674) (lf 134700912082952) (lf 34088820293674) (lf 34088820293674)) (node (lf 15772459235) (lf 108864000081990) (lf 15772459235) (lf 15772459235)) (lf 981879282806915083)) (node (node (lf 87046201075363972919820304) (lf 8855446060660679245876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 1103478676735262756) (lf 55531042086981) (lf 55531042086981)) (lf 110620845065368920025317422) (lf 16107044875)))) (node (node (node (node (lf 1204357) (lf 105562445103168) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 116561118134336) (lf 2617548835) (lf 2617548835)) (node (lf 14564253893) (lf 1103490771766001706) (lf 14564253893) (lf 14564253893)) (lf 811091)) (node (node (lf 774704907278172292) (lf 1117015861950873696) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129204361715875) (lf 9150593969139103825978) (lf 129204361715875) (lf 129204361715875)) (node (lf 132506252353681) (lf 6272559594774731063308) (lf 132506252353681) (lf 132506252353681)) (lf 3211535)) (node (node (lf 10182981046450943836164) (lf 9150611967044938924060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879686289) (lf 9150666041026793046100) (lf 11879686289) (lf 11879686289)) (node (lf 15101305045) (lf 891813891356016662) (lf 15101305045) (lf 15101305045)) (lf 3162479)) (node (node (lf 88521223397525) (lf 131953475846196) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058221) (lf 134702523580428) (lf 12685058221) (lf 12685058221)) (lf 1892455) (lf 954862086377865268))) (node (node (node (lf 1409359877) (lf 126453166161996) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338053) (lf 14227783764) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979639883) (lf 134703731900490) (lf 58829979639883) (lf 58829979639883)) (lf 2007269)) (node (node (lf 1302667) (lf 1117024658312331376) (lf 1302667) (lf 1302667)) (node (lf 26391299260428) (lf 9150566950839874437184) (lf 26391299260428) (lf 26391299260428)) (node (lf 46734747664404) (lf 675616916899020812) (lf 46734747664404) (lf 46734747664404)) (lf 3178785)) (node (node (lf 10256777031044682629126) (lf 11543347244) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 1117024657037197398) (lf 12550824099) (lf 12550824099)) (node (lf 14967070879) (lf 936849888300892192) (lf 14967070879) (lf 14967070879)) (lf 10470121500)) (node (node (lf 4228128799) (lf 1026919677798481972) (lf 4228128799) (lf 4228128799)) (node (lf 4362584112) (lf 1103473178237517846) (lf 4362584112) (lf 4362584112)) (lf 66528037642341) (lf 1080962875944468532))) (node (node (node (lf 188423) (lf 1080980468130512980) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 125358956118106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43985633099788) (lf 1103500669518282826) (lf 43985633099788) (lf 43985633099788)) (lf 136905708437688)) (node (node (lf 3288604689) (lf 10469687324) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 126450683002956) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 7674566187574735667212) (lf 66526963769431) (lf 66526963769431)) (lf 3211569)) (node (node (lf 118759605141652) (lf 94563771973676) (lf 118759605141652) (lf 118759605141652)) (node (lf 9002857884217955877012) (lf 9150639026026098540640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622460577) (lf 101166479114282) (lf 123709622460577) (lf 123709622460577)) (lf 810742500255236140)) (node (node (lf 14966579351) (lf 1053941275965440052) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 134700510019610) (lf 13356277955) (lf 13356277955)) (lf 129207784521898) (lf 704523))) (node (node (node (lf 1155211) (lf 1035947767908483083) (lf 1155211) (lf 1155211)) (node (lf 11812520100) (lf 136354877866086) (lf 11812520100) (lf 11812520100)) (node (lf 14966989007) (lf 101165136265224) (lf 14966989007) (lf 14966989007)) (lf 3187075)) (node (node (lf 12013707411) (lf 8265096193911231774748) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 1080980466318360660) (lf 12819226791) (lf 12819226791)) (node (lf 51683154018330) (lf 7453367388276404027404) (lf 51683154018330) (lf 51683154018330)) (lf 3195211)) (node (node (lf 120409073901723) (lf 8634085127377715462188) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559979) (lf 134701985955848) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007363) (lf 909835983762571334) (lf 15504007363) (lf 15504007363)) (lf 1026915279751708683)) (node (node (lf 106113677910173) (lf 8855464075059188760628) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543875) (lf 1103492970386636836) (lf 15369543875) (lf 15369543875)) (lf 62129856913457) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 102263910219834) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 8855491096656953032756) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 134701181157412) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129789599792)) (node (node (lf 42333143932933) (lf 1117012563684425818) (lf 42333143932933) (lf 42333143932933)) (node (lf 32438613270563) (lf 9150449853951027707962) (lf 32438613270563) (lf 32438613270563)) (node (lf 1712209) (lf 104465953177608) (lf 1712209) (lf 1712209)) (lf 3318163)) (node (node (lf 12013756563) (lf 1026906483659030556) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446929) (lf 8412724220483030745172) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245066955) (lf 828747003763834900) (lf 122610245066955) (lf 122610245066955)) (lf 3244369)) (node (node (lf 8043618171440365453450) (lf 9150638997438796218412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 134703730999304) (lf 855787295844221082) (lf 855787295844221082)) (lf 1876069) (lf 1080958476085461003))) (node (node (node (lf 1335431) (lf 1053947873035026443) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 126456722931776) (lf 12013838499) (lf 12013838499)) (node (lf 13960265924) (lf 134702523875376) (lf 13960265924) (lf 13960265924)) (lf 2007267)) (node (node (lf 253963) (lf 1080989262411497483) (lf 253963) (lf 253963)) (node (lf 8633913991695816810634) (lf 1116998268757835840) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107619411) (lf 7305577262904345001996) (lf 6107619411) (lf 6107619411)) (lf 3195157)) (node (node (lf 10537312389) (lf 9150666010240467468316) (lf 10537312389) (lf 10537312389)) (node (lf 12953460881) (lf 1035951066443415638) (lf 12953460881) (lf 12953460881)) (node (lf 53332690034775) (lf 6272613645666841002010) (lf 53332690034775) (lf 53332690034775)) (lf 3342703)) (node (node (lf 103914654638229) (lf 9150422829054728552500) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356244527) (lf 134699570495500) (lf 35738356244527) (lf 35738356244527)) (lf 127008828350631) (lf 981883684142137396))) (node (node (node (lf 4630618117) (lf 136348770959436) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 128657088397396) (lf 12148056227) (lf 12148056227)) (node (lf 129207314768067) (lf 1103489673596534846) (lf 129207314768067) (lf 129207314768067)) (lf 8121147479)) (node (node (lf 1433759) (lf 98966515908636) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 8634103152771341254720) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 6493947545257412608012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211559)) (node (node (lf 12416458903) (lf 125355869110316) (lf 12416458903) (lf 12416458903)) (node (lf 3557179428) (lf 9150612001129799385178) (lf 3557179428) (lf 3557179428)) (node (lf 53332689952801) (lf 792723701350400036) (lf 53332689952801) (lf 53332689952801)) (lf 85771235803164)) (node (node (lf 4228112407) (lf 954862082821095476) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 1103496267982045206) (lf 106115691389105) (lf 106115691389105)) (lf 61030076604459) (lf 12886007872))) (node (node (node (lf 1630343) (lf 125353654517846) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 125359358771296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 134704133947472) (lf 5436465223) (lf 5436465223)) (lf 1941725)) (node (node (lf 14026940557) (lf 128653330300956) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 1117015860944044108) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 7453232280287582666764) (lf 15101272277) (lf 15101272277)) (lf 3277119)) (node (node (lf 85231410240267290920763402) (lf 1116987273641558060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 9150666049822886068324) (lf 16711622837) (lf 16711622837)) (node (lf 1013430876934635680) (lf 909828291610361904) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 864785695783780396)) (node (node (lf 53330676293663) (lf 8486484157588052852788) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 1103486373048336416) (lf 14161600707) (lf 14161600707)) (lf 16175177901) (lf 15301927012)))) (node (node (node (node (lf 548875) (lf 1035930175722176523) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 12482953274) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854511622) (lf 1103496269055787046) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16175169712)) (node (node (lf 81000834017446539126980612) (lf 1035951068658057312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 9150539925943575281722) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078771728) (lf 12348882952) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3260681)) (node (node (lf 29139004465171) (lf 9150566931048665137180) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 8634103163766457532500) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253867162) (lf 7453205263087864905748) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277145)) (node (node (lf 18143888236557) (lf 116560312827956) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 16442523656) (lf 12953559227) (lf 12953559227)) (lf 55531914428452) (lf 12080021515))) (node (node (node (lf 1597579) (lf 116557561364556) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 14227767372) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1103496269726875696) (lf 1663051) (lf 1663051)) (lf 2023635)) (node (node (lf 647215) (lf 1053968765970890854) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 9150539929242110165056) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 8191020978444014092300) (lf 14698569923) (lf 14698569923)) (lf 3277079)) (node (node (lf 14295408773) (lf 8264952087519248678956) (lf 14295408773) (lf 14295408773)) (node (lf 8855301943827497320592) (lf 1035953265466703958) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12913148743045081579550) (lf 7674566195271317061658) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 85771235328007)) (node (node (lf 8117414157133615939732) (lf 8412580087702768582708) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575599) (lf 1103478675661520916) (lf 12953575599) (lf 12953575599)) (lf 127008761233574) (lf 1026919680415924276))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 15033172054) (lf 11611185285) (lf 11611185285)) (node (lf 1053962173196812426) (lf 134703328591940) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023655)) (node (node (lf 1187857) (lf 8412526031313100505116) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 9150620994035402981440) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 7453178237092054122508) (lf 52232775720983) (lf 52232775720983)) (lf 3326247)) (node (node (lf 14563942549) (lf 136350985551916) (lf 14563942549) (lf 14563942549)) (node (lf 101716973740181) (lf 8486529217773582450784) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332622835744) (lf 101166210727974) (lf 53332622835744) (lf 53332622835744)) (lf 1035913683047514123)) (node (node (lf 10805829783) (lf 8634031088580233429044) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305118368) (lf 1103473178505953306) (lf 869299194305118368) (lf 869299194305118368)) (lf 58830449360938) (lf 622603))) (node (node (node (lf 145136138895364) (lf 136347495612423) (lf 145136138895364) (lf 145136138895364)) (node (lf 1035923583015338118) (lf 136354475212896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 134705073422430) (lf 6375989323) (lf 6375989323)) (lf 16577716415)) (node (node (lf 936845490254913676) (lf 864776896133988380) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 7449468967) (lf 1080990361923141708) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 7969759128750899150860) (lf 16711950553) (lf 16711950553)) (lf 3195205)) (node (node (lf 102815008792731) (lf 9150539918246993887276) (lf 102815008792731) (lf 102815008792731)) (node (lf 2039993) (lf 134700106678280) (lf 2039993) (lf 2039993)) (node (lf 6778806339) (lf 972886383511928902) (lf 6778806339) (lf 6778806339)) (lf 954857684640038923)) (node (node (lf 53330676293649) (lf 8412724202890844700724) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 134700912672800) (lf 1613893) (lf 1613893)) (lf 62129856929871) (lf 15704580202)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994971498381370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 131953878499386) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 134701315375142) (lf 15503843527) (lf 15503843527)) (lf 974947)) (node (node (lf 702640716170477700) (lf 1053965467436007520) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204227498147) (lf 8486484160886587736122) (lf 129204227498147) (lf 129204227498147)) (node (lf 16175079633) (lf 5903624713299868942348) (lf 16175079633) (lf 16175079633)) (lf 3195149)) (node (node (lf 46732801187861) (lf 8486529180390187106332) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 8855473099850629562452) (lf 16174686383) (lf 16174686383)) (node (lf 15101305051) (lf 7674755343157132083220) (lf 15101305051) (lf 15101305051)) (lf 3178857)) (node (node (lf 17594132414476) (lf 125356405981236) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953559221) (lf 1103472078054785036) (lf 12953559221) (lf 12953559221)) (lf 1099004218327990436) (lf 98961147199499))) (node (node (node (lf 7158066364012550996100) (lf 125351037075467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 15435874380) (lf 1351717) (lf 1351717)) (node (lf 58829040083011) (lf 134701986463792) (lf 58829040083011) (lf 58829040083011)) (lf 1728691)) (node (node (lf 1302673) (lf 1080992560946429963) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 1053947873035206720) (lf 26391299309604) (lf 26391299309604)) (node (lf 48933972254741) (lf 5903633720499123699724) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 7822230220957683957892) (lf 8855247897879028072492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 1080990361923141718) (lf 12550840499) (lf 12550840499)) (node (lf 15101321423) (lf 7453250305681208459296) (lf 15101321423) (lf 15101321423)) (lf 774704907143184412)) (node (node (lf 1302559) (lf 954862082686812212) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 1103496267847827476) (lf 864796144299262110) (lf 864796144299262110)) (lf 62129454243941) (lf 1053941275965161483))) (node (node (node (lf 13221666949) (lf 1035944471856726100) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 16107044950) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 1103503967784779846) (lf 42336231399437) (lf 42336231399437)) (lf 8121139288)) (node (node (lf 2214731785) (lf 9150395794262824747036) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 1008922871206674508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 7231844329804901122060) (lf 1777753) (lf 1777753)) (lf 3260715)) (node (node (lf 118757994446996) (lf 8633941012189639344172) (lf 118757994446996) (lf 118757994446996)) (node (lf 9002857885867424759972) (lf 8634112177562782056544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025179345) (lf 7453277332776530870314) (lf 123710025179345) (lf 123710025179345)) (lf 1116978477548142599)) (node (node (lf 12819095707) (lf 1008905279020646452) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1103489671180615706) (lf 4765294659) (lf 4765294659)) (lf 129758144512170) (lf 14227767307))) (node (node (node (lf 221195) (lf 1008926172627337306) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 136354743648356) (lf 12416589989) (lf 12416589989)) (node (lf 7449862223) (lf 792710503452475400) (lf 7449862223) (lf 7449862223)) (lf 1818814)) (node (node (lf 1812127763) (lf 9150449837458353291292) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1008922871206690900) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 792710507210866700) (lf 52232909840411) (lf 52232909840411)) (lf 3260743)) (node (node (lf 120409073885339) (lf 9150566939844758159404) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293658) (lf 134701180551176) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789635) (lf 999917876880851032) (lf 15369789635) (lf 15369789635)) (lf 981879286095626284)) (node (node (lf 10625756967207516225552) (lf 9150593965840568942644) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953868503918561476612) (lf 1103486373316771876) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13503521126143398363182) (lf 16107266160)))) (node (node (node (node (lf 1335429) (lf 1026926274868150283) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 12885606464) (lf 2885984291) (lf 2885984291)) (node (lf 14564335815) (lf 1103496269324222506) (lf 14564335815) (lf 14564335815)) (lf 811059)) (node (node (lf 139275) (lf 1117015860944044043) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 9150611983537613340730) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080987069898670224) (lf 6493920523659648335884) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3244303)) (node (node (lf 10537312403) (lf 8634112140179386712092) (lf 10537312403) (lf 10537312403)) (node (lf 16174686381) (lf 1008926169741606998) (lf 16174686381) (lf 16174686381)) (node (lf 15101304989) (lf 909828289865531414) (lf 15101304989) (lf 15101304989)) (lf 3244399)) (node (node (lf 88521223397517) (lf 136351522422836) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058205) (lf 1103489670241091596) (lf 12685058205) (lf 12685058205)) (lf 61029942616135) (lf 98965106901044))) (node (node (node (lf 2483101701) (lf 128649974611979) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 119860995244116) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 134704134553680) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007253)) (node (node (lf 1433739) (lf 94568469331996) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 8486511185782886891584) (lf 97318390292645) (lf 97318390292645)) (node (lf 48384216432660) (lf 675616917301673996) (lf 48384216432660) (lf 48384216432660)) (lf 3244321)) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 8412724223781565628506) (lf 12550824083) (lf 12550824083)) (node (lf 1008928926708908190) (lf 909815093041643552) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 864776899690758172)) (node (node (lf 6375612447) (lf 1035926877187440692) (lf 6375612447) (lf 6375612447)) (node (lf 4362584096) (lf 1103478675795738646) (lf 4362584096) (lf 4362584096)) (lf 1621357445551800420) (lf 1116991671687872523))) (node (node (node (lf 319495) (lf 1117009263874179079) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (node (lf 42336164282380) (lf 134703731245130) (lf 42336164282380) (lf 42336164282380)) (lf 1121531563521802424)) (node (node (lf 5436088337) (lf 119857237147676) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 131948912230476) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 720652913172807692) (lf 66526963769429) (lf 66526963769429)) (lf 3244337)) (node (node (lf 1269787) (lf 1008900880974053420) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424645268) (lf 9150666047623862812768) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1013431976714764496) (lf 7453367404769078444074) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 11543085067)) (node (node (lf 14966841503) (lf 1080962874132316212) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1103472079396962336) (lf 13624713411) (lf 13624713411)) (lf 16175177963) (lf 1138774))) (node (node (node (lf 1269899) (lf 1035947770391609434) (lf 1269899) (lf 1269899)) (node (lf 12349391012) (lf 131957099724906) (lf 12349391012) (lf 12349391012)) (node (lf 13893198023) (lf 765696601867108360) (lf 13893198023) (lf 13893198023)) (lf 3195139)) (node (node (lf 14161191059) (lf 8486457122796149047324) (lf 14161191059) (lf 14161191059)) (node (lf 855780697969082534) (lf 1117009263874195540) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 50033282596890) (lf 7453376395475658784780) (lf 50033282596890) (lf 50033282596890)) (lf 3244363)) (node (node (lf 120409073868947) (lf 9150593961442522431532) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 16443179016) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 111058057232458) (lf 15504007331) (lf 15504007331)) (lf 1026915282369413164)) (node (node (lf 123705863954589) (lf 9150611980239078457396) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182403) (lf 1103496268921569316) (lf 125908377182403) (lf 125908377182403)) (lf 62129856716849) (lf 16644137080))))) (node (node (node (node (node (lf 548869) (lf 981886982677020730) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 9150639001836842729524) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 1103478676869480486) (lf 1630279) (lf 1630279)) (lf 62129386946608)) (node (node (lf 42334217805837) (lf 1026943869403299936) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 1116994970222952506) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 108863999754248) (lf 62128917192781) (lf 62128917192781)) (lf 3178761)) (node (node (lf 14161240211) (lf 1035913683047989276) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 8855446078252865290324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066907) (lf 7453178241490100633620) (lf 122610245066907) (lf 122610245066907)) (lf 3342673)) (node (node (lf 8043618172539877081226) (lf 9150666019036560490540) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 134704133701640) (lf 855787295844155546) (lf 855787295844155546)) (lf 57731139018789) (lf 1080958477897957420))) (node (node (node (lf 1597575) (lf 1053947875249963072) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 128655746220096) (lf 15235063971) (lf 15235063971)) (node (lf 14497136836) (lf 1103489672657010736) (lf 14497136836) (lf 14497136836)) (lf 2007251)) (node (node (lf 385035) (lf 1080989264223535204) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 954868679890862144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698586323) (lf 7453151215494289850380) (lf 14698586323) (lf 14698586323)) (lf 3162391)) (node (node (lf 12147990677) (lf 98967589650476) (lf 12147990677) (lf 12147990677)) (node (lf 16174817457) (lf 1053965465221333078) (lf 16174817457) (lf 16174817457)) (node (lf 53332690034767) (lf 828750302701420570) (lf 53332690034767) (lf 53332690034767)) (lf 3252619)) (node (node (lf 121506840682645) (lf 864790089602433076) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356244511) (lf 134699570544652) (lf 35738356244511) (lf 35738356244511)) (lf 135805189808295) (lf 1008905279020367883))) (node (node (node (lf 2483200005) (lf 116557292945492) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 131955623329876) (lf 15369281699) (lf 15369281699)) (node (lf 981897982089117834) (lf 1103490773108179006) (lf 981897982089117834) (lf 981897982089117834)) (lf 7986798679)) (node (node (lf 1695903) (lf 7822230220953321111580) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 8855464081656258527296) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002017000365523092) (lf 828747003226963980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227943)) (node (node (lf 14563942551) (lf 126455380754476) (lf 14563942551) (lf 14563942551)) (node (lf 3557179412) (lf 8855473103149164445786) (lf 3557179412) (lf 3557179412)) (node (lf 53332287299617) (lf 101166076461092) (lf 53332287299617) (lf 53332287299617)) (lf 981870490002604060)) (node (node (lf 6375596055) (lf 8043735278220454035508) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 1103500666028621846) (lf 106115691389089) (lf 106115691389089)) (lf 60480320979018) (lf 12885426187))) (node (node (node (lf 1188959098322862084) (lf 126450683002891) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745419427) (lf 126458870415456) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 1103503968992739416) (lf 6376005711) (lf 6376005711)) (lf 1941693)) (node (node (lf 11879587985) (lf 131951865233436) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 1035953265466703948) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 7305676342096147333132) (lf 15101272277) (lf 15101272277)) (lf 3309887)) (node (node (lf 85232590831888008332066826) (lf 954857684774584364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 9150639029324633423974) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 101166881767472) (lf 1859683) (lf 1859683)) (lf 94567060308012)) (node (node (lf 35736342732817) (lf 8634058110177997701172) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235342531) (lf 1103489671583268896) (lf 15235342531) (lf 15235342531)) (lf 15906676909) (lf 15301640203)))) (node (node (node (node (lf 286739) (lf 1035930178205564986) (lf 286739) (lf 286739)) (node (lf 12953329809) (lf 119859250413626) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 1103500667102363686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132506990543024)) (node (node (lf 95117487743109) (lf 1035951066443415563) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082665643) (lf 1008908577555529786) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 12348932104) (lf 15101206735) (lf 15101206735)) (lf 3293449)) (node (node (lf 46731190509587) (lf 8412724189696705167388) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783085) (lf 8855464092651374805076) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253801626) (lf 720657311621971988) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162463)) (node (node (lf 15944730714125) (lf 12080300084) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 16442572808) (lf 12685107381) (lf 12685107381)) (lf 57181383196708) (lf 12080734260))) (node (node (node (lf 1335443) (lf 9328836684) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 704588) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1103500667773452336) (lf 50033081294923) (lf 50033081294923)) (lf 2023603)) (node (node (lf 81605370723245044590002182) (lf 1080990361923141643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1008911876090413120) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 666609717644263436) (lf 14698569875) (lf 14698569875)) (lf 3293463)) (node (node (lf 14295670933) (lf 8412526040109193527340) (lf 14295670933) (lf 14295670933)) (node (lf 1466419) (lf 1053967664244621398) (lf 1466419) (lf 1466419)) (node (lf 123710025195727) (lf 7305676349792728727578) (lf 123710025195727) (lf 123710025195727)) (lf 98965106622475)) (node (node (lf 8117414157133615939724) (lf 8633941016587685855284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575583) (lf 134702523645972) (lf 12953575583) (lf 12953575583)) (lf 1108012517094375590) (lf 1035926877187244043))) (node (node (node (lf 11074117765) (lf 1008922874092453972) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 15301640278) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 134703328641092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2039929)) (node (node (lf 1140957193) (lf 8486313007608072929308) (lf 1140957193) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 9150639008433912496192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 693631315811188748) (lf 48934106488855) (lf 48934106488855)) (lf 3162411)) (node (node (lf 14564139157) (lf 9150422824656682041388) (lf 14564139157) (lf 14564139157)) (node (lf 103915996995749) (lf 8634103170363527299168) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332220182560) (lf 7453376409769309945894) (lf 53332220182560) (lf 53332220182560)) (lf 1035913685531148316)) (node (node (lf 12819112095) (lf 8855392017465150701620) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 1103475377529241626) (lf 869299194305052832) (lf 869299194305052832)) (lf 130307900137643) (lf 1138764))) (node (node (node (lf 145136608681990) (lf 136348502523990) (lf 145136608681990) (lf 145136608681990)) (node (lf 11879637157) (lf 126459138850916) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 16442572904) (lf 7449731147) (lf 7449731147)) (lf 2015454)) (node (node (lf 1204243) (lf 8043645193033766928412) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1117019159478976588) (lf 7449600047) (lf 7449600047)) (node (lf 1843417) (lf 8191120057635816423436) (lf 1843417) (lf 1843417)) (lf 3162439)) (node (node (lf 120407194837147) (lf 981879282807259180) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 134700240912392) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 999907981276201030) (lf 7181492323) (lf 7181492323)) (lf 954857688331354156)) (node (node (lf 10625612834976808796176) (lf 8486511179185817124916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412128323) (lf 1103473179177041956) (lf 46734412128323) (lf 46734412128323)) (lf 62129856897071) (lf 15704612970)))) (node (node (node (node (lf 1106053) (lf 105558217064459) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 136351925076026) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035941177349128326) (lf 1103478677137915946) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931)) (node (node (lf 774698310208405636) (lf 1080987065200279648) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167038635) (lf 8855419042361449857082) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206673) (lf 6051198665889813790732) (lf 15101206673) (lf 15101206673)) (lf 3244301)) (node (node (lf 46732801122309) (lf 8634103132980131954716) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607919) (lf 9150621005030519259220) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853205) (lf 828747003898052630) (lf 14832853205) (lf 14832853205)) (lf 3309929)) (node (node (lf 15944663597068) (lf 126455917625396) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953559213) (lf 1103475376589717516) (lf 12953559213) (lf 12953559213)) (lf 9003074083391570215076) (lf 98965375254580))) (node (node (node (lf 1089541) (lf 125353654517836) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 16107044940) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 134703329247300) (lf 58829979623499) (lf 58829979623499)) (lf 1108019663920054450)) (node (node (lf 1433745) (lf 1080992562758418538) (lf 1433745) (lf 1433745)) (node (lf 26391299309580) (lf 1080969471202082880) (lf 26391299309580) (lf 26391299309580)) (node (lf 48384216547396) (lf 6272568601973985820684) (lf 48384216547396) (lf 48384216547396)) (lf 3277083)) (node (node (lf 1237015) (lf 9150395803058917769260) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 1117019159478976598) (lf 12148170915) (lf 12148170915)) (node (lf 15101321375) (lf 7674611234566125731872) (lf 15101321375) (lf 15101321375)) (lf 810733704162213916)) (node (node (lf 2214846491) (lf 98961818484788) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 134700107366420) (lf 1581121) (lf 1581121)) (lf 66527500755045) (lf 1053941278180196404))) (node (node (node (lf 13221798021) (lf 1053958868151468043) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 16643981398) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 134703462809670) (lf 44535388872717) (lf 44535388872717)) (lf 8121024600)) (node (node (lf 3288473609) (lf 10469605404) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 1117009263874179148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348821) (lf 7305631306099873546252) (lf 53332287348821) (lf 53332287348821)) (lf 3309867)) (node (node (lf 118759605059732) (lf 9150449846254446313516) (lf 118759605059732) (lf 118759605059732)) (node (lf 9002857885867424759956) (lf 8855473106447699329120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025179297) (lf 792726999885283370) (lf 123710025179297) (lf 123710025179297)) (lf 1116978478823964700)) (node (node (lf 14966579355) (lf 1026919677798563892) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1103500666297057306) (lf 5033730115) (lf 5033730115)) (lf 129758144315562) (lf 14228217940))) (node (node (node (lf 352267) (lf 1026940568519524363) (lf 352267) (lf 352267)) (node (lf 101166882275492) (lf 128658296356966) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027448523) (lf 909804095508938760) (lf 14027448523) (lf 14027448523)) (lf 16510599358)) (node (node (lf 10134659219) (lf 1116978477548535836) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 1026937269984608340) (lf 11745452199) (lf 11745452199)) (node (lf 51683154083914) (lf 101164465848332) (lf 51683154083914) (lf 51683154083914)) (lf 3293511)) (node (node (lf 102815008776339) (lf 8412724198492798189612) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820228122) (lf 134701314785288) (lf 34088820228122) (lf 34088820228122)) (node (lf 15369789603) (lf 12348932200) (lf 15369789603) (lf 15369789603)) (lf 1008900880973791243)) (node (node (lf 10625756967207516209168) (lf 8486529193584326639668) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 11953940561512599404548) (lf 1103489671851704356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13503516619794991923246) (lf 16643981319)))) (node (node (node (node (lf 1597573) (lf 1026926277485690944) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 119859653066816) (lf 2886000675) (lf 2886000675)) (node (lf 14564335813) (lf 1103500667370799146) (lf 14564335813) (lf 14564335813)) (lf 679987)) (node (node (lf 253969) (lf 1117015862219309152) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 9150666026733141884986) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 12147925139) (lf 8855473069064303984668) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766673) (lf 1035947767908483158) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832803997) (lf 936849887629803542) (lf 14832803997) (lf 14832803997)) (lf 3260783)) (node (node (lf 121506840682651) (lf 837768492509249588) (lf 121506840682651) (lf 121506840682651)) (node (lf 12684992669) (lf 1103490769752735756) (lf 12684992669) (lf 12684992669)) (lf 61029942616103) (lf 98961818288139))) (node (node (node (lf 4630585349) (lf 131948912148491) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275589) (lf 123159530176596) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 134704671424600) (lf 120410416439491) (lf 120410416439491)) (lf 2007221)) (node (node (lf 1695883) (lf 8412490002516081475612) (lf 1695883) (lf 1695883)) (node (lf 103915728511147) (lf 8855446067257749012544) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530437) (lf 5903651734897633214476) (lf 119311307530437) (lf 119311307530437)) (lf 3277089)) (node (node (lf 10671546515) (lf 11543429164) (lf 10671546515) (lf 10671546515)) (node (lf 837768498751226002) (lf 9150593986731289870426) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1843297) (lf 936836690805915680) (lf 1843297) (lf 1843297)) (lf 85771235721244)) (node (node (lf 2080595991) (lf 1053941275965358132) (lf 2080595991) (lf 2080595991)) (node (lf 35738289045536) (lf 134702523662358) (lf 35738289045536) (lf 35738289045536)) (lf 1621361843598311524) (lf 1116991672963498036))) (node (node (node (lf 581639) (lf 1117009265149542484) (lf 581639) (lf 581639)) (node (lf 1324083581831888902) (lf 128657491050586) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 43985633050636) (lf 134703731294282) (lf 43985633050636) (lf 43985633050636)) (lf 2007277)) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 136347495612492) (lf 3288719399) (lf 3288719399)) (node (lf 1549291054346977364) (lf 720652913575460876) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3260721)) (node (node (lf 50031738724379) (lf 1026915279751970860) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 8634112179761805312100) (lf 12953526453) (lf 12953526453)) (node (lf 1013431976714764448) (lf 7674755355251759988778) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 11543863340)) (node (node (lf 8191210140627843104918) (lf 1116991671688151092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 1103473178908606496) (lf 14161584323) (lf 14161584323)) (lf 15906726117) (lf 14630871130))) (node (node (node (lf 1400971) (lf 1053962166686400523) (lf 1400971) (lf 1400971)) (node (lf 12349472934) (lf 136355146301546) (lf 12349472934) (lf 12349472934)) (node (lf 14966972619) (lf 765699900402040840) (lf 14966972619) (lf 14966972619)) (lf 3227907)) (node (node (lf 10403111059) (lf 8855392004271011168284) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8265123246295321624660) (lf 1450033) (lf 1450033)) (node (lf 423388398255423514) (lf 909804097522712588) (lf 423388398255423514) (lf 423388398255423514)) (lf 3260747)) (node (node (lf 6862900449933387776138) (lf 8486529189186280128556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 134702925594632) (lf 105015911276699) (lf 105015911276699)) (lf 15772442819) (lf 1035922481624170540)) (node (node (lf 12953329823) (lf 8634112153373526245428) (lf 12953329823) (lf 12953329823)) (node (lf 15369674949) (lf 1103500666968145956) (lf 15369674949) (lf 15369674949)) (lf 62129454063665) (lf 864793392365174842))))))
set_option maxRecDepth 524288 in
private def p28182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b62368e10823303cc08c472b80e63872394c6391b591c9e0dc8e5a8e4b0194726472388ca38ca036c05900d9059603a816484bf017412f408d80e60232145c0770515059e03a816682d301d40b4440b80be102a204c05f0811103e02f840e881b017c206426380ba098a09dc05b027504e602d8138811701cc0454721890e1162146c077051910f603c843c8cff1c9c33f470b8e4e1c2a360c7270d811c6e3948e2c8cf31ca433c47198e521c6a374c6e90e491c5e37487188e0f1ba438347138e261c8a388c7130e2d1c3639087108ddb1c8438646bf8e421afa33ec72b0cf91a0e39586ec802b1a0c00a467f8cfe005233ec67d002919e633c801480cf035402c80668df7017437d4ddb81ea016c7014dd38a3e376a6e2c38f1ba5370e03f8dc29b5f01fc6e242c380fe0b0a223c081088d026e03d809a812f01ec04b45938c76164a1acc63f06b10d6e31f835a88930204224444d81021132136c06304d90aa603f82a8854301fc15042a380fe0a8a152c07f0549365e03f8d96854f01fc15344c38c7a130a0a0c0610281025603d8094813301ec04c45918c7616422ccc63b0b31165631d85948b2f18ec2cb44c98c7a1322262c63d0989130631e84c0898f18f426343578c7e0d5a1aec63f06b90d5631f83548cbb18e432e4d8f80fa363a0c0c07d030105fe03e817e830b01f40c24d838c7e36ba686c0631b05019e70f806680df151c03741ab8afe00d20d4c1ab0cd206a266cccd9031a062c6534cd999b2063c6864e1985c2036c1dc83069b57070402e8e188e0315646d5441780ca105a358c6e90e01022639486b0808701cc06982b30086022272dc0f10271396601884049caf03e401a4e5586621882729c1cd0195394601984048d3f12042d9426180ba0982057c69f015d393e27785649c9b03ac23c80ca9c9712946cc4e4981d6391e23d80ca9c8b0c4c0654e43862a032a720c5fd091538fe1dc81ee9c7b03940d94e3b8dde1a1a71cc05900cd38be3438e269bd70f6471746c38d8602ba37dc2e51bd51bce378869d8e561bea34cc07f05e2032a225c081089501ae02c80af0d321ca4343806b000a37ba191c323019501a605786990d3a1ca439386870de601a4204444f8102113a71bc06305e6032a037c06f0d5607d271ac0d708d61a02719c059081538c6381848a80d3001c03446a38d4602ba717c5c5087936862a28da08d0301643404e2d8d3202ba6f7cdef04c1389602c8e249c571a2c36e4e2981aa389e02c806e9c4b00f40334e2380b237a2710c3b90615383e2a2848c9bfb0bac365c0591c1e1c4c365825f001e00146fe4e0f80b21a3c3578e0e8d871b0c13146e58e421b926ffc015015e37fc33e46d78e261b5a37cc6e90df11b9e37387130d711a6e34d80ae9b4302bc2468da10d31046601d805901aa062c03486a50231387e35581ee9c3b0164067808900d2386e34586969c3303d409c4e13894a149427c4ae7968210dc573428980ee0a22350c6a1015d382619883468db70da41e546a58d4a1cac344437586620dd2367c33106891b1e39486ce84cb087c2d182648d7b1c9c36346ab8d7a1a2e393868a827b016c05786ab02791b4636886db06111a5639586948db31b641844e058e561b42361ce090d8d1a4e02e8e128d0b06dc0c680af01161a6439486928cf71b0c365867b0d0a1a1c37b8e049c2f1a740574681815e1a6434e867b0d021a1c3798e059c0a01aa70ac7270de5384e10f82609c230f64268840e9c1f019c00181388db71cac36d4e0d8102382e23b80ca9c0f381c05746ab8d563826393869c9c0f1a7c6d881388dc31a143704e05800e102a353c7290d4d37a603380af1bd21a1a35bc7210d6d37e66fc86c29c0706fc09c4e018e521b0a359c72b0d651bbe39486ee9bff1cac34d418380fa060a356c6ad0e421b226fec13900ce37ee3538df98e521a1a6fbc72b0d4937b603f8dec9beb1a143654df38ad6171a6f8c0dd03dd37be36580af0d0a1a826f6c2f9054937ae10f825e8db302bc36c8de98e521a620c3c07d030d08ae115822d0c6d196e31c836b0cb5379e0af81929bcb0bfc1dd4de389b619526f0c4a10971377e31c865a9bbb089401a4ddb840604a40d64dd9894a13e26ebc1eb07793756242860a9ba718f419a812f06ad374632486709b9f03a41e846598c7219626e6c20d0ac9372e1c2838706760a8a18bc32b062e032a6e4c02f0062160a6e3c3990cd5371617c82a09b870bdc1514dc18c76164433284c09b7f128425b4dbd870a0e2403f822305f20a8a161c22305860a826ddc3ab0709367e1f18d9e9b73020423e83e3089d2bb631f835f072a0d52574cae915da16d42dd8aee95db2bcc2db8aec95d32bac57485b915cd36de1c883889b6b0e5c3354db38dea36c639086ac9b5f0e3c19a8354844f02fc0618034844b089411386369b5b019432c864b082d36ae23d8da983a214f2387c7290e1d369e31c86490cb9369606282169b47039c1964da18e521c0a6cfc08108fa111a2a8c5510cd5367631f82530b31366e04083dd08ee111a6ccc43709ed365e11482a09b2b10dc2e54d93886e13f26c8c48f092e032a6c7c107030136366c68b0709b22ca26c6c4db09ba2bea6c5c4a9095600d26c4c6551b0f18641a24d858606181a6c1c22905ee09b26c0c525094a13da6bfc3030569) (q (ReplayFast.packedGroup 6 0x147410381ae9f1300a405d81409e470e5c7914f87894612e27c2c051012d0dce1438372845f08bc11886369f0718dc11883889f0338b41cf80948de711ac1ec840f0de610f27bfc0eb09393df623783d90b46103a7bdc0f502793de6095835c8a5715042954f7783aa0e040bf4f7581ce073c0654f7381ce3dc60e880ca9edf0bc415e8f6d84460a827b5c1cf05ea0f241da4f69894613e27b3c5bb0b1d3d962b5858c9ec7343413d4f619e92032c03e83889ebf114c2288ca29ebb0c0c1dd4ea39d4610227adc0e901c232a27acc4651d4610327abc2ad05113d562e286d09ea700e47a8c45301153d3e0df80f502c93d3617a83b49e97128c6cc4f4980fe0be40654f478a3206c2352c4b51c721a9408d4f45812e179424e4f438cfa1a227a0c21d05620a2279fc2dd043a0ab41454f3d88e6167420541d383a63cee07f81409e7307541c082f907693cde1c08dae9e6b021c22f4f3385963cc607180969e5f13bc2af4f2b9e560f42796c4510a91369e2788da69e5739cc2b24f298942135c25c4f278ad21882792c5690b153c8e18c83d09e430dac6d34f1f824e0d5a78ec24b06a93c6e097836106ad3c6628d866a9e2f146c2604f1581f205fa789c3ed096d3c4631885909e1f129c2604f0d8bba19aa785c07300ee3c2611e82b89e0f18742c64f058bc6184a781c517094e130a780c33507113bfe25384c69dfb01cc03b88669df705d40d84ef984a60d6277bc3270c193bd626e86549de7094c1404ef187fe1322777c4950ac93bb614b8db69dd716ec3294ee989b212e2772c5730ba53b8e10683cc9d6314647584edf87da1302758c1750a192286333860a911f0c9c1e8487b8972185c32a48538c2a162241cc5770aea00d2410c4a70a151d36316850a86470c4419144ff872219aa1bcc379111e13fc4588379111e13fc03a80791072214c75b887b0cea0e8c450874d06f2223c27f882100ea01dc28681751dc522864508379111e12541bc888f104213fc03a80731d613b7632286549db7082c0fe80ca90730de444784ff104220e476bc4e70ab93b2e26a8654907301e4039848508b620e2760c13306b522ae09484c290cf0c0c15b44ff80ea01e4291853110f6219c25284fe91430de444788211156228443d48b18c5a19ba450c8a110a60de4447853111613afe08a81969d6315840f08194979f0fb422e48b18cde19043248867116222be26c865491430de444788af094e2f3c32086491162194c2dd88a109ca2f5e1ff84c0979f0de44478b938a6219ba455c07500f213f42528866904301d403c85150a363b72406c3a307791cce14b85d486f322ac399807500e601dc76f8ecb10f63b6c4108379101a3afc33586270c7a18e4314885311621374760874d02ea2e4c2868bcf070a2f445eb853b0a720be475887af829e06b21bcced70cd601d403b83791d820cc43a6839d0f5d3b5e03a80770c7e3b5a765cedf11563b2c3a6807500f23b94335863d1d6e214a772c07500f213f403a80770c3e0de4760880d071a2082765cedf11563b2c03a80791d6e13ec42985230c7a19cc33583a31dc93b9e14b83829dcb01d403b83931dc70ddc4064edf80ea01e47718edf0e993b8e76d8ec110413b6e7658edb101a3b861d586709dbf147c28c8edd90a63adc43d4edb9d9601d403b83771db30e8c3384ed78f5e3b4e198837891573b4c45588ae9dab088c1514ed390723b4603c80731d893b3e03c80771d713b361af835c9d97219c32488b109b63b2632086549d8f0c641e54ec5890e116a761c66d07093b0603a80731d793afe03a807307261d3475ec1eb03293aee23d849b019522ae03c80770bc6177445088ab1d7315ac2e64eb7894613f275ac05d0dee38546fa8e1700160982759c07908de1c6a758c07b01c2032a757c05101293ab61b883a89cfb03a473e4ea187b23a92723c48103963a84283820b0a7936ce0e880e91c8d11b602d84d108da36cc09d4eab807e3aa606b8e3881a715e42e9408d81a61154022808c9d4f14740d94ea588163a8e71d8e389d43141c6c74e9f89de158a74ec105066a05fa74dc3b90376019a74cc1c502713a5e07c81cb033605fa736c5df1cd9060e0bf8183020e142a368c2ad043a1b420d5c58103553a56279853c9d27147c33543e785ea0cb21f2c3e707ca18da748cdf904c136ae6d586ad04bd39760268e5c9d1f128c27b4e8d80c207640654e8b809a025a744ce391c36022a743c5730b213a162ee85d69d0714fc29e4e5380c2394a740c6090cd539fe27981689cfb156410b4e7b83ba0ed273cc68700d939de1b881c102c939d61cf85e505ad39ce17a81dd1c9139c607b81409cdf120420b4e6d8ae61762735c5a119fd00566d880149c5f1c6c7174e6986620dca733c4d1027538c638d8e309ccb077429e4e638bb215cc2c0825a9cc30f6c20b4e5f844a096a37dcdf90df539760d180e10129396e06b8e2685a711e420b42cf85a6199c16746d185ba1b441454e4d81c2025a71ac36f076e0ed2719c68b1c4d38b607280969c430f841ef86369c3f38e470ecdfb1bb5384606b82dd007a0ab410e828b0da61b063458e388483090436086d280df01640374def80ba37ba361c05d0d851a1606886849c1f01e471a467b80be19ea701c4671c1d37ae1708e209b5b01e46f5452d88ea14b2132c05f04c9) (ReplayFast.packedGroup 6 0x1da43ac866500f201cc768845b0eee1214400c4ef0ab91d8e03980770ec63c2440e47b9890a116a3dac62f07051eae3d1877b0bbe1e023d3c6450ca11e8e2f385e111451dde0398077112617842ef87771e1222223cfc10b06951e661068fea8f2b05d482d47698eb21da403c80771d9e3f7c2e683790c363fc43ca85231b3221dc768853111111e567f885230bce36643b98ed10a621dda3b4c07900ee172c03c807300ee1e8c15b475980f201cc03b87950bbe179c2f1883d107e1da47ef85cd06f218743268671056e0e8c181881706e61d623cac8351e161da42f08ecf10791d661d588008e5f1e5403c807308b61cbc3d5879f0eb21ee403c80730f2a121c3d3845d07da0fcc3de87988e5f177c3da87950eb21ee4397807900e601dc2e587a38bfa116a3cfc7a300ea01e427e84a50f3d1ef62728ea28e5f1cbc3dc87598bba178c3da8ecf0f551cbe397807100f201cc03b906f0f6a1d643de83791d9e17343d585670c9a3fc42f385ab0b5219c41358dc3090207740658d5701c633c23ded06f0f6a01e47ef475980e601dc3de87ab0bce1d623dec5b50b760de43de90718c964062837c07300ee17843acc2b70eb1196e325865a9d47129c78b406980d200040068ea2a0db15cc2ef85929bf737ec71c506b866a0e3c1c250699ce2056a752c2ad1c3119ee752867aa0cf014c09a506587e63d92269c4d90942134a831c51b098541862b885a8a0bf2c5c1f98aee8e5700e43955007820e401a82ec21b05d6097a82dc4a70a1941662be8034a0af13743284dc38452370a79dc1d51e7541561b38ddea0a7414c55484d91581414e26b84db15594146110826ca09f0a5c168504d840a0e641e6504b8c86194a426d04b109a136c423504b89ba136443047058b461c12824c5551d29411e284818085870dec1614ce580e601e46724e67838e399a822c3030781410e13a8592a08307146fe40418082063c08d503f8bc63f8a81ec1eb0a9d40ee10f8dee8d2708f41a542e585ca1a4a81cc619068d40de2b885928d0b01d434250358d3a1b122d8c5b10c5616b2819c00d081d40c610d9014a04719348114f7b837e3dea817c4a3096d3d0e7a18e389d4b004c0028ea4a05b178c2c8502b87ee1a0c34450298bce19aa813ce2b0611409613086ad0275408e03280630b6140861d5838d079d407e21b845aa03b1464335501b8c9240661b68ddea02f17442d4501585be37ba33dc67b04c1404e3188635046540461c88384921f241426d890ea01f086c382c2ed04c11b063608704a01b007c013802d0066362c262500b8af216a2804c3dd088d401e2838186a00b13d40b443a985de0ea207ac1bf01ea04ea801c3eb0c6d40062848d9e9fff040c0a04ffd873e06bc75380f9030d3fee3228a549ff3057c27c4ff7810e06627fac6490cb13fce1c6866a9fe319343374fef8c861942169c42705a610aa7f6c56b0b113fae28e85609fd316ec7f3c58b0c2a194a7f2c1cf1e9112ce30d84b30b193a2e3338665035e3a2c0d64fe38ae216427f0c5690b113f7e2f5856f0b8d3f761fd840300693f6e1b181569cb3006c72c4fd989ce3c0a7ebc05101353f5624f86209fa33f4400a4fd380f601fc2f3825705ad3f4603d807f06323f3e12582ce9f9b092c1ae4fcb8b72194a7e1c3ff084d3ef67488e38802b00543e14fbb8a4615327cec36904fd359e6ad8cf7055e359a682c23d0569331e1d18cb38c9a19c23c7c6411db11cc63df81150ead1976040807d0a32143a142c6491bbd044e2438548802b00541b4808100fa1ff408987e3050a1f7c7cd87d70fba197479485230216143c28986690a3218d439d8357022a1e3a32ec07b00fa135c250854b03c212e408581a90e76062c682428580f601f4142873b07323ef4142873b07321f8c03d807d0fae1f7432e81b102163ca232ec7e30fba14943eb84a30cca1f3c6ef808100fe18ac2ec8d990fdd0a160af8fbb0fc5044e00a87fd06d2044c7d1873b02be331c3af411386d2020403e87df0a2a144431684f10cb900561b48f890ebe3e747e1873b0fc63f2c00a810f9a161f7a00ac7d70e6201ec038807f00fa057c75b87cf010e10cc6618cb3032e06541428113021e00543934fcb9f361f7c0af8cc780f601f466380870f9d3f2610983d09f8f084c1e64fc587e616227e1cfa30fc53f061f984b69f6f178c3354f9d9f6e3e727dfc4371b013e7629f807b00fa1cec1cc8fbf1f1a1f5c10281af035214640858f9c9f7f0e6403d807d1f7b147c10281ae9f6f3edc3eb8f9b0fbe057c7ddce130fb93ee629e86749f6f137432a86450fb93ed62bc85da9f2317747c84d0b8a2a342a7d9c4e509813ec61cb807b00fe0c846924fa3873201ec03e8fa29f5f042c0d84fad88de3eae2fa87130d413ea611e86ce9f4f10bc2198dfe9f4b15ac2c54d0b810201f4298850e9a0701fc6818fa5031a063c6854fa59a0601ec03f8c9b031633427d1c51d041a06ba7d0c4dd10f53e7e21b85c69f3b12e425187de9f37020403e85171f253e6608583469f2f15ac1438f95886e17327c9c4a70a21349e1cd8d269a4b179416a4d0380f601fc03e8cc31a4a06446814ea188d63a827c8c08100fe175a693c24b05ad341603d807d1a4e331c0c88d049f1f00a400c863f0c7a04d243ac84b09ba21d27c6c7d709ba1f8a7c5c07b00fa))) (q (q (ReplayFast.packedGroup 6 0x3b92586cff11ffa423c5978b0ca11f1e8c5374ffd9ffa423c75c9091912627fa847c9f90f4627da63bcc770975420e26a90830a2a423624a855ca1170fcc25e5005a00a2d4a597cb63165e34bc48b5089822a21ea843c4a11f8142161f1847d0891420e26e84d9164e3ae45915081872214640ba850d102e12bc1f482930892089c83fc093024a06c283ec24f05a11ed63da8672a0f7360451d507989b2240a83bc0811b16130426183dd024600d272bc0810982130c1ee8e56a0eb224c5aa507389aa3b7a837c4e70abd41a631e84fe9ffb3ff4503504f805e061a823c4d909ba2c8a061c0270185401e26d8af6a00b135c5994ffd9d7227f27e9c1f90195030e061844e9f670c8c3074f8182be3b4a7bac1151c111eae3d585cc8b6719342d94f1f87d63c7a6a0c2311a813d6626e84d9164d3d16292854a9e3f0f742c84f1b875619d2785d0390ca537ae2168dea9dcb045448e4ed1822a3b3e0f581989d5b15a42da85889d47128c25d4ce586323392748c6490cdd39f618e86109cd736b43374e3183d6152a701c115033137ae4f389f11b02276a6ddc0df1c6134be2508d2e9b5b188c3354dab89423ba26cbd06902b1358e3228de29ac3135c25b4d5f822a3ca26aec1151f41350611185929a63136476e4d2f822a3ba2680c115097133fe4928115163533f60e580ca99f708d41a54cf9822a0d1a677c4d7167133b608a834a99d7093c2cc4ce7849e164a672c24f05b1333e0f58192999708a417b82a8998310742d846db86320e5c36d4cb783d62b4263ec1cb042d31de30f8346916b137426b89de914b19ac3118672914714747fe406f81b201ba449c5b7209507c606a81f08a57119c295488981b23d62236c1c708d921fe1738eac85d70bac6d544d38c8a134a43bc5e1209d0106079804090af070c802483f81ca3d123dec2f51ee91ee606d8dea8f2b11ac6d6452d839214b2132c2e904c91e1628d8fb28f03145c3ca477b83ae411a3b4c39d1e3d1d8e1ca8f1a8eb316d4792472f81ca3e02393c1d11cf91b9602d87268b5b0e346dd43a98bbe3b92161c1d7200d0a9e17c82c2833b0e6c7e940a985ee365a04cc5e50bba027405480b90132025c412801f089902a62f285dd013a112c2248825003e026a04ec769106a025a039c09d0bba1d8c2ef88a50e5e17843c2823d00e50296027825a80e701cc03b82b90f0902763b1872f0eb216b43bd819d00ea01cc03c8781199a01dc67482a70bca027406482a5070219d204ec19d0f0201cc03c872f0eb202943dc809c814b01cc0ce807700f21e0467485e51b861ef204ec07300f2027467e85e500ee33a40528ce10446029e15182f10c210296032807300ee01e467485e51b86339403a8ccd014a340467f86110b3e0bc434c900f054a0754364836f19f21b941d4409d80e601dc03c8ce90bca370c672807900e631dc04e80a9014e01e40398e6b0cf520f62258449094e0f7426347818e5e1d6403c80730f021ee40ce807300ee33ac3b182a719de20f423e8ce718e602740008e39013a0034054807300ee1a1c34886ef0e0e102470184d10996334465b814719d920d600e801f0546032422447818e5e1d8c3c08dc30b5a20fc064844907c620d241fcdc3054600cc224847d106b01e403b85b10f460de23bbc6650cde19d431683810a191db62d1867a833b1cbc3b182a70b5a1d6441a876d0eee0674072866501c2158407185ad0eda01e403b85e3107e35846af8d350a8a3b3c444483f816e370c151822304f51eae30d84fc833b16b43b687590132062404e8001014a01d403c807300ee1eac6b08d311906067469a8e390d1a1afc0f8854508b520d63978763106a02e4072883d88920f741f18424906b1e047c28097003e112423b847d084920963338665103b05d440bc50d0c6a0e223c0c76d0b5b01cc03b85ac8ee7199476b4769816e02e4151803308910a9e3b1872f00e601dc15385ad916a1da42f18f0911450a9e397876300e601dc3c082a70b5a205c11a82b90ee5205e03a807900ee34c40eb807319d21db403888170c12038c7998f85002e109418a84810195205e03b80791a8201cc67485e30eda205c0728610902f01cc03b807919d23e146ae8d630b0e1f9a2d6c72f0ec61e043b68dc30b5a1ef605b82a304460ca413d45ad8e5e1d8c3b68dc3054e1e042f1800b014e01e403987ab19ca16b4679827b0446096c67f805718ee33ec6808eab0b3e3a422d6c07500e601e466681d71b8633941788cff1a020a8c2cf802504620de434c84810b591eae6e18097003a013c15182f104f50a9e3b1876d0cce02740068001015201d403c807708fe11242258033003e0fac1f18509054e34bc63e8e390d0e1bbc20587a38ade1732153c07500e6370c15382a3016e0be404b8385199e332c660862f0b4616cc1bc47818eb21dee3b687778f0a17a403c807300ee0ae422e85cd046a0fb42b385948ee71db43c285e31d9e1dea3b6c5e70bca3b3c4524769916a17943c047638cca1cbc3ac88170ec601cc03c87691da21ddc22d84850426393a3b1c7690a461d6403a807900e61d8c2f087a31da2117427d877707da0fcc43f84ef1d46215a3b1c7630ed2148c3ac807500f201cc77e87ab1da2117427d877707da0fcc3b987bd0ed91d8e3b48762902f205c3974763904a17842ef8762902f) (ReplayFast.packedGroup 6 0x2b9486ac08708ba434e1f690d189d21302867c0730f0241a425385170a1a42ec4c08ac91236057472b8aeb21962d4a866c93711aa26cc0ae8e57138627d4865c0871d7942ee03984a70a2e421485d90bd89aa3b2433750bb89820f7422484770851425e84b8dd69caf42dc2248033004e007c2738e56a16f11dc76b50b3810e11740cb90b187da042c26350698bca01cc28b9068a13313a4261509189aa130a78fc053098d20762f18f1e80e73c6c039881d143501ce039844b0cea0e8c7f7c47721620eea7accd8115f924762528afc903b01cc40e8e9112392d568488a06923b01cc225844d0192031c23b866f006600c431788c105462d5485d8561089a00cc22580c90546031c018891d0cce0e24103818096ab3fc47ac8073089619bc31786411182113401980c9054610b47f786670712057484c8b551d6e2d225aac6530b6e3bd45aa4f5980e63a4440e807321663afc225844d019200cc85b82a31eb142ee334851d03020e2285cc4a3212712845904f598cde1904317842d0c161994333855d071213540ae90930caa3d6285bc0731183230422550b3a16601cc40ec5e3103942ce039842d08961134064866f1d2200cc31786411fde199c2f282a30712057484c8f590caa137426c8971215e2b627acceb71eb1426684990472009424e75b865516893fbe039891c918317944604fa1840a06ca7accae1215e25d2783cf0706893afe23b844a923b424c22548c1863a3ff2452c23d1b1120961f984ba903b3c7c849844e8f473e1c5a2469389aa10a204cc6230c4a16a2042c62f0c6616a2039c42d114a17948428073010a236484c866f0c8242cc49e4073914a178c2f2842d1fe23a44042807301321a4c48b89230eef224c48e46939eb22bc45b18fa1130902667f788d080e722940428e9100e602642168693215e235a349c5e3010a238204ccff10bca10b404c88c3130620940ccc2830f45026604c8ff10bca10b475c88930506207446040998bc6179445f80858eee2092039c189114a178c04c80730bca199c332842d010a045475f81990d2628ca75fc115128a3ae414188170f6a05741d58193127207846678943092a3a7a042cff10bc63afc04290af217242ea042c36f010a42f275fc5e51d7e3a4449b4ebf8bca178c7f890b68333021c08a8ee5085a3afc0ae845b0332143440b81b701ba0fa41418dc3106a11243d182b7057204d423090311931432630f834882f705ec1d9850d0c5a19ca863c1e1101943161948612a17f0f0485f82baa1870e8c6f250bf83220d2a803d0071609420e19383ca9e830bfc735c1eb0781390e11a85929bab0ca40654aa186960d1c30f86190976161c32949518652390a479c4d913a9229673590951e82236447990951e822294216908312a22a840438dd508b5426633786491491423611e8344a10719d41d1908307753d0684c842d1cd623847a088d69cd714641c98e6a9eb304547ac887b0a2a1354846509991e642fc452842d2132430c7a0866f0c9228e2861c115146625140438199144607ac53a8a6509db19242768658a133045484c869310f6430626c8a4ea17f10b485f8fee914b0e3445250bf9fe20dbc216808521763d0485ece9113f942ee74889c2810b42e40428994a17326f444989baa16f24bc4498930a12b3c7c84a50b5809e026a859ca2d010e117422d848507da195426a8420a1630bfc30850af87e63ae422e82b120c9207628c8393103942a60ae80871d7d400e1f49002a1470c9c7fe509d846a40da84cc94512763d061f98dd508b102160428eb884831254305408587e637cc174845d20ca021c042821d04823d02840c23d20c9414e04382b89fdf24cc4fc89bf1f430fcc586c08708b9065649989bf010e065247ec04f012923ce74888f3072242045868ff10f6a22941d18fef11fa27444808aad1f422c2247ed09920a6427447e88fb0c861954850c4db11f1414e555864320a542767d08a3ea13326a44638dd71391414e32a9053154d420e17f860c9f430e440f590a907820cbc17f9099068923ce1c890811fde23cc4cc8fa1022a23927d0ca7f1eb33d6443d48f3872242047f788a51fe23e8484188f511e223cc26e909b8c861952841c391161a42043da8fef1f420e8c7f890ab210623a41dd82ff05a208d46c484dd11bd420e84188d49fdf14547354fa1961a0e444528ff1085a42ac1c88fef1f4242745364fa1822a3e848514fefa142426c26e8995132e16dc7f750ad88ee1572855c31d20f942a60f583911b6e0e0c0ae83a31d7a0efc04182ff05a9429e1f990a5822a31da851c391213604541a58347046a0cbc16b8db70106057475f509b93da426c4dc509d87224274564909b154942761c881eb21420454667819902ba020c1c382d507464272850c9fd1386426e1f9845d21363d9284fc31d05a20b54309824d01ca025284ec2ff077d426e11a808305ad426611a82d0a107233444988ce961b420c5865097874619d2841c31d05263ff422480270062420a84ac449212711dc305508f87460eea841c0811fba16442cc83eb04b200d2687c235068934266848d0f031a32c27fec4770c1d3b96257817d0a192cbe2168eb8914b0eac45286730a062c4e31785ac961b0a0c840842d1d223fc47fe8b0d1d722cbc58c889316252cbe75c8a7f1fe2420c75c887b1126)) (q (ReplayFast.packedGroup 6 0xd961b28284813b33bc04e4d0f81923ee2677c335163b0d8c3b44b0786c21da257fc2530b292b3e726889980a206c23d7c4371fbd15062018594813b406c04e43f782a21eba0b2ce431afd02768658165113215041fb89c313a227d45048487116a02721fbd0cb02ca22642a083f7131a13744cd8acf13150fde86583f70a8305940ba8393102e1502567c4870139205e1d590a28a83059486588990a822b3c5248a811472121c04e84d714ad02760ba85190726153c2a481e10a4606bc40b809d0a1d2b3e2a08a6c913314641c98fa08cf311fc224454182ca432c44c867909ba150426e90b28cf319e44aac4db147522667f488990caa227626c8a4c91330e4c0b281750a32432c7d0896915522c1c181908f106b412c1c24679943615060ba8519072640e40858e4d035a00740f088ed077a18d41d18511106a0e1a0b2c1650a8227ac86589c71a62274a2a0d0cb02ca15044e889c313ea128c50390dd1b3115060b2854121ca262a2a0d0cb07ef272469889d487df1244305416587ee298c33c84a302ca0fbc53684d715be10dc6cc854108b212d486846eb84d216ba1f7ccef16b5059633c84a3205e12e40858111022e29fc0b284a320e905961f684a3219606241b78ae5113a22644be90ed07de36640ae81c321f60594197834521fa1ad233cd0cb16122c6456b84371eb10fde1fb86790dd6137432a87cd8c8a292a3e5c22320d11bae8658a3c8cf3432c57f8d3116390fde83d910d09ba128c1c9902f07da12e40858111022e0fdc33c815d21de43ec1978d0e8cf313742518d930caa3624488895487ef0fb426e83930b0a24ec1fb815d21de2b3c6c443f78f961f3426e8eb707ae0fdc3758679046e362287dc39321f544366988a4ca20f148c33951038bc640da56cc4d915b141ee8659103220e41ec522510b8a4619ba83dc43720f544261b4815aa20f432c516510589b62b4a881d0cb147d435627b90d509f944061b4904ca1ff148c27b50fd846e19fa87dd0ef1b7a23b42cb801d0cca3932876cae521da2cfc6c98b5a9c9b06b472681b0a1f3128c6c947ab886e1eaa87bc6550c2e12da87ac43708b143ce12a8598a1e3190c52150ef8c6615dc47650ed967e128c58450eba17a0e0a874c4dd21c53e1676e87d89ba7147c0948dd31f0a06c2873c9eb09b6274a872c99913223efc4c750e3a1be195286ac15d21a923be47789c2a1c315bc2f585c8a1bf19144c750dd8a4a277a86dc3cd04ea0f3a86cc1cf0359435e1c2838700fe42f286ac523212943468668346a19f01f403f8386a19b187c83a50cb87fe3d9a85fc4370e4142f619d833d006942de03e807b036142ce32a90b18c8a2872851c3850c5e3b8284acb131f5d41de1d583cca0eb298c52b8a3914fe14946cc506985e20a8a825c62f0ce13fa63228a4c9f6f032429e4faf875619ca7d0c63b1f6d3e661ee84489ecf147c09484e909913c860948fa09dbf127c30f8ede9a1f343c2ca4edf9f32131a767c303217d395e1a482b901063eba6f5c10b1dd12d3e0438ece95c70c0c7354acf846a1652562c5b920952a8e2438985810e116a4bdc3030c0925563218a76922308d4460c5710b291dde243903c8b9b091c6c544eb847a3fa2226c23d1ecd065632286528187066c0c0407380e606542e6844d018606546f5444d889a0654460444d818611347488a7e889b0654226803308960324151803108ee031c03990cf030243420cac0730a2e06542538e570a1906560398777032a13ac790419580e618f428b8777122e129c286815d0f02030c2169095122226bc46889f103d60652488c517094e14340ae891111ca261428b84a7158a25ec4aa823d069218742c684eb1dbd2616667897b821613ac78147779e3601cc3c080c30a2e18f484a8777122f179427f47778a2e129c286815d0eee2bc44918acf130a2d6a3bbcff1169e25ec3bb891692f7145c253850d02ba25ec08590bd1e052616865898492f7333c0cb8aa3010e2552488cae3122242cc4bd4b4fa0ea2d3a75fc6650c15030e74880c291e308f47b240c380e641a406185cd8a363afc76b40c3818641a42e689eb138627d4477cfbf13bd1736834844d0cde18bc7f880c307d200cc039863d085a173428f83930cd617942f188ed02ba23c42b58a6d14c613f46c0861f1fde25ca2e6c44d08960f741f5803108ee031c216818111de17946db860f05060af42cb85cc91df00cc47745cd9d7217342b78b609fdf08f485848f1968a2d4c6c08b3291df2284476c389070a0be415140c3a0d201cc061844b089a0f741f488ed0cca428a476c38d098e13040a7814d111d030e83480c300e64334225844d0066007c85b866f0cea0e8c32088ed0a3e3b2c83b48ed885a3fbc47888ef1b0223b2867c44d07ba0fa428f90cea1a319bc31788a10711433e26084c709aa042c81c50cda0d2112c23b8e7d219942de28d90b6a19b113401881890896031c0c083dd07d200cc0648073054619bc31783890cd2434285dc633070542c61a490b10b1941a678d90688ee712543b95069a12a41a284bc577048e164a81cd0390ca942562f19094849315dc1248592a0d3433c039878120d2129c28b850d2176433484b88c3047a434c7b2509780e6129c28b9069217610b484b8aa521aa255a84bc073094e145c2868e5720d242ec216909712fa) (ReplayFast.packedGroup 6 0x203628a917e8fdb093c81b44f187363c721b3c4f1230e0d9c4068a53092a29f429b86450fde1fb46c886530b7616e45388a770ae24626326917d84d616aa406ca530c8a13bc406855f0a3645f432a518786da29fa278c367092a13c26d3c5e314bf43a465944f19b4e29fc277880d0fde1fb453e84f10b7616e45388a770ae205640ad80f717ae199452f855e97af164484b8fdc89e3369c53f819514a50d9e4068a5317ae0d9c2b284f11dba29fa1b3c367101a3a7c2778a5f8a6e365a4ccc14106720d5a1b3ca530a36291452f899906ce34c453f4a5f8a3a2394529851514be129428d8a451a022f5e40684d50aca146c8be8ff514fd289e1c3810503012036406866f0a6a20340f087ef0fda19c41d18bd7077a289a5ebc215230120363248a7f14a620346988a44901b192453f880d0c5a19043268a770caa224c26a8bd714e146162739062a3070c0c1df480d84260784513880d0aa7154c33a5181875e0eb4065517f8a62158283bc38d20ed45f652284d914a535d603e80810a2135b66ba84d11ad945ee1a59179897a1e6a8bbc3150c2145d6316862f021145ce2ba83fd0b2145c60d481d302a545be1cc820d1d4d45b60a7827ea28f42f48a3516b894e12ac0c351698a3e04a485b51478a3e362c8a38034a2cf072c0c351658aee456a8b1c03502e2435a6a3c129040e139c2af81a90586130a67bcd4719ee0ac46ad5161872644da8afc2ad0775457603e807f0711456e2f18592a09f413c150514d810245328acc1dd070944c60b99130a2af0bc42ea515585e20a828a9c33506ad454614382b4a29f07540c3511b850e3b4a59ccb2122362ce28a6c3dd00693ff61ee8ffd088d39de078813a934b269449b43e987d2111a43fc6cf15311b9e0798e770dce21fa8a5c4d11ef5452614382b8a26714642578173226619e428851338a3244cc286844902e6089a849c91d21262c0a0b7c16f0a19451e89c8123072605c40848147035945161988372934b26941438a06a287164c3198354a2830cdc19c8034a27f0144716513d83b6056289dc13306b935066a082a882d705ac08e81f9035144e628f8d8b006a048c26151378a3a19aa0d8c1b3036207e40c35135824e0d72034c2070ac5017e02f806881f703ec07e86369fa7080c7e951338a32142a673c5730bc2339a451cedb019602444515131895e1432897c5730e671784399512d802e009c0328405084d44ae2408428a253074c0aa4a018b6e16ec500512782ea1442892c62d0981448e1038564a24315742b285351db5447e249849b1ec1446e21b8ade911f0d7c4474dd59fe232cc6ea83b11d7537567f88cb30a6a18441d88dd49f733ee43285119a2260d5288bc0d51c7144367fd8654a1bb13bc7774fa5930e08f45044af19672421c5784f8389de10aa52cc393076605b41c24991a21613e248ec4a3123925262da85eb1f4923be1d88670813b23bc04e8a6512920274477896f9ac6293a41ec4a71079252688688ef91de29a44a4898d0ad623bc4c8832f0c6a29644a1494993220cd44c988ef932223bc4b7832f068a08f44a4496f91de264419a899891df263428f8f8311de15ac4c88335065e18d486e896f1fde447c26a84db224543764c88335124e3e0c4778991066a406c88c90dc9f0726444c68635107b05d475885390a321444094883c94b3147c7f748efa0362534477898d0a3e15ac4c8832f0c6a3fba41ec51f107923be4c6851f13220cd431a901b11de27ac3c081750a2214e4094883c93232644534898d222e29647c189911fd2194c2db8a4d14ce12947f885231b3228c252cc99114b141662bd90589f07406c4c88a6c9caf08f42c546eb8afa1baa4c8c9911cae448426d8a529323395c89084db09aa446c4c8898d0a3e3e0c891c51f07263d9c0948dd30986256c0ae849f1b253e0e26a823d06963d940858f82a243446c72b88a5223f3b7449f511da166384a873d01b21cd446e58e899913222c7488cc98f0a4a12946cc898aa1cf136c45a89c49bc7136c26e89669323263472b8b1d222e25be3e689911bc625ba4c8c99109b6292a86ed0e71321433611e834b068a042c30e9069098d3e0e1f684c89caf3e0c80d90cd02ba395a866c4f321b9395e58e8f8307260e2414188ef09e6263428f901b129a0e4c8668e5691df406c4778a069f07406c7c1817514c53e0e4c6901b1f06298a88bc1751f070e4c1c2863d094e1e043368f82a22709141288034a21f0bec2d84b0786d2223a582c335160d26364c6809d2226443c5828d31164544563228a4ea227443c04e898d14821374888cedd149d443e4c6910d813a406c53a50fb89ba362481785870cad26464528990a1d33fc43068e730c153ee630a858a9f4b3e9430182ad1f7126364c68a3f221a406c536498d931a43ec26e90e91b1208f4698893ea1d333bc4c690e921f543f625a834aa1f7406c53f901b19de263487d90fd047a253287ed01b131a419451c50fb93be22d425084b721df0fcc4e150ed86521264308498d99de406c524898d21da08f449e50ed92aa3622872d08715c1437652b8e1314c5434611e8758a16705740d650af867a23b2851c4d7210d423e21b90aea0f7121c2a7507587463d72834c3ed0b19395e11e8e569f073e0c4764fb98ad617227c9c143028a06b27acc47f0a79390e28f81751f25)))) (q (q (q (ReplayFast.packedGroup 6 0x44408b858f0b1208e42b6867d0d1201b45c645598c7a28ea101c63b0c4a188c31c863d0cbe21843ce8af516562c8c10184b51a52224c5938b250ce219bc2ea91c11fc9012626a80490ab210ac3a1869301921894311917d1cc11a4e02485590d25137e31c863f109901263a182db040e13548ee844d0cc2157402484191d5e2e3462b8ba518da11c4067805f0386071c5ed81d3179501262268049096a3132024c53f089a137c376868d189a2e34024806c8e871354103820110921d0c2ac842a909313541038201120a1d0e3a186610c7a18fc2ae8d910f421d1408a8848920b477410089050ab210a2482c66100ca10641ed855d09022e7406540418cbe0904020486f8cbe1832426c9df0c7218f457e811512151cc64898115161101062268bd5021619843318905171a00ec03686870d121a9c6fb91ef23e239dc426807d00f642dc3988bdb174a063c02084dd0e91213631c863d019621344374e77836a073473b8bcaa3e3197c52f51ef89aa24145ea810b0cbe05540308f8923de297c06551ef889a2fb426a810b02aa076c6a98c6d0a861e728f6c65f08f6182a8f5c63b0c7218f48f4cb111636479e2da8b16a3c308148845129846a1b3a862c63b0c7a4314585c5b90b762c2a862c63b0c7a33265878be78b6e2c525eac65f09324312398c10b0cc2198c31c863d0c7e42dc398885e973b18ec31e91e6965324842da8924889b1354085863b0c4a188c31c863d0c7e11344ef8afd10e62ccc43781151216354c5948b3b0b6a2cdc5ce8fd3082a16a25cec6250c4645f2594c6391aa621bc439865f120a3f4c52fc3150c19241632f83ee889b042c52f84dd096a1354330863b0cc618f48948b2902aa074c0d6879d0abe47740ed81410036396404a8b8117ce2f546648b9d0e560464484844d12092ca631d8a5f09ba18fc59485bb208e275c103811512092ca659489dd040e0454484512994be1374894865f048247828f3c0190809478631d86250c462c8c43180270f3a16dc0fc8203164a4784248917d019544a626e84d502161984777879d1aa744a46a94a5f8c7618f457b85bb0b6e2bec57c863d1092211c32f8a5ea3cb197c12051e38932184a8f0c65f0c15477e0728428a3bb19848edc49723b308442b249038c7218f44814d758cc2189c05f8d750a79240e6c68b3a8f3b18f431f890313aa045457a47438c7a18fc4238743022a1e728ebc4cf099a31528eac5e123a1474e1af9082a12b07440e59094a3a315e42ea51cf8c7a0e7c74951cd8af2472e32685aaa3930eac1e551c7847a3f9a8e2c2931b6d470e12785e70b25470623f80d2a2b3075c8ac4e918cca199c0d74e2b9c56389248ac5bb122937467488e731ba146fe27384c8a37b145428e8180a34b199433482d4a057147c8d24d7d809e38b23f6c5e70fd91dee2f08297070e0e0c31981050ef617626bdc57922a503f607c80fd0a1935e628f84c69aa7198c33081ac8edb11cc3b643d7807e0f5c22a902b1aa3033c71c4d4fa30219ca694c5bb1fd9335666a8d511af2168c6be4cd599aa353c2ce8d5299ab16842cf8d7a999333240c7818b19a9332666481911a511b7e40181150f2107ce0f986bf0dbd46ee1cc81aea37308bc150519588fe4022033c1b900cd42b61178dae9c5738ac1834f9987b211ac2054e2188ee3e6219fc03300620cfc710502788fa0f8c20b500f8b3e403c36687170b79003600680131bdd3bde1ee86789d8f178c77b49638bbe46524b0c4750bed257e1cb8ec692bb1454298850c8a5f14bc856850a92b3035c8138e388b9b406c4b285cd1dba256a3b5c0571ca2096a3b3c20507322c1a2e6c95b2036259426c895909b6257428d84d50ece1dac8dc89630b7616e44af89610ae20ffc77885951b8204b42e651b9892a3bbc2ae84290402084424091770195122e231848aa36f015c12d51b58bba3bda6cec3631b3946ce8bb83b4a363450401a811f06ad46a66c591a89daf146c24a8ed6a35f094c2b88355235b199c2c94fb98b763ee28d5c4951f0546a609784e9098936762f18253212e36742c9835907c2015408f803487d718c4286851107d619e28d3c47f088d46966c584c0a3470a0c7345079888a142a47dd07911f5196e32d836b1a1a09e28d0c23b0d9d467e02b914c9ae3168c2cf8d70a33b0a74147809c9c17072c03e80e91c15466e0e5817e9c83037c7205199838e133473b4e8980fe0bdc06540f381e606dc0b342a588aa3a22118c2a5054208c42e951978a8606f40f846a580761a921e1c3c30cd546562b985d4a327121c2a6505b8a2e416a883d1070a9537ee1d283ba8dcb0354372803b1bf53b0e2bc87329d6318bc31681751d620e4c76151918a3205d41c983f6a31f08d413d518d885a174a455c51f1155462e0af8e12a133147c0949098a30f13a4781489b8a3e371a446c3ff2059221e1b48158804f21840318027111a01942d84027a036226c32286532036226c2db88870b363b7401384d5109a0ffc16943218bca0c843064ee787223b9a85dc733052e42ea8bfc3ff1fc533961cb8ce4a2a717742ea5135873a44d2447c395111d449e28c912699d7179c6754877872221da898c519226109262f382489f5b0e3c8a94f0f8a2e3c3a7d3c0791f4d3dee03c8fac9c0f016c7034f1d80ea3dea18fd16101390c3e18f830f0195) (ReplayFast.packedGroup 6 0x3afc2c8811923563e348fe8e091ac6202218fc0d102161e9467d87a501a2042c1a58019005203440d3813500fa069403d8e91063e3afc9058883206e16e443e431f834e1e9403e81a500f6006401480d1026a3a440858e750eea08f443c863b13ee0c7c39d41a581a200a400c81a5026a069e7cd87de834b0694068810b1d7e020403e8207034e04a43d08511093e3afc7c681e110d620446b18ee9109d069606881e102163afc36f8207034e081409481a50e8a1e8432e85231f1a3e447d0898d0a96202c3bc47a190ea21ec42547459cea34947d092008dbf034408580bb016200a400c81351f1e3e6c3d286df1f62179410b851b09fe1cee70488068dbf1d1c41881e11fee1dd2068c0d10fbe3afc0f08f9b1a16216444588631f1a1d1405d80b1042e020403e873b0f361e843cb84a10a9612dc29183f30a261eb431686de8e773e6c39d90890fad1d163d4884f10661d243a2877890c7342c7cd81e11d7e19742918f8d0a963b74431488b817602c47d88217073e215242ccebf10b2342c435c8971ac621aa42ccebf1f36342c7c681e11dba204236fc1e10dbe441c31d807b00fe0f2400a85e7234a36d242ac07b00fa3d1a408c86320f620ba3d8c8970b76222a3c8c6310c5a16a23a7c2351b111d160438e028863127421540d18fbe01ec03e81a91d7e3e6c068843113ee1d1439b879b0f6e340c666874f0ea313643d0474f9f361e6c68587a90f4212843a78793207a12dc22887968e9f3ec43ad82870dbe1e423a5c14102a91d1675f807b00fa06a47cd872d0e9e4832218c07b00fa06a47cd8ebf08623e6c06887450e961d3e08a87d68e973afc3d685b70f621d3c3a587928e9f354c583474b9f361e6c6858ff10f52148c26e8e308e8b3afc3a28f9b0f3636ac3d047459f363afc3eb8dab1542219208ccebf10ca16dc43440d19f3601ec03e81a91d7e034442881190b761eb43a581151a16222c7948864823301ec03e81a90f7604643a940d19f3601ec03e81a901a21eec3a9885b0233045468588971e5221aa068c9f71f3601ec03e81a91d7e16e4068874f115a21543d88d03199a171408a8d0881a327dc2b880d10232204439f91c30e8a0e8c3c18f5d104d046608c87c90e8b0da405d80290282054a36fc3ab0e7d046675f807b00fa06a42b880d10e5a340c66685c5017a02c41db91c3065a1b7c3ad87970606021c6698c75198a046464e46df9d7e3e6c36f87418ede34c43b846df9d7e16e47cd897b208a3d7424281eb07461cfc36f909d10121994727473f810201fc03e8387071619a431a85108e5b3e6c218c7450e8103462b889f71f3601ec03e81a9010201c403f88590ea21cdc39687410662470c39a873f050e0dcc76981c1068e045c08881670d6a1adc044868b0d7601b463f8c8318e610c40688453015e07bc177897a90b315c468192110662340c4fb8f9b2386484c1438cf910b1484e7cd8cf90edd48464fb87b723860a1c3ad4d7b87fe2302428cebf10b616ec4284d2b9a4e1edc7cb87969a4f3afc03f89f71af61eb42db87b0903f3e6c3a08ebf0e8b34c43a247ff964a1ffc40f89f7033a209c1438764903f2c943ff807f1a0e207c6938d7b050e209a693c88f0ec9341e03d807f0bca349a661c2871985207e75f881f0b6e208a66cc07b00fe349a661c08100f601fc03e808719d2330c21b815f1021225675f807f112a27dc6bd888b0b6e2242666c08100f601f466c8d071a560644666520f89ca3bba906c5e3068e187c1a582350b320fb425d87d69a0f020403d807d19b2341a788c3ff1e221e12901c66507fe02fc058802d093a3f8c20b8420a13b0d1c198834b101e42749015039a0723afa905cebf110616ec43c52099d7e21042dd8836a40f146c2728ef099cb179c6724e7580f601fc73a5201803200ac900480b9d7e202c3c987ad077a16dc1d18cb30f61202e1a38331069608f4405520589462092414cebf103e16ec41452039d7e202c2dd88129103212c44090651061480618e825aa07f40fc2f184190c1547fe31885d8a3fb1e6c3cb908b0f5947ee2f291f9863a18328fbc5231b3134d6040807f00fa34d41b88d2aa3eb01ec03f807d197e0dc46684fd1964a3f428f9c08100fe3ed22e4c56f0bd60a1c2e44d2580f601fc69251f189d210a26a9c397071a00525cec369173a0e641028d5307a147be40382871101477e1d58b26a38302f405d91ad876a32ca877cd5317393c0632685a89d7f406c3fe4e778bc6183271dc63323592e761b48b9c9aa70eac18c80149a5302f405d801507692f5664b858719452e76593895f00292c9e03f807d071a0e1a592c07f00fa0e3c7804b238c9a402a57ac24b226927de03f80811cd9241614b839110ee0cce16b80e301290436199810d068d240e75f855c90e343bc4e84861875621367d88014909328044fb85b913f51e762848da88e87036406b8c2c8d2718741a241f79c721aac0fb467d841a157a226c21b05be0982020c0410899137e71d806c889b042c26a8155089a2fb426f818b03a62f6a2b6c42723be3aba26fc44d171a00ec036868d0d7e11345f68b8d021613540aa863d1aa6074c26f88f917b613740db81f08ab3106462642038c7618e431f89fd022a246a024c26d04ed010602086390092113431d863f1206080c2ac84b509ba22d443688711666)) (q (ReplayFast.packedGroup 6 0x7043d0ccad0a12324a12ecca908ca329423e806505fe17ec16f825d0f42324c0db81bf192a32440a2827e8f43167c0558509195a071c0de8c91192a03fc3d08f7719360b9436687a98dd217d23d0c0b700423f4a3cdc00100163ef2231c07908c601aa3cbce2718e11b2e3658c908f271df464f44658b3a0b8c2fe84650f26102c37b87130be91e4e2fe82e30b3a11943c9871d0be91e4e00380df0f0f1a2c3c1ce3918e1123664e82e301be1db464c848d0eff09c464f448d993a32bc2ce85fd08ca037c64b803d1c72222434786910e221c1c2e08d6309191df63be814519291df60db81d319251de63828ca48eeb00842fc85fb1952327417a87248ee3168c1ea8473081d07ce70c83b9037607ca3b7c39f012206ca3b2c4c311563c523b0d05105011d7e06a81ee88630e44218475b955a23d408a89b282df14640b747539ebe344a3a8c7511a2a1154654475188ae114465346c181b21b04245422d806608b48ad84048e832ffc5dc8bf90e822ea23a5c3d51e791d2682f8b608e8f14d4337473b83461cea3a2cc6f18ae168c6094741899e010239ec05708091cee02681348e6f0144396c63b0c7a1cb239ac05502691cb61ee84048917114424546df8c7618f400e8e508cbb0bb403545c784360baa2a7cbc318a62ec48eb804088bb11742cf85a118b1117660a859d181510c66db81d507050d06100855e823304140bf40d1a2260d62010c02101a2069408c419d8ade3e7a068c021023203444fb819d068222b4448883b086e360443443419d7e0d043f1909b09ba1f5a1a0c0210232067401683ff09d20b4a0d2c5e3048106762b8864d207e16a208cc1190f92006401581a5033a0d0412d83bf0041067608c81a500420064015819d04b61e4c1dfc369064e0a020cec1191d7e1fa42db8b251fa2470441141199d7e00843f481a501a20efc08c84310ede1d6c0ce90fb0e6a1de428e820721b910c608c83bf1d7e034401087e90862349c3db879b211e1e5a218c8a5047a0d1430e858d07da46ac7c64119834a1d7c06880210fd206941df843101020064015825b017602c403d80290232349c3cb87b70e6e021c21b845d0b0e338208cc4e9076e08f41a2834b0c3a042c2c683ed23560462218cebf0fd2069403d801900fa147c0948e4d03520e4c10384310b8e153c6b188048b8f358c3b8454f81a200843f48fa91a5510c63d487791f5220221dfcb251d7e1fa42db83bf101e0edc8e043bf834a1fa401080d11f221fbc3af8f970f9d043e099810e834b47ec010c0211d7e1fd42dd87e8833b3afc08a8aa08233085c3a540218fea06940ce80bd01620efc08c91df065a034475f84370b721fac2b891cb004200b400c807d0862199c86b83a30f923d743af4431810240dc2c8827107da35942ff84588233067400a8ebf023206740d283bf086202f4058832d0a9e0a1c36f454f81a210dc040807f1b2a17ec6aa4431900634c440243bf93ee1fba0d3c38d102d069675f8119105a34c4417419d823227dc75f807b00fe06742f3824f23860b5c81b85990ace0e7c1c883ed034e069442085b91075069e75f88b70b7222b20d2c0d1086e171c22c85f90f76216c4098f750ea504660d2811913ee03440d388190eca209c21b84e907fe3d9c215873d090a26120d3c0bf017602c427483ff0856127410987851ffe221a08cc119034b02fc05885e71e2213a41ff843082330694094810b076e04644fb80d1017a02c4040807b00fe0cb40d387bb108222dc3c38753086e021c6798ce9055a0d2a0d3cebf01a216e40d3875b0efe0d2c1ff8910834f27dc18181a700fe01f41a3834b1c123d74197823507460e2c6bd880e834f020403d87b70f2e1cdc21b808719e50696274920724063bc208cc0bd0162069a087c39d0a3e42da068c0d1021e04bc2748f891fb5043e06881191a0e03445928ebf017602c40d2865d021e0bfc396876f12761d943b087350a9e085c3bc84dd03d640f41df91f508a634d2396c0d10232197408782ff0e763afc3e7872d010e3e4415b8b250fde0a1c3e1473b81a22c9408c865d021e0bfc4188747010e3e448f782b68cbb0e7409388550fbd153e6858774821f043c068854f046a0d8c140454f823206947c88ebf0cba1e0c3b7893b0eca1cd43bc84dd20ca07ac2a7877d090a3c1232ec0d10232069405d80b1042e3e445928ebf0e821d1439d8749090a3c1430986650cba020403e850f0a463e342a547499f1a153a3a2c81f0e8d1d06419889510121d2404391488e7707ac40c87ff20a5197644088788233034405e80b10232069c905431f9fa20cb208cc0bd016204640d3c19d1fa20cb41b18ef2823321449048fd11d7e020403e88291a16046426e81a70a320c7c2918513093e12dc32a83f30c8a219218fce310a92121c3a941a7810201f428785110a46127c2a484b7090e0fcc45341a59fa2034208cc7b11d7d0346040807b0052006403e80d1021606940d381351d220c7c28c81af0a220e4c31881191d7e197439d8e0910061364402473b8ea21e6a32ecebf20721eec8bc85bb07da16443d6411980fa020400c8029026a1464288863100f606bc1c991bb1d22042c75f80bd017619748d681188dbf1d0475f465d803200a409a807b00fa146404085110c623a44085802d07da10142c9823522f613547778f8c8233) (ReplayFast.packedGroup 6 0x32ba0b3c029004602b40a380cb0a5232547ad8cb1105e32742fe8469019a059c650843d193203fc649807509ea0a9a294c103194e32c421e85290fd64734378452981fe324c0db84f50206329c6588029004602b40a380cb019a10f464c805d00ea21a40778031005e02bc35086b70e261f5c2fb8c9b0b86216227ac4f5194a040c653859b204d13d66588029004602b40a380cb087a326443484f4820732c40148023015a051c065843d193221a40818ca509eb03340f4c76d18e1040e658846f0052008c0568147019603340b38ca1087a326402e80ff1926040c080886900622e4420b859b0c9a18dc2bc8caf0eea3dec2fa81b70e3a325435e882f04c21b6464e414783d210f464c80ff1926040c1758ca9196211e423d8477194a32b42898ca70b4613d463880d5192a051c65584cb0cba2c7a0f4c79301fe324c21e8c9908c201d4434805d036b385c345879682cf03fc64981c1074610f464c810110d203bc0118029005e02b465881b5019a0bac0658ca908f211ec23b8ca5195a329c2d184f50a5a132c65581670e3e1bfc4b087950b861a0464d416785d632a423d8cad08ee329c27a80a30d6e1c340b3852903d2051c64a452d9efa1ee429641b599621bf407f8c9300ea21a40e0843d193201743f586a10e2606d465686d51017167c65746d590d225842e186d4836b1fac0188e6f194a10f464c85a300ba03fc649807510d2070470b868b1c2a06d463847eb88e611bc40c46fd8c9a1bf236ac0ff192607041d1843d193201740808869005e1b5237ec59b196203fc64981c1074610f464c805d02060404434802f172218dc2bc86d58d02326c10f83710daa0a342e28ca70fae1bc6018846108911b5603a886901de1b5470286b70d3605a4239846f09e632946dc8ca68d030aa480882a28b4f31c4340859d195d10f60818101005e2e44136843d194a16962d285a70c6d10f6017826d1962166c07f8c9310d2101c43a8c71087a21ec0e18cad08fe11ec6538ca90fd6123221ec47301de00bc1758ca908ee11ec6538cad195e0f6427a840b0dfa1bc464d86b30d3a215c21e836f101521ee6388cb108e6166c03a868090eb31c40148023015a032c066802f04da32c4239859b01fe324c03a88690d0200a401180ad0196070c0db8cad192a3d6c7b9848c8fd73294136826f0b36325c3f58c7090d321a465882e3109d21ae8088dc3071521a664c886385da32c242dc66f0c56174a0dec1c7037a3244420c8051929204e0de88128dd3167c17682610d9a1ba4420482385da13442d18822909711a4239846f1952329465380810e49197620385b0800f1b3470086f90d0e102c003806c85df37d417242eb81b231c20dace39000e102a056cc71195e0bbc64c80ad01aa32540e681cb039e32446498ca110960bac6d880050d1a01b2056c2ef193202b40da8cb108eb0bb432e422f845e0aa2056ccb1014602b41778c99036a11d465681db0d952166154844f06de39fa177c84f05de215606b8c7085df31c465788550d1e1b8442c8ca105de32440e68c9507720c2c658485983b23244177c2ef19610c2e171830a90ab396c427484b839a072c42a8c909067119c71147b98e1a1bd2206c4d108190bbe17781cf10963252177c2ef00ea324c0e587b919290bbe6388ca105de1ee464a81cb03a2324c656847510b200f464b826f1066035c64e485983a232b423a82ef00b606d46f480d7109f214464e47b98f7232ba425c1dd195a11d40ea8c9300ea06d463880d5109e212a42acddb19251ee66588c7101aa32844288c9d0bf61ee436e877f0d16389464b485184e6327a185c5fb061520ce03a81b51066388a425d14b10963292427c0c7016a030417482ef05c6326c6508c9d1fca07641398152909701d478e8e23099a00fc655841b19451e1e032802101963d2417d82f51936326464e8077043e20a406b87872029210617684610be920ee0ec8140906700f44074831899e04e465581b902a23252417c0e71ca520b664b8bd5201d20a62cf8cb090130bdc64d807705e63274658805b05b6037c23485fd1f5500260e2805b0012385c09e86bd10110026004800b20491f2617d87c91931209e16d82f31932087c411c2610d5a03d240fc5fd1b7507d629f81f49033329c8138ca4902f0b741568e2b1c6a0a22409c4671b4120460668796901f327c1388c969017170c15440118022004c81246f78dea1bdc6d88df5027620260078260900f01dc1738e16900b051464f48039bf2098a3ffcf5b0feb11a465847ef8b4232ba3f4c03d0fd11fae01e8ea08fd3036471c47e388ca32ba3efc2ad06111bf61ec87950dfa385479e47d780ee40ea3e7cc9b1e72324a3e4c7b118e11f0e2d184731c2a1af420580130e091ec606f87ad85da1db23d0c021195d1e1e2cf82e50d9a1ba42f985c30b8a329c3d08db88db317ec16f8219000a087c64d82f905460aac18487870db917ce2fd859f05be17c2153c2df00ba37bc35090310db2086410f8713192e0aac64d85f3054e3cdc6d785c306fa23b232ec59f0f3619723d0c1b50156097424287ad1eb632540db81bd0f411eb623e80650bf6167c16f8f4919360b9436686e90be6170c842425d8bf6167c05581b505be32a42328ca500ca11f41f18d9f0f5a328412e8f4919360b9436686e90be6170c22447ad8392))) (q (q (ReplayFast.packedGroup 6 0xc036406b815a03341758ca90042215464e8cb10e4a032c65284771e7a0f64653405f8bc20b6202dccb100b6329c0328c9918e210646518caf004211e424280ad08de017c06580cd1eb6097464a81bb037206dc6508c911e76324a02fccaf1932167c2378c71007e02b405b8787194201ac64d82f1193a09fc42a825d038a1df4648405b9932218c6388419194600fc6578cb10b3e016c02f8c9d05e2326c035c2e51c0239e202fccaf1932167c63882ff10aa3aac2fd827b0d0e1a3c11a8e010dc20b9415c830880b71064651803f195e008423c8065015a032c39280cd193a421471c85c30d0e1c642f9400d9bfa3262004c0ab194a10f46588009001a32b40558ca500b63264132886903d1002602f805b193202ac652806b192221a409e813b1962168c0048ca105ea0be464e8c9b0f920b9465486cd0df23df43b88ca71b36328a09dc05f00b632640558ca500d63244077809f10aa3274178813b1962326c35785a305dd04f6658813d02d2324c0068cad0a12329c279805f00b632640558ca500d6324443485a300121bcc65085c505f2326a09ec05f001a32b40358c9101de027c42a8c9d05e204ec6588c9b0d521a74207405f80b632640068cad015632940358c91015a133c655805f05d621541328ca9193a03242aa82f10a7a32c464d85a305ca40d4207405f815632940358c91099e32ac02d8c99001a32b40b48c9301de008c014805f0372071464a8ca10aae31c41858cb1194e168c1ec813d1b6632a439186f51b6220c464f413d8aae02dc0648da9075a05cc63e405f8a5232c40558ca500b632642d1800d195a05a4649803100ee01e41bc8c9b194e11fc284844f0ba216ca02dc00d195a017c17b8c9b196201dc43482f3193a21540358c9100b60bec65081c50d461ac4207871b0d760324056813d192a0ee40e281f50a79103e0b48c930156329427985090f2a329a09ec05f05ee326c03b886905e6327442a806b1922016c17d8ca1038a1a8c3588cb1019200346568169192602ac652813d099e32ac2ab830b1b52329c2798794827b017c1798c9d10aa01ac64882fb1942071417b8c9b00ee04f202fccb100be31c40558ca510a21232185c47f0f3906d623f8509088d017e0068cad04ca05a464980ab194a01ac648805b10d2008c01480ad195236cc23d8c95037231c402f84cf1956155429e8509194e01e40da428d8d0e1e5a02fc0ab194a21a402f4265804600a405680cd05d6032c23d8ca8827b21a4077813c81ff166c136400d801a32640358c91038e02ac65284d110d2214464e8c9f10aa09c46388c97007a38e434880ff1c461be42cd9032801b099464e80ab194a32c42d1828d08da0032146c0ab194a01ac64880ef05e2326c1468e6684cb2154006c06b1922071c0558ca509a221a43f78eb5001a103a0b4ccb102d2327442a847482d3169c06480ab194a0c2c64c85a300d632440df80ef015a0bc417a8c9b1942087c41383711046133c1328475195a32ac36282eb0d6632a482481688b4f02ac652830b1932168c236847581563294239806b192206fc4348075061632642d186c288db02ac652806b192203bc0118029015a033417580cb195211ec23b8cad08da329a185c02f061611d442a8c9d0a5b0bcc136447588ea01ac64881bf00ea14a60558ca510d2169c65844f58aaa14f223ac0ab194a10f62398cb08617057403580ab22ea02142d4863102110a9e2fd85f482cf00fc3609001194d03fe4348d0d193601dc71140ab81561204656806b192211840e3847919520bac077886908fa329c03c8e06815702ac6d8868d18e203fc64c8167193a21547134167815a059c1798263909632c207fcc71015636c434686af1bea21a413180ff193a028c0b340ff90d203fc71c42639d5203fe002825e815701ac64880ad054e328418580ab0372325463880ff1932098c7ad8147828e32c2131c167193a21a401884170b36098c65886cd0bfa1ea207fc2fb01fd0c2e0358c9101de04e2153c06b192203bc74c416780d63244077816705e60bd41788cb11932328464d8caf0b3e0b946fa86af1d310a3635682e482cf01ac648886901de008c01480ad019603340738c71192a06e409c8e071b6200043468e3881ff00a401180ad019601ac64880311722071c0dc81bf195a32546498e47020a03fa081c851193103fe2d2841680d732c4081806b193a0bc41798c9b193203fc36281670b360b920b3c0ff0d8a040c0358c9d05e632641788c9b043e1de408180c90062105a07fc0ff1926040c0358c9d05ea32841788c9b06e20bcc64c821f02ce032443480ef00623814359828d02d2170c2e284f3089e329a035c2a7194a01ac64c8103019200c41358416854f01ac64c8c7100b203fc649810305f6328442a816700ea21a423986a10dc20a9c1dc8840854f21541858cae84bb11d4657406b90aa21a400d802f00d611a423987eb195232942cd8419194631c465785fb1d5620b434786e10e220c242de82ab0b0a327c1b1825a80d72154638816700ba03fc649807510d2385c08180c9006201ac3e18ca480d7105c2cd806a82cf040c06480b701fe324c434809f0156070465082fb196231c464c81670eda32920b3c0ad028f1e1c6574103804600a4056843d1932051c0658cb10206329c2948c9501d220bc64e816704ba) (ReplayFast.packedGroup 6 0x1aa172c38d23910b6e2fe8fbb0ced0ae6349858a854f0c941e841858c9a1d1a0bfc17f030a075c285428d85f639ea144c64d0ce509966cf842304c711dc2234261a32e1aac88b425f835e01340d6425d816202ec10b40d186c6146c09784c30c6a12a425580d0844f03e40c041cb81f2072c0c0416f8a6605ba10fc3632269086e0ee8cb28433178414b839105ad07d6243860083d346f433541c997ae425c41c8fdd21e507161cd914106b5070e1ca8ecc837b15c42a0418f873e06b20b9c05302ad05a66b48d5b06e234ca0b3c98712fa121c4b24147810211fc7b84003800633d467182ad19e104f633383ca8277075c7ac413987323b8a081c43709f503b64ff85b914090336198823d22360a1c784818f0691030e1ff84c50c6240b2056c39d1d81028e2f085d28143136484340798a3e130c20f8d7880b7178414b85d8806f072c8278fad01f2030a006c3930c7a3a4a005c46703921c6a004c399079d000e0018d5705623512001c2b3055e350a000c0091932214400180008013218c0004003993a0b8c6584001800600043ff80010012000c0768c95087a329402d880f18e2002464e8003019a02dc0568e250d0e1a3c36386e10016326c75280a11941002e34786e10d0e1c640048c9d00060334686859b196232bc2fd83090556370c2e185f08013000400180b7015a098a000c13b192200dc09e8003006e051c34386c7027632440df8c930002002c64c8079001a327406680b718e2002405680a31936028440740a39eee082479c40a1843a205a01bc0010016326403c800d193a000c0668c7100b237a401b803f007a028c6514079800602dc00480ad172201dc03c80751936329c649822907023ddc79b8ccb030e1784281876f07860ed2005c00b192e086c0a386871c02097a005c0010276324400180cd18e2016400583b7028e1a1c34680a10d7e32540dc875f0e3601d40cb40a1878e327a005c103193a000409d8c91000631c4050800b037232547ad81470d0e380409c8ca50f6232c209cc003027632440dc8c951eb6071c65681bf192602e405980b118e200240b48ca30272059a0b4c05707b600d410c82610b3639820a3c8110005002e00580028207000464f83c5001a028603b80750f9d003609d8c910006039c64a81b90017033463880591c5d000609d8c91000603346388ca1038a00344278003019a31c409d8c9119420714006813b192232840e28c7100b2000c06680010e361a1c0058ca3014200dc01e80a3992e088400180b7016602c4638800904da166c01a914d07b6329c7078ca4814304ec6488ca1038a31c402c8003019a00046f4400b98e200fc05140018002002c0508c9701461a1c700825f0efe3262051c003019a1e0a050c2ff046a09ec03b8c9b1a1a166c6388003019a3894343871919620a9c657409f89b61374553400382063294001809f090206f4656409f820632946388003027632440e28ca1013e02b40a34003813e000c0518c9905be31c442a80590142385c65881690b361e6a0b4c0a31932202c1bc40a198e20284001413d8372325204fc103194a019400180a319320b7c6388855015a118409d809f19423d2464d87f5195232c420c8ca3007e38e43438caf1c02167c172413b801202b40a04103996231c400180a319320b7c42a876c8147028c6588003020632a42fe846905ee326c03b82fb19420b6c05e806310aa31c400480ad027a325c11087e3194a05a4656813b0b36050464881c5101105a6638805900120724419871b006e1c0c0b9413d80ee016401e82ad043a38e4343868f0d8e1b8479f828901560c1c1d385ed0e35040e05182f7193632c4001885518e232bc2fd877f192e1b4405585c30b8a1b74653868b1c423aac65140a380c602b40518ca91c1a329c09e8103194904f60518ca900c602b423c813c8207028c6548063015a040c656847b027b1e840654103995e000c6388cb10b3a0b8c0de8e0e8147018c00182ff015a32bc01080cb014605a40818ca4814731c4657800310aa002405681c3194a120423e8cb1195a329c1348141014604f20e1c0030207119465840ab85ba1f7a051c1c71921000e0018c9c802309bc16b4003995e040c4148c71002201840318065000632646528c9f04ea325c01e8e390d0e028c6584011820632c401080ad00221a640658c9b01560b94700828c80230bb40108c71015a032423080110cf63294392848108fa32a46568ca70bf2118c37481c30392087c6498ca119360e047b7821b192d00466388011000505ce01a83db07c6328c2458ca682d332742ff885508fa32c4653826d044208a464b8f55193504f602c807905c6118440f8e231ebe00dc1ed8226827721442408c9d082e0f6c651803f07c6329c36081398bfe32ba051ce010dde1c140098f3c81432154719409f99220714365406b8ae6165a008c0d51081000e0108855193a0bac65480ad01561c9465280d5192a324400184cf1956054464f40039922008442a8c9d05d632a405680ab0e4a3294051809f0142000c6568e4900c632642d080110dee102a001cc910042215464e82eb195202b40558725194a028c001806b081a018c2d08c9880071bd437c8db10d22000c73340ab98e2035464a88051922215464e82f3193232c42cf82f119360b9470086870d9236c404f81390007)) (q (ReplayFast.packedGroup 6 0x1cca414c0172241209e2918e4a904719d4337862d0c56143479c9152904304546f0481f802e19340c28d4e90330fcc4299056902f078440648118c5e18cc19b878f8ce236bc8a942a985520be433846218ad60dcc3c78620901f214c329480b89ee20262918ff0900b005c3a38ebb1f651ffe17c82310fca42b2071c0e3035d009e742802722a51fe600b85dd0c161c4c7c8885b0ba639cc31586708feb0c7438947f1810606a23f7cb23239a1fae6cf83068fcb18b41f4866e8fbf0fcc75647d981363f5c027806a8ec718d4893446d802e1dc483c803486d70e4c77d41ab802e06aa060c11f00cb005c88c4063842e365a030c13b0ba5009e2bf91a6804b14c42af40238bc219aa00bc027002e0dac14280178ff2009c3ef8023002e11b4896401780461f640138063002e009418c836904b609f2011c7df0182009c0308023002e0da44438763040a019409a40c1804e018c1b080c084af095c2f391428fc70d841ca8fc68fbf13547c247d9804e018c7ce47d7a216044a3e9c3611f5a053483b47cf9e1a02723e4c3350e3d1f16290866a8f8718ec2ef866a8f3b18d4831478b826635e239cc5171dfd1b462798446899f094c8364195835a1cbc0d440b38bca1832032c06509d23f0a013c02709de02cc03284cf0e721f643ce87f90da21fc421381950b761f941b183ff0f1634bc3e9479d86da02ca267c7d90166133c01384ef00c2081c0aa81290fa612846f540278fb2009c059836d1ac61fe2267c36d0ff10306129827c81671e743e184cf004e02cc6b1884681670304059806109d21d8c0ac8129042d133e3ec806109de056410380650f8a1f242678d6c8f9301940308d1b1a42132c69147c580ca1c9c21444cf8f8a07841de806300ca133c2668c871a9235bc3938d6b01b241023cec2850ff21e7401384ef0ec6042c6d587d88f870a143fc479d8f3a3bd2368c4950da11ee62f586008f6f0ffc35047b38a36483a3d8c29f07111ea602a88988f4f129c6c747a189d211b23cec6450fb11e6e33285d28f2f460433842a786d20a9a236c12f06c21d8c7e8846c8ec701840ab446d8ec618d41b083950f2e11b20bfc2f902fd11b623691b107f246a23cbc3370ec51e561988992820f041c72647938a3e1322061c4e901851e1e6f1897109b225a23c1c1dd1fe11dfe03e8cfc8213189c31481088a0b021c00043e98a0a11fc1f4477d89ca146c264477b87e6117a042c41301091de609084c48eeb18dc3b8c4af0ee11dce103851d031d1dc625680348edf15940e8855c8edb419c39a85968ebf031c223460f8936183a392cd8d16ba2cec26b8b1a8e4717842c08295852a17521bfc39b1f9903d626680f4823307541bf81188e3f0eac38ec38d07051c6603986a28e271774306470d9aee35c46a547038cca1762234c469103d1bfe4c189870b6a260237ec1a9036614648a746f78cca448a12cc3ab001109262f3825904923f72056c635095212ac88980ac881f13a420746f389ca10aa378c39f11d11ba633391f88dcf382447545438946057c7b484b90a86379a36cc42d01a5096612c85908dab00c400f813484b320e412c85988da3019421446cd8486093401a46cb81aa4102364c9ed119a07ac4d646c596ba32dc492422f9a1a258a0bfc62f0c5218d41174101820220ea096c17f0a210486090812d00691b0e8678dca860f15e4183440f8a2e103a130c03f04c11b061c8877a8d7b06e43af452f8a2a14ba35dc4691c8119f6017867c8cbb19746594603818a180a236c4e908d91ace1b18af48d6343148f546af817635d2356c0391aa11aae27791dc81e7062c07946a980c63a22351c5171041072e0cd81ca8d43177c743469d8bba034a349c0e51d5d1a2e1c991628cfb006c89941c183821b9a33dc51d1a8d197681190e88c070eb468745f781ae3a820bdc53b02f517d62f390aa8a131d8413f40e181c23aba09dc509027517ce0298ddc8be307547a441238262048c82c45ef89b236fa2f6cff1051a32ca2e8c4a3205e3cb427b40eda03603b450345a789d23bc22a0c3010bde180a294c5e5239d140e26d87a681db03b44f88d6313b508261cc832504120f42195c32b091b178c8f1448b893211d62158e61085111be253909888db04b420084c481db03b4503836d08da03b46ef8a0688db03b43248a0688cb3ffc73884c288c714741cc8f2b02710f1e1fc84c0878b139c45543b987620e1a076c3c7126603b44d783b9140a276c3228d31139a194c2dd8213078a3c444fc43c793b619141dc83c70ca503b61dc8a051eba0e8c65983b913b61914076865288c314746e6444f821642ca1e3ca0501da16ec1e3443d8a3a19f2207cf0f1c422082206c63b20510f1e3f689f887730ee424a82410cca178c3b9855d13f226fc4e689db09aa421a1e2c66509de15942af84970a46199c3d987b70a6214dc4f389db1b22129427c815d1d1623440af89a3076220d21e1c63d1e310ee624a860b0772199486e43b98426155c0f083b907460ef44d743b98bc627e46598ff516a90dc62f38397063241f21adc2ef1a1a0e0a0c9c1150325060e06585390306199442d41838a1e142c0c1862d0c623ebc33b8f390bb50d2629c866e8617021c15d430781a6176c2f080a885e70cc41a442ef85f609b2176c5691f890bae2438606854f083c153406b8bbe) (ReplayFast.packedGroup 6 0x214c3bf45f3821e008404e86c90c9a197465985ed0cbe199c1d18783076a328c2d885ab12a245dc2098631140e09ec33e8d7d0be61bf40f086e9077a027a364c767021f1b24010810f0cba199c1b18ff119660774876864d11ca0cd44778d831f5a215c6de8349044d23967f88cb303ba17b446ec3b505ea09fa10bc363025e13a40ad8157039a085a45ec335071e360c76a8382914b04bc8c3410f8d92223c1af810f039e0c9c010827f04d6351a364cd270d9223143648d4b00422624659877f0746375c4c947919326358c4c746c98f221b2446b88e111ca22f411e88a509aa3d941a583ed02163c3c3be88dd11be3efc46d47918d9200846a5865d19661dfc33283a30f22349486689391a9e0ef23c8ccb31fe207743c884a71aa3105429e4d4f83c207ac3d989429a9732cc1d78d4a954325bc53249d589d23c3a364c6c911b21b240108cb31fe20e8c0ee8d4b0efe286c6eb8a3e8d932a8436488c4934f0da414046c9954200846598ff1074607746a5877f13aa1b241f989a71bae26e2364c6c9077a26b24eac5ef21ee13744ea4aa19542235c47088e5210222f23bfccb31fe2077424a877f2365352e0108327075a351e24c86109543045484484d91542293a6a2c6551a8719145284d358caa43dc87848a38672228a699ca5f04d934be33390369a5714c408c8672843f094c10f4d299ac6295247ec0e511f9349e01089329a4b288c4708dd714c9214e010864d0e8e32cc7f883af075a0c5c42986109a43362411a8d209a4704548648d009a4334544604d1b896e12f42508115131d34561f690f69a27083404e4ab5829a053c1e64953818a3eda374c3bd12a517d637485f4950739bc33749538caa3b7430c8ab515060dcc4a94d0f912e06ca684c74716a9341e065848d86521232681c3ff0a36139463ec0210b3231f42604cfd89ca1e142cc8c7d895212ac63e457587fe13a416985750952370267ac51d1b8d33ce33381c899e32704076843713d131f612a824700692b660a6855c8b3316542cc863118f92abe05b80c909392aa67bf8dcf09392a2e09091849513137456c457787fe13a42bb4779918e26d458689288cf32a2426d8a8a813f027c55784d9155101ce33c80728aef45cc01085910c6215dc3bc4ce98aee04825afc0b9018e085a481c49509de10a42158e610902240a573cae716bd241e698890695f3136c26e8af8993313a47818c991e1d22461fc889099c7006c04b4ce187323c82669c25f012e46ea09ec13d0c19333609680f90a21331602881b2996f17743054cb182be364a091c4e90802109a03cc631024601e2269c4010855101e20384d28933124424c80ca995f142c3308636995b199c3064cab909e182a653c57d194d32a628f86310246130a653c6310af604842614ca58cca1832651c4150b61328626a8d88993f07740654c9d93e6358c4ee4b5589de2f544238b54993714542b2855f0a66211a64cc3f90241222e28e888b0abe14dc4234c978a3a13bc4458bd5108d325609484e923c1324e39286549923136c5984c839ac62cb263fc391217531f633284c098eb0fb42438f3488c70da42314c7386d23f22087c39523a502b608780ac98e30c6462cc20d0011118e1068fa308c610f223ed00b08fa034a3ffc5dd0ffe19c2503cff1140e32ca5ebc53d0cdd01862ee86710cea18bc31580610709226e31e889a8f9f10dc252815f09f914a6294863d0a3e1f3a5eac53706811f4e1c987d281a3139c06847cf87261f3a3ffc7ff004d2e463268ee096c33fec3294b55a3b2032a58fc52315eb0e8c1444aa783d640f42ff83c0940f07747db83b4940b0c3418d80ca93ff02dc6d249f99b4614224f8c3c90ce1279e69488ac93b7061c8dd49cd8a6a14dc4dfc3ad110126be85b80cb10aa38f444549a38a4a15323e9c1290a3e081c27381b30aca44fc3c947c98a4a044a33dc269202507e60ad815703f205020e5c1d521b1060e28f867b078a04a427382070f2615942af8051058606520b9c7d307562c9c19a87c920d60d8457681d305ca41dc7d682bd02e6088c17881ff041e047c0e58035054611140c14969864a25a24c2c43d130a222a4c6c3690271261629b884a91171474414477f9fe214dc445437b86f6009a0ccc4370331005e00b877e8f2f005c3cb4775802e1dd23b8c0170ee11de600b87788be7005c2f940ad802e02b2366c0170d99048600b81208493005c1244183802e060a091c017024517c600b85f088c7005c2314951802e2542068c01701a1071600b81c4828f005c0a34983802e38324b8c017233d25a600b8e4492c3005c6a74933802e369a488c0171ba1234600b902a916f005c875430f802e0c3a456c0172301229e00b8e0a9147005c6ce4899802e46c20e4c01703911a2e00b868a912f005c7e94895802e451a448c0172271222e00b8dd49113005c8a04883802e447a440c017114521f600b911290f7005c85e4875802e435a434c0171fb9218e00b8fe48d33005c34c485b802e3dca42cc0171e91215e00b8f608f7b005c3de4323802e0c8a42ac0171db5214e00b8eba90a3005c6d9484f802e39ca425c0171c910c5e00b83168197005c0654847802e364201ac0170069210600b8d8a906b0a5c41a48398bca197241ac0270cdd20ce2ee865c906318ac337482f866a0d8c278482d8356))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e47c183ed0f3e23fc69889088f3f429452341bd84aa06f2364cd4b0b76353c2dd86c921122382364c07910ad11663268b92878f004436484590f3e1b241e385bb002227b48f889d7210a136c4dd81130a46149435189e28f3f1b240088459113a1e7c1e3489d8f0a1b241ff85710b2a08d48bf8665194231f23c2c3c70b7629941e385bb12dd1b261e385b90d92265c3648c8321c61b241e38011113a23ca364c3c70b721e143648a4311c61bf458f489d8fda136c26e84d50f0e23e45698c7508551b2636488099012227451f480989ba2552364c80907da1b24469c8d91b7e236a364c7850fda0f1c2dc86c9165a28fa364c3c70b7235743644809942a1e12364ca2d090e282a22cc3ff0d910f1e03c8a6b00f234a2008c011121e340c22c890e819b247c2db8918802303344878011078e135440485b90f3e0ffc78788e314ce28d44a38a7716ae2972404c3c709aa243c008848500f220241ff8f0f1296239c51b8a7d19222982404c079078e03343d343c7819a243c1e385750f3f16ec207c5b914dd0f1e0668079213629e2066c90f00f203341e38d570b76265426a879e878f243c010840f07fe45fc460866504aa091c1e3440f80f2004448780cd081e16ec4dd880913d9103e24289c1126a234c51e80870a46103c678845a8f3f0ffc8bf866518f9033648780cd149a16ec26a8aa107fe45fc4608665046a1e7c2644b57886e2a8a526c0cd00f2228a066c90f149a03342dd8a3314ca20264048112819b01e4473864d121e0334526c3ff142b1d3c46040cd890a004403c8d3514e6252c53e80cd1dc2285251ec54913e5243e51e88c5147a293448785b918e62d5c4e584d913b12d5e010801110ea35545ab82351a3613644da892919ca26a268dc9b7135624ac672c303061531ce8718a3d98e628f4651c8d909b2236a51ecc73121e16e451e8a4309b2294251eca4d002212143268d5517262d5c11a8ced14792d5e2b8864d16ad28f61b3893d145a28f4648c087203d31ce6398edd11b531ce48785bb0b7244445a6cb1f1dba28ea526ca4d16a22d32479c8f313912d468738992969b293448785b9132e293432684851326442c2a44a4d949a2d445a64b57918210642d44b5192aa28fa5a6ca4d121e004446c85b9090a282e5168a45148628fc49e864d207a044c50d85231dc219cc50583a3228929365a684d914992d3648790890f0a16e469088e2921f01e448748f389ba23ca596c115163e36ac526c4dd14992c7e68d81151a460fb46d5823511822942573c9cf1a622772487c99b148e239c08a8dab14a91bae10991088023004434986ea90eb123c24b88ad19651a4e1cb831918e50046375801119d61a4c672401190ea1e14375890f0b7216ec57384db00222d32573c0111659243e43a87850dd601e400887a6914729ac26d8a5490eb2d5c2dd8aa0802319341cb802109d20a9c3cb8ee108f200423c2c7850b76328a429c47b0cdd1e1603c885316ad1bae375887508b2179c7884459895e243c24280790c9e2ba445183ed0f0a16e42dd8ae708b11e1603c85b194e616dc53c44af8a360084326866f0a6e211c65982fb095e16c431884190f092a9e29188b0921f14c420748758dd624e4242890f154e16e443a4aa780f234d43d3c7a70b6e2d42487cc910b762a9c4878a65090a136c58f8ab0992301e42428c911a69355e4f984db13b93246535848509b62adc4848b1f83d6375c58f854c96a332445a84d3580f228a4535903d11cd1bae0108d550fda33ac8e1824f07da1a4c31586eb061a34d4423867103ba19ba69ac2ff0c5601e47bf847b0cee0e8c69a83bb013d350e0ef8d429aab352c2dd8d53a222353e8608a409a9701e47fd8d438caa01e442b8d2789b22952683cb0f09b22cc2651ca65148226546ae88e0954f16ec5328a23154e2382641c07910a62d5c2dd911096af01e4886493987fe33aa451c4e505a612a43c248758b76320c5a647a7966a136c5ab46eb9ec60b3a33dc7a71b6d03de0ad80f702b109a6010862d0dd62102091ce0914290486149867a802300842b685b1024609a466588410242199433480112349215e52385bb1481214e6c685bb15f11dfe427866e8d9313a421544af8b6233042d5841922490f1e420812189d2130c27483c7024112363218a6e851f34341684257885210ac209840480f347ec03c41778736095a0b5c3910062006c45b8875051e05dc065407982d601e4481885300f21dfc03c81df0caa136c49c417983ae19d20b5c0791206215c2f183ef004205e40e48a5f00361234065809702d505e642b85e307de00840bc81c9212e297c1518d07067a0ecc0bb838a82f3215c2f183ef0d9200840e48a5f0062228c22483a11f42148468384af0a7605e42894a07940e195242bc85700f2328c57c85b70df9349621f84110905281e30b864321e2281c51a4ca380f2077c32a4af9a08e401a503cfc114dd077e3218d42827f05e409f81de927329442db8a4e91cb4214710842690af01e448148538bc615da3bfca670b6e299237ecaf914cd1ba60be90ae8d9301e42f9c369027b0c9c140827f20a20bec09e411982320754087cf1506ad01e6010810f0be6147c3268079013a23bc24a84e5105101e66a58ff11966077432680210bda0ed42d582f500f2184233ec5e30c76371a2f9c0210be6) (ReplayFast.packedGroup 6 0xd7c3c2813c91f70d7c14048f391e62d7247cc57f0bb523ce5848ae516a61f7c5ac48d995e623645b288e787e62c6a46ccb1b205e2d2a469c5b912fd108681383dd0882127421047538ea21d4c6884101840a049c08048c7918e167c2d08d72918f35242ce8d4c86c317542eb8081035504061b0839502020f3221fc43f0a2522de4cc8156913b03dc1e647cb8c7e2c9419a8774857b0af43e5410186ae04040a94819807600e4000464b8c9641523f1c3ff19f905fe3f1817f06cd1f8e0bf8a5302fe358c53446179db23d722bbc63b0bce0e7c89b417f82fe004432986170c8219145c98a2f149647dc3374435846a3f9a16dc1df0ca505fe0bf8809086907d61f6845e82ff05fc00890cb05b604bc32981f521610b6e008817f21960b6c32b85770fc6042c0fac0c303e91f8e7858993131623145a7892685b700440bf90cb086a0b6c2bbca2109b628720bfc0110ca615dc0bf81de8aef15dc00887e28aef20642bb801105b722740fac6530c8a19047f48ffb145e236c24381f503d6375c30383a305b52276329864503be1f7441c4577802215dc447c8090cad15de00886530cae437c26a85768fc7194c32287e321bd20660088a211432288c40c8a1b1fda0fb44ea8a1f086e360450e40258a2a00921f5c51902ea0faa444c5670b2d221e03f807b05ad043e74e810e90530d8c77c46c98ae21b220bbd10515a902f61298363080e0a040bb80b1017a0cb2245c0b90915205e1c981828f27191409145778aee3c2c1f6810b0f25024604880ca8f17126430940ad815a1e2a3f1ca4f0fab471c49f4045819e0112060c335018105ae014816a8fa30eac4f3422d844208b230cc62f0c3111a67cd8c9882e72c140b9436b8a320daa152c2e308d1011602282a48f3f00f474d422d803a08b20f9c0db03e51d968b587648f07178448242c9a19e22da13cc8fb09ba42820bfc2c906c613c4317837f105e0e6c13c83190ce20f440bf8e5d1f9d09e6164836309e218bc417824b04f219c43c183b484f309ac18682788c3318d4695895c80ab0154202431f90aa06b2164c61906c646bc129910305020b2405880bd063d1e167e88327111e0d8c1ca877921051bde32686f68ef33fc41d688510c211bf61ce913a8c43094402a835c8c33193431f8619164a0e3c19a862106c6030458e8d830066007c2bd8dbd0c6e1dd46c746f787ca3c02310c3b322b20a221fcc36311120fe230cc0110ca6185c30c8645127e294c5278621141915de32986150c8a162452744358022195a091c0110ca50476106851d22de03e48dd41078cca18dc07d810680f304a428f818e802301e42dc8011023a290c090cd3114a1047609086f70022048c28e811c8243004403c85b902421bf46a2412180221bdc09088090ef1048621a86f680231bdc8658577024200423bcc6551dba437c6908a3a8def01e42dd8d530f0a01e42dd85b914de0084068801100421394654851b095e19348be88288de70d8c0ad46c98c9a1dd22d2c3a322010656102839922e20a9c04b412189d204bc3328ef0823b1fb42b8802109de081c0ca811d03921bdc2af84971d16075c8c4884680f301e409083c687f322640178064824301e40908a4704d334c452a412180f2169400886c90b62266c01081290efa46141f6840107f2048413446c98b4a004403c8a550d9234c452346c98252481a0cac51d040e13bc0aa815b03a63e4c33381c90aca006c0ca45a589de169409382070a3a0e740d681d31fb5169621a802101a2048c6a144899a622f9c68344358042101e12982c906c60d641aa811f19e50f1e6948a6a868734c40de42c98c660cdc19c886915fd08de1648f3083872b1c2db8aca837b2cc42db8b34826f00c422441238022048c09b40f782b203dc41d4137802206f40e184ef00f204dc42b4233998e3d7209bc5bb06c6353c09b8a4e838706f427781c3002103061b1838f01823eb20ecc36304261f8c6cb81d9110d070e1b180790386215c03c8d26838701e452a8857026f36ac6df810b07da055c2138137080d06f60088c83024715c40108363037a2bfc8d783fb1111026e128812b0385004604d807900220f1c4248d03024616e44e58d3113b1048e1e3809b00f200444248d0315cd004600883c70466026c0768d03024608dc46388c909b236fc1f68f82846f06f43f684ef1f060fb411b83430bde24ac4db8b0d086e11644e9434392521de44da89a9086e411440b89c68467026c07683c7024616ec4dd89d70c9a2e4c337882713c5048e04d8079078e270403c80ed13ba19345c9866f104e27a2066c0cd0b72245204dc233024616ec2dc809b078e340c5374233878e026c09185bb1a0629c45278a330c9a1164337882714b5048e09183c7013601e468185b08247026c1e38d0300f2139400884d30de60fe41f6802123e20486272851b194e3fec31e8a7d14e615ac7b28235047a252c1a1834702460cbc0908a8b0b4a0a4c1194121824221021a1c10b06863f548c2409b81361e7c2dc8a430b720f1c0088f83120e0fb4852423784260da446c409b913a1e7c36487ed037a026c1e3801119463e0c1f687ed214a1f443ea8a45145a24f40438b0d1e6a10d42fc85ff09120aec086823b046e3d0c63c489d878e00447c183ed11a6227436448d98dd603dc09a489d8b362d323cfc3c70022)) (q (ReplayFast.packedGroup 6 0x18bc31983370cce1aa43d1832d865a09da2c7c58f0966479c29648b78c2a0d8c08c84cf06fe13bc3798fdb040222dc0a08667005e00c472c82650ba618ac17c85d692470dfc408810f06b104661b1811908c91e765758a9d12362d4c5a28981010e1e72490c9ff13f122e645c8757102a1e244228cc31109234e12983591c760d723d1c0b501722f5a080c2511cb210140168100897b292425e87a286370c6c56848bf92da2b5c04389009133285c53a894d14c63e5c53f48318b1a3d942b48b668ebf36a433743818702176a354c2ef0ce104de09b919a8c4318ac8a945619186248c4908949123513d63628ff6888f14dc1da434d9bda19c218dcac9124e2ab217ccdaf0ce10716433894c811f100439c405f80be19d2032c5d50bae15fc223405f9b5e0be41da80330ebd0136032824b009a026c0bf85e109ea19347618cd9239a11f43f782810636158471b404d80ca026c0bf85e109ea034c3268ec319b2092c8e68b2308fa1fbc1f1804d04e6017a026c7230af2193431f808f069a01343ba408fa3aa071404786a90ac314ec7f844f580ca0e6c1258363084310841aa44418882174a24dc783009a0862249ce7b0cdd0196032825301360e56836817e837b469c2e9413395b2158204fcf910ce219bc305884f0e2501960328133013605fc2ee83630c9e18fc128860b021e0e3c7d6809f023e1544249849b06c219d41d98858821f177430582450c7e13d40de87ff072a18ac08788bf22a506f612281bd0ed21884222810e8c43026c2ee860b04a209147c8887d1132047c33488230e4e1bca27ac5dd0c1618843ff83950c56043c8a984411eda031427a8daf0ce90e563ff8263072918862ee860b21da1c4c3fc8a5f13063dbc29d883122a50196099809b02fe3e442ee83631b06188400e802f00660cdc2c0836100ca174c054829b0cd21e3c8d384470cea031c1da478f9f22208c221853b12a209da310cd830bba06f41ac812b023e0d84244d1550e2506f631786330f1d04061228771020221f2099c489066a2c741b184891b8a026c0bf863f09120cd459280c106c6360c07c81df0c420e3c122813304a205cc7d6891f050608d4327865315d203340de905311a6341a310c48906c6371404d848902fe2c9419a863f018203e4503461589de1882244c09b02fe04cc1b1861502330464068812f0cce01fc04091ff230906f62dd84890379185604d817f06a2185437ec48d081e194a30ac09b02fe0d4430a86798b7616c230ac6530c2a190c878858907e628d2310c5310a2a2e4c1a0862d12ba074c78a8fda8bdb18b474b895c86a319342bc8350826704cc326809b02fe15e4327809f06a317b42d5413382660d42207c40f14e50d460ef865515f23bac6c642178cf2136426e8a8e8267026c0bf864f013e0d8c4528217073a147c09986fd015a0d5c3108350842f026c0bf864f013e22943f7836303be195426a821688cb13a410bc12f0136085c23280b50cd222da4a3c5dd0ffe24f631591530ba622fe2ee87130c16455401982628fff1ffc33746f782fe11b62ee824082e714c428a817308d9027e04f81c3871e01841d98b250762177424c860a813f0cd458e809e81f315fc37b409f866a2c941b1838f03860e8c1c28fad01f2019404d83351b0608d41c783a307060a0c6e2809f1ff6324a04fc09f127a35fc4a2409f813e3ee44a341c386c6070c6e28d83046a22fc49e8d8d221924f64048fb8917f29cc1de83bb060625dc0f588be83870d8c6c1823501362c940608dc52162027c4a38fb90ca224f40e14947a1622b1c32885b9158624f62098b22897b3e1c25e83f315c124d64768929044d247e1c4891f044d24a606282a3123d249e56687df15490ade04382b6923f0e0c0ea838880bf0e6c02f425d9f1209740a9491988420d62232c12f09d2056c0ab81cd08c92456277866923b50cb68ab832c921344f46cb48fb921206c211bc23711f6025a487d15504ed0d461a8824b067206c47268909812e02d40c3490782ea146425684450a2123fe194850891f3109455788f90a1123ee05b8508896712f425984b6821f15fc08741598422056247cc0eb06591f165848b1b090e2b5a3d0c037039e03da3cec15f1d791e6e27883370496101a199c33305a10d7e7b2835e8a5b332458d411989ce04620ecc6350672076225cd0b9097504660978118887f09447bc4421866e101e140852d04f90e56315810e86bf2bc458c41d983b2020422283f883b31e6c09641738a2a3b9209ecb1512d635fc5554049818a02d402441198f3a0d5a087c5dd0ba50406222812c80930cb4024409b83b2026a051d0b90971026e080813d1fa2028c3d08173072a0a9c203809b07f21f14125803306be18fc21f8771023218bc326835711f2031c087842091f30a9c55488ad156a11d208cc3950ce21e5c08c84208f8b0e541af863f15da23ec31a862f063219c43cb8119084210fe2f487c4884314e421f40a39fa20e541af863f11fe026c0b982a707f2028c31784f115da0d5c21080331211108615380a30c9a2ad41e58f6f084223e2051c57f00661e5c48384410145241e77086710f2e36bc48349099b5e22b4483c44111f1076627781d8920b1c9458d8b6521162bca47fc327194a3c3201bc33507060e1414e81d3006e05623c2cf8d10be227c26b8872827b) (ReplayFast.packedGroup 6 0x5668028b10821f043c52b412f8a06236a093ca570c8e29ea08fc973010e2b7a08cc0250bda2e4a087c4d714d903e626b8ade81a31454298880d02a21572060c9131202135c48540ad862e3292051c6a10021026e3018f6c809b2c241f98ae4806f00dc326804d066a0e3c592863f06c620bc0608b1d087e3eb4019857b01f21f2c49a404d806e192c01b804d06c6026c7f88cb30a760a3446e404d809a0d8c05680a3163a087c093833914ea292485c81f909aa3f0451c40a3809a02b4051809b006e056408f810b149242e453a864d14723f0426a81190de502b61b1812f06fe03441ce8b1d015a147c21f833911f6374a068c36308ca028e06886b3006e19341b180d109e20cdc04d813305520dfc085839b0496013430c810f087e0ccc33287ed14ea29240c280a3097213541f98bd5108a28141404133a3aa3fc46598291088d043e1b180d1025e0dfa068c09b006e04cc31f835108b203441ce9137043e17a2068c04d013600dc1a8864d06c622e406881590b1e292451c90b907e63f0408784d50216056c0ab82010cde0504393801b04ad0566026803706c6094c81b88c10cce0fb41ae810b021d04ce7f88cb30a6e0ed424a917682570ca4307411f823e04ac480890b1e52244a095c12b0266150c536413396423ca459f412b95fa2c0c8c58b08823f2a345488f291535043e25c8a4882030f9c338404987ce19d201bc03719de0122031d12b08e9012601b86b300920944122803706c61da4093862f0d5208dc13f91711ed619c2024c363226a00de1b18285020200dc1b18049066a13c46c18253048a3eb41c78b25009a026c31f810f1b7a24a41ad817d10fa047c095813302b20ec447f806282b3012459283631f5a00dc0808d83048a0cd41c784f1021e24a41ad8dbd02fa21f431f809b009a094c08f812b026622f405b8062826745b44a8853909223492095cfad066a0e3c28a8531026619d41d88882823f05742f481e90f3a042c479811f199e1582087c03706c601246c18251048a2c940b981c3009200dc1b18d8304a20914592817302020cd41c780c10afe11140958283009a0d8c0248fad066a13c46c1823504a6042c087412b87120e041c1411f924a2bcc27a8986806f0d8c142811f02021484332804906c6360c122833509e23eb41c78935123e2c9406084ef0f4215fc01b8e711b2e11040ac8862823f04041b18049066a13c4026838f1f5a247c1418d83048a24d40858253046a18fc786811f021f043c48287490eb206f208fc63f00920d8c6c18245066a13c47d6838f126a247c14e8b250cd6173c0608b550822123c29a8482821f0d3c575891b20a62602080c3631b8a012205ec3ff0b3101261b283630f3602f4080812b025e0124026809b021e0d8c08f8a750356071411a824506b213543c2848b00c61dc4063853b08ea239428981d50ce90716024810102560d8c140827d080e0ca4015803307f2199c33483ef089238dc666853b116106ae04d804d025e047c08583630c7e148452481ab06a6028c26a848b00c6031406385091d0211d20d5c27d080e00cc11682d309aa12f208fc36304a64594203410f920602f604d810f009a0404097810b017a241453a832d14721f7c524410f8092013404d80bd0c2a0d5a024c3630f36012202fc4930ce101261b280490202047c09583630136017c2ee8f911022043c1b081ab06aa34342e986690f1d017e0248101025e013404d810b017a185448281bd065a1d6411a811f0256026c026812f017a185418d81ab02160d8c02f81c50cce07641aa41c58f3a24140de832d0b6a3ab41b085d30506343412e9027038a09dc07582ff0846181c26a87c508ae378456f432d966e2c5c57790a316b106f65998b111e522d4a02fc05507be0f840198445037a1c0c66640498c7e251c1968101025e04ac08f84cf009a042c1b18a75120a29ec3ac805f046a026c02481bd06c2199c1aa862f0c6619bc7ac85da837b3434487405f823e04ac04d802b006616041fc8667037a0d8402f85d2865b040409784cf009a042c1b1890314ea0cb411a834f0e9215a41af858a8843239c579435f8e922ba42da88e6869f163430d856909762c5a196c903023e04ac04d84210cce24541b0825d80fe34340d5832c839b057c3d5410186c60a14080834f06c6165c452804d04ba240c48c81cd046a135453a835986be28e41f98a4884bb0d8c080834f0b2e229402686151472292412e823514ea0fcc418425d813609741bf83590c5e0cdc19c86a9009209dc0a0866f02a614e44ff885a8b2f094c414835d0c6a18bc31983390cce19a42cb812d1dee19ba0e6c09b09161bcc7ed81cd00c5163e5758b63153a246c5a287cf16650d3e080836306fe01341a7828506af226451c434f86c6234a18dc85f1166211445487df117504061b18285020104665af875e820322dc1b1809b1246097418d858f02020944319834f03b1040604d8119099e22dc1b1892304ba0c6c2c78251048a1dc41bf83570cd20404490815303a6144481388f88f3b2b245528ab91582428c556458f86fe026c1ac835d0c5e18cc19b83390cce1aa42e9804904ee110c0a0866f22ae216c0a9431b809a046426788b706c6248c04d837f06361e743d182350b1e1c943ac8b37162e135c5ac458f91b2163c3ac87488f470dfc04d835906ba))) (q (q (ReplayFast.packedGroup 6 0x23e098808e878f28242da8a02877f27d445a89d08737367c1318428872b191c72a4177951205da029c05304b50b5603f807b05a90a562f08f67213210043188295108106c604981b086ef224446843658a3a081c727435984b6088c731432d806e04bc3b3832d025e004401083bf06d20e6482682a7115a15e47f8866d090216a21a2c4810ce90ce629c8ff0865b0cb419c812e865b0cb40978657238e325426a84630f0d096618c8258865b04bc196833986320cd212cc20d1f4610f462c802504b22732196c657065a04bc26a8b51041a10f423080250a6a14dc1bf8c5904b20d6408e433587320da419c432f9c12113c1ba432d992a04ba13bc2770d15061e1968335030d0b6e14191d083b30cbc11a81d884ef0a7c164426587561b6a0b9c3ed101d04be2c28037025d055e0188180825f055c16d8157025e16ec0b986f7146d05ce09785bb02ae0d9451b415782ae0e540b9827701ee08d47f385bb1b12228c11a83b702fe1a746c484d5068a0d2c30e810b0b1a0fb44048f03201a099213bc893073505ce07b8157072a05cc11a8fe706ee09da1dfc5bb112629e21cac39502ae0edc0bf812f01ee05cc5008277095e13948e6813309a6088412d4173876e1bda0abc12f0b6e16ec07b823502ae05cc1df83c7157e362426d8ab6878f004401085dd0cba2af455984db1b110efe008846d145105ce0ab812f0b7605cc1b2801101ee08d43678d890f4e15e48e681c517220884234821682e704bc1b285b70b7600440b98a7882af04bc2dd801102ae26c4236839482af04bc2dd801106ca28040b98c9c825f10d407bc3c704a604bc07b8d6314c903de1df812f04a644540ab80f702fe04bc1298a730ca6103c0998cb320ea25121e3c253025e293a1dfc0f704a604bc511434f8c620d3a1cec42d05061762113c40109910766773817da18621da099cec3026504be097817d05b504be0be8227025e16ec1e3412f844e03dc0be880f07e60fb40bf839d03b2471c785810b112604bc1df81eb07be15e41fc873903890fe6523880920f50f7e53c907b09b629421dfc943147e299c10087390fdd04be09788de83b300dc4cd8993118a07ac0ec907a873b28842818a1c85b728c46b18a2e844f03dc0be82db0b6e00840bf85dd0cba03dc0bf8a2514ce089c471439b94ce358c5284395806e1e4216dc17d05b603dc8e3817f0e260c744a18503127d0b6e07b817f006e26244c988c5044f3d0438941d989b6263a0bec157044e05f42dd8a3682fb089c0ec82db072a471c0be893a872b089c16d8f0b11ae045451642db844e00dc4c5417d81ee05f40bf422783b2089c129827709ca146c2dd80f705b628a21bbc34b068a042c30e90690ef90b6e2578cb3218e159213bc5bb10ae0fcc2f78a5482fb08040be4227806e203c1f682270efa042c7858380844f203c1f986530c8a28ea0ecc2530cf20b6a0cbc3b10ce9055e37b80f782ae135407b819682af065c326825302ae0a341b081d8832f094c0ab828d032e299426d8a4e832f094c0ab848d077e103c328415782ae0e7426a80f786d2193414089f101ee24241444157872a094c0ab80110b7646d42d8415782ae065c1ce84db0fa9065e01b828d073a055c26d83bf136e00dc26d8369032e0b9417f82eb13b9065e01b84db125600dc26d899f13b200dc26d84dd09aa3f8479283ed032e2d4478789dd05d60ab433883a304ee0dda0cbc62d0c56277446489c50b922a8c260839b01d9055e146839d07be00dc49689ef1372232c0438643006e232c1b484d5032e26841d582e51dc241dc31781ff0b5a0dfc0e9867502ae14e411341978f2a0bb47f08f2713920fb424f89d5098a2784085815f032d0f862b48e5687bf0a348e38942873b094c32b8011236a19e43268ff1164619c424083af06fe269a1b0c64d1dc20c9c4268cad06c22c1a1cdc66523190e561b4831905010e3e11e830a82e732cc59191cd02e60eac3f54381a1be194a1bfc325062643bc0654365a36a0042116c64d045906561b4819486c714744d7431f8a3a0c7a1b0c77919650d7e85b8d0e86bb00dc72f40dd81ba204a1adcfa313090b2e08e82cb19e90d660728e2d065a006c8a74219852e1b043da4201852e1e0c10c849b00361ce4399863304023bb21abc7d303050d560928cc486a7128472a434f8fca174a19cc20507a106c628f801b026206c219bc51f19c10cd6671811c865b083428e839919a503ee07d876c823b083428e811d13b5067e83b8ee1033e2c4a18dc40307f61a2a18bc29f11290aa60c2864d01a62e4c804429d871a0eac030427793a6057c464425384a609dc14e8808851b0da410984ef05190a761ca825306d21354109828d9b2e22743348bd484ef094c26a80bc84bb0eac1c685df0ae641dc82183ce84331e0c028821884af075c06542538cae0946836801084971454286424592c60ea415080c9201108b62bc822d0c6d08de015802d0b0508b67f883e91f6904ee09d8f1a843f17943368804842b0a5c3108834840310c40c041f995362a3426b8a9083d33b641b9415b8c9a3fc4338815b1cc907665398a650fae28ca0e2c64d1fe219c42d481dd1aa1070e1d68cb2837b0a0c0d5c42d1cd905ce685887502e505f6099817e82e714c44068215103d056e2bc841508fe0c1c2d940f981f22b92087c10f1491) (ReplayFast.packedGroup 6 0xcf441641738c6212ac25384a90e461ccc0d8803481430a840978173014215841c991690af60a5449f457b825e0a840508561072645a414a81731ac6250a2b0c56101420a840978173127e1f7414a456585e2264a2b0c2a1065a05cc6b1856111260d444bc456181420a8409784db873e45a414a40a1854205cc44780210b6e16ec05081770b9a178476e8adb0cba2b72050c4db0142358c51f44db94760fcc40490f6811f023c4838175043e21ec1c441738aca05cc11e8d8909b60cb48e38011055601842dd8a5482e70cb401b82ab0c9e05cc00885bb00c2092a0b9c6570aca00dc2b084db119200dc5a881731ecd15961968037132615948e385bb14d51596155806102fd15860c4812e8abb27f44e88871096504e609c8025075e061a0cfc19f041a41da1e5c3cb13250b2647b8aa503d62b920abc2c902ae0e1a267c4cf0ca5156e03f85d48aaf00d443d91c483f715c40e2400983f600222a1cbaf0cd514c6240872888931b3c509412d8036007c224812c8a5f265408a88e08a5b1ef43384513859e332c13d45038ca6123c86f40ed802203b21c0c793006e004428184910701140e1508a4e8923124412940ed891e03b21e5ce0914210af61c683cb057a289c38e41f5810607d2267c5b10b76103a262cb29123512be2968b0b23d1120e2dd8a7a88b31b3c508439d8f6e05fa18bc17509890b7616e821d1ead008e1cf8022860f1d3c12942f187761b3c17f823523460b4214ec29d0139036e0dd80da83630e7c0d842cd8a3e0b32093c1df024d092e25c8a08820f199c083421f80fe0c5a108c537043d073e31d86c8837f44a4836419b85e241b20cbc31906e2093c32d414d899e072209bc64d1dc212ba08fd053073a2c3208ccdf30c0211442c440fd847a3b3a073c147060e1a7a024c6c507822b42012c45900920092068c11f1215012602480d1033625743168b9281a31454298804901fa034433781190c5a092a068c5150a622e4c316850b12ba03442ae8197114d03460a680498a6219d410881cf01a20ec45c9862d12ba1454298850b204e01247ec8207233620042ad8e59084d03465c9862d1a16032c277852e809306fc2988515034a03440738049081a0e447b5867481a314c428a8483037e14c45c986750c5a257479c8963026e229c0688508826f081c06483b1026d13c64f589df09e2270a232c465129913f61ff80a289eb120433744f19c9603b226fc51b20dd134e045899c85e317741788962899f00bc37444c9918e1c32232c46514e913163b18388833f18ec04e819f0bbe3fca25eca810b6a29d2257c1c3095d12e64ee84b91a62273a25cc9dd0972358c4f944b98f76146c25c89fb025e0b341ab83ed052a03b40088fec89733fec1ff80a30ca50aa62ef82a90d4112be2b885df12c63db42c94473805601fc00c808104b617842ec440b8066007c12d40079092001a1e6d12904a50c8e24c83231e090f1e37d86ac81b7036c71f43bf96a20efa1b9cbb70cd50cbe127825285d32164338423199fe28220fbc3bd03c20cba0f7c11309aa1d920dfc213004b13bc01241ab8b4a0dca06cc283035613f205fc0d503ed022e47481151491004e23d8c9e800f0f1c4fe400588e6168c00387050026001426f840a81130da41928327011241344278fa3017d02260458089040a0da4640408b81120da40458c87173a06fa045c0d901120da40c483b703de3e6404586f50d7e322c6f881bb190907be647859d1919022e0ee836901b202240c48319076e3e6437a86bf191637c40dc808b18f506fe1028369073212044b481dd0799036604484b906d23222044c4af01120c64045c1411ce2006c0ca4089840a0da418c832502a6049404480d5019e036404b8cda811308141b48153095e12e40c48e270d0e1a2437786950116022403e81a112d212f42408d39037e3d4c69d41bf99ae0f6479e8cdc8113022c71386890d2a1a1c25c820503120c6418981ef1d2213240df8089098906fe6968f53197d022625e808900b206fc7a78eb306de0ba41188d371ea63342264c20506d234e20f7c20506d2054c0928319064a025a045ce270d1a1afc1b48189076e07bc35e81b71a2e389c34686bf03120edc35e86890d2a1a1c377820506d2054c25784b900fa06844b484811a3a022c65e8cb907b23cf465d408b8072022c2298d1e898b34647a98cb4897b34f466f80391ea234fa25cc08108fe25a4257c36903ba413205fc0bf0939126e1fd893689270ea46cf9060892308d4247cd870ca509e68ca8d9b0ab9030613c80c081f303e456b42f19ede1832150c32d02fd098e111803704b501867c885dd0ff21c4c30580eb08ee018413191530c561dfc338426385e21a6429d88230cea14641d98f6d01ed01863fc85dd0c1611dc38980eb006e098c0328033003e207417886990542096c1d980f707260182245c3ab18fd016e776863300b5120e3a68b9288d30da47914465847a113a231c129102e081c753444f806e2672166c129237d013e027872f1afa0b342a84447809e1cbc47e883f20390ed605b80b5076911061f28a828497155c8cd824a887f24a40c088ec887b21042624435805e10c600d825a88470a0c87040c38bc62234061917319d1104612d91b71e3d0fee4b6811511850f4633383d087f3147c09887a91af10f7e09884011af1)) (q (ReplayFast.packedGroup 6 0xeac659832d091a048c1328029006e0da477090770c5e425438f85ad053e060421880f681631234329402982ae009401480211f363e3432b4029865614e4058802902160cac09b81350a7214ec4b48369041e05040a94135865614ec19c813702f500a619e832b0a7204fc09b803701ee00a4058838101f605ea058c3970db60a9c336879680530cf41958539026e009401b8019005200b403d808101623e6c09a849d080a1d4c1968836828300dc0a0843505010cf6195808981120cd2195c3811fe204dc8da817b865a1bf20a6c369029a425483b413f87561cfc33a85390a76053209bc32f027e04dc1d5873f0cca05ec255814d86d225a4172413f826e0eac39f838d067a053209bc32f027e04dc1c0413f86560da4197801503920e042b985d3045e110c13f837f0a760ebc0ff813e867b18ec1c683ab076d0cae2ef838081db00dc320864521be03b450681e9127d0c8e32383528637095c30543118c1a19c4655866e85eb11644c94277872609da0e7c351067a073a179c345082d0b8612480cb0c1a0bd433841bb83ae0e2a06dc1bb05c2036c35f80ae85772d6c4be915114210a962f1917f0ae90a7607586710cde077417a80131f3614f2124c8530c1503ee09b81c30c9a3fc42bc840b1eda19c42ed91d103ba469c33382a7067101c631d80fa801701c400540dd80e20372116c0710549086e0388dfe815f01c405741fb80e21a6a0cfc0710e35066e038867e82d714d417440d982be036476940c392e62cec06181ab1665030e59d8973208a078418180fd047a242c367834b05762a44085808307263a9c04e839312e62cec0618b33006e277c11e83031a0a3d743ac8283074629ec5918ff11f6a40041c340c3813a2cec0d58972817b474432f822c815b086c7f84061817a0184056901b169502b605e8061006e02b4061901b13d62d140b58b0308da2cfc0cd8ae1042a2c841f9897509ae08f4259419ba03600dc2ee8f910cba29ec4f58a990ad20bcc590416b996e1fe46cd8d9f09d2109a061c0bd00c202b4061901b0bca199401b888513d62d245a28975047a05ac24a819f09d21ecc76b819b0a6a14b4308419f95c24194581419b806e27ac31684c107da23c20b5c66516922b8401b89eb0bca25d411e8b210ad62cfc8518b0309d216341f684c10c6212a40e282d2818702f403080ad20362d14061824115c218345a4803713d60bfc18e8975047a45441858a990a522432061c8850cba240c59f8b031642135c87240ad815a178c1f780c3033e1fe2061c1a5018618ac324902d111a2c848498b3f07da358458140c3834a00dc0cd816b203227ac59f897516922aec0618b0303d22a6404e890d03f62b820f4c33103d107ee0438ed08337406c442416b8bc60a741f78249064605ac0cd81fa82d702d41d9816a853b0c4430641fb8bc617d452f8d40815b0c840fd884d0bc60fbc19587d1053a19f4056832700110a7619585e307de1f4414e867085e7424c1ca429d834a00dc3158649111a27ac59f890d1642357c58141fb8bc6069431d8ff3053a1484770862b11190186530806102af46d41c04061806e055c03089e9152e07ec1e68b4311260d445a341fb8022160a030c03705e601843d289e312660c6c4f2406185e6018454981a503f62a5418dc6430336048a030c0610f9a11b4091406185e61b3c11a825301ee0c6c3fa806086372cf443c80110ca6195c32184d509ba2d045808ca903890bce2c1801108da02820abc15714c20af60bf85dd048201820abc17f042a298205ec0bd02ae0cbc0ab8a5b0b76160a05cc0b70172220205ec0bd02ad06ae1818963050641b411a82b4833f40243504157a036298a05ec0bd0b1225042758a5b02fe0ea46cf8b2307fd02f62c4901b0b1e06ac05e8369033d02f60ab8975121a0af405e81a715c242a458142bd871a0eac86d909506360da415e415787560e34129824704aa436c84a82f302ae0c6c15181c307ff2b1452e431b875618ec3db85df1fe6154c29042f3964e0c6c3508d128357163c17981ab04a608d41238597091d06ae4ba8a9907fe41b45a4833103550ffe11a887e85e7163c2c98a99121a0bcc1ff4245848e091435043ff866202f467c8b02817b13a405e42f3910a08d4123825505e6042c08a8b0309d20ffc21e45938b1e094c11a85928b2f004412280a28b271b3c507458f94b60cb45314589806e406c4f58589006e00442dd85b913c6279432684928b13406c01b89eb0b1219144e94589806e406c32989ea84330e4410c45838f9a194a2bdc62b09423c4c81642b18af60ac41598c168af72fc41578bf28ac32e7c60d82af185112ae29c8674876f19d42ef83a90a0219aa19cc1c30672032a12bc47b04ad0de61f68ea283b333e40ec8cec80ef33e430f8d0080eb270c46a8087126d01c603880750ac201dc1bc87e7225e3bf43ae4379806e1e340388561095601dc1db80a1112616ec1bc91c702661d72038c561095601c43f985dd0b061f9c449857a8b071fcc25581a50fc2358c3ed457b8cba0de203bc07709561f1c19687e680ef01dc3f98ec70f8d01de25587c7065a1f9c255857b0ca616e41bc87ed00ed15ee25586450fb501d601b80750f1901de3e384ab0ca600442dc813706f101d603a80771da61f022b0c38109550dde27283768957406c3fd41b19dda) (ReplayFast.packedGroup 6 0x5409b90f10ca904de68a86a0823f258c00a81df00fa0a5c32780a30bbe15cc12982350b220fb432a87870172047c060401581f600541c089630bbe47cc00490371fc6088c2498403039e21a2049c33b0f6101f609d807d070200dc0498137002a177c09e8031039104f607d8381027600dc03e8093026e005431d857304aa177c43d834f0c6d024e12980158146028400a407d8702016e14b83930bc2024c16b824d00fa016c04081b080fb0a5c1c985e101260b5c126807d0279024e03d8093036204f60b8882c8277028c050813b002b445400a413b81f60cbc129824705f2258c1c04121814600dc10b86cf16a104767c885dd0621043e4c98e691421028e07d810f01460e7c7c583810bc214740128d090192038e148806481470474051812101c62d82090c12101c600241c0835106860e04012824504a104860718a46814704ec08e813d02420e042ef85730c7600dc01280fb0ca6028c33785d3067e469a09ec13b023a22bc3298381001216e41a88a508277002432290b103be08cc49f411d8702038c0878037023a048409d82691dd6191486f84eb127d04ee0878381023a048407d88ef222a043c698865510ca1354103888a8243038c01b81210c8a038c42b86528243259c57d89c509d62bda08ec63b0bbe4582071c10f01f61d1c28e802500120e0433885dd0cde019429b8f3905d2082c1da860f0726038a087c0f7046a00dc087811d070204842818037034a193c12585730bbe03dc11a80a30b720aa41f68931137a047c4674121825e0e0407b8235006e002449789ad119a26ec18582ff06061c4c25c411d81ee08d408e812109b204ea08ec12f148200241c080f7046a043c0d2848f0552047209bc02b003227dc12d41218e9e03da087c02501f60e0408786710e8e3e4433785370422009c05b8858816304bc058410f865e04bc0048037070204cc4ca8a410a5e103c78540fb827a039c09b803701f619343248641021e06941258fcb0241043e09e80e7026e043c32686410ca600dc2368848827b039c14680e7006e192409b810f0c5626cc09e89fd034a092c8e181ab126d04f609b80370c92039c4e1864d14f6043c07d858508da001c1764137826e03ec326813d027e13645288141218216dc8e382ed12b5050609b80fb027e136409e810f01ce188c011812f149d04fe7648136827b04dc183813701ce04f408785df04a618ac2e9851d046a009426a82790146123a09ec13701f60c1c26c8253046a04ee67688da826f043c09b906d0c92039c012810f026e177c0d2909301f600dc3118235049e1a8412283ed12c645840548283097608c41fd8d7f0eb504de08781370bba090407341378c92193453d80fb14ea2a042da82ed147104d659d85b51665043e07386490c9a04d41c08a7b004a0e0408741358c920e0454080e70c9a240a087c36714c61ebc51c40fb8c9203ec52440a98152097207dc10f01ce03ec0d2864d0c8200240bf8253046a194c08ec963050604f42dc8a46821f03ec31591c281f7192407d8a488047147401140fb801205fc320865301ce1934324846d095d039e07d80e71d9103ee08e810f0c92193453d80e70c5629245368a39026a29d409b8a812386253409d80fb0ade28ac0d58a7e8277192452b84a10c82357c4748eb11caa285a07dc649026a29d452b862b02760fb42ca82551bc203ec0858194827719246df8a56826f192451c813514ea15ec52b41358c92428c52b4123815241da08ec64914ae192484980e7149229b45318a390a4a12dc1f683f314ea1a846cc8a7e821f192422740fb94ae208447440f98c561cca076c19d00c1039e3248809021d02e60bb80f881533b841d58b27041e42540548339002e18bc38f8369029a1b6c68680c91daa09f2054c3ab040a084c84a80171dc218bc38f85ad0c06060401786db0545005e00b820f0c9a19c41d591f31fe215e40e180e70f2d005e1b4801680531b9c46a4017802e08bc10783a904fe0c4c1e481470ce9005e00b8319026e257a00bc009050a29ec8da80370052005c172828104fe08d411080a9014a359c4c08759130d005e014828500120c9418983c9017227c4317827d1a1a09b438f801d005e005c04b816919ee253a05cc037081609bc1e48009050a29ec17984c8805300241428a7b00520f2405c826f03fe00844b48345118d02e60148313064a02e4686827c817327c431583c90cea051c2ed4017802e12ac8b34029a36a00dc109827f050208843b080c9155e102c8db841708490026004832f0052002431d8253017203b42ef85730ba61f9411282f912c503b600480b904a608d4076812281733b84014c28d0051026e28d84e704f23c5a014c0b900120e04014809b04a502e600483810c5e16b409d83a88137026c4b140098012358c1968a4e80130cb40048a64802b2be432a4009802a0e640148fa3041a002407d80b90f3214d41879021137e0f3a05cc015001203ec12c8fa30052155478d80b9023a214c4b0411d802a002412c855501f600a41068f1b0a3a0e643118dad05960da41e840fb875e31c2004c015065a03ec06283af00120d6c88a8eca81f70cb400a8029131a0eac0c3811d01ca44547658460802b0e0409a8037065a04fc00a80f701f612342f984ce827f0a341c08029026a056c36d8369063204de1d68508826b)))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc2af81f303ba2dfa07ac6df08322e0c0028b7500ee2dec0228b6b01de062402186971c2a03fc7cc40ef96ea01dc5bd8b6b0566197c33182d90c7618f472c86390c7e1cd407b849b16d903a65ba85871701025631180950cdd03861338118812b10740228031000a025417d811e812b188c31285a9004201dc31d86630c72197c08f80131a1a039416885d5002229ec37f82b10ac216745d34045800a0232018c031171a001420f804b00ee30cc6018ea90d0e1bbc06b841d18ae047c02285550d5e31bc3d68c1305f6214400980e501c20acc5d24045883a315c20f8c4d07aa31b4238840909a22f2c0a48c408063188c4298c69171a047c0028031012a01dc6198c03084e315c06b803d1c721a1c34486ef0d4e380434a8f99089a31746098e21008a03ba04ac031171a047c0028077083230cc601804b01ae38e434386890d4e380434a844d182601146108e110b86239463785c518b9011617d8c0300ee30cc331865f0452011407480e517da0b645d28f37008606345ed404580fe004c74685f118da2f2c07a8bda80632e3408f800500ee1984331865f0b36049c20c85591866012c06b8e390d121a3434186bf204e105c62e801f07a600c41b984b507ea11545d280e5012a38b40e5885905a100c60188c5d0cc218f431f86270daa06240228ba50e7606845f68bdb0a2209840db8c6d03e207747414127800a166c08f842700ee09ec36f82ee82032e0c5c486250c4618a431c865f0c4e11dc23d8b850ba62e2c657838109962ce2077cc210b863842067c07701ae02646148e5d099601045d640a596d638445cb409980ee035c0678b98811b01dc13d404b82022e040258b74800b18943118639014a001420c82710b5e04dc53d845d0e89001600283a3023d00fe31d8639097900160528271007e0014052808d0292026435880ef05a600c441d40ef988a12d4624408d807e00140468077180e30245bb8e5b0d0e1bbc04c86b1096a303c20e8c0b0e963052046c03f000a189431180ef0b5601dc5de8b6f00762f04358808d083a2f0c2d0811c81df00fc00280a50c7204ec62280990d6212d4624841d02a203bc093865514f504ee31286230b5600fc00280a50c7218f4358808d083a0544077801514f503be2d08b830dca2fa2046c10b0c4a18e432f842702aa11e407488630baa004453d859f18d612d4627403f800a00fc31c863b0c7e33ec003403f81de0292002c0a500ee1984331865f000a15645c68c33007e02341b98ea90d0e03bc03b8c3302862f2c1388c1302962fb406b81b905be01648138c5d1d6631ba077c2710133189431185aa811b00145c680771866156401f841d014a18ec31f808d081609c41698c130b360472046c005171a156401f80771866035c20e8c691c721a3437686890d2a12d423c80a50c4a197c1558099204e31740468ba501ca0b1424e85d90a7e0e0427140998cc601dc32f82d5083a31a4020855902162e3461980d7082603bc352818901322f2c0aa84cd01d231b439381d106721c0204cc14503a602645f640ef8cc601dc32f82d501de1b32002c0a5171a315c0028271182500160028c6e814b02945be8c371882106461c813b0b3a310a09dcc37083230e403b8c250c7618f439e83dd18763e6437c81358d22396a08ec2df10063aa208cc6230d51029603b86610c76198c31c863d0cbe18fc6128b7d18860b8c01f827f188208842fd8eab12b21a1c15586ef014a014c3a58b9b0a8630e41578479083a306461f82f7096a2c3c58d835f025d040601f803d17ed01de080807700423102080c07700fe008403d827318262e3461083c7174903ae57c815881c31984331865f171a2fb45d28c410e56053c0c883728133062c5ed40778c4601dc27a863d002a03ac26a80770c7618e408091ed08f6109404c83ed14f603843588119094204d2070cc6f18ae168c0708c12823312dc35841018c4619ba075c0770c4619bc23d912a80ef01dc8f286ab02321984075830d16a903ae311810080ef18f400a8119023a2544502811f05fe0f9c0758f4d074604ec13986390c7a0bfc33086250c46198c32f863f0cde16ac29e8475232213540a7807706e60eec3ad40778c7618e431f80070d6201dc262413b874618e46208c3d0776310c2fc8ad0824308f4101411f8c4619c208ec0b5018a046417f86610c7218f4313811d04e609d409083a30f7a3a340ee81d50a1a047c00a806102760eec55c413b8c7a005431c852514d9047e0ee81d517d62f245c58c01023e2f6209bc63d00290486311852d0ce6076c0eb8121026e2dd45dc8bdd0d962fba09bc13716de2dc42e38b76826f00f403686871c0204dc82e8bba826f00f403686871c0241745ef8bcd01aa387a090cb7f17ca2f045e98bf5023f035401e8e1e823b188c29686230ce202d40628e8d03aa2df45f18bbf17a23874714411982320da406383190626188c08e8121023e212c33741218c4613d208fc4250dbe18ec31f91b7080d047620a809882330c94311879681c309cc62040698ac601a407040cd8ad60462058c331068e446c367810b02ba08d42e48a7b206e23043328ace81471fb41b8842314f501f62b78322802b0e0403e811f002a028c07d8037023a02c40978a648163193c09080b1019a35742574121825e265208fc253046a04dc08f8120826f) (ReplayFast.packedGroup 6 0x1740028b8716e603745c5804308a2115c5c28b6b0102004c00280770cc2198c13d827f085610940a483e320020fdc08486cd2169010e0028b8700262ddc02e803116e6004403b827f085605245b781b9045a2e3a020c031000a01045c34011800a2e1c0188011008317fc5c64011807e00445b58005170e18ec31e8043048601042298e5912e22e12020c011000a2e1c01880df007e2dac02b804100262ddc16f83090dc61c1c35d8b8e808718fc31d863d0ed5010631d82ab055e098c5bc4011971a00440028b870e6e2e1401f803100262ddc16f80df0c7618f42ff83090dba1cf470a83db170616847cc40118e6e00fc02b863b0cbe18fc1558359007e08d41f68005170e00c431d8639171a17fc0088b691eca2d9201fc013011900c6018800500ee2dec0098c0700ee30b43a18c25029e050c0a58c2f177a2f8482081b9077601ba018c077175a18e431e863f026e134c09b800500ee30b45bd8013180e1d0c1b2863914da01dc61281890076389c3448df700622ef482080f1023600f4617815117c20eec033403d89ae0102018c07702920514617854717c1007e26c80408027004c0028077006230b400f803d055a343460e403d80ee0014009803118c6012c13886630cbe0a3c03640318026010c0188d0d0c7200f409b803f14f500f603b8c3318060ab461040318026343403b80130cc6197c02182d100da00f4018406d8c7618e409b86fe807b01dc6198c03007a31ba025c04300ee0a02021c22100260462018c03104e22df2018c013171a04dc31c863b00ee2dec0028b870bfe2d9431f86630cbe2dd41478fa4802700c400980050086318c637803d180609c4620403d807a18e431f85fd04960b8c31d863d12b208f400a8b648087004c5c64031802601dc6194013806201dc0098271184900c6018807700262dec0028c2d0b362fcc3f4868f0e22010a018c0770026001461685f91869004e00280130bf617fc63240138b36004c0028031008717042de8039825e0d9405040318e2e04d200fcbfd04e230f2009c005170e17fc2cd863d002600545c48005170e17fc03b863b0cc618e432f863f0b822d9438a86ef16fa09c45ba80e91f4a106c16c8b830e6e3e645c240138042001433086390c7a135421484150e4a1dbc355826b0195001600280770062004c00f8b7b01d218ec31c813716ca17ec5c7401f812a00c40098427000a012c03b8039185e2fcc613858700da1a3c388827b008601dc5f9858708f218ec33186390c7a197c813841701d630ac00f849707ae2e6468682d1012d010e21380210cc218ec31286390c7a197c2cd841304d616fc075884700220d042e98533234d00e6002807704f600e400280130096035c0188e390d1e1c4404a8427004218ec31286390c7a197c021859b00ea17ec6028c4f0b0e16fc07580110baa174c07b8d9f05ee081c64d40758b360084312863d0cbe189c2e085bd1b1a09ac008812f108e174c0b78d9e808700e40028013009600c431d86390c7e001c3588137008617ec1718b6512b208f403a40438062001431c863b0d6218fc00380390026010c03ad0fd17ed01562da8482808700c431c863b0d6218fc00380390026010c6278045896a3822021c0050026012c06b8e390d0e1b1c16e8d0d184500e600280130096035c0188e390d1e1c44370809517fe312c2c38045008600e40558d0d183d010e2cd85bd007317ec6354013812a00c40028419008a03840098b89008600e462d404380ee30bc5ff863b0cc618f432f83dd0e6e388407a805505b22e8c07b8126807302540098b8900ee30bc0028bff007a3aa434386ef0832314c01883d91e7a31aa009c03108320114070802100ee03bc03a86df0026029406a8be110a2033c61840138cc6001401c8031083202542b6818901ca1b7c03a80ef008a03840108043007a3aa405f868d0d7e004c04c8c550a9e465c5f48077028a0a0204cc47b04ae0c7c24e4013831203940d18be90f3e465c623801318a9010e06b818901ca016420c80e100422fe423580bf00762ea40d18bdd1cb6036c3468bf50d7e004c8cb8c0080731b7c03a80ef000a106402280e1013202940218bf9172a00e405f40438cbe01dc33182d90c7618f472c86df01c218e431f803d1d521a2434a80bf173e0acc02181890e6a03dc24d8bb0817f03fc2fb40a5800a0114070807718522fcc01e80ff1d4101d607780050062106403b863b0c7a01d439b805118a22fec6158405007a3aa41e986870dde3cf462f40758c7618f472c80ef000a106402280e100ee198c31c865f0c7e0b64080873501ee047c71080a517e62e645d688bf00ea048424d40a58b862064002865f00ee198c16c80450c4602fc5ca80a5202e343205fc031000a03dc04a80770c7218f431f88bf00ea0a04093874117520514020849b046204545ee84d7060602fa093c5c30c76188c31c863d0c7e3844159849b0dfe405c5d5411f8cbe01dc33182d90c7218f431f8bfb18562e845d982b30935040604c8077031203d45fd8c2b1742389470d804281eb198431d86630c7a0f743968055020103be0028419008a0384330863b0cc618f407a8b8507ba1cdc396805501de04063d488a70365038631286230b52038207ac03100ee2dec04a84190202008433080f501ca15b489f849d01960624155853f10aa)) (q (ReplayFast.packedGroup 6 0x4dc029823100b20cc4846812680b300dc0a94053826e47ec01b8153054a03ec0f481268087000c68691530c56160435440218006178c84b8d3280070d840218e77016600dc029802b0032096c010807b00fe010c326800320320502029c04319660e8c7f885230c9a02b401380370e26197433286670c22121423d8d4711de0bec88791cb1982104c29886310afa254c13d805900a604b403a81b303c20ef42a6819e808741c417f8cb30746017c430804280bf0c9c4198933107232cc7f8884f114202b4013805f038a18cc2be895109023d342128429013a10fc2748e5880bf3fc4056853912a1010e1dd81c8804f13b40c3802500be03ec3a380950bba009c1a7867100ca0c841d58042812b017c07d84ed004a018400a8437041643fc337405f8a3613b40d28231004a018401b82410bba179400a856b1dae148c6cc849f0c3e12941128fef0231009e013805f012e139407d40278bba009404d80fb0cde009c09580948137177401283c3013619bc338837b00dd026e2ee8025069e18ac04d85d2812f00942ee834f00be18ac07d91530ba6146c78b80971ff9017e012821500be1d1c071424d82f608f40bf42478766039c170422b84560ef40b942458f020182121c7ed0441002600487308463002453a401180120042117c009057500a600480288163002405840a38012028a061c009018508b600484d284570024164422980121192112c00909e1034600480d080930024024408b8012022a111c009046108860048a7a843f00244d2421780123e92109c00907f508460048cfe841f002443841f9801207e2026c00900990836004842084170024849420980121bc20b3c00902cd080e004875a83ff002448e41f3801221120f8c0090f7d077e00487fc83b700243fb41d580121d520e9c0090ead0746004889e839f002443941cb801221b20e4c0091055071e00484e08387002459d41b98012295a0dbc009152106c60048b2a834700244ef41a180122a120cfc009158106560048ad08323002456b4187801228e20bfc00912c905ee00489c282ef002456f417380122a920b8c00915e505be0048ae482d700244214169801223da0adc00912250566004892482af00244614155801226ca0a9c0091339054600489d0829b0024515414b801229220a4c00912d9051e0048986828b00244be41438012255a0a0c0090f1104fe0048b5c827b0024536413b80122a1a09cc009153d04de0048a16826b0024546412f80122052093c009129904860048a80823f002447a411d801223aa08cc00912e504260048936820f002446a41018012242a07bc00911d103d6004890081e3002458d40dd80122172050c2090271005653f80098012040407a400981e2005407b82350202002405080dd11c229cc4a28ce514650406080801501ee093c11a8037014211244ca4101802a0e441c085e1052e427c1c0801501ee093c0508ec30df903fe8988060811f129c03040158702005426d808f01e203d4050838101fe44543f784ce81ff11bc00a408f870200541c99169011e03c405091150caa135400a838121323d9c31884a90802087c1cd85da81eb002415e40f180120e7400a40ef89de1baa071c5e101c5037e31880ee81430054050863101be0a8409780ef8bc2156c0b940a181e2037c07780f7002a0a841ef8723014103c606f80ef01ee0e7c44385e1070103be01b8585046a0a84077802108e6159c2c540ef81be090c1268015025e02861bb80a081d71ce403040e98a160182072d05b00c103861808dfa81bf04bc00a8357014103760978a2281b7199476c82f081af3e9c87f40d58a463cba00bc01708d1033e1b48122817f3254055c089014b03ec337404b8732012a04cced906e9025e16082bf003d025629b816a811b406c55c881b011a2ac404a809702fe028414a8356812f005455c4095957202340978ab0811b00dc4d58ab9002a13f42484023804a0182002c005004501de002844080eb0014223404f800a013a037c0050ffd01b6002900280cf001489b405d800a041a02cc00506b9015e0028774809700147864043800a42b2020c005237100fe0028916807b001427f403b800a08aa01cc00507c900c60028550803f00143354013800a18da008c46515021d6453a400180e20002005c01515f90016002807710dd001603b8005002600c400880590e8600e40208e270d0e1a9c387803b03c2052c0a88145003e0c0401f8043007a2f140058bc8807b01dc3a1803d2332012c5da403d807a3042025c1c7099a14aa021cc61178e319c23381c7033d00fe009862523960014020803b02a2018a01ed0410779007e020803b02a2052c1b480050c7218f431f8a1b007e2ed4630803d003e1d6c1b28ac0807f01041b48077007200c400985ff231e18ec31c863f026e2b2415c89b2807701dc009827b026e0014021803b046a18f431d86390c7e0d2c4e88993116a157201dc005008600e40088031002618f401f8015046a00ec31c863b00ae012c53a40578c7a18ec31c863f13a2264c01e855c80971d6415c85ff023a3032021c6611c9d00e600280388017002c1de40398c7218ec540803914e5010603b801304fd00465be804116da0044002814f0855010602580430081012e00880050855010e0a88b7c8083042c0208011170200c40098b7705be) (ReplayFast.packedGroup 6 0x40bc75684d5044219bc6598185104a0774085836281df033411880c9029501ee03d808c81db010c1ab40e99fbe148c073cff10441038e8368230819b010c09340c9847a061c1f98f0680db3d740a4400d8726003403c4011872646741dc400d80860e4c033809d001a10b4036822100060ea400840c382860654868815480eb049c03a8120814b01548c185451b09024609f814521a2264a006c00d010307fc27b8523014901ee06181a280db0e4c033800d01f6010c04e91d101a610b403d81ff09ee148c040828906fa01b2040c043001a01ec1c98067013a034c07d847d0da101ee1c980798082007a03ac1ab029901961108003047a01863ac812080b70e4c8b4851f00ae023c037809307f2019444a404380f601d403c80610086148c02d815d00ae038c081817680eb01ec030804300ea0ecc02d80911d2a015c040409181ce017a040c39322d20ec4428851f0766016c2e18e95011e01bc77b9085084901ee03a80610086148c1d983b1019a016c001839301da015c020805f00f606bc0f0889703a21e142a5407b80f60242021c04300c30e4c7c580750762325a021c05b000603341c980e901da015c0208061019203fc021808120fe155a076c23101c6070c0bb81b100160fcc85f40e980b60914073c1b901c712940c3843709ee149409e407581ce0a0c02d80cd04620e4c03a805700820e1431a80e280eb08c414180751d71039e1c9904b0705016e02d801481c72cbc03740cd872647ec071912f002a179c03387ed044203340c340e38726010420640cd886e06742f580ac8193015c02080728177057405d40c784421a4c00840c58166382205dd0f900ad02ce08580ee815b04fc6c081c2814f00f407440a385fe0c7418c8048813f023c01e84c28137121474f40978ce6137c07d40959b7e054203fcdd9034501de279844a80c3143403040738a1e0182037c51100c10196222806080c714ec030405f8a72018202ec50100c1015e0ba8060808712b403040418a32018201ec51700c100ae28a8060804b065c051401b80360172003c043002a05ec0128993000e018421b8040800f00f40128993005608c40bd80030496001c1078720800f001c3268ee1000600944c9817b0496010c28b84a7107a0554083877720e61c82029c9d500c100f6003864d0006092c0bd80251326010c00a839103e210b421b806100a60efc13281550eee041c1f591270a320c5c31a803d058e0a4c02b812506d5014e0bd8043002a10dc030842d004a264c001824b1c861a8c08382650a460554017c1eb2325001e001824b02f6010c00a802b04620884003802e804b05ec02180150006092c012806100a61ebc1104053808600540bd802500c23fc441381a28057090c2f3817b0006092c0218015072217ac49c8151049e014c4c98487033a01847ef90e1085a0a0c18b833305ae0144041802a80a7000c1258043002a012e2f5802501d9010e07c82970bc20e4439985d70c6615fc1c481b50cdd01066c081a2807f055c4bd85eb0442193430b81568077179c7f8823104420154017c5eb019900b602a82eb132500ae3bd8ceb0461009e0ab81eb028500860bd83e102fd000e001802e803b00dc0bf813b1f5205ea001c003004239f2001c003003a009c27480e680070074316802701ce008430586650986192465b809d1142005401b8003044218bc214847500c60d1438c83a30756018448f819904550076010860b2036008465b801d0676029c333806f000618d401d8027013a077c3088021196e0054013800304423b844a8866f0ce214e423f8481074601840298cd4803b008465b801d0006009c04e802b005a199c8ae88ed125201041a489510c2100b60158021196e007405380030492184c01f8019005a077c11b8659002601dc21284bf080900fe4a8866f076606ea015c021196e007405388ef004e178c1528f050652012c337824706360e2a00ec01d0bc6425a00ec021000601dc019801d084a47c42024021a3f600fc0018d0d0086017c354803b0676008403280030d5200ac1884065804e0274001866700de0e2433785070081017e8fd803f0086000c686862f0c92077c02f866700de0e0c1d8849880bf00fc02186490c5e077c52f8499076605e4435403f80be0ecc01f904b14b100fe032839100be0ecc0638027007e02cc14e86750c5e456201fc02700be0ecc032803f01f619cc29d852080cb017c0328713076602d406280bb0cea32b412b86c280cb017c1d980c7016a031405d8003006e182448883110cea088431782570a760e2c0308065002a1a040198073082e335403ac437030d019602f83b30cea182405d83110c5e456433480b5018a095c1c5802701ce0a9429d862d006e1fe414f8d9b0822131c032814f04f901be1d980c50d86075c3da40658c5a1304073405f804e017c06483b10cea14f418a88ef0c56009c073888d0a2e00fc31683b1006e0bf414c841104f5017e0258498808306046c781050081014e21b822a8097406c0ef40419b92004a01dc03b0d5100be80d8053002a177402f8065005e18ac04f402fa2a612242ee85d30886454c7c8829b005e19d429d89510f1500be8a9829b005e17742e9804b0cda0fa4020404b804e19bc073851720b6208c0258f7680cb017c02980150bba24f4037405f80a61fd400a4053a3f6))) (q (q (ReplayFast.packedGroup 6 0xe400a8d990a460142003c01f000e04ec0128003002a00ac5088139090e010c11090e10bd61ee4141860500aa0bfc118824f19d607d41674043800600540d0802b142204e43268ed9002a1fb4118856b090e010c029845f0b1a020c11a8de50a25014e1f683f300a604d2021c4371b0206da015c0030272008c21b8fdf044219343378827036d0096349801f002a001c09d80030272284424380250c9a0e5c09784690db60a9c0f081b7115a19bc4d1805e804b08843dc8055004a08c2003c265002a001c0158061008606e2030c0030241010e02180f7029a061c030843701d2392a030c023027a333c017815d0a460392015c007002a042c0018187005601c403081b880e313a404f8437015901860218187005601840328437094a36046c9818b02b50196085806480c3061c015810b00c204f2032c4e9013d0186243907b13460192015c10b00860e4401183c3086e179c1188eb90506146c273918517aa18d433d40078056010c011813d006e001c045814b1e5206e2015c015030e10dc040401f8556000c01b85e1026e001c1c8848b00c201c429f802b003d01c62f0800d1d8644bc118807f00aa01c203fc5e1001a00dc003848b000605640ca81d901e101862f0800d1d8608840018201046a0184897823080eb0fcc3ef87210db20882038c037000e08c415c823510ee0bfc051818705d604f2036c10b006e04a41df80691c1207e2034c03900860272032c08f007a424202ec8c10441016e0c8811502d1013e011804f002a016c21b8463059a020c5e7404f8216081c28e8039009e03c440b8463078a0b3427381ad01be0b0c89f8068809f081c28e800500ba05740328365040e042c0d48083090a013c89f806b0ef608c2032c2070a3a3cba02ec4a301aa13e202dc10b02e203c4103851d00b60054078810b027205c421b82070a3a3a3c87c852302ba1dcc0d481ad028e199c7cb82871fd608c47ca913f1afa222202dc0390726005405d81ac80af3ea41184051802a10dc7ef80e6807300442ef800c806703e4118402b80a200e4118801b00560844078820d18ed00ae00d802b02d206440bf8f7503b204ea015c01b009a00cc01580ee809b055c8538148805708e411f82350036170c019822100aa3ab4176854107e2013407a80dd005604340cd86d305163e0409a817d043100ce33280d31fe23b0c216852300ba00cc747813480a300dc01c8231003605cc028819f0a3600ac1019205143501460b9801b023e00dc01c82310cca01440a1823d0186414c16d822080a306540b9801b023e00e411880510342015c8538a1a80af00f48c5808c80a305cc761822100aa1d6417682350402286a01cc01b006e00c401c811f02e605540cf819520da01140a1912f22520682022d06d046a2a8c0de90528073016401c80748083056c29180c10a9100e60df912f003600c401c811d026a28446af81b6807300c400d803d225e047409d8139142206dc01ac525005d00c628d802b006a00e40ff80308073199401b8573003603ec038811f040605cc0d0912f0fb214140a1403180b200d428d802b0062006c01c912f023a045409a40398ae60d2c11a873300d60de409a403180b2199401b85730036146c07d80710fb200c40b88159042214140a34031803600dc28d86650ae603ec03880310ce60e8c7ae81268063006c3ec802b0a3615cc33486650a4600c427b842d1cda0a0c01c817f02ae05241098751214900e63328164806b00dc0df815280673a3c27d815f01e9006e28f80370cd2000c07d80330036054450d80f11db2036c036401b80821474332800d003600dc0c380031d1e3d2c216801501a6088401a82f5027e08d43ef80e2806b199428e80410a3e00dc00d8e8f085a061c7a5801501a6088401980030ba20efc3678045046a41b41188ead0e4900ce020851d0a3e1994006801b030e284409a81f90ba100b6704804502161fc422f401b8a46147c07d8673074600dc001851d008219940068669003600b4292819f0aca2842016c665001a19a40d181b705e2023200dc01b0a4a067c08782f522be051200dc08d03863d7408c40199d6e06f415a4011801a00dc02180ed013a199400d8019072600b402b805b04be004407d866f00be225a016c043012a03b404e85dd0cca006c066807b005a04c401a81e100663d1426a8226806b04c4332839304be06cc0ae80511bb22a9c263402d819a08c4021809501da02742ee807b0cca006c1c9802d03c2097c0ae8e131326032451f402d805a00ce0cf9045027d00b67a289a30e4a121c05c401b872600cc8ae804301da0274006802d0af202f4326829f003600d401c8b228067010c076809d005a47cc042887a805b000c1c9800d005a00cc8b4833b01fd00ce06682310086025401b80ed013a0034016805b04420244061839322ba03fc019809304ee05741d180650242029403f40ff8086025401b822101da03341188665005a2104061809101fe1d6407c824c81ff4334125402d806e010c11882210ad200b410b820d0b1900b604a822101da08c4066805507c205540bd8303005903e6181805505d502560018231019a025411e8121172203be3ac8220812b32540768231006e0efc0d1820f012902d605a81fd02da3a2a076c037000604841c98023046203b40ff80fb11de03bc0bd8151041e) (ReplayFast.packedGroup 6 0x14947258015231606fc118800b023d00367b381f50351002e0008061030e121c01b800706de00244d181ed1c2605840b18d81086610bc8c581d500521b3c07080470472086a004c001030e0014030800706de00f40478009085a029c037852300c607ba004c0050002061c030808f007a434c3904005830e00240008061090e001c02c83310a7e0d1c0858005001a002c70987c92316268c0ae80c103c20042006c005000e000402c86cf046a0cc41a3800900c2121c07d800d002a06fc118908d00ea199433385e11db207dc1094005800e00040028058801b43d421b83ed07e63f7c02e82308013001c02c80010012001650d86cf046a023485184d7000900260a58009000e0164198800100c2004c0068e690506005c0f581ed03ca07541a386cf01c20eec7ae8117022203cc11a821d05fe084c35a86b90d6e0b3c0cd86d7015e020c14584391d89005e1de800d80120004030848700b2001c29f800d20f63dd40604013800e0164000800900c2121c29f8375001a41ec0c980c0801b0e8c000853f01f607ac020867680130004030848700b2001c07d800d0a46044c8c981e100260024016401380c2001c000853f001a148c8c981e10226016407d806d0012004600d80fb00c2063c30b8148801b006c0008061000e016419880fb068e042c006815d00e610b476280830352078476c83bc801b001c02c80fb013100260ae8098800b36fc11883ed00d6230400a807d0441000e003833100ca0d1a000c0030002070c0018001000e00dc1258e090006000409f8005009e05c2002c001000600dc09f8023094a001c125815902be38240858223230a18b44c84001800a0004349813c800300140008015000e04f40048231030e00340468015001208c401184a5000e061c006802319623664104811f0a4600ec033400d804610dc01b8df30bd6005c04082210746146c7f885231c9613ec0d1815f041207dc08040098046001c01b8577001205ec0b48e0902be042c02d918502ee18b48858dd8801300540258242800b000400a800706de00dc004800d132605bc0cf8145000a0c0c1438231045e0adc11a815b050e43840588d2f04410036003836f002a008c006801102fe38240098119094a32c40c181568027042c011843703fe084c6c9820702ba06a4041805e802300340118015000e0a1c76991450746005c6ca85cb02d605cc21d83a510ce41148d08684801b00dc0aa8023002a05ec21b800706de087c08485cb1eba0e8c00b40098032088400480891fe10026000800d0022001c01b801306de0f2c01b89930216002401e85a6803300040088015000e17240a24013800200440a2801302dd005e2f5802a8027005421b8007050e17247ca82210c36202a008c007006e00540118127050e00440bd8013039a041a009c00706de0092006c00706de00dc0008015000608c400280230166031c0c2864d00ee0d3400e8437001a3824084400d850e0da46ac400593263ea40a24001827a00340008133006e054c1108001000a001c01b8ce704623824756810b07da1df4116400d802e0006003800d00b200440a28057001a016400885df002600643db814502de056c0438009000100661cc80788027003402c80110362003402c8011000e129406c80bf02b500460628006801b016409e800d003600440df80068023001c1b7803704620d44110805521a200847568e090fbe0fb408591bf02910036003836f006e0e84006801104620d441108e090d9e042c126823d009a3ab41f6877c8023000c01887c2801b05140cf815b1c1203f400487b70461001e00f8003024200340118137000e01a402c80110026009c00a4013826e00640918012802304dc00c81230021006600c8007026e0034011806900060da4008801f00b20484013c02700ca022a013c0f7024e0d2c0228228803f0034011813c80330034011801506d204f4009c061000e049c0a68137001a008c0348011090e001c571803e80230034011813700d2001c001817102fe05bc0388168801b009c01b800d020e04dc01b801f02f500360308027000e04dc006815702d20404008801500260884868823101520884868823103a6047c1818f5d0066056c83687e3046a03d46bf834b03820062019c1ab0065004e5c88233023d004625284371c9643547ef8523023e088457a8f5c801b04dc01c8015001a00d4110400d8086148c09b8039002a01a428e8393002201843268571001a10dc6cc8e4b09f6127c0ff81cf02ba004c1fc887b07fa3b7a006c137000e01a400680b5072600e406681f302ee01446ec80b702ba069c361907502e5010e07381370072005401ac0610bd606740c340278086001c029802700c201240a1817f006a0462024c3030299009e021853f000e06240018049004e121c0388166804f062400380430a7e012401380d113460634709404980060122013c043000e0164013817f00e32b8c0b94027806e0624001845b085a10dc00a807b0752268c118838f004d014e02c8043000e000c0c38127029a04840dc81db027a1294029405f89ee116c291809a80a70c0c185823b056e08747ae83c1021a0e8c17381e103c6079c06b809680a319340c288ef0195000607d80370ae6177c3ec80008087033c09b402b99660882012c3690141007e0348023006e068c25280030496)) (q (ReplayFast.packedGroup 3 0x3ec26b84a11a0201043374007832202e402d8de0800b001405580038372001400183990a3e226c1028129066e001c07583551e660cd2003c003000a000428f81290732081488e4003800612940008525000e3fe407b400380060162002c001030e001c030805900120014258800b03960234070800f038e41ec089877703da07942938101001a07ea007c0e103961c24385800d020239ac6eb802f1f020c141d38527100d00366fb8e051c121b3c02384e9066212c40c488ab2196046c24f8231001e058c6c9908d05163b4a005c001030e01840048487000a268c70981e102ba002c094800c801700040c380070012) (ReplayFast.packedGroup 1 0x60db40004003850a000602c800302960004030853f000606e40028007090e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28182 : (runProg 6 (evenMask 217) (s28182,get4 s28182 0) p28182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h100 h102 h107 h116 h119 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28182 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4379 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),Z5409,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1753 100),Z6390,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4636,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R Z5506 u27 27) u91 91),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u71 Z2021 71),(R (R Z6783 u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3322⟩,⟨⟨(R u65 Z427 65),Z5019,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,Z5762,Z1191,Z1191⟩,⟨Z2323,(R Z7026 u119 119),Z2323,Z2323⟩,Z3670⟩,⟨⟨Z647,Z5301,Z647,Z647⟩,⟨Z1487,(R Z5998 u68 68),Z1487,Z1487⟩,(R u121 Z2551 121),Z4239⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4451,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R Z5436 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6486 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z305 7),Z4675,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,(R Z5598 u102 102),Z1070,Z1070⟩,⟨(R u57 Z2086 57),Z6892,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388⟩,⟨⟨(R u76 Z470 76),Z5049,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1223,(R Z5794 u107 107),Z1223,Z1223⟩,⟨(R Z2396 u102 102),(R Z7253 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3823⟩,⟨⟨Z683,Z5333,Z683,Z683⟩,⟨Z1547,Z6078,Z1547,Z1547⟩,Z2623,(R Z4280 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4544 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R (R Z5467 u27 27) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1909,(R (R Z6562 u28 28) u116 116),Z1909,Z1909⟩,Z3018⟩,⟨⟨(R u71 Z327 71),Z4932,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1106,Z5636,Z1106,Z1106⟩,⟨Z2183,Z6919,Z2183,Z2183⟩,Z3491⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5214 u27 27) u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1288,Z5823,Z1288,Z1288⟩,⟨Z2459,Z7506,Z2459,Z2459⟩,Z4084⟩,⟨⟨(R u7 Z719 7),(R Z5370 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6198,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2691 u20 20) u36 36),(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5485 u27 27) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6674,Z1977,Z1977⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z4960 u27 27) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R Z5730 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6953,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3550⟩,⟨⟨Z615,(R Z5263 u102 102),Z615,Z615⟩,⟨(R u76 Z1432 76),Z5855,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2504 u128 128),Z7675,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z4200⟩,⟨⟨Z758,Z5390,Z758,Z758⟩,⟨(R u65 Z1695 65),Z6306,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2807 126),(R (R Z4343 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4396,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,Z5415,Z798,Z798⟩,⟨(R Z1787 u36 36),Z6418,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2920⟩,⟨⟨Z268,Z4651,Z268,Z268⟩,⟨Z1044,(R Z5542 u107 107),Z1044,Z1044⟩,⟨Z2046,(R (R Z6842 u28 28) u68 68),Z2046,Z2046⟩,Z3352⟩,⟨⟨Z436,(R Z5026 u107 107),Z436,Z436⟩,⟨(R Z1205 u20 20),Z5772,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2336,(R Z7067 u119 119),Z2336,Z2336⟩,Z3726⟩,⟨⟨Z652,(R (R Z5314 u27 27) u91 91),Z652,Z652⟩,⟨(R Z1498 u125 125),(R Z6014 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4248⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z5440 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z6506,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z310 7),Z4688,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1075,Z5610,Z1075,Z1075⟩,⟨(R u121 Z2117 121),Z6896,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3424⟩,⟨⟨(R u76 Z479 76),Z5198,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1227 84),(R Z5799 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2425 u63 63),Z7299,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3866⟩,⟨⟨Z699,Z5342,Z699,Z699⟩,⟨(R (R Z1579 u27 27) u63 63),Z6114,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R (R Z2660 u116 116) u119 119),Z4288⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4556 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R (R Z5471 u27 27) u91 91),Z897,Z897⟩,⟨(R Z1920 u102 102),Z6586,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z332 71),(R Z4943 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5641,Z1114,Z1114⟩,⟨Z2188,Z6924,Z2188,Z2188⟩,Z3503⟩,⟨⟨(R u76 Z582 76),(R (R Z5218 u27 27) u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5833,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7590 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4096⟩,⟨⟨(R u7 Z725 7),Z5375,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z6222,Z1640,Z1640⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4320 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4604 u107 107),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z947 84),(R (R Z5490 u27 27) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),(R Z6694 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z4964 u27 27) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5740 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6976,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3613⟩,⟨⟨Z625,Z5270,Z625,Z625⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5869,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2509 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4211 u102 102)⟩,⟨⟨Z773,Z5394,Z773,Z773⟩,⟨(R u65 Z1703 65),Z6322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2821 u102 102),(R (R Z4348 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4408,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z802 76),(R (R Z5424 u27 27) u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1792 100),Z6438,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R (R Z2929 u116 116) u119 119) u128 128)⟩,⟨⟨Z287,Z4656,Z287,Z287⟩,⟨Z1053,(R Z5557 u107 107),Z1053,Z1053⟩,⟨(R u100 Z2062 100),Z6884,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3359⟩,⟨⟨Z450,Z5038,Z450,Z450⟩,⟨Z1212,Z5777,Z1212,Z1212⟩,⟨(R Z2346 u125 125),Z7146,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3754⟩,⟨⟨Z663,(R (R Z5319 u27 27) u91 91),Z663,Z663⟩,⟨(R u126 Z1535 126),Z6030,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2607 u116 116),Z4260⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4524 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5457 u27 27) u91 91) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,Z6522,Z1874,Z1874⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z318 71),Z4703,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R Z5619 u107 107),Z1082,Z1082⟩,⟨Z2136,(R Z6900 u119 119),Z2136,Z2136⟩,Z3441⟩,⟨⟨Z484,Z5203,Z484,Z484⟩,⟨(R u57 Z1242 57),(R Z5804 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u127 Z2430 127),Z7337,(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R (R Z3914 u27 27) u91 91)⟩,⟨⟨Z703,Z5349,Z703,Z703⟩,⟨(R u127 Z1594 127),Z6142,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2664 u116 116) u119 119),Z4296⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4568,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5476 u27 27) u91 91) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1925,Z6630,Z1925,Z1925⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z336 7),Z4948,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1124,Z5650,Z1124,Z1124⟩,⟨Z2207,Z6934,Z2207,Z2207⟩,Z3519⟩,⟨⟨(R u76 Z591 76),Z5237,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1322,Z5840,Z1322,Z1322⟩,⟨Z2482,(R Z7621 u116 116),Z2482,Z2482⟩,Z4108⟩,⟨⟨(R u71 Z740 71),Z5380,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u128 128),(R Z6254 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2764,(R (R Z4329 u27 27) u91 91)⟩⟩,⟨⟨⟨Z194,(R Z4615 u107 107),Z194,Z194⟩,⟨(R u84 Z998 84),(R (R Z5495 u27 27) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1995 7),(R Z6713 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4984,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5748 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2287 76),(R Z6980 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3644⟩,⟨⟨Z631,(R Z5278 u107 107),Z631,Z631⟩,⟨Z1461,(R Z5966 u68 68),Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4220 u107 107)⟩,⟨⟨(R Z780 u12 12),Z5399,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1718,Z6354,Z1718,Z1718⟩,(R Z2847 u63 63),(R (R Z4358 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4428 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R (R (R Z5432 u27 27) u91 91) u102 102),Z811,Z811⟩,⟨(R u100 Z1845 100),(R Z6454 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z297 u102 102),Z4665,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1060,Z5564,Z1060,Z1060⟩,⟨(R u100 Z2075 100),Z6888,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3382⟩,⟨⟨(R Z461 u12 12),Z5044,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1219 84),Z5784,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2384 126),Z7197,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3800⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5323 u27 27) u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1542 126),Z6058,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2612 u116 116),Z4275⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4535 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,(R (R (R Z5462 u27 27) u91 91) u102 102),Z873,Z873⟩,⟨Z1883,(R Z6542 u28 28),Z1883,Z1883⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z322 71),Z4716,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5623 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6910,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3447⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5209 u27 27) u91 91),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u121 Z1271 121),(R Z5812 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u127 Z2441 127),(R Z7447 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨(R u7 Z710 7),(R Z5366 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z6178,Z1614,Z1614⟩,Z2671,Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4576,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R (R Z5481 u27 27) u91 91),Z909,Z909⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6650 u119 119),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z4956 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1128,(R (R Z5718 u102 102) u107 107),Z1128,Z1128⟩,⟨Z2245,Z6940,Z2245,Z2245⟩,Z3545⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z5258 u102 102),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1338,Z5845,Z1338,Z1338⟩,⟨Z2489,(R Z7646 u28 28),Z2489,Z2489⟩,Z4191⟩,⟨⟨(R u71 Z748 71),(R Z5385 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z6282,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2770 u125 125),(R (R (R Z4334 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4628,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5500 u27 27) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2010 71),(R (R Z6730 u68 68) u119 119),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3317⟩,⟨⟨(R u65 Z418 65),(R Z5012 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5756 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7003,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3651⟩,⟨⟨Z638,Z5293,Z638,Z638⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5982 u68 68),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2544 121),(R Z7821 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4228⟩,⟨⟨(R u76 Z785 76),Z5404,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1740 100),Z6374,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2884,(R (R Z4362 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),Z5410,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1754 100),(R Z6394 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z247,Z4640,Z247,Z247⟩,⟨Z1023,(R Z5512 u107 107),Z1023,Z1023⟩,⟨(R Z2024 u119 119),(R Z6823 u68 68),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3323⟩,⟨⟨(R u65 Z428 65),(R Z5022 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,Z5766,Z1197,Z1197⟩,⟨Z2330,Z7056,Z2330,Z2330⟩,Z3689⟩,⟨⟨Z649,Z5305,Z649,Z649⟩,⟨(R Z1495 u125 125),(R Z6002 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2556,Z4240⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z5437 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z6490 u119 119),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z306 7),Z4679,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,(R Z5604 u102 102),Z1072,Z1072⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨Z473,Z5052,Z473,Z473⟩,⟨Z1224,(R Z5796 u107 107),Z1224,Z1224⟩,⟨Z2401,(R Z7254 u28 28),Z2401,Z2401⟩,Z3824⟩,⟨⟨Z689,Z5336,Z689,Z689⟩,⟨Z1553,Z6086,Z1553,Z1553⟩,Z2632,Z4283⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4545 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R (R Z5468 u27 27) u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1911,(R (R Z6566 u28 28) u119 119),Z1911,Z1911⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z329 71),Z4935,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,Z5638,Z1107,Z1107⟩,⟨Z2185,Z6920,Z2185,Z2185⟩,Z3498⟩,⟨⟨(R u76 Z575 76),(R (R Z5215 u27 27) u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1296,Z5825,Z1296,Z1296⟩,⟨Z2461,(R Z7510 u116 116),Z2461,Z2461⟩,(R Z4086 u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5371 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,Z6206,Z1635,Z1635⟩,Z2719,(R (R Z4316 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4596 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5486 u27 27) u91 91),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1981 7),(R Z6682 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4961 u27 27) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5734 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6957 u116 116),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3551⟩,⟨⟨Z618,(R Z5265 u102 102),Z618,Z618⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5858,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2505 u128 128),(R Z7676 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z4203⟩,⟨⟨Z761,Z5391,Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z6310 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2809 126),(R (R Z4344 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4400,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,(R (R Z5421 u27 27) u91 91),Z799,Z799⟩,⟨(R Z1788 u36 36),Z6422,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2925 u116 116) u119 119) u128 128)⟩,⟨⟨Z269,Z4652,Z269,Z269⟩,⟨Z1046,Z5544,Z1046,Z1046⟩,⟨(R Z2053 u36 36),(R (R Z6843 u28 28) u68 68),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3353⟩,⟨⟨Z440,(R Z5027 u107 107),Z440,Z440⟩,⟨(R Z1207 u20 20),Z5774,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2342 u125 125),Z7070,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3727⟩,⟨⟨Z653,(R (R (R Z5316 u27 27) u91 91) u102 102),Z653,Z653⟩,⟨(R Z1499 u125 125),(R Z6018 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z5441 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z6510,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z315 7),Z4695,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5612,Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z6897,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425⟩,⟨⟨(R u76 Z480 76),(R Z5199 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1228,(R Z5800 u107 107),Z1228,Z1228⟩,⟨(R Z2426 u63 63),Z7301,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3868⟩,⟨⟨Z700,(R Z5343 u107 107),Z700,Z700⟩,⟨(R u127 Z1583 127),Z6122,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2661 u116 116) u119 119),Z4291⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4560,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5473 u27 27) u91 91) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1921 u102 102),Z6614,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z333 71),Z4945,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1118,Z5644,Z1118,Z1118⟩,⟨Z2194,Z6925,Z2194,Z2194⟩,Z3505⟩,⟨⟨(R u76 Z584 76),(R (R Z5219 u27 27) u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5835,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7595 u28 28) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4100⟩,⟨⟨(R u71 Z733 71),Z5377,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u128 128),(R Z6226 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z4325 u27 27) u91 91) u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4612 u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R (R Z5491 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1990 7),(R Z6698 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4977,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5741 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2284 76),Z6977,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3632⟩,⟨⟨Z626,Z5272,Z626,Z626⟩,⟨(R u84 Z1438 84),(R Z5954 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2512 57),(R Z7749 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4212 u102 102)⟩,⟨⟨Z774,Z5395,Z774,Z774⟩,⟨(R u65 Z1704 65),Z6338,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826,(R (R Z4352 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z803 76),(R (R Z5425 u27 27) u91 91),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1794 100),(R Z6442 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z290,Z4659,Z290,Z290⟩,⟨Z1054,Z5560,Z1054,Z1054⟩,⟨Z2064,Z6885,Z2064,Z2064⟩,Z3372⟩,⟨⟨Z458,Z5040,Z458,Z458⟩,⟨(R u84 Z1213 84),Z5779,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2347 u125 125),Z7147,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3756⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5320 u27 27) u91 91),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1536 126),Z6038,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2608 u116 116),Z4264⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4528 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R (R (R Z5458 u27 27) u91 91) u102 102),Z859,Z859⟩,⟨Z1876,(R Z6526 u116 116),Z1876,Z1876⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z319 71),Z4704,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5620 u107 107),Z1088,Z1088⟩,⟨Z2145,Z6901,Z2145,Z2145⟩,Z3443⟩,⟨⟨Z485,Z5204,Z485,Z485⟩,⟨(R u57 Z1245 57),(R Z5805 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2431,(R (R Z7360 u28 28) u116 116),Z2431,Z2431⟩,Z3955⟩,⟨⟨Z704,Z5350,Z704,Z704⟩,⟨(R u127 Z1595 127),Z6146,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2665 u119 119),Z4298⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4571,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5477 u27 27) u91 91) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,Z6638,Z1928,Z1928⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z337 7),Z4949,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1125,(R (R Z5708 u102 102) u107 107),Z1125,Z1125⟩,⟨(R Z2213 u171 171),Z6935,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3521⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5238 u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1331,Z5841,Z1331,Z1331⟩,⟨Z2484,(R Z7622 u119 119),Z2484,Z2484⟩,Z4112⟩,⟨⟨(R u71 Z742 71),(R Z5382 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z6258,Z1659,Z1659⟩,(R (R Z2766 u119 119) u125 125),(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4616 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5496 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),(R Z6719 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4986,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5750 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z6986,Z2295,Z2295⟩,Z3645⟩,⟨⟨Z632,(R Z5283 u107 107),Z632,Z632⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5970 u68 68),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2538 121),(R (R Z7753 u28 28) u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4223⟩,⟨⟨Z782,Z5400,Z782,Z782⟩,⟨Z1729,Z6358,Z1729,Z1729⟩,Z2848,(R (R Z4359 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4436 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z5433 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1846 100),Z6466,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z298 u102 102),Z4666,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1062,Z5570,Z1062,Z1062⟩,⟨Z2076,Z6889,Z2076,Z2076⟩,Z3384⟩,⟨⟨(R Z462 u12 12),Z5045,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1220 84),Z5786,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2386 126),(R Z7250 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3818⟩,⟨⟨Z679,(R (R Z5324 u27 27) u91 91),Z679,Z679⟩,⟨(R u126 Z1544 126),(R Z6062 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2613,Z4276⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4536 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z881,(R (R (R Z5464 u27 27) u91 91) u107 107),Z881,Z881⟩,⟨Z1885,(R Z6546 u28 28),Z1885,Z1885⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z324 71),Z4724,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5630,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6915 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5211 u27 27) u91 91) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5814 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2443 127),(R Z7448 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R (R Z4064 u27 27) u91 91)⟩,⟨⟨(R u7 Z713 7),(R Z5367 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6182,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2677,Z4304⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4580,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R (R Z5482 u27 27) u91 91),Z915,Z915⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6658,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R (R Z5720 u102 102) u107 107),Z1129,Z1129⟩,⟨Z2248,Z6941,Z2248,Z2248⟩,Z3546⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5259 u102 102) u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1339,Z5848,Z1339,Z1339⟩,⟨Z2498,(R (R Z7650 u28 28) u116 116),Z2498,Z2498⟩,Z4192⟩,⟨⟨(R u71 Z749 71),(R Z5386 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R Z6286 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2771 u119 119) u125 125),(R (R (R Z4335 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4631,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R Z5501 u27 27) u91 91),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u71 Z2012 71),(R (R Z6754 u28 28) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3318⟩,⟨⟨(R u65 Z421 65),Z5014,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5758 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7010,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3663⟩,⟨⟨Z641,Z5294,Z641,Z641⟩,⟨Z1475,(R Z5986 u68 68),Z1475,Z1475⟩,⟨(R u121 Z2547 121),(R Z7822 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4231⟩,⟨⟨Z787,Z5405,Z787,Z787⟩,⟨(R u100 Z1741 100),Z6378,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2885,(R (R Z4363 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4388 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),Z5412,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1763 u102 102),(R Z6398 u119 119),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z265,Z4644,Z265,Z265⟩,⟨Z1028,Z5519,Z1028,Z1028⟩,⟨Z2030,(R (R Z6839 u28 28) u68 68),Z2030,Z2030⟩,Z3326⟩,⟨⟨(R u65 Z430 65),(R Z5023 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1202,Z5768,Z1202,Z1202⟩,⟨Z2332,(R Z7058 u28 28),Z2332,Z2332⟩,Z3691⟩,⟨⟨Z650,Z5308,Z650,Z650⟩,⟨(R Z1496 u125 125),(R Z6006 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2560,Z4243⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4455,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z5438 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z6494 u28 28),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z308 7),Z4683,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1073,(R Z5606 u102 102),Z1073,Z1073⟩,⟨(R u57 Z2095 57),Z6894,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413⟩,⟨⟨(R u76 Z477 76),Z5054,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1225 84),(R Z5797 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2402,Z7295,Z2402,Z2402⟩,Z3825⟩,⟨⟨Z690,Z5338,Z690,Z690⟩,⟨Z1555,(R Z6094 u116 116),Z1555,Z1555⟩,Z2655,Z4284⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4548 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R (R Z5469 u27 27) u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1914,Z6570,Z1914,Z1914⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4937 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5639,Z1108,Z1108⟩,⟨Z2186,Z6921,Z2186,Z2186⟩,Z3500⟩,⟨⟨(R u76 Z578 76),(R (R Z5216 u27 27) u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5826,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2463,(R Z7520 u116 116),Z2463,Z2463⟩,(R Z4088 u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z5373 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z6214,Z1637,Z1637⟩,Z2735,(R (R Z4318 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4600 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z943 u27 27),(R (R Z5488 u27 27) u91 91),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1984 7),(R Z6686 u119 119),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z4962 u27 27) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5736 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2279 100),Z6965,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3610⟩,⟨⟨Z620,(R Z5266 u102 102),Z620,Z620⟩,⟨(R u84 Z1435 84),Z5860,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2506 u128 128),(R Z7691 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z4204⟩,⟨⟨Z768,Z5392,Z768,Z768⟩,⟨(R u65 Z1700 65),Z6314,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2813 126),(R (R Z4346 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4403,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,(R (R (R Z5422 u27 27) u91 91) u107 107),Z800,Z800⟩,⟨(R Z1790 u36 36),Z6430,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R Z2926 u116 116) u119 119) u128 128)⟩,⟨⟨Z270,Z4654,Z270,Z270⟩,⟨Z1049,Z5549,Z1049,Z1049⟩,⟨(R Z2055 u36 36),(R (R (R Z6846 u28 28) u68 68) u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3355⟩,⟨⟨Z446,Z5034,Z446,Z446⟩,⟨(R u84 Z1209 84),Z5775,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2344 u125 125),Z7076,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3729⟩,⟨⟨Z654,(R (R Z5317 u27 27) u91 91),Z654,Z654⟩,⟨(R u126 Z1530 126),(R (R Z6022 u68 68) u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4255 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4516 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5454 u27 27) u91 91) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6514,Z1871,Z1871⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z316 7),Z4696,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5615,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6898,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427⟩,⟨⟨(R u76 Z481 76),Z5201,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1232,(R Z5802 u107 107),Z1232,Z1232⟩,⟨(R Z2427 u63 63),Z7302,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3898⟩,⟨⟨Z701,Z5346,Z701,Z701⟩,⟨(R u127 Z1588 127),Z6126,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2662 u116 116) u119 119),Z4292⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u102 102),(R Z6622 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z334,Z4946,Z334,Z334⟩,⟨Z1121,Z5645,Z1121,Z1121⟩,⟨Z2196,Z6926,Z2196,Z2196⟩,Z3506⟩,⟨⟨(R u76 Z585 76),(R (R Z5220 u27 27) u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1317,Z5838,Z1317,Z1317⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z7596 u28 28) u119 119),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4103⟩,⟨⟨(R u71 Z736 71),Z5378,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u128 128),Z6242,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z4327 u27 27) u91 91) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4613 u107 107),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z969 u91 91),(R (R Z5492 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1992 7),(R Z6702 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z386 u68 68),(R Z4982 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u7 Z1148 7),(R Z5744 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2285 100),Z6978,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3633⟩,⟨⟨Z628,Z5275,Z628,Z628⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5958 u68 68),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 Z2515 57),(R Z7750 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4215⟩,⟨⟨Z778,Z5397,Z778,Z778⟩,⟨Z1712,(R Z6342 u116 116),Z1712,Z1712⟩,Z2828,(R (R Z4354 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4416,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,(R (R Z5428 u27 27) u91 91),Z804,Z804⟩,⟨(R u100 Z1797 100),(R Z6446 u119 119),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z295 u102 102),Z4660,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1056,Z5561,Z1056,Z1056⟩,⟨(R u100 Z2073 100),Z6886,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3373⟩,⟨⟨Z459,Z5042,Z459,Z459⟩,⟨(R u84 Z1215 84),Z5780,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 Z2377 126),Z7158,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3793⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5321 u27 27) u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1539 126),Z6046,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2610 u116 116),(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4531 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R (R Z5459 u27 27) u91 91) u102 102),Z864,Z864⟩,⟨Z1877,(R Z6530 u119 119),Z1877,Z1877⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z320 71),Z4711,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5621 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2151,Z6902,Z2151,Z2151⟩,Z3445⟩,⟨⟨Z491,Z5205,Z491,Z491⟩,⟨(R u121 Z1268 121),(R Z5808 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u127 Z2435 127),Z7428,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z4056⟩,⟨⟨Z705,(R Z5363 u102 102),Z705,Z705⟩,⟨(R Z1600 u91 91),Z6150,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2667,Z4299⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5478 u27 27) u91 91) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,Z6642,Z1931,Z1931⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),Z4950,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1126,(R Z5710 u102 102),Z1126,Z1126⟩,⟨Z2242,Z6938,Z2242,Z2242⟩,Z3522⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5243,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1336,Z5843,Z1336,Z1336⟩,⟨Z2485,Z7637,Z2485,Z2485⟩,Z4113⟩,⟨⟨(R u71 Z745 71),(R Z5383 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z6262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2767 u119 119) u125 125),(R (R Z4331 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4624,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5497 u27 27) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1997 7),(R Z6720 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4989,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5754 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z6990 u116 116),Z2310,Z2310⟩,Z3647⟩,⟨⟨Z635,Z5290,Z635,Z635⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5974 u68 68),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z7763 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4224⟩,⟨⟨(R Z783 u12 12),Z5401,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1734 u36 36),Z6366,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2850 u63 63),(R (R Z4360 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1849 100),Z6474,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z302 7),Z4667,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,Z5575,Z1064,Z1064⟩,⟨(R Z2080 u102 102),Z6890,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3385⟩,⟨⟨(R u76 Z467 76),Z5047,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1221 84),(R Z5789 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2390 126),(R Z7251 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3821⟩,⟨⟨Z680,(R (R Z5325 u27 27) u91 91),Z680,Z680⟩,⟨(R u126 Z1545 126),Z6070,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2619,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4539 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R (R Z5465 u27 27) u91 91),Z882,Z882⟩,⟨Z1897,(R Z6550 u28 28),Z1897,Z1897⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z4922 u27 27) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5633,Z1103,Z1103⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6916 u119 119),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨(R Z519 u27 27),(R (R Z5212 u27 27) u91 91),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1280 121),Z5817,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2449 u107 107),(R Z7478 u119 119),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4072⟩,⟨⟨(R u7 Z714 7),(R Z5368 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6190,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2689 u20 20) u36 36),Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4581,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R (R Z5483 u27 27) u91 91),Z917,Z917⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6666 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z4958 u27 27) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R (R Z5722 u102 102) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R Z6944 u116 116),Z2254,Z2254⟩,Z3547⟩,⟨⟨Z599,(R Z5261 u102 102),Z599,Z599⟩,⟨Z1340,Z5850,Z1340,Z1340⟩,⟨(R Z2501 u128 128),Z7661,(R Z2501 u128 128),(R Z2501 u128 128)⟩,(R (R Z4195 u27 27) u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z5387 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z6294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2800 126),(R (R (R Z4336 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4632,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z5503 u27 27) u91 91),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z6767 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319⟩,⟨⟨(R u65 Z422 65),Z5016,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1177 u119 119),(R Z5759 u107 107),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7016,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3665⟩,⟨⟨Z644,Z5296,Z644,Z644⟩,⟨Z1484,(R (R Z5990 u28 28) u68 68),Z1484,Z1484⟩,⟨(R u121 Z2548 121),(R (R Z7842 u116 116) u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4232⟩,⟨⟨Z788,Z5406,Z788,Z788⟩,⟨Z1746,Z6382,Z1746,Z1746⟩,Z2888,(R (R Z4364 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4392,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),Z5413,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z267,Z4650,Z267,Z267⟩,⟨Z1032,(R Z5540 u102 102),Z1032,Z1032⟩,⟨Z2044,(R (R Z6841 u28 28) u68 68),Z2044,Z2044⟩,Z3351⟩,⟨⟨(R u65 Z431 65),(R Z5024 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),Z5771,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2334,Z7062,Z2334,Z2334⟩,Z3696⟩,⟨⟨Z651,Z5310,Z651,Z651⟩,⟨(R Z1497 u125 125),(R Z6010 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2576,Z4244⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R Z5439 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6502,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z309 7),Z4684,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,(R Z5608 u107 107),Z1074,Z1074⟩,⟨(R u121 Z2115 121),Z6895,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3422⟩,⟨⟨(R u76 Z478 76),(R (R Z5193 u27 27) u91 91),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1226 84),(R Z5798 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2403,(R Z7297 u28 28),Z2403,Z2403⟩,Z3854⟩,⟨⟨Z691,(R Z5341 u102 102),Z691,Z691⟩,⟨Z1556,(R Z6098 u119 119),Z1556,Z1556⟩,Z2659,Z4287⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4554 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R Z5470 u27 27) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1919 u102 102),Z6574,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z331 71),Z4942,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,Z5640,Z1112,Z1112⟩,⟨Z2187,(R Z6922 u28 28),Z2187,Z2187⟩,Z3501⟩,⟨⟨(R u76 Z579 76),(R (R Z5217 u27 27) u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5829,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2472,(R (R Z7529 u28 28) u116 116),Z2472,Z2472⟩,Z4092⟩,⟨⟨(R u7 Z723 7),Z5374,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z6218,Z1638,Z1638⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4319 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4603 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z944 84),(R (R Z5489 u27 27) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1986 7),Z6690,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z4963 u27 27) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5738 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2281 76),Z6975,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3611⟩,⟨⟨Z621,(R Z5268 u107 107),Z621,Z621⟩,⟨(R u76 Z1436 76),Z5864,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2507,(R (R Z7695 u28 28) u116 116),Z2507,Z2507⟩,(R Z4210 u102 102)⟩,⟨⟨Z772,Z5393,Z772,Z772⟩,⟨(R u65 Z1701 65),Z6318,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2816 126),(R (R Z4347 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4404,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z801 76),(R (R Z5423 u27 27) u91 91),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,Z6434,Z1791,Z1791⟩,(R (R Z2928 u119 119) u128 128)⟩,⟨⟨Z285,Z4655,Z285,Z285⟩,⟨Z1051,(R Z5552 u107 107),Z1051,Z1051⟩,⟨(R u100 Z2061 100),(R (R (R Z6847 u28 28) u68 68) u119 119),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3357⟩,⟨⟨Z447,Z5036,Z447,Z447⟩,⟨Z1210,Z5776,Z1210,Z1210⟩,⟨(R Z2345 u125 125),(R Z7081 u119 119),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3750⟩,⟨⟨Z657,(R (R (R Z5318 u27 27) u91 91) u107 107),Z657,Z657⟩,⟨(R u126 Z1533 126),(R (R Z6026 u68 68) u119 119),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4520 u102 102) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5455 u27 27) u91 91) u102 102) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z6518,Z1873,Z1873⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z317 7),Z4699,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5618 u107 107),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z6899 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3428⟩,⟨⟨(R u76 Z482 76),Z5202,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1235,(R Z5803 u107 107),Z1235,Z1235⟩,⟨Z2429,Z7336,Z2429,Z2429⟩,Z3911⟩,⟨⟨Z702,Z5348,Z702,Z702⟩,⟨(R u127 Z1589 127),(R Z6130 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2663 u116 116),Z4295⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5475 u27 27) u91 91) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1923,(R Z6626 u119 119),Z1923,Z1923⟩,Z3071⟩,⟨⟨(R u7 Z335 7),Z4947,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1123,Z5648,Z1123,Z1123⟩,⟨Z2198,(R Z6931 u119 119),Z2198,Z2198⟩,Z3517⟩,⟨⟨(R u76 Z588 76),Z5233,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1319,Z5839,Z1319,Z1319⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7612,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4104⟩,⟨⟨(R u71 Z739 71),Z5379,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u128 128),Z6246,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2755,(R (R (R Z4328 u27 27) u91 91) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4614 u107 107),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z997 84),(R (R Z5494 u27 27) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),(R (R Z6710 u116 116) u119 119),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z387,Z4983,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5745 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6979,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3642⟩,⟨⟨Z629,(R Z5277 u107 107),Z629,Z629⟩,⟨Z1447,(R Z5962 u68 68),Z1447,Z1447⟩,⟨(R u57 Z2518 57),(R Z7751 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4216⟩,⟨⟨(R Z779 u12 12),Z5398,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1717,Z6350,Z1717,Z1717⟩,Z2832,(R (R Z4356 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4427 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,(R (R Z5429 u27 27) u91 91),Z808,Z808⟩,⟨(R Z1817 u107 107),Z6450,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z296 u102 102),Z4664,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1058,Z5563,Z1058,Z1058⟩,⟨(R u100 Z2074 100),Z6887,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3375⟩,⟨⟨Z460,Z5043,Z460,Z460⟩,⟨Z1217,Z5781,Z1217,Z1217⟩,⟨(R u126 Z2380 126),(R Z7178 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3799⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5322 u27 27) u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1541 126),Z6054,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2611,(R Z4272 u102 102)⟩⟩,⟨⟨⟨Z35,(R Z4532 u102 102),Z35,Z35⟩,⟨Z869,(R (R (R Z5461 u27 27) u91 91) u102 102),Z869,Z869⟩,⟨Z1879,(R Z6538 u28 28),Z1879,Z1879⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z321 71),Z4712,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5622 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6905,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3446⟩,⟨⟨Z493,Z5206,Z493,Z493⟩,⟨(R u121 Z1270 121),(R Z5809 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u127 Z2437 127),Z7429,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z4060⟩,⟨⟨(R u7 Z707 7),(R (R Z5364 u102 102) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z6162 u116 116),Z1606,Z1606⟩,Z2668,Z4300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,(R (R (R Z5479 u27 27) u91 91) u107 107),Z908,Z908⟩,⟨Z1937,(R Z6646 u116 116),Z1937,Z1937⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4955 u27 27) u91 91) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1127,(R Z5715 u102 102),Z1127,Z1127⟩,⟨Z2243,Z6939,Z2243,Z2243⟩,Z3524⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5245,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1337,Z5844,Z1337,Z1337⟩,⟨Z2487,(R Z7641 u116 116),Z2487,Z2487⟩,Z4116⟩,⟨⟨(R u71 Z746 71),(R Z5384 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z6278,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2769 u119 119) u125 125),(R (R Z4332 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4627,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5499 u27 27) u91 91),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u71 Z2007 71),(R Z6725 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u65 Z415 65),(R Z5010 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5755 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6999 u28 28) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3649⟩,⟨⟨Z637,Z5292,Z637,Z637⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5978 u68 68),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R (R (R Z7768 u28 28) u116 116) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4227⟩,⟨⟨(R Z784 u12 12),Z5403,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1735 u36 36),Z6370,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2851 u63 63),(R (R Z4361 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4448,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R Z5435 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1855 100),Z6478,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z304 7),Z4668,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,Z5584,Z1067,Z1067⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,Z3386⟩,⟨⟨(R u76 Z469 76),Z5048,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1222,(R Z5791 u107 107),Z1222,Z1222⟩,⟨(R u126 Z2393 126),(R Z7252 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3822⟩,⟨⟨Z682,(R Z5331 u107 107),Z682,Z682⟩,⟨(R u126 Z1546 126),Z6074,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2620,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4543 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z884,(R (R Z5466 u27 27) u91 91),Z884,Z884⟩,⟨Z1908,(R Z6554 u28 28),Z1908,Z1908⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z326 71),Z4931,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1104,Z5635,Z1104,Z1104⟩,⟨Z2164,Z6917,Z2164,Z2164⟩,Z3472⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1282 u91 91),Z5821,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2454,(R Z7482 u119 119),Z2454,Z2454⟩,(R Z4080 u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z5369 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6194 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R Z2690 u20 20) u36 36),Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4584,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5484 u27 27) u91 91),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6670 u119 119),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z4959 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R (R Z5723 u102 102) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6945 u119 119),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3548⟩,⟨⟨Z609,(R Z5262 u102 102),Z609,Z609⟩,⟨(R u84 Z1431 84),Z5853,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2503 u128 128),Z7673,(R Z2503 u128 128),(R Z2503 u128 128)⟩,(R (R Z4196 u27 27) u91 91)⟩,⟨⟨Z754,(R Z5388 u107 107),Z754,Z754⟩,⟨(R u65 Z1694 65),Z6298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2803 126),(R (R Z4340 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4635,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z5504 u27 27) u91 91),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z6781 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321⟩,⟨⟨(R u65 Z424 65),Z5018,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5761,Z1182,Z1182⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7025 u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3666⟩,⟨⟨Z646,Z5298,Z646,Z646⟩,⟨Z1485,(R Z5994 u68 68),Z1485,Z1485⟩,(R u121 Z2550 121),Z4236⟩,⟨⟨(R u76 Z790 76),Z5408,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1752 100),Z6386,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2897,Z4372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28182 ok28182)
