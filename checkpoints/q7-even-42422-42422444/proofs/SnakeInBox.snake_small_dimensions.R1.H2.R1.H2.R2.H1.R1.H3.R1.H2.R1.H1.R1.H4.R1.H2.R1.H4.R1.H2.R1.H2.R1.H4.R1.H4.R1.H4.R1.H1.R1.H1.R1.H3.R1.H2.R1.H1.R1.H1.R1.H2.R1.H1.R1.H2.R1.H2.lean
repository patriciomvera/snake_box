import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981886982677020730) (lf 57349) (lf 57349)) (node (lf 15637733541) (lf 8412670159695316156468) (lf 15637733541) (lf 15637733541)) (node (lf 99740291179273090748661770) (lf 9150566962934502342742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324271) (lf 9395961868) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81000834017446539126980612) (lf 774702705905336344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 117659958689846) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 16845438984) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 1071953475720118320) (lf 2056413) (lf 2056413))) (node (node (lf 84023517546408279848181766) (lf 8412670144302153367576) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814563866) (lf 7527172407557188288576) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 532511) (lf 954857687458938924) (lf 532511) (lf 532511)) (node (lf 46734412161093) (lf 9150548940839411433544) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1103509463866605616) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 1335435) (lf 954873077803057159) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 8486529193584326639668) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 123159932829786) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 12751192084) (lf 2056437) (lf 2056437))) (node (node (lf 1695889) (lf 9150395792063801491480) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 12214681654) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 1130488178260787212) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303889002688) (lf 15570108504) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1677910037) (lf 1008889886529028120) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 8043735284817523802176) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 16443015204) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 11208532131) (lf 1026915280154820652) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 8265096220299510841420) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 16846274670) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 1026940571136852058) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 102266795671606) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 126458870415456) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 10067050518) (lf 2007269) (lf 2007269))) (node (node (lf 401425) (lf 102264782405656) (lf 401425) (lf 401425)) (node (lf 12282388643) (lf 7822338323837052616762) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 137998775795732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 6107127827) (lf 8043591158634331406380) (lf 6107127827) (lf 6107127827)) (node (lf 106115691372703) (lf 8412724209487914467392) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025162911) (lf 1103489671985922086) (lf 123710025162911) (lf 123710025162911)) (lf 3522881)) (node (node (lf 12148056227) (lf 7084387492795500675124) (lf 12148056227) (lf 12148056227)) (node (lf 117661570236610) (lf 126457528238156) (lf 117661570236610) (lf 117661570236610)) (node (lf 66527500755045) (lf 1130525565817438282) (lf 66527500755045) (lf 66527500755045)) (lf 3219847))) (node (node (node (lf 10268844169) (lf 15435874311) (lf 10268844169) (lf 10268844169)) (node (lf 846771849111306380) (lf 109963377180726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396576851988690042896) (lf 1032298) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781975) (lf 130852890460196) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 8265042148516679974936) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8265123232001670463546) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 138004682096660) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 253979) (lf 900814490588217388) (lf 253979) (lf 253979)) (node (lf 140750441922748) (lf 918844282260521032) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942032) (lf 134701583630378) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391829)) (node (node (lf 1368103) (lf 7896107282434980642868) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123517960) (lf 8412724220483030745172) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960523) (lf 9126969352) (lf 7449960523) (lf 7449960523)) (lf 1026919677798285319)))) (node (node (node (node (lf 548869) (lf 12482723851) (lf 548869) (lf 548869)) (node (lf 11879620745) (lf 9150539922645040398388) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 9150593984532266614870) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 10066509844) (lf 16040902862) (lf 16040902862))) (node (node (lf 918813498284261508) (lf 6715425574329711493144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 1130514566271811592) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 122058542137406) (lf 2105533) (lf 2105533))) (node (node (lf 100615985504407) (lf 954846692342661144) (lf 100615985504407) (lf 100615985504407)) (node (lf 102816351084699) (lf 8265042170506912530496) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 1130507970409906202) (lf 122610245066907) (lf 122610245066907)) (lf 3260715)) (node (node (lf 794649) (lf 963864885371519020) (lf 794649) (lf 794649)) (node (lf 97926090784102505085681668) (lf 123158724870216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 16443277380) (lf 7047258181) (lf 7047258181)) (lf 3391845))) (node (node (node (lf 1597603) (lf 1026932874555457612) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 1035926878798266420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301325) (lf 1026940570264436826) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 720916) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 7527091320773662916632) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 1116992771602710582) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 1130496974353940492) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 130857453863016) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 1026904285038542872) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956087) (lf 116561118134336) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 1130514568150859812) (lf 69825498701915) (lf 69825498701915)) (lf 3359035)) (node (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 8265105227498765598796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012188368994) (lf 138001460691006) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3424627))) (node (node (node (lf 13221798021) (lf 14630469643) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 7822284278442500816950) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 15033417824) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 747682206444732442) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 7527136356769936703512) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 8486421110491804434490) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134423) (lf 137999849668628) (lf 14430134423) (lf 14430134423)) (lf 3178765)) (node (node (lf 120409073868947) (lf 100067101294636) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299327662) (lf 1008911878103760960) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008928926708973726) (lf 134701315194918) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227973)) (node (node (lf 125906229436579) (lf 102266661453876) (lf 125906229436579) (lf 125906229436579)) (node (lf 126458200178882) (lf 13691240524) (lf 126458200178882) (lf 126458200178882)) (node (lf 1621353597059760200) (lf 1130525566220091472) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408255))) (node (node (node (lf 900803498022609028) (lf 868363) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288719399) (lf 8412634131997808754742) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 137997836255240) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264484952) (lf 107763280150566) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3556941843) (lf 9150485864056349065240) (lf 3556941843) (lf 3556941843)) (node (lf 11437512780695877238806) (lf 981886981804605498) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 1130496975025029142) (lf 66526963769429) (lf 66526963769429)) (lf 3391773)) (node (node (lf 2080595991) (lf 8412634126500250615852) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8043735289215570313288) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 1130531061228175402) (lf 140752589668560) (lf 140752589668560)) (lf 3359063)) (node (node (lf 10847144912193109417990) (lf 9150485879449511854132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15638077641) (lf 1026937270387376212) (lf 15638077641) (lf 15638077641)) (node (lf 61030076604459) (lf 114358336749576) (lf 61030076604459) (lf 61030076604459)) (lf 12080734260)))) (node (node (node (node (lf 548883) (lf 954868679756480519) (lf 548883) (lf 548883)) (node (lf 96768164659336) (lf 8412697181293080428596) (lf 96768164659336) (lf 96768164659336)) (node (lf 981897982089117834) (lf 126458199326806) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 84668301131796) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385031) (lf 7527082313574408159256) (lf 385031) (lf 385031)) (node (lf 11215908654132681342992) (lf 123157516910646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 137997836812296) (lf 14295916739) (lf 14295916739)) (node (lf 1153058959936684220) (lf 130855037943876) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224218816401005428890) (lf 7822338327135587500096) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 137999044771866) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244337)) (node (node (lf 4362280977) (lf 8265123224305089069100) (lf 4362280977) (lf 4362280977)) (node (lf 117111747289283) (lf 9150611991234194735176) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 16443375696) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 963886874261880839) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 1116991672091082804) (lf 102816082649251) (lf 102816082649251)) (node (lf 990906280989769868) (lf 119855224012890) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056419) (lf 104459510726676) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 8043645209526441345082) (lf 3959857203) (lf 3959857203)) (node (lf 134155184283858) (lf 1130507969470382092) (lf 134155184283858) (lf 134155184283858)) (node (lf 3318163) (lf 999903577189843006) (lf 3318163) (lf 3318163))) (node (node (lf 5972893705) (lf 126454038577176) (lf 5972893705) (lf 5972893705)) (node (lf 69823216705567) (lf 963875880487796800) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 1130525563267301412) (lf 69825364451407) (lf 69825364451407)) (lf 3506491)) (node (node (lf 8338730055520019054755) (lf 6863008549512073887796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 8412724216084984234060) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577798375) (lf 1130534361105285182) (lf 16577798375) (lf 16577798375)) (lf 3375481))) (node (node (node (lf 319495) (lf 119856096591962) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 8412580088802280210486) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1117018059967381604) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 114359544709146) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 8486367048604578218008) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856916) (lf 7896161328929044070458) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553951382) (lf 2007060) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162383)) (node (node (lf 981886983751221386) (lf 837764095804915756) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 860289795624386718) (lf 126456722931776) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 1103512761730449446) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 12148056197) (lf 7822284277342989189172) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 117661971955796) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257893) (lf 134705744511064) (lf 15638257893) (lf 15638257893)) (lf 3539327))) (node (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 8412670160794827784246) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 1130493675550572552) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284712) (lf 122056931524646) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 46732801155093) (lf 8265060162915189489688) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 125356808634426) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865689) (lf 1130507970141470742) (lf 66526426865689) (lf 66526426865689)) (lf 3244321)) (node (node (lf 6375596055) (lf 918828890439909420) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 116561655005256) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1130507971886301232) (lf 7181475939) (lf 7181475939)) (lf 3342681)) (node (node (lf 15503515811) (lf 8265060178308352278580) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 126458065109076) (lf 128107132035209) (lf 128107132035209)) (node (lf 876589) (lf 675616911396077580) (lf 876589) (lf 876589)) (lf 864791188308672523)))) (node (node (node (node (lf 1204357) (lf 12885426183) (lf 1204357) (lf 1204357)) (node (lf 127555161342088) (lf 8412724202890844700724) (lf 127555161342088) (lf 127555161342088)) (node (lf 44535388921869) (lf 14362329174) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 11408850964) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 8264952076524132401176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369129474381430800) (lf 125356540198966) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134419) (lf 1103512759717183496) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 122059750096976) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 963870386017198226) (lf 119856968712216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107373) (lf 918839884214009920) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 1103473179177041956) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 2617548835) (lf 1008900881645305900) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 109959619362888) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 16443490398) (lf 128108474179749) (lf 128108474179749)) (lf 3539307))) (node (node (node (lf 2483200005) (lf 14227767307) (lf 2483200005) (lf 2483200005)) (node (lf 837764100167843978) (lf 8043618185729653817398) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 1026943867457142880) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 84672461881366) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 7896044216647034552344) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 105565599039546) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 134699570364428) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 1044957166320730200) (lf 3547567) (lf 3547567))) (node (node (lf 10268885128) (lf 136349643374616) (lf 10268885128) (lf 10268885128)) (node (lf 96114251527134608588390430) (lf 8412697187890150195264) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195735) (lf 1130500274633703462) (lf 123710025195735) (lf 123710025195735)) (lf 3350935)) (node (node (lf 55528894275589) (lf 8412535051706494795828) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503843529) (lf 1008918475173527628) (lf 15503843529) (lf 15503843529)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015)) (lf 3473785))) (node (node (node (lf 9740205138888510980100) (lf 125353654567012) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 7527172402059630149686) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 15435907174) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 909811793030365210) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 864774699795087384) (lf 1812111379) (lf 1812111379)) (node (lf 134153036538034) (lf 954865384040333370) (lf 134153036538034) (lf 134153036538034)) (node (lf 48934106603545) (lf 138002668584980) (lf 48934106603545) (lf 48934106603545)) (lf 3293455)) (node (node (lf 1812111373) (lf 9150449846254446313516) (lf 1812111373) (lf 1812111373)) (node (lf 106115691421873) (lf 12885934144) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510288977) (lf 16845717546) (lf 6510288977) (lf 6510288977)) (lf 3244369)) (node (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 8412697198885266473044) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016101) (lf 1103512765488545886) (lf 16712016101) (lf 16712016101)) (lf 11543085063))) (node (node (node (lf 1663115) (lf 7379472332187444281368) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 954863185017077814) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 1130496974085505032) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200461544) (lf 127554758180906) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 47832447000599) (lf 9150503878454858579992) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 102263037968442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 1130525562327777302) (lf 66526426767385) (lf 66526426767385)) (lf 3162407)) (node (node (lf 14966579355) (lf 8486457131592242069548) (lf 14966579355) (lf 14966579355)) (node (lf 1859779) (lf 8265105225299742343240) (lf 1859779) (lf 1859779)) (node (lf 15369789603) (lf 1130517867491098672) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 127005875364007) (lf 918833288486420532) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 1117009264277127252) (lf 58829979623499) (lf 58829979623499)) (node (lf 1639368545190641708) (lf 84671790792716) (lf 1639368545190641708) (lf 1639368545190641708)) (lf 864793387331960843))))) (node (node (node (node (node (lf 90117) (lf 1026922978950807610) (lf 90117) (lf 90117)) (node (lf 11879637129) (lf 8486457135990288580660) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385855918090) (lf 8412724221582542372950) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 127552744914956) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 963870384271835190) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1130507969201946632) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 107764890763326) (lf 2056381) (lf 2056381))) (node (node (lf 84023517546408279781031942) (lf 954846691000483864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 7822320312737077985344) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1130500273828397082) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162411)) (node (node (lf 794655) (lf 8043744281021662281772) (lf 794655) (lf 794655)) (node (lf 55530505183301) (lf 119860189937736) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258211) (lf 1130534360165761072) (lf 7047258211) (lf 7047258211)) (lf 3440993))) (node (node (node (lf 1597579) (lf 1008916274136809479) (lf 1597579) (lf 1597579)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 9150593986731289870426) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 13153894420) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 810731504266543128) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 100064014712886) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522516036) (lf 1130493675819008012) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 15972810840) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 123155503644696) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244535) (lf 8265096213702441074752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 16845668388) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867796758692) (lf 1130511271360757822) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 119853881704455) (lf 13221568645) (lf 13221568645)) (node (lf 3288703019) (lf 9150422830154240180278) (lf 3288703019) (lf 3288703019)) (node (lf 7449862223) (lf 15033253984) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 127553416003606) (lf 2007253) (lf 2007253))) (node (node (lf 663569) (lf 9150422813661565763608) (lf 663569) (lf 663569)) (node (lf 12282388627) (lf 7896125300132025040954) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788950) (lf 137999044263956) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3260681)) (node (node (lf 6107389979) (lf 810742498040643628) (lf 6107389979) (lf 6107389979)) (node (lf 105015911309487) (lf 1008911876761583680) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099727) (lf 1130514568285077542) (lf 122610245099727) (lf 122610245099727)) (lf 3547567)) (node (node (lf 15369281699) (lf 7527109350565335220276) (lf 15369281699) (lf 15369281699)) (node (lf 126457663258818) (lf 1035940072937799756) (lf 126457663258818) (lf 126457663258818)) (node (lf 57731273498697) (lf 1130534361910591562) (lf 57731273498697) (lf 57731273498697)) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 15435874315) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 9150485880549023481910) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502292496) (lf 16644030584) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781943) (lf 93469628776486) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 8412616101106624823320) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8412697184591615311930) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106505241) (lf 1130488178931875862) (lf 48934106505241) (lf 48934106505241)) (lf 3293463)) (node (node (lf 253975) (lf 109962706092076) (lf 253975) (lf 253975)) (node (lf 1153027620231151792) (lf 112163608428616) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123709958095056) (lf 138000118513706) (lf 123709958095056) (lf 123709958095056)) (lf 3424597)) (node (node (lf 10846928735012479320070) (lf 8265042163909842763828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399365) (lf 123159530176596) (lf 14027399365) (lf 14027399365)) (node (lf 7449960491) (lf 1071931485487005704) (lf 7449960491) (lf 7449960491)) (lf 1026919677798285323)))) (node (node (node (node (lf 286727) (lf 12483387450) (lf 286727) (lf 286727)) (node (lf 15637815461) (lf 954862085505450036) (lf 15637815461) (lf 15637815461)) (node (lf 8043708269824413548682) (lf 1026938369899003990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902830) (lf 82469277843476) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046280383705464964) (lf 6862999526919656341528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 9150566945342316298294) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 1103496267042521096) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 114362363281476) (lf 2007261) (lf 2007261))) (node (node (lf 118208171548823) (lf 8043744270026546003992) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150620029098) (lf 900825485704495168) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1130511268944838682) (lf 122610245001371) (lf 122610245001371)) (lf 3326251)) (node (node (lf 532497) (lf 117659287601196) (lf 532497) (lf 532497)) (node (lf 97926681115943860034904068) (lf 9150593976835685220424) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047258149) (lf 16845930564) (lf 7047258149) (lf 7047258149)) (lf 3359079))) (node (node (node (lf 873787397950750852) (lf 13690830859) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267569981440010) (lf 12080463924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1035947768177016922) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 14898937876) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 8412535036313332006936) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 7379562422871689527354) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 1130500272888872972) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 8781532989073698357310) (lf 3252619) (lf 3252619))) (node (node (lf 1677893641) (lf 125354526933016) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956079) (lf 9150539929242110165056) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034719) (lf 1103496268921569316) (lf 53332690034719) (lf 53332690034719)) (lf 3391803)) (node (node (lf 12013854883) (lf 94566456573996) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 117661435084876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400238713586335782) (lf 1130525565012131902) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3506547))) (node (node (node (lf 882795696314450053) (lf 14630871130) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3288703013) (lf 7896071254737473241142) (lf 3288703013) (lf 3288703013)) (node (lf 16040730831) (lf 1117015861346893920) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 93468823470106) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 7822284261949826400280) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 918836585679126586) (lf 1482805) (lf 1482805)) (node (lf 16577716439) (lf 138000118136852) (lf 16577716439) (lf 16577716439)) (lf 3195149)) (node (node (lf 837756402512576650) (lf 7084387488397454164012) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299327646) (lf 1026926275271098432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708908190) (lf 137999850078246) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457353)) (node (node (lf 12148121765) (lf 9150422829054728552500) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 8043744303011894837332) (lf 1646665) (lf 1646665)) (node (lf 1621361843598311496) (lf 1103512764549021776) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3441023))) (node (node (node (lf 106507) (lf 1138794) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 112162400469046) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 1130485978969063432) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161192) (lf 111061815083046) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704425491) (lf 900803496814116888) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 123157785346106) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 1130500273559961622) (lf 53332287332377) (lf 53332287332377)) (lf 3490077)) (node (node (lf 4228112411) (lf 918828889097732140) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 140752589652176) (lf 1130534359763107882) (lf 140752589652176) (lf 140752589652176)) (lf 3408215)) (node (node (lf 88859811120685952352403462) (lf 900818889976905780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 125358553464916) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164155175485482) (lf 9127526408) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 98964502642699)))) (node (node (node (node (lf 548899) (lf 954868679756480523) (lf 548899) (lf 548899)) (node (lf 127555161342116) (lf 119858847760436) (lf 127555161342116) (lf 127555161342116)) (node (lf 1679437) (lf 14362165334) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 11006148628) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385055) (lf 7822230218754297856024) (lf 385055) (lf 385055)) (node (lf 1369129474381430828) (lf 9150593966940080570422) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 114362765934666) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782210711) (lf 9150548914451132366872) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227823600260169882) (lf 8265060184905422045248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 1130525562596212762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260721)) (node (node (lf 6510092313) (lf 981879283881033772) (lf 6510092313) (lf 6510092313)) (node (lf 125907840311491) (lf 1026930674659786824) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 16846028880) (lf 128108474425541) (lf 128108474425541)) (lf 3342697))) (node (node (node (lf 2483101701) (lf 963886874261880843) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 7084387493895012302902) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990904631520952460) (lf 136354072559706) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 1071961172301299732) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 819738703521300504) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 8265006138411358617658) (lf 3557187603) (lf 3557187603)) (node (lf 134154714497220) (lf 1130514566540247052) (lf 134154714497220) (lf 134154714497220)) (node (lf 3350935) (lf 1071961172301512766) (lf 3350935) (lf 3350935))) (node (node (lf 10268885128) (lf 9150620972045170425880) (lf 10268885128) (lf 10268885128)) (node (lf 69823216672815) (lf 117660629778496) (lf 69823216672815) (lf 69823216672815)) (node (lf 105784551419033653416149022) (lf 1103509463061299236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522875)) (node (node (lf 1351717) (lf 7084369478396991160372) (lf 1351717) (lf 1351717)) (node (lf 13893181635) (lf 1008918473831350348) (lf 13893181635) (lf 13893181635)) (node (lf 15638257831) (lf 1103496271069052996) (lf 15638257831) (lf 15638257831)) (lf 3408249))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 864791191127326774) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827023) (lf 125352782151780) (lf 1827023) (lf 1827023)) (node (lf 8523800663) (lf 10335485978) (lf 8523800663) (lf 8523800663))) (node (node (lf 936845489248239752) (lf 864774698452910104) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1387137825643986964) (lf 8043735281518988918842) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 2056212) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 8043618172539877081226) (lf 102266124582956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 12885770304) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 1130534359494672422) (lf 53332690018385) (lf 53332690018385)) (lf 3342667)) (node (node (lf 15369412773) (lf 7896071253637961613364) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745221) (lf 9150548947436481200212) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712016103) (lf 134706147213400) (lf 16712016103) (lf 16712016103)) (lf 837753102903230488))) (node (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 954863183674900534) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 1103473177297993736) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410315284712) (lf 127554489745446) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3556941829) (lf 8412634115505134338072) (lf 3556941829) (lf 3556941829)) (node (lf 1107989974220161174) (lf 1026922978078392378) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769417) (lf 1130514567211335702) (lf 66526963769417) (lf 66526963769417)) (lf 3277089)) (node (node (lf 6375858207) (lf 7896161321232462676012) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 9150539933640156676168) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1103489672657010736) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 12282355879) (lf 918833287144243252) (lf 12282355879) (lf 12282355879)) (node (lf 1044949476249731208) (lf 14227947604) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 827469) (lf 9395404812) (lf 827469) (lf 827469)) (lf 918834388870463542)))) (node (node (node (node (lf 1335429) (lf 12885426187) (lf 1335429) (lf 1335429)) (node (lf 127555161325704) (lf 8486511179185817124916) (lf 127555161325704) (lf 127555161325704)) (node (lf 42336231399437) (lf 1117010363788755030) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 93464394285076) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 8412526029114077249560) (lf 1187979) (lf 1187979)) (node (lf 1369129474381414416) (lf 1026920779055136822) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 127557308317776) (lf 17249018081) (lf 17249018081))) (node (node (lf 963870386419859607) (lf 9150566928849641881624) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12953559221) (lf 112163071557696) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 1130494776941264932) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 136352864600136) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099005867797004484) (lf 16846143582) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3178861))) (node (node (node (lf 4630683653) (lf 116556688949259) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 8264979114614571089974) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 125359358771296) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 693636811892932630) (lf 1728691) (lf 1728691))) (node (node (lf 139273) (lf 8043618169236979400728) (lf 139273) (lf 139273)) (node (lf 12148170915) (lf 9150449853951027707962) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721043) (lf 1130525561656688652) (lf 52232775721043) (lf 52232775721043)) (node (lf 3383707) (lf 1071978764487606360) (lf 3383707) (lf 3383707))) (node (node (lf 10268885128) (lf 10201579544) (lf 10268885128) (lf 10268885128)) (node (lf 106115691405495) (lf 119859653066816) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 16443031590) (lf 123710025195727) (lf 123710025195727)) (lf 3375425)) (node (node (lf 10773132750418740527108) (lf 100067638165556) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909065) (lf 1026932872340865100) (lf 15503909065) (lf 15503909065)) (node (lf 16577781927) (lf 1130517869235929162) (lf 16577781927) (lf 16577781927)) (lf 3506553))) (node (node (node (lf 9740205143287027277830) (lf 15301640199) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 846773498580123812) (lf 7822320307239519846454) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750412361) (lf 136354877866086) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 1071941381092212762) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 7527172385566955733016) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751396) (lf 8412679170193105797178) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287348809) (lf 138003608223764) (lf 53332287348809) (lf 53332287348809)) (lf 3326223)) (node (node (lf 172045) (lf 7527172396562072010796) (lf 172045) (lf 172045)) (node (lf 141300197744817) (lf 1116998269160849472) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 1130507971483648042) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293521)) (node (node (lf 125905692565637) (lf 9150449850652492824628) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 119860995244116) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1130534363252768862) (lf 15638241481) (lf 15638241481)) (lf 11543085067))) (node (node (node (lf 1155085) (lf 7822194189957278826520) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 8412679167994082541622) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1103478674856214536) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 11811881008) (lf 2056411) (lf 2056411))) (node (node (lf 84022336846697872777953286) (lf 7896161310237346398232) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048137830297584074776) (lf 1130534358420930582) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211559)) (node (node (lf 12819095703) (lf 954857686116761644) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 8412679177889687191624) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 134701986283568) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 1035927981531652258) (lf 7896161325630509187124) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979639883) (lf 8412697199984778100822) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999)) (lf 918836583665713159))))) (node (node (node (node (node (lf 155653) (lf 102261695397895) (lf 155653) (lf 155653)) (node (lf 15637815463) (lf 954862084163272756) (lf 15637815463) (lf 15637815463)) (node (lf 99740291233317385788735498) (lf 1008923971389489238) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291503) (lf 130851279847436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552835717) (lf 9150359763266782461976) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 8265123229802647207990) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1103489669972656136) (lf 6107603027) (lf 6107603027)) (node (lf 2105589) (lf 114361960628286) (lf 2105589) (lf 2105589))) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911276699) (lf 7896107289032050409536) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 16442933274) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195179)) (node (node (lf 6509813785) (lf 8265105209906579554348) (lf 6509813785) (lf 6509813785)) (node (lf 55531042054213) (lf 8412724213885960978504) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264549) (lf 16443228222) (lf 57731139264549) (lf 57731139264549)) (lf 3490145))) (node (node (node (lf 1335443) (lf 13422911560) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1026919679543509044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 1008926171754922074) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 13556596756) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 6863008534118911098904) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 136351656640566) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522515988) (lf 1103473177566429196) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 127558247841886) (lf 3195139) (lf 3195139))) (node (node (lf 1677910025) (lf 9150593950447406153752) (lf 1677910025) (lf 1677910025)) (node (lf 69823350956091) (lf 8412670166292385923136) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 1130507971080994852) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 12013838499) (lf 9150611975841031946284) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 9150539935839179931724) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1130514569895690302) (lf 1892455) (lf 1892455)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 119856096428122) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 837769594705231926) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 123153758896224) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 90170288537626) (lf 2007221) (lf 2007221))) (node (node (lf 5436219409) (lf 837753102030815256) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 8043699252721969889338) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 134701180551188) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293449)) (node (node (lf 85232590957989897410068490) (lf 98967589650476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 123158187999296) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 1103496269055787046) (lf 122610245099679) (lf 122610245099679)) (lf 3178821)) (node (node (lf 99517413499043) (lf 7822257255745224917044) (lf 99517413499043) (lf 99517413499043)) (node (lf 126458200129730) (lf 13691076684) (lf 126458200129730) (lf 126458200129730)) (node (lf 66527500755017) (lf 134704133767248) (lf 66527500755017) (lf 66527500755017)) (lf 3359103))) (node (node (node (lf 13490069641) (lf 15436177510) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 900819989488533558) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1103458883646619656) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577650871) (lf 96768163708966) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 900803495471939608) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 981886980462428218) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882073) (lf 1130493676490096662) (lf 66526426882073) (lf 66526426882073)) (lf 3326231)) (node (node (lf 516127) (lf 9150485875051465343020) (lf 516127) (lf 516127)) (node (lf 140750441922736) (lf 9150503904843137646664) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589668572) (lf 1130525563669954602) (lf 140752589668572) (lf 140752589668572)) (lf 3490133)) (node (node (lf 10847144907794593103878) (lf 8412616116499787612212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012101) (lf 9150593983432754987092) (lf 15638012101) (lf 15638012101)) (node (lf 7181459499) (lf 82472499068936) (lf 7181459499) (lf 7181459499)) (lf 12080021511)))) (node (node (node (node (lf 286731) (lf 1116994971498381370) (lf 286731) (lf 286731)) (node (lf 15637717129) (lf 8412679166894570913844) (lf 15637717129) (lf 15637717129)) (node (lf 927853687049044106) (lf 125358687682646) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1071939182068416532) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918828891648401546) (lf 7084360455804573614104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583343) (lf 981884782781349942) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1130517864806744072) (lf 14430150867) (lf 14430150867)) (node (lf 2007229) (lf 13154058308) (lf 2007229) (lf 2007229))) (node (node (lf 118209782161559) (lf 8265105198911463276568) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150620029082) (lf 109964048269376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1130514567479771162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178801)) (node (node (lf 794641) (lf 9150548925446248644652) (lf 794641) (lf 794641)) (node (lf 117111478853827) (lf 8486529204579442917448) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 16443326538) (lf 57731139018789) (lf 57731139018789)) (lf 3457383))) (node (node (node (lf 1089541) (lf 13691347020) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 136351522422836) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989769924) (lf 126458467762266) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023635) (lf 15570108436) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 8486322012608304431128) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 7527136375461634375738) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 16442818572) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260675) (lf 936853182003937342) (lf 3260675) (lf 3260675))) (node (node (lf 5972893717) (lf 9150611964845915668504) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 954868682575216704) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 1130517866685792292) (lf 69825498701911) (lf 69825498701911)) (lf 3440955)) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 119860458373196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257891) (lf 1103509464806129726) (lf 15638257891) (lf 15638257891)) (lf 3539315))) (node (node (node (lf 73735) (lf 1117012563684425818) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 8043645207327418089526) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 126459138850916) (lf 1695947) (lf 1695947)) (node (lf 8121147479) (lf 765696604954247194) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 7896071238244798824472) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 112162668904506) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038103) (lf 134701985955860) (lf 14967038103) (lf 14967038103)) (lf 3244301)) (node (node (lf 981871590588432522) (lf 7527109346167288709164) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144299262110) (lf 125357211287616) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926440472734) (lf 1130525563401519142) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162443)) (node (node (lf 11611185285) (lf 837768495193604148) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 8265105231896812109908) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835916005) (lf 1130534362313244752) (lf 136904835916005) (lf 136904835916005)) (lf 3473791))) (node (node (node (lf 221195) (lf 136348770959466) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 918834387998048310) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 1130488177992351752) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161176) (lf 114360350015526) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3556974613) (lf 7822338305145354944536) (lf 3556974613) (lf 3556974613)) (node (lf 135802505322647) (lf 9150593969139103825978) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 16442900502) (lf 66526426865737) (lf 66526426865737)) (lf 3522845)) (node (node (lf 6375596059) (lf 112161729380396) (lf 6375596059) (lf 6375596059)) (node (lf 1614019) (lf 8412670170690432434248) (lf 1614019) (lf 1614019)) (node (lf 1859683) (lf 16443113520) (lf 1859683) (lf 1859683)) (lf 3490135)) (node (node (lf 11745419427) (lf 7896125296833490157620) (lf 11745419427) (lf 11745419427)) (node (lf 15638012041) (lf 9150611997831264501844) (lf 15638012041) (lf 15638012041)) (node (lf 876645) (lf 127552476479496) (lf 876645) (lf 876645)) (lf 837769590141796359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232839) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881714614408) (lf 9150566944242804670516) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921925) (lf 117656200757334) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 90165859352596) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 7896017195049270280216) (lf 647199) (lf 647199)) (node (lf 1369121227842879504) (lf 1008906380545622070) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 1103509461182251016) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640414) (lf 127556905664586) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 819742003801809042) (lf 963853891597418520) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12953559227) (lf 8412634137495366893632) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 1130531060154433562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309873)) (node (node (lf 10625756967207314849808) (lf 119858310889516) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125908377182403) (lf 126457259802696) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 2007128) (lf 128108474425509) (lf 128108474425509)) (lf 3457387))) (node (node (node (lf 4630585349) (lf 963886877818667092) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 7527109351664846848054) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989720716) (lf 14630764634) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056371) (lf 111056580591636) (lf 2056371) (lf 2056371))) (node (node (lf 139277) (lf 7084387477402337886232) (lf 139277) (lf 139277)) (node (lf 3959873587) (lf 8412580091001303466042) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 1103496267310956556) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3449251) (lf 1044949469739286608) (lf 3449251) (lf 3449251))) (node (node (lf 10268885128) (lf 10201415704) (lf 10268885128) (lf 10268885128)) (node (lf 69823216672799) (lf 9150548936441364922432) (lf 69823216672799) (lf 69823216672799)) (node (lf 105785658228184424664121374) (lf 1130534359360454692) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244351)) (node (node (lf 55528894275619) (lf 8043600170231632674868) (lf 55528894275619) (lf 55528894275619)) (node (lf 14430052547) (lf 123158993305676) (lf 14430052547) (lf 14430052547)) (node (lf 16040911075) (lf 134703328460868) (lf 16040911075) (lf 16040911075)) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 15033171979) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 105565330604086) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958095) (lf 136354743648356) (lf 1958095) (lf 1958095)) (node (lf 8523800631) (lf 122056126218266) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (node (lf 169328347742228) (lf 8412670162993851039802) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106603593) (lf 138001460477972) (lf 48934106603593) (lf 48934106603593)) (lf 3244303)) (node (node (lf 221205) (lf 7822284272944942678060) (lf 221205) (lf 221205)) (node (lf 4362592305) (lf 105561572851776) (lf 4362592305) (lf 4362592305)) (node (lf 6510338137) (lf 1130500274902138922) (lf 6510338137) (lf 6510338137)) (lf 3178833)) (node (node (lf 15369281669) (lf 8043645206227906461748) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 963886876946251860) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 138004682096728) (lf 15638257865) (lf 15638257865)) (lf 864774695634010119))) (node (node (node (lf 1269899) (lf 1032203) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 1130494775062216712) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200477940) (lf 130853024677926) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5704687637) (lf 918817893981454360) (lf 5704687637) (lf 5704687637)) (node (lf 1107986125593821334) (lf 126456320278586) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287234073) (lf 1130517865746268182) (lf 53332287234073) (lf 53332287234073)) (lf 3178789)) (node (node (lf 10671579287) (lf 8265096202707324796972) (lf 10671579287) (lf 10671579287)) (node (lf 1663171) (lf 954873080621727816) (lf 1663171) (lf 1663171)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 15503646887) (lf 112162266251316) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 136353669906516) (lf 1663051) (lf 1663051)) (node (lf 827437) (lf 6125012663782550487052) (lf 827437) (lf 827437)) (lf 981884783653765174)))) (node (node (node (node (lf 1597573) (lf 1116998268757737479) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8412724223781565628506) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 11811553300) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 810731502924365848) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 126456051843126) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 137998104690700) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 130855843250256) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870386419851410) (lf 981868290106933272) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559213) (lf 9150503900445091135552) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1130496975964553252) (lf 15101305045) (lf 15101305045)) (lf 3506485)) (node (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 13422805064) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099005867797004452) (lf 16443572328) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 1008923973604081750) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8412553067204515938358) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 91269531746326) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 8412553050711841521688) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 864793391492759610) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1103509461450686476) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 1253512) (lf 7084360466799689891884) (lf 1253512) (lf 1253512)) (node (lf 106115691405487) (lf 9150566950839874437184) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 16845684774) (lf 123710025195679) (lf 123710025195679)) (lf 3408193)) (node (node (lf 10773348923200854310916) (lf 9150404814656219037748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909059) (lf 125358016593996) (lf 15503909059) (lf 15503909059)) (node (lf 9076870068535266394278) (lf 134703731114058) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539321))) (node (node (node (lf 10268778629) (lf 15301640203) (lf 10268778629) (lf 10268778629)) (node (lf 792728653582860428) (lf 8265042165009354391606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 15436071014) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130775) (lf 91270471270436) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 7822320290746845429784) (lf 10403111059) (lf 10403111059)) (node (lf 134153036538020) (lf 963872581952913466) (lf 134153036538020) (lf 134153036538020)) (node (lf 66526963769431) (lf 134705744510996) (lf 66526963769431) (lf 66526963769431)) (lf 3162391)) (node (node (lf 156132396138508) (lf 7822320301741961707564) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115624304816) (lf 7896125307828606435400) (lf 106115624304816) (lf 106115624304816)) (node (lf 123710025212113) (lf 1130514568553513002) (lf 123710025212113) (lf 123710025212113)) (lf 3342673)) (node (node (lf 125906229436549) (lf 864790092957876276) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745161) (lf 9150566961834990714964) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016073) (lf 1103512766159634536) (lf 16712016073) (lf 16712016073)) (lf 11543863340))) (node (node (node (lf 24740152582149) (lf 7895981166252251250712) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702695) (lf 8486466144289054965814) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 1130500272620437512) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056379) (lf 130853695766576) (lf 2056379) (lf 2056379))) (node (node (lf 84023517438318590189256710) (lf 8043735262827291246616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414164371814629418) (lf 12483280954) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103972048137830297449857048) (lf 1130493676758532122) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3227943)) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 963880278534307912) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 138000521166896) (lf 15504007331) (lf 15504007331)) (lf 3211615)) (node (node (lf 11879637157) (lf 8043735278220454035508) (lf 11879637157) (lf 11879637157)) (node (lf 58829979607107) (lf 981902373625217110) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 91268860657676) (lf 69826438324327) (lf 69826438324327)) (lf 918836587893719098))))) (node (node (node (node (node (lf 286725) (lf 102263910383674) (lf 286725) (lf 286725)) (node (lf 15637733513) (lf 116560312827956) (lf 15637733513) (lf 15637733513)) (node (lf 120410416455883) (lf 123159664394326) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 693636807732150292) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774698310208405636) (lf 774702707247513624) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 981884781439172662) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1103492968507588616) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 12751405118) (lf 2105565) (lf 2105565))) (node (node (lf 118207768879251) (lf 9150539907251877609496) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 8043681241621995257920) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 16845586458) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244331)) (node (node (lf 532505) (lf 8412679162496524402732) (lf 532505) (lf 532505)) (node (lf 55531042086981) (lf 1008916274808094792) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806309) (lf 16845881406) (lf 6778806309) (lf 6778806309)) (lf 3514795))) (node (node (node (lf 1597587) (lf 981896878281670732) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 126455917625396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 125358956118106) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 13959299092) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 7084369463003828371480) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 12214845494) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544182333624451366932) (lf 1130494775330652172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3219847) (lf 130856782774366) (lf 3219847) (lf 3219847))) (node (node (lf 5972893719) (lf 1008889887871205400) (lf 5972893719) (lf 5972893719)) (node (lf 35738356211759) (lf 954868681233039424) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034767) (lf 1103489671851704356) (lf 53332690034767) (lf 53332690034767)) (lf 3522871)) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 954875279644983372) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 1130517868430622782) (lf 61029942616103) (lf 61029942616103)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 14630469639) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 7527136373262611120182) (lf 3020251173) (lf 3020251173)) (node (lf 1712335) (lf 136354475212896) (lf 1712335) (lf 1712335)) (node (lf 2023543) (lf 91269800181786) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 7379562404179991855128) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 8265060181606887161914) (lf 12550824083) (lf 12550824083)) (node (lf 14967038163) (lf 134701314785300) (lf 14967038163) (lf 14967038163)) (lf 3326217)) (node (node (lf 120409073901723) (lf 819749697295401004) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084410014100092207262) (lf 9150593972437638709312) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008928926708973774) (lf 1130517866820010022) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195205)) (node (node (lf 125905692565667) (lf 8264979113515059462196) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200178888) (lf 136353133035596) (lf 126458200178888) (lf 126458200178888)) (node (lf 66527500738633) (lf 1103503968455868496) (lf 66527500738633) (lf 66527500738633)) (lf 3383707))) (node (node (node (lf 13490135177) (lf 868359) (lf 13490135177) (lf 13490135177)) (node (lf 3288719403) (lf 8265060179407863906358) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 1130480481410842632) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 104464745218086) (lf 2039929) (lf 2039929))) (node (node (lf 945853788618670227) (lf 109961363914776) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11437512784544503578646) (lf 119859250413626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 1130494776001740822) (lf 53332287332425) (lf 53332287332425)) (lf 3195163)) (node (node (lf 778271) (lf 8265060173910305767468) (lf 778271) (lf 778271)) (node (lf 140750441906352) (lf 7896161336625625464904) (lf 140750441906352) (lf 140750441906352)) (node (lf 1153045214564942032) (lf 1103509463463952426) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539285)) (node (node (lf 10847144912192639614982) (lf 109963242962996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495625) (lf 1008922873220038740) (lf 13490495625) (lf 13490495625)) (node (lf 7181262891) (lf 91268592222216) (lf 7181262891) (lf 7181262891)) (lf 12080021515)))) (node (node (node (node (lf 286739) (lf 900825483422728199) (lf 286739) (lf 286739)) (node (lf 15637815433) (lf 117659824472116) (lf 15637815433) (lf 15637815433)) (node (lf 981897982156300426) (lf 1026938371241181270) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040706222) (lf 10334978068) (lf 16040706222) (lf 16040706222))) (node (node (lf 918828891447050372) (lf 7379508360984463310872) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 8412724203990356328502) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 134699301928968) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 122058944790596) (lf 1810621) (lf 1810621))) (node (node (lf 118208171532435) (lf 8412679151501408124952) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150619963546) (lf 9150485886046581620800) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1130517866014703642) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211569)) (node (node (lf 794689) (lf 963864886713696300) (lf 794689) (lf 794689)) (node (lf 125907571876035) (lf 125357748158536) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778560549) (lf 16845979722) (lf 6778560549) (lf 6778560549)) (lf 3228009))) (node (node (node (lf 872488965) (lf 1117004867103031372) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 12080627764) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 14630600794) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 15972810772) (lf 2023603) (lf 2023603))) (node (node (lf 927837191354318986) (lf 819738702179123224) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3691421747) (lf 7822284280641524072506) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 16845471756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293443) (lf 8191291221909447508030) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 1026904286380720152) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705583) (lf 8412679173491640680512) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 134701180977188) (lf 69825364451415) (lf 69825364451415)) (lf 3473723)) (node (node (lf 15235113123) (lf 11543756844) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 981896877409255500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1103512763341062206) (lf 16040927463) (lf 16040927463)) (lf 3252619))) (node (node (node (lf 188423) (lf 119855223881739) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 8265006136212335362102) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 15301689444) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 792718202718519322) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 8412580072309605793816) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856932) (lf 918836587021303866) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650839) (lf 138000520839188) (lf 16577650839) (lf 16577650839)) (lf 3326221)) (node (node (lf 981886983952621706) (lf 8264979109117012951084) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 864796144030826654) (lf 1026926276613275712) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 1103509463195516966) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195211)) (node (node (lf 15369347237) (lf 7527136372163099492404) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 8412679184486756958292) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608659657) (lf 138003608223832) (lf 128108608659657) (lf 128108608659657)) (lf 3506559))) (node (node (node (lf 352267) (lf 9329164394) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8265096208204882935862) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 1103472077786349576) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307046488) (lf 11140792358) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5704458261) (lf 7896125281440327368728) (lf 5704458261) (lf 5704458261)) (node (lf 855784546461073558) (lf 1008908579568877626) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972287513) (lf 16845553686) (lf 48933972287513) (lf 48933972287513)) (lf 3178785)) (node (node (lf 4228112407) (lf 9150503889449974857772) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 954873079279550536) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 16845766704) (lf 6913040483) (lf 6913040483)) (lf 3227993)) (node (node (lf 12282290339) (lf 8043699249423435006004) (lf 12282290339) (lf 12282290339)) (node (lf 114912455598217) (lf 1026937271729553492) (lf 114912455598217) (lf 114912455598217)) (node (lf 876621) (lf 130851011411976) (lf 876621) (lf 876621)) (lf 837769595577647158)))) (node (node (node (node (lf 1138821) (lf 105560230330375) (lf 1138821) (lf 1138821)) (node (lf 127554490237064) (lf 981883683269722164) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436448843) (lf 136353804124246) (lf 5436448843) (lf 5436448843)) (node (lf 974899) (lf 11140382740) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 8043591147639215128600) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1026920777712959542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 1130531058946473992) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 13959364688) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963857191877664914) (lf 8265123213309972791320) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685107381) (lf 8486421113790339317824) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 1130534358689366042) (lf 15101305051) (lf 15101305051)) (lf 3375413)) (node (node (lf 1335331) (lf 981879285223211052) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 13422641224) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 2056280) (lf 125909316706469) (lf 125909316706469)) (lf 3506539))) (node (node (node (lf 2483134469) (lf 1008922874092453972) (lf 2483134469) (lf 2483134469)) (node (lf 837765199746654346) (lf 7822257256844736544822) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 1117012562812010586) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 130849266401300) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 7822257240352062128152) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 864793390150582330) (lf 12282405043) (lf 12282405043)) (node (lf 134155184283844) (lf 1130517865075179532) (lf 134155184283844) (lf 134155184283844)) (node (lf 3514795) (lf 8560289163674697580624) (lf 3514795) (lf 3514795))) (node (node (lf 1253526) (lf 1116976278525526040) (lf 1253526) (lf 1253526)) (node (lf 96111964126363120197550110) (lf 8265123235300205346880) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658223678075989245982) (lf 1130496976098770982) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277119)) (node (node (lf 55528894341157) (lf 8264961099116549947444) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503794371) (lf 9150593979034708475980) (lf 15503794371) (lf 15503794371)) (node (lf 15504007335) (lf 1103509465208782916) (lf 15504007335) (lf 15504007335)) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 123153758814219) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 9150449851752004452406) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 15301853284) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 855768597501820954) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 9150449835259330035736) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319574692) (lf 116560715481146) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526426882133) (lf 138002265882644) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 221197) (lf 105564659515436) (lf 221197) (lf 221197)) (node (lf 175926223028272) (lf 136352327729216) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338129) (lf 16443064362) (lf 6510338129) (lf 6510338129)) (lf 3211601)) (node (node (lf 99517413499013) (lf 8412580087702768582708) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 8265123246295321624660) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 1103509466953613406) (lf 136904835899593) (lf 136904835899593)) (lf 94567328989228))) (node (node (node (lf 1400971) (lf 7084324427007554584600) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 9150539923744552026166) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 1103475376321282056) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905708437736) (lf 11409227818) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 12483117114) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769369) (lf 137998776336406) (lf 66526963769369) (lf 66526963769369)) (lf 3309861)) (node (node (lf 12819095707) (lf 8412670155297269645356) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 8043744296414825070664) (lf 1728707) (lf 1728707)) (node (lf 15369789635) (lf 1103496269726875696) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 127005875298467) (lf 9150503893848021368884) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174317131) (lf 14228111444) (lf 58829174317131) (lf 58829174317131)) (node (lf 630829) (lf 6272586616372495335436) (lf 630829) (lf 630829)) (lf 100064887128118)))) (node (node (node (node (lf 1204363) (lf 105561572507659) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 9150593965840568942644) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 1008926170412744794) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 96762929217556) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 1035927978309894198) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1130485979237498892) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 14898937944) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 8412724187497681911832) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 7896161332227578953792) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1130500274499485732) (lf 15101305037) (lf 15101305037)) (lf 3522869)) (node (node (lf 3422871587) (lf 1008900882987483180) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 7896161338824648720460) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 16443621486) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1026938372113596502) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 837769593363054646) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1026943868799320160) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 104463671476246) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 837753100688637976) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 109963645616186) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856315822162) (lf 1130534357749841932) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3211529)) (node (node (lf 1269787) (lf 7527082324569524437036) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 981890280339488832) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162959) (lf 1130507971215212582) (lf 123710025162959) (lf 123710025162959)) (lf 3440961)) (node (node (lf 11611185315) (lf 819754096684089396) (lf 11611185315) (lf 11611185315)) (node (lf 15503909071) (lf 9150611993433217990732) (lf 15503909071) (lf 15503909071)) (node (lf 1908841) (lf 138002265997386) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 13490004101) (lf 15301959780) (lf 13490004101) (lf 13490004101)) (node (lf 846773498580123788) (lf 8412616117599299239990) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 101553310987325458780586000) (lf 16643981418) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 11006574628) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 7896107267041817853976) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 138004279394324) (lf 53332287348761) (lf 53332287348761)) (lf 3227927)) (node (node (lf 1302559) (lf 7896107278036934131756) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 8265060189303468556360) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490641) (lf 1130517867088445482) (lf 141302345490641) (lf 141302345490641)) (lf 3375445)) (node (node (lf 8412526040113556504708) (lf 7822320306140008218676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532535098593321028) (lf 981901275455766612) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1117020816129425608) (lf 693629111150739464) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1116987274916986924))) (node (node (node (lf 5167751181) (lf 8486276976612030644248) (lf 5167751181) (lf 5167751181)) (node (lf 12819243183) (lf 963870382929657910) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 16442785800) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105595) (lf 999895880608448560) (lf 2105595) (lf 2105595))) (node (node (lf 84023517546404981246148614) (lf 8265096191712208519192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371814629402) (lf 1116994970625966138) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 1130494776270176282) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 14966841503) (lf 9150539918246993887276) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715075) (lf 117661166649416) (lf 55530236715075) (lf 55530236715075)) (node (lf 1035953273856082082) (lf 1130525564072607792) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277151)) (node (node (lf 11208532105) (lf 8265096207105371308084) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 119861129461846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 7453250294686092181516) (lf 69826438324303) (lf 69826438324303)) (lf 981886979388424199))))))
set_option maxRecDepth 524288 in
private def p29186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eae037817b1f9e19ec79181531a1a350c6e0816d033a110c0608faa8e2b1c5437e4d1b9a3601147f3479d9f9e054c1368feb088217a4303879d0d561bf47f68d4d1fdf01447ec4fed8cf6219c6178fd90a0233fa7f5c241047e08f40378fcf0cf63c8c0a9826d196634346a18d291b8201447ec8045088605b437e86ab0daa02640628dbb1fd301cc7f3c0cb010d3e9636887bf0d91094633e8077050a08dc1288fa49fcb02dc12482949fc701cc01f80869fc3026435986da9fbf1b5404c425180e619f4142823704a208427eec62105293f6e0cb823a9fb306740f24fd78d0619fc33e86350c520bd41b383489fab14046174fd38cf611047e8cf231ae9054e03a81529f9f114c33d8fcb899a153a005cda10cfa0a240058fa51f963f3c0af835103ea35bc6578241134e3f444d44fcf9b423f2c0058fce9fa317f44d74fcf85121a0c33f867d06ce0d241a682eb02fe35bc139806f195e090405b8d9b19de110c0278fcd81321b44351870d05293f2e0058fa51f0635627e4c6df01f53f1e7918d0c9f8b015400280fa9f671b2c387c7c10e1d1ac633e8a4112920884550400b9f660a240398fad1b421a0c33f867d0016057c0bf817b02ee0d9c1a482df03fe33bc3588d6e9f873ebc04c46b19f7e1ac22cdc59b01313ed63d786de9f5f1b7c38ac7af0da91ac6640804f04da02f46838fb5024a036c2cdc6d71e1e03ea005c2891f5e3ecc0398fad1b4219f41a68351015e0d4c1758f810b3608f400546218d621c52005c00b08a61884689817119c518860b4816d19f1002e6b78fbf086e002c22381ff0c41002e136867b05223ddc386800b009e1a8c67487031e46089c2f48cf29f7f01b40378d008c43031405e8c8c8b37068402280730d0618d431986310c42022c16c80e703be3c2c10083930b353ece14480731f5a368433e8fb3069a0d441a982eb1f5e02bc7c08fbf1ab233bc6b78d0704e605a40368437009e3ddc0628fc1888e364a7dfcd6f1f7b348c11f8d589f771efc36e4fb39a463ecc6b74fb9809e00cc05d81251f6f01547bac0991eea1af27d9cda1051201cc7d68d5902f605fc0af823f018209cc0378fb30e1a1a8c3688fb599de366c027844301313ece13982949f630d241a982989f5f1a0c33f867d013a3daa7d6c67d035208ea7d5c26900a219f404c8f770daa0d4c35583490dfa0b7c0f14f8f9f1e1be27d4c2911e32078a7d3c7bf0df13e96341867d04be098c03b82851f413e8e1318fa1834608ea7cfc7c10da53e767ba86ee9f371a8c35e80549f3301140434f9783c63e56370879f0dfd3e4e07d80551f231b747c7c7bf0d793e361f580689f17104c1ff4f89888e02ba7c1c67d00ee3e0a7c3c6b10e013dc633d8f709f0b1c0404c86b10db1054e33e867b02a53e0e14282369f0319f433d8f7f80ea053a7bec07502a53dee0ce81e29ef319f433d814e82a703740a94f77852202643868f758f7e1b42670c15519c13dce33d843f1ee33c8c6e14f6f8cfa3db604e809f06a13dae1b3834c9ed3192434b8ed39d9e19a23c5c67d0cf601d40a946bb8f621aec3c585a88e4f1924769434b8c6618a41e183c508a613421a4c34b01520d22257c643072e148425746b98d721c9a7a4cf490e5119d632186749ecf12943b2866d0d6f1adc3dd4f659e9a3d5e7ab87c49ec70bfc30d85029ec3043417a4f5f8eca0ac435b871d05a13d7632486989e7f3cfc3944f5b85a23d663d987198f861c627aac7b30cd91cfe3228f548d6b1ed435a873f06ad3d5e35d87b10cd93d5615b82d89e8b197c7a24f538c360b427a8c6490cd93d3e24285029e9b195434c47218f8e1c827a5c7c51e931f1c38b4f47855e0b427a2c69d1e8718fc33a47a98f5218723b1c7b70ec53d063af87738f8e1dca79fc7c70f613cf635a872505cd3cee25f875f0ed31f1c3b4471b8f6e1c6a79cc0f909813cde14282329e6b0a0c11a47838a420e84216447f8ab61ed43db878288eb11d4050847e9e6719042cd4f318caa0ca41724f2f89aa3cb624184a29e5706940d18f169e530c3478b807703460a1411a4f27899a131c0734f2586ea3bc2791c079089a0dd42084f218c8a0c6c16b4f1f977a3c765e385c1178119e634d86789e370a5478cc6f90f7e1c32188c67d06320c4278bc67d06213c5604e80a10a953c4e18e86909e230f0c33083c09e1f1e7c37045b1889a0f0c2d6c5ad0b6218f2786c31705720b5a785c0a70055069e0d281a70c793c26330844d07853c1e22683c09e0b115c0574f038a3e10c2780c62b0c6e134277fc69d0cf13bf632d86769df7147c21a495992b20c6455d4ef98c7e19e277bc44908f93bd633e8af89de70a043084ef180f211342054eef8cfe1a042b5455f8abe15743484eed991214046494eeb8c8a074c2d14ee580f20dbc7724ee9888e0f8c2a4c36d0785151e2a480ab0a8d3b8e2238ee29dcf033c1f780689dcb107c222840a9dc70fac23e4ee183ba07240154edf8c9e13dc3364edd835208ca3c4c7c30f113b6e31986251db3147c3484ed78c7618b40fa82f49dab11ac23980ae9da719ac768c6971d9f1ec4766c7c70f893b2e32684e50cd93b26072814c9d8f3b1c5f184d7180d3b1e26e84e917a13b16327866c9d871244249802a9d833b042f881d314553b060e781d312893afe15a832305f93af60d4828303f5) (q (ReplayFast.packedGroup 6 0x1dc7d0503ba076345a816c1a3205940ee17d8d6a8e931ebc3a4503984f634da81bc0730cfa093c11b50358502183a7d2cfa5013140ce3e086d3013140c66aa82fb1ae140be03b8a04995f055c7cc8caea05b19f403b824d0471324667b8c90a0573f9c366502981b603ea813c4870a4a140a812c525187d408e0378224a0430c941ab4a058cfa281280fc7c90e571f0c39546cf8eba1ce43674f9980e6032412a8f989fc33f843ae4a0583520a0c11d489da03622740778a04a03703b407a8902a007054c05581790c1e33e43498cfa9f5b00640a84cf7824e04c46354c9199ee04946484f79890a13c47b346b78d6e1d9277ac6490cd52a8e3e487758f861dd23dac7b70f6926ae36c80988faf1db43c387ce8ec31f0c3b0475185620b420a7c67b0cfa053c4d587510fae341c0a98aa31ae233c402780c102c63de405480ab02f236ac77a8d5b04763eb40148d3f082209a46d28071087e3f3277acef50c1e36c277ac4431de93de63eb8f789deb099c037829296ab08ec6ad4aa382a61a0c33f8b551dea0d8c5514ef58c6a18a41794b558c6a18a41798a5386a619f4529901f1de92a8e33e8a53156d1f5e341807700e6097c3eb475193561d448018d029357053c33e89ab201e341c0bb9021069926ae80d89ab1a12408c1928c6094a7294c191832d16a9294e551832514a5408e5a99021854626a24d5c153203618d431482f320420a8c4d59023128d408631a862905e6406c8108a5316aa408e1968d86a04318d431482f32036361c19283231545407e1948a3e829f053c80d501d9eb20b3a80dc67d15ed3fde2d28608985705ec17a47519fee35ba0a7cc2b029d087e329852d0d31053e3a8821f1a1208f4358814f1ab5406615882ce8ea3087c68382df0ea2361a80bc43f202b34546d2486f9b4a11046d846b180ea19f435847518cfa403c37cc17706a1087e37c821e8d6308e411b802501521e2a10fc6b1064208f434186350c5219fc33e821f064a1d4403a815305e6294c1af82a1046e35623a8c23d0cfa34043a880772025087e3588321047a19f4437821f02a634043a89013832e08e23a8c23d0cf619f46808077047208dc00d8029034606a404f80ad04ca09ec143841119fa33fc6818d171a1a092402881e300e21104650870101161e0420986d90ea210041b58d0b084e343c062809906623182358cd070d621be61968c608d630c840a9823d0c6a18a417986b0843f18d431482f31545053e10f814f18561be20c2c0c30132061422f46f9847a320c37c8cc319611be612282411a4a08246b8414f985634240a98cf1017604940a7415382ea054a0a7d011009a08f402a86bd0f7e1be47bd8d3f029e32c412282411a4a07f46b8414f80ea19ec33e814f02a2027400c8086a02300c466a4c2b9856341a807c28d04fe09427fbc17702a618d4314867d051e094414683511fee0bd2806c2b5065a0bfa805c28d2013112c30747c58f8e1f147ae50079a0217a46864eed9dda31b2802c4570c1d400e147825120030a347ffc4550c1d3ff622580ae9ff7099c1348d369ff316943054ff783ea182a359c43f0d65330e0638fe2993b330c64e81551941330e0ad815719853fd6055860e9f570ac47d54fed844e3e7e04c8f9f0e091c0e3df87028f3b3fb43ce8ca89fe719ec7918d5c9fe31ebc37e4fed8492090468e4feb8de23f9e3d786c09faf17a46a14fd58cf611043594fb1809e02647d781028d47026436886a30e1a0a627d5c2cf1e920bfa394c7c70e513dbe0948dbe9ed73c8c6794d158cf63c8a688cf590cd530ae0bb8f8093271c14387829484a3002c1288fd68f3b08fc65146cb9eb619aa149c0c11f990946005825105251ace7918d428d571f043654293852619ec353cf231b1d0a4e355817b02a63efc3ce85a51ade002c6d086810cfe19ec22085e90d4e33fc02885a71a2a3f3c6898293047a08fc1208cfd194208340228c6d017a1acc6178c610a52158462146b380e60fa406584471dd20f0c0458d0b06d2104c01a8d1108020f543a980590d661b1a149c19d00a20a4a353cda10d5617a40bd800b0d4e264c7e78d4c932719ec7ea46a79b421aac0bd81531f7e35bc12186a690873f3c6e446a7833a01442f4829384da19f411387030e0a1a8c353870d0df63dec16f834906a60a4a355c17b02a63efc3ce8da11ade09b4005867d0cf634dc68080511e463f3c0608d5d1aca11040b6850101321b4436986d50d461a9c355870d0e9e1bf442181e305be3ec2421c67b1e4635742208013080a17f461a479d82f6054c6d08d6f04da002c33d8f231f9e1e741288d371aca34046ae844300e20304028817b1f9e359433e816d108602647bb86d506a61aac1a486fd05be07a2421c17b1f9e3594280816d00e2014411e8843013202c405e80b718f23f8c6544843847a01c4028867d0da61b5435386ab0e9e1bf40f481e505be004c7b7835107fe0294209807f011a32a2128c67d00ee0a1411b823b04a206fc109817b0d0619fc33e820d04b60a147b5479d82f63f3c0a98da11ade09b4005879d1f5617a44c98cff108635324c9c06f00a206747ec82270df61f0438248439b42002c6b7817b0f3a3eac2f48441043a01bc13686830cf618c4314816d0a02210c61589930b7a096c1068fe701321b543558d3d0dfa3f627f3c0bd1901) (ReplayFast.packedGroup 6 0x356c6b8823720cb08f414a46a38d261a8c1aa9065195d1a8e03684430cf62cfc35190658a0235d240fc67f0d06184c0bd8363088600340af8cff1a12340c3498355103e1a8a7b5c61302f6328c221800d02be01bc7b58cff1a12340c1aa86a29947110c05d800d0cf6328c0a78cff20ca3c8c8035065801a057c05580a90146013433e823b206e00a40cb8ca100d600bc830c09919933e1436885a50f7e1af46644ca3888602ec0af804d00da02647b5904d0dae1e7c3bf86d10f7e1af4309817b015241843498ca30a02357481b906382ae32ca830c0a91ab640dc827c1571961328e05d815f0a6a15546b180a9206e40b40c481570d4e328a826c0ab0152028c33d867d07ea1044014823b1fe53dae22180bb02be013403680990da61f043a787050c2605ec33d8f2300da110c57c8d3f16aa36942808ce38bd2418257cc67d0d260bec2f18af8993f17a45724613a0be184c006815f0152028c026867d19c6339c67c806d209e3dac8268ce9047600a46cb8cfb04ee418c7c280bd0166327c6755063815618a431985a509a20f227c2cf8503c9413630980ab015241343098ce704de417c67c8f6b209e0034671806d02be013468a8cf30a0217a405d80990da61f04382874f20c3089c2fb8402a0bf184c0be8ceea09f02a4051867d032e067411d8ce8a02317a46ad46a384ee013405e86a29b2f02ac054860e9a4717ec1284cc987860f2c02c47a78f861e9c30e4caf8cf619f4827832306522ba2526c67b0cfa293459f832d1561184e6648d3d0cfe19f430982df06921a0c1b3817f024a02ec006815f009a341c6cd80db195e348c35386bd0f7e1b7407e84bd1b2d32be0068caf1a0d1a9e02686a699933f240af90111992049405d82751f25417617d8336a08b3f9c388501199920b8c7e450039eea016a5aac0a9014619f40cb819d16a93f6e1ea8da89f9300346848cd582aa33527e2c36d07813f0e05d8f73809a016a664c00d19fe1ace0aa8cc88d4f00cc02a4613824a02ec006815f1f361a9c681861319fa40b43598d008c27049405d800d02be02ac054804d03323e4c7e282770f02345c38086128d4f057c7cd86a7024a02ec02690290dba1efc35e8f73195600bc02a4f9b824a02ec1348f929ee70134092815f20521b843cf86ff0dba1efc35e80bb015602a47b98f9300aa09dc00380331a6a184e0f385a50c2534d66b5902d1a693dce092815f01761ace1378f928d4f0134092815f0d4e40a436e87bf0d7a1b843cf86ff024a02ec0af80ab015201347c9805504d209bc13b8007006640f40f390370b4a184c6b546a7824a02ec006815f01523e4c134826f1a0640dc680400d8152028c33d867d02f2003435386b31a991a9e05580a9205e41147cd8f730d4d3e6e03780711fe51a9e81786a71fb605dc0af804d1f86356c05d81252006026436a8f9b0f5e00147e45003a05e02ac05482790c1e35aa7cdcfdb024a02ec7cd4fc39fb6049405d86a71fb605dc0af804d2006001480880fb04e23f0a801c0bb0d4e3f6c0af80a3009a19ec33e90029f6f01347db505b84e2099c6b84f9b809a3e6a822d02f0d4e3f6c0bc817702be01346d58d65017601bc138905b01321b543d786df2089416e0bc867b20ad1a9e0bc86a71b35415e82b90599e46370282bc0ab015211043f88ddaa0ab17a46e046a7801a02a4051867b0cfa1a9c359c6b3208e34da359c00d20aa1acc7ed812502ee34fc05d815f009a01bc1388fb6a0ab00c466446b38cf61aca353c0ab01521a9c7b9c4430c1e3dca828c2791ad541261aa82988d4f19ec353902f027e053c824904b8bd235627dccfb91a39412616f9049209616e46d0504b815602a40fd8613034234d2824c071205e3f6c0bb815f015602a43f88db11ad609c47dc4fdb801a04fc0a7815319ce40bc6748d1519e617a467d87f9815602a43f8c5b90c2500360bc817702a6057c054804d0ff200346788cf9017609d47b587f12092026436a87af0dfa02a4051867d1ef6078c7ed8ce88fe3054c0bb800d19e209d405d87f90c6a18a40f082f9027e053c02686830cfe0d8c67583550fe22af27c9c04d1f8a1e0438081e3001e001c7c9400d8ff205e40af80a90146013433e905104ea02ec00681251f8a1e043808f7b03c63f6c6b24fc5809a1b143718fc4801b414413a87f902be02ac054804d20961e7c36b86ff03c607a400685a50132184c829c4431ee5412e3fc904a8e2b1c540f450518ff205dc0af80a3009a19ec33e901101760494801c0550d7a1efc36e9002a09f19ec33e8a8d064a28e2825c6e120891cde3cf8736a08b057c051804d0cf619f4092900381f603540a847f9a08a1fe27cec0991f3a06523fcc13f029e05dc0a9804d0d0619fc33e8cf1017609d4825836320820d5455e87f9065a207a55ec15302ee33c41aa817919f23dac0af80a90cfa3ddc11e86b119d208848018abca09b183c67d4f9b9f361b42825c15302f233e47b5817719e209d405d815f009a02a482480990da21efc35e8cc1006204ac02a504980de01ac6748c9fa06e327a7b5c67b087e3daa822c1770152028c026867b0cfa0b8c80880bb024a015435e87bf0da241141378d5b208f08ec0128150a08b05dc05d81791b56057c026867b1e4636940389043887e0262820cd7105c633aa81fca53156d40f633e8d1f1aaa))) (q (q (ReplayFast.packedGroup 6 0x33d2839c04d19a941be7e78cfaa0cb05ac03690729f370134004805884530bec138816b00da08a21a5c67b1e4605ac66d800d20fe42141a5844119823f3c03b8a0520523f541718f9b211635d21a5d08504f205ac66d806d001a013433d80990daa1ebc36f834b205e3f3c2298ce90a9e036c25c80fd0252358a1a5d08519b6420c8468cdb02d609e4036804d01321b543d786df0696352e006804d0cf63f3c2298ce70a9e036c25c80fd0252352a1a5c07704f2013404c86d50f5e1b7c36887bf0e1a0c84006867b0cfa423c056854f09723f3c6be834b20ca08e21a5c6d50f5e1bf436887bf0d7a01340148197034607940f185a505c60d2c67283cb20dd35f602690411afa33ac0948100a11f0034340867b0cfe114c2a58ce10ad5423603b8cdb001a422e13d90898d0219ec33f84530a9602bc068856aa10709e4036816b001a19ec69b8fcf08a6420c67450878892153a842ccdb20fe0c8400686350c5219f46b58dc300ee28146a9908507f63f3c17c8cfb05c6050c51f50859ad601dc5028d530642207c0b5806d001a19ec7e7845319f6420e2a780db05c612e47d84d358daa1ebc37e86d10f7e1af46b58077140a354c190881f001a013433e8d3504f60664353823b03c6047c01282df05c6045467d507f88ae41fc840c28b0c1d41fe006845702d641e483e8fcf0fe234dc6b18ce902523e4e1718f92a0fb09ac13a8d38a0f719ec22b854f097205ac0368fcf0fe234dc8398ce8a0f3115c81a507381b60b8c7d8503784f640da837c03300b141b603c844501a202ba834c02f010134a66dd86810cfe19f42b3855715dd3326026867d00ee281411d8d430052065c0d182771a5202640198cc89a6301347e44613809a19f4502823b1a9a068c13a86131a61415e3aa84609f933fdc7c24ce18d0619f403b8237047602bc0d18ce09b630a343074ce18196098a66ac5a51f091fc6143860e8c270264019906e801b02ec30980ab015219ec0068f230fe241a2008ccfb002236c23fcc6930bc230c2008c0db05f60512006cd97002205fc3fc867b0cfa33540068f2310de0bec5748ae50bfe3682006ccd51b2e02a40558613002205fc66b817d0ff200348178fbf02be013433d80990da61f0437387050e9e3384791905701b6051417d8fc8a0af33c46798d03a0be101266acd97015202ac309801102fe335c0be902f1982340a008c613205e00446cb8da104e63562008cd970c26415c3fc902f19aa05ec6d0800d0c2640bc7df815f009a026436987c10e9e1fe433d906d1e4641cc00880db080a33ca839d06d0cf63c8c0068613205e3efc0af804d01321b543d786df0da61f043a786d10f7e1af43fc8cef20d6049425c9073080a363a839c0ab009a0da400483c10796015a836c613205e356266ad06d19c2335433d867d05f62ba45728f2320ab1a4c82a46db8db60262114c5e920be08a2833ccf90a0233ca828cddb0a023dc2814ccfb088233ca66bccd704e209cc3f88db099af40bc6ad87f120a11fe63fc8d9702aa33842208d1519ad33067f984411ad51fe666d817f0c2640bc3fc8cc11f7341448394cc199b605f43fc800d0c2640bc7df815f009a026436886d50f7e1ebc37786df1a0605040be817f02be013433d815519820494835902909720b7c2a38551032a3ee42f18a531f913ee616f8db11ee2179c5294d03801a184c8178fbf02be340c67490671f323ee266dccdb0cf61404791815519ad1fe63fc8612a0af02ac054867b0c1e414c82b4cdb82aa336a83bc67b1b563c8c2808da4a0eb3fcc2808d64a0e7356c1398db0a0e30264837c6d10f7e1af402c506d82aa332a835c04d024a03f2834c613205e0034803c14f200e345a202c5e90809419e309902f001a3404830c157195141461389050a02b3f9c3ac4d038c2602ac05490151a0635c43f8800a9a07405405580a91a063f4c3078d829a07184c81790151aaa09c40068d0305f63efc0af80ab0152013433d80990da61f0437387050e9e3c8c6ba905f0fe2360c2f48229845217dc200505f84e20bec0088013028a0ff4115504d8cf64162824c5e11fe5405633f86830c2602ac054860f00160d8c817800d0cf619f480a904916762ae45a9822102863402824c3551b0d4056309902f015602a4307800b1a4a19fc3418363001a057c02690151f7e19f47bb8b5915722d4c2ff903b1b6140561aa8db12092110480a5049801a184c8178fbf02be01347e6503d824a40a27b5c6d10131252e1aa82fb1295349682d826b1ab52d5604c8fcd0da21efc38690491ab608fc6924613815602a430786128d470bec57046138c2605ec351881f903e09dc13c8d3e903f354c13a8db08d471a8c0068ce11a2d1a8e05d861302f6417c006867b0d4635346d58d13103e359417d8b551947110482c4b55903e35940ce800d1a2601b40af804d0cf6026436987c10e0a08ac2f49058903f0034689806d02be02ac05480a3009a19ec33e823b0052065c0d184111a623704019844120c11a8e05d861302f61a0c33d867f19460d8c7b5881f209a1a8c69f8d431a721a4c8334b3f86aa2cfa351c6a30cfe1a0c0bd83630152028c33d867d032e06645aa823b207a1a4c6ae906786aa140459f46a38886057c026806d01321b543d786fd0da21efc386867f0d0605ec1b181e305be1a8c05480a30cfa) (ReplayFast.packedGroup 6 0x1164006827f0cfa0d4416f86810cfe159c6cd806d009a09dc1a5867b0aae309460f85fd0e2b1c5404c461384de3dea29ac67b0a6a184c21b9035213d184e30985351b4e01b4006804d0cf62ebc6d584491b512ebe30985351b4e034469f834b00da0034026867b02da2ebc81a881f1b42026436987c10e0a1d3c7918da5194602bc13d8d5b033a338a651c67b00ee40444224baf8c2614d4543c4471b4d14d61a5800d0cf618d4314816b0a6a10dc5d7854b206a15447918fcf05f240a46578ca31faa0b8c54685ff150d328e029906f1baa1b7467b87bf21492ebe33d8baf20a6328c6ed4baf886e40d229ac53508a605ac036804d001a0d2c81a881f01321b443df86ef0cf6152c2a880530c6a18a47e782f9192232bc0ca45358c260d2c006867b0cfa34b481a85351a9a351c6a9869301a22ba442880af05f640e229ac16b00da01343098d2d206a207c04c86d70f3e1dfc36987c10e9e1b443df86bd069619ec33e8f231a6a14d417d8ae520aa2ba229ac67b1e4605ac036800d175e14d47f9827b19912ebe6e48d6501a22eba29ac16b0696003433d869310a214d42a88cb7015e09ec6af8f9b079611f27cdc551069601b47cd83ff082611ea65bc0d102ae32da69ac16b00da013404c86d30f821d3c38286e7069619ec33e8dcd1a6a3dc406882fb033a417c1ff8801044a104c03f823d011a32fa696c16b0c260d2c036804d0cf619f405380ad08aa207c04c86d10f7e1af437a84471b9237343498ae905f6357c65b902d047608dc0178d2d032e08f435381bb01da33627fdc5e715c936a62a790350972207c6d447f98f821d3a309c61308b20034340867b0cfe1fe466ac56b0a952ebe03b827b015d1fe62298613869601b4026867b0c26373c5d78dab1a7e05b47918da5206a207c6d080990da21b4c3df87c10d7a1d3c3fc836900263e6c1e58cd49b9f19ec21d843920b12ebe0b58613069601b40269035103e026436b879f0efe2ebc6a68d531a471a4c2ab8534975f19ec791806d02d6013404c86d30f821d3c1a5867d1a460f646e78baf05f62ba47fd8dd4975f1b5c3cf877f0da61f043a7816b069601b45d78d349b9f0f2c036816b009a0da40098cd599aa0f0a691c67b1e461b4c3e0874f069601b433e8d231b9e0bec5748da11ff710147fd4dcf8cf63c8c36987c10e9e0d2c0368d3519b6373a364c04d01321b443df86bd00b2001c7c24613869601b4026867b014e02b421b86131b5605b479184551b4a207c6d080990da21b4c3df87c10d921c143a787f90012004c8488ce31ab5424633e9037046e32c411e841901011fe620283ff1ab6106481b8cb08c2710dc1a5806d009a19ec33e816b08aa207c04c86d30dae1f043cf874f0efe3c8c3098eef0ff22ebc17d840515d23fee3498dc0975f1164340867b1b9e1a4c29a845d07fe2ebc7f990370861373e6e08d6507fe40dc20c8cba8ff301341a58455086e01b40b5881f01323bbc36b879f0efe19ec79187f90c260f641e586d50f5e1bf41b480131b9e12e41e285a503c9373e0b584370a6e373a777c6d30f821c14373816b00da3dc469a905f1ddd1fe633d8d4d1a861fe46a946138cf63c8c36987c10e9e0d2c6918eef19b605ac21b80ad014e0d2c03686129ddf1b4c3e0874f086e0284053834b00da3dc41ff8413082a10646dc8cbf008e0222309c6131b8210146b245378d2614da691c6d10f7e1af47cd4cdb8d2630d2437c4590cfe1a042b3834b0cf619f46ed8d350d47155c351434b81760d2a3e9c449015d0d2e66d8d230fa60d2c144900500150d2e3e98d23205e42441a5867b1ae23c8c8408d2510de425a3e9cd230cf6336c00690910a96014c33e827d1ff60d441758eef01a2324409d8f9302861f4a7fdd0911a4609f4307800d0cf6336c2a5840f069621bc84e4d239ff6426c8518d22a14b1bbc0ca50a3a13619ec66d800d2122153c31a86290cfa09fc1a890a1899a0bd284dcffb0bf60d2c33d909b213f3c8c4374ffba12236846d88cdb0696424433d800d0a9e40d425c806d1a7e35c47918fcf0fe23fec0b08da519e2356c84b83fb01b6067483586e10f3e1c240a1822aa13b335c84b509b903e425a84cc67b1dde152a84bccdb0cf60034848854f09720d2c036804d1b533f3c6788da901b605a40948faf81323ebc07e509585d60d42849c67b082301e4208509188a6336a567c5e915ed2b265658acf0bfa2b221a5c0bb0695423e17185e9147d3e4e13e80ae996f32dc81b8d5e84531b9c382874f04510d2e33d8f2306953dbe21e8dbfa1023dc2659c3d108bd103e03c867b08220dbc207827d20da02bc0648efa86970d2c0b58cdb001a013433d8f6f086e153c2a584b90aa2423c7e78cf31b7e036c09480fd0dba1efc3778f93032a055c1aa8cb31aea01cc13e90889f2733cc1388f931a85423e1a58f6f05f619f41fd8af6a1170d5455b405b80b63fae7f581949edf0d2c138816b19b601b4006804d0cf6026436986d50f821ebc37387050e9e1b7c84582291f9e114c679854f01b612e47b780fca1170d2c138806d02d6013404c86d50f5e1b7c66d845320de4204845506f8cf60034229854f0972013483780db01fa04a46ea508d84fa183a845c67b19b60034229854f09720d2c138806d02d6013404c86d50f5e1b7c6a5819d20ca34c483750859086)) (q (ReplayFast.packedGroup 6 0x3ba46d180351fb6016211cc0990da61f043a786310c5216942de8f8507d23322003c16100da0134007881f01321b543d786df0696001c6a98d4b1b51001e047816100da0134007881f01321b443df870d0a6a0d2c33d840f0d9201dc11c85a5000e30d4004c67b0cfa17f40048ae4800f14d4036804d01321b443df86bd1ee2001c77480591b720f546ea46c9801e14d4175834b0d0619ec33f8d6b2106327c3498363167d103e6af8dcd04721694207423980ee026436887bf0e1a19f438a8f8505be065c6578239047a0a42007c16105d601b422a86c920b621bc00788511a7d003e036804d01321b4c3e087050dce115429a834b0cf619f417d8801028a003c112823d048208fc6988ca690df023c0b0806d05d61b2482d845510a2351a364c4550d921fc46ad46c990de058422a853504d61fc47f98d370d920f2c036804d01321b4c3e0874f08aa0d2c3078609013e41cc664c47900263e2a653cd1b194d32de209847890df14d4047867d1a8e357c6d3827500ee0a1c11d823702d6065c11e8d7c8a6b0bac29a82510a6a023c175900b1af114d604782eb1af20d2c036804d1ae205ac4378d8304f2026436986d50f821ebc37387050e9e1b7c29a8cb7205e340c6aa4cb7888e35c46c1816b069634e46968cf51afd21be04782eb1af2112c1a5867b0cfa14d43f88d5520623fea047c08f086e10f421c8f711ede36c421e84391ee2373c21b834b001a19ec31a86290cfa183c1438ff31e463f3c6d28d4305f233cc422c2fb05c628e229ac67b1fa1023e175886f04a221bc1a5806d001a013433d867d196e023c8178fb9108a05ac04c86d50f5e1b7c29a8cf515ce327c17d8d230a9d14d6437808f205e0d2c422813f0cf619f467b408f996e003433d8cc910de207c29a834b00da013433e808f1b4234fc422840f00ee16947e68f85047a404a047c86f103e01b402680990da21efc3868535069619ec33e8c3515ce00261928298800f01b402680990da61f043a7834b005a0024003802f07fe35f465f8413047a023a65bc86f0696358c8178cb7108b19ec6d08d5b1e46211265bd02f10de0d2c09f867b0cfa114c64f8cb719ed358e2298baf0cf60d2c43785351e46207c05680a700da013433e8d631b4236946178fcd0bd208f411b8d5a9ac70d2c4378453015a029c33e8d63047608dc0cb823d1afa354c6d4ccf51a9935f6036804d01321b543d786fd06963ddc0f182df195d358e437834b027e19ec33e8c9f19ea33de81d8ae699eb19ec66d453585d621bc1a5806d009a19ec6b88d830a6a05ac13c8077140a026469c86d50f5e1b7c67b8cf51a5b003433d854f099a12e46be4cf785d60d2c33d845319eb336c6bf486fa00221bc66bc455210121be006867b08aa21bc664c16b02d23322437c86f08aa01b466b8d3f0fe209a44288d5a99af21bc135834b0cf619f467b84550c12183c14386c90b5e0f6c6b4486f85d601b46b8816b08aa1fc48408d551a7241f4428c19d1a611b260368d371fee1b22422cda50bd230ba29ac67b0cfa40c4573440f8cf630d461785fd18590bae1a5800d0cf614d413e82eb086e21bc30790531b42110420780d1015e21442ff8844881f19ec6e48dbb081e152a437c437087a10e46df42eb82c221bc29a827d205e0d2c036800d009a19ec33e8cd706a20b7c1758d2d0c1e36846b1827301321b543d786df19ea034483680af00e621142f490629ac700346af80d1015e01cc8304d2d80da01347778f9b04e6026436a87af0dbe111c67ac04d207a33d266bc86f0a6a09f4817834b00da00340268fcb0c1e335c04c86d50f5e1b7c6b18d2d1b523f526b1cda71b4203448368d63015d36a633d867d1b513f5633d8d6b1ab6357c34980d110a202ba7e5c45308aa3bbc7cd8a87193e3f0633d867d05f61a4c5744f9b88aa111c6e64eef888e357a6d4c2fb15d2200434980af01a23732671c45708963722437c16110dd33265d78fcb19e121be4378535001a09f433e835105d60b7c671902f1b523322437cce30a6a09f41a5806d001a013433d8cd701321b543d786df10de42046968da11b563c8c8448d6399463692696c27d205e0d2c006867b0cfa327c2a78d2305f620048444d23897201342668ce91ac6036c09480fc993f19ec33e8d651bb63c8c17d8c9f1b8121be036804d19c614d413e8cd701321b4c3e0874f205e0d2c33d8eef1a5a1b5c3cf877f0a460d2c691886e9ddf338c8468534904f10644134ce38a6a09f4817800d0cfa338c1a8816105be0bac22a8da11b5301b40268d5904e6026436a87af0dbe40f46774d359862307c2968bfc99c7338c2298bae99c714d481784551f720d2c036804d0cf6026436987c10e9e338c696cd5b1b423c8c6d285e9082e100a671c535205e11547dc806d009a02641a5867b0cfa3bbc65b8ce319ef0bec5734ce388a6359265bd02f0cf619f43498ae918620bec8244baf82d605b46d54535801a18d4314867d0a6a09fc1a882f5175e10dc65b903504fe36848298441108641b47e78dc0996f10dc22c90991b9d2ebe29a834b196e2ebc81a8da104fe003433d8d931e4603446c780af00ee412c4224baf996e14d4006834b0d0219ec33f84592132159c5d78d4d0aae30825d7c16104fe2ebc664c60f1b4132de7e081610a6a11546d080a71a7a09fc0069089175f) (ReplayFast.packedGroup 6 0xfc3f8c13700d11c562f4903e8dbb18d431482f90d0619fc33e906105f621bc2f48a5306c22ada351c6e70cfa083c35182fb159e19f46a98cfb05c62902351cd6b1a6e1c542d38d68828b1fd400980a9014619f40be814504520fac36e801b007e08ec35146dd81560274318862900d2042c10785bd078d1a8e83086a3193e3f0443746a38a021fba114c00719363bb46498fc118f240dc0ab8c66828b004c0be87f5103e057c34186810cfe0514114903708620d8436e87f2845301b433e87f105f61a8c6ed8dc9088217a411480c30f821b4c40280988d4714047e086a28feb365c00947f3811a050c3a7471580da057c6af8d3719d210e4061805105c61c523f8c67f0d02159c33d867d1abe41d46b28557150a30941968ae08fdf055c65d47ed8cfe1a042b380070cf619f47768c930fe232323a7c67b0cfa28fc51c83f914691c26006808c8dcf001c63c82fb0e9d1b862fe8aa68a6f03447c4401380260bae81b8c9c820703443e9407d9f4a0202009c07d0026401c0b58169175e3f3c67840138206342483c8012820741e45d7407d9f7e0bac29b90070dce361c31a862905f20d2c33d867d05f601f46a18cf31b8601440ce80db05c6291451f86930bfa37040f584530a9e1c0425c87810dc6040a03ec6350c520be41a582fb0e9e033403e83fd9a7a0b8c677407d85f619ec33e87ed0fde28e451f83fb0a02100c2f483fd01b6354c6ed8453033a153c25c906502061b843cf86ad0e120054112802d00fa08f40438cbe8e9f001c33e8c7518d6423c64d46e78a6e401c31a862905d60be41a580070cf631e46ad8d3719d235ac02880db05c61b9c229854f0972040c370879f0dfe082468e819903c51b9e33d8d6520ea1a4c54645378dce14dc68646e7811e0bac340867b0cfe1b9c22a8cd5011e0a0431a862905f21a0433d874f019a02bc03984310fe6369483b8da7104e32c23f9c67b0cfa0bec3f78801100e1ff483383f905c6350a3a7c6350c520be4003867b0cfa31d46358c831dda2112373c08f050218d431482f9000e1a0433d8c791ab6357469b8ce9019a0b8c22a80af00e61fdc3fa843107f21fca175cd5905d6401c4218fcf0e9e03341a58a051b4a41dc6d08ca3015e1b9c8274a059f9e401c7df8a05149a2be48264a4d85f63f3c066867b0cfa11042f4880515ca201c2808229015e1f043698099016a1b9c65d4a0585f63f3c066867b0cfa414440080af0dce21be0ab8cbe8d47376c340867f0d45214615080ae8d47159c3518dcc908735641758fbf1f9e111c4218da51b82370c17d86931a51210e33f86810ace10dc1a588431b5635346ed8dc900a2030c8198228908719ec2808fcb1b42155c2f48c1e8d4719ec33e86a28fe3155c570474f800e19ec33e8c831912326c17d85e915ca3f3c776470d800e030c64646e7819a0a747f1434b869609c41378d3e86970d2c6ad46dd85be02346c7800d8a02366a003c00d1f02001c68346c988ae4202201c40319f514de68085e7029d14d682d8d251aa9103e15280ae880717a4674434b84ea34da175c2811ffd023e2259034802705bc0b98cf902a6344a008c28d1ff9001e05d8006801f1154057400785d6003c128800f000e10dc6d8400f800e0bac1a586830cf619fc33e800f0022004c04782fb06c608e61aa8ab0811f001c008867b213d00460038011051610dc3074011811e003c0038095012e10dc006804d00a619ec11c90171a7e36ac2a784cd097233c464880db20d61b7437087bf0f3e1af437f80551fb200d42d2801086a302347e782f884730d2c175816d8d0619fc0a2835f0119051631a862905e1023e0078007086e023c1a5800d0cf618d4314867d1b4e420417d8d471e4636ec21f908510860b8c17c8a38811b32bc526400f800e0bac1a5800d0d0619ec31a86290cfe003c82980131b4211046608077140a41341b18f231f9e0be46d283551499004e7e98d82801f001c0048d5b1fe610fc83f8d64801310dc3f8400785d6001c1288007051a023c004900919ae351a004c5350012099c00680070cfa0a341a882df011e01b40268f7b0e021e0436c809902da338c30740098a6a023c003828d2016003433e835105be0d341a9804d1abe01dc5028f830476351c11e819704d23ea2003c535011e0bac1a5806d009a19ec0b08007205e349404c86d30f821c143a78009001e05146d38da11e46369465185e9080a100c0098413044e08f41208cb1019602320a2c2fb0cfa19ec573400f8012023c0b0806d009a14d41758007205e349404c86d70f3e1dfc36a87af0dbe0d2c006867b1ad6356c7e5800f0a9e336c64f400f9ad60d2c25c8d230a6e327a004c08f02c201b4026853505d6001c8178d2501321b4c3e086e7001e05140048da6828b0a2c047834b00da0bec0a280d920123362007d02f1abe00262259080800f023c0b08535069601b4026867b001e207c04c86d10da61b543df87c10f5e1af438686e70e9e1bf400380091b4e34fc6d08f231b4a3f6420285a506d600467748da280130d2c40f867b0cfa0bec5728d1500123f5c6a9400982c201b41a582fb028a001406a867d0cf62ba4006804d1ef63f6402a82df0012047c08a8010800f023c0b0806d009a003c40f80990da21efc35e82eb0696003433d80071b4e2a1c69f8d5b1e4633846d2809f0472)))) (q (q (q (ReplayFast.packedGroup 6 0xff632085a087f7190c25b43658c8612ca1b1c64309690b6632282d885bb191416e42d78c8a0b5a1aec63f0ce50d4631f8676862719f4189430f8cfa0c3a185c67d06150d2e03a8ec8829b01d40a6414b80ea052a0a8c07502a10bae33d8514852f1914786425f86ea3c1a11cc007192d016e2ac83d900b508de36087af0e220a62114c65d0ce1054e13580c102a50896387870482a70d5414b414f8a96153424a8512811f09d4028816b20ba023c7bd40998d0e1a3c1af408f8dfa1ebc39a408d86ca1a241ae407d8a5a260a007c7390ea500266c78d870012023c0068071027e18d4314815305e6053c33f868306be02341fd800f205e07fc29a807d0a6a35bc0b7804f01820d547de8f7680fb01c40a98ceb04be0d5411b400f801204fc31a862902a60bcc0a7867f011e1a0c1af808d07f601c403a867d044a0ff483e800f1f0202a40af807d1ade3e8433e80c106aa3ddc04c8a330daa08843d78ccb0dbe061203ec15319d6030455e400f8cfe1a0c1b18153044a18d431482f9045201c409f814f20fa02341fd83f904be3e04054809d02de41f40a98225001e0bac06083550fde3dda007c239001e01f41aa879d1eed01f66558d1f1aaa091401b807c85d7089469c8ccf1a3e41040cc8f970309097e0a98ceb19ca059406083551eee08f411f86b119d108a600386830cfe320c63e826b06c608a211bd02f102e335c201422980e2054c0038c7d018231ac027816f06aa31a406b81211f0205e4649843f01321b4436a87bf0f5e1bbc36f819501f603f416f85250119061606b812101f5023e003808f04063202047cd87001201d433d867d011e09ec823408f8012054c31a862905f2023c0668185011e03340a981371f1a01d433d867d1f590616341867f06c200240a986350c520be41a58d8f011a054c112813f029e1a0403883fb07f23564677816f046e08a4218803f1a7a3dec38087810db21d6c12f811f00d20f2c0c28d9284bf1b64371809901f6035c0618cd8846f0b8c69e422986a2291a112c04f00a2339a047c13f029e054c03a80070cf619f463a8c8918d6014413a807102ca0b8c0478c9b088217a463c86b1205a40dc13d823b047a31c46338025016a00dc03e878b07f205e454686931925023e0388051000e19f4140808f191a1c3421c80990daa1ebc37e822503d6065c0ce823b18f108961408ff8801300246834145840600360038c808013361c33f8683028a0d8c004902f0cfa00346ba8d5d06aa08da006c67f0d0605141b18009205e00341128229019e159c1f5844703fe096c23c8fe3205e1a0412f843305d607d477446a3820a039a12fc68304be19f46c1879d1295159e0b5867f0d060d8c81785351f7e35546b5844101820d540ff881916a908a61128009028a19fc3418363001a40bc0ff825b0ace330c1144567887211046e64229801240bc0a2867f0d060d8c112856705f61a0433d867d086208a43ff880507f21fea114c683001240bc0a2867f06c600340ff816b0a6a3efc11445679aaa35ac1aa85e116a508a61148239818202d465542298452055c65542298f3a3f32112c0090516051433f868306c6420422b860b03ea1c22006d02f000e31f411286c90019051600480070ace00240038229028a002410180071936001c8178238828b002413e90050012001c0a285678406320a114c203191105160048145040608a2115cf9f04550516004902f011e080c0038c7905f61fb2004c0091a0d004e0218ee68013361c6c78009002618d431481451b420bc42b385e114a5159e33e8ab916b20cb452a43518e9e0c9453642eb8cfa0bec38a42398cfa31e417d8ace846f0bec55c41e580a20792007c0770d0619f47d18236801b001c33e8c9b18f217a417d908a8013003433e828700ee08dc11e801320fa05ac036800f1a8635d40288355018200247bb400f802600341438ff50d0601dc143867d046e08ec0d18263047a41f40b5806d000e00240078457015e031c1758c7c801f19fc341836320fa05ac036823905d6031c00742eb800e31d4060805106aa3dda11cc0070d0219ec33f867d18fa35fc0638501015e112c2b38d790aae2cdc5708325184900366cb800d1b1d0516341867f06bd0036359867f0d06004c1b1814520fa05ac036800d05d60bec0ce835104720144225867d06aa030455b83fb1f910d460098d6e85d719fc341836320fa19f46aa8355018208e40a18ab707f641ea11cc6350c520d420b6c6d701310036009800d02d90896003867b0cfa31e463e8eed05f608e20a2cd3d00260bac83e86830d0219ec33f83630d460514063805102d601b436e82fb033a1b9c36987c10e0a08943f7c23d1fc51b9e3738d791b92030482146e78872030c04c46dd8cfe1a042b3867b1aaa35946af83550a02155c59b46a38cfe1a0c00983630d0219ec21881450d0219ec33f867d0ace1a8c17d87ef0a022b840c78ab08d4719fc34085671aaa32a46b28d5f08320d542ab8b1285d7001c63c82fb0d0219ec33f87ed028b115c66a40138cfa004c05180a9013a02ac0af81451a12343467f807100a209d417590071a2e40b481b8237088233f4650823d006e1a8c05a807c8d47001c6368413083610646858d0f07de11e2175c0ab206905166c38d8f05d6004c31a8629028a0be43fa881f013a1b9c35183eb0dba) (ReplayFast.packedGroup 6 0x361e6c38730995f0c546574d8f9b1e366e07680f51201363e44d80ef1401361e37385029b0719f418a86909aff12346bec6650c7935e634f8f128ea71d4c1f94d758cca134268dc6150c2e346a6b8c6490cd1356e2ba8d5a9adf0af416b4d6b871e0e7c0154d699cc639ac2f48e749acb196c6b1c69d06b9357e039807703b209826aec1cb05b9356e2e78f329a13029c04d807900e634226acc7b11d953556236856a9aa7019c09d46798cf21b742514d4d8dba19e26a5ce0f1a8f055c6f94d4389e234fe0788d3985a234de37787bd0cd934c615780ed05a134b628e8b3e9a531ecc38c90189a4b16fc2894d23890a1292689c07900ea14646894d1f9c0e055c6f84d1d890613642524d1b894a345e1688d158dde1d9a689c48f096d343e039807704c1343643585f10fb9217e42f85ed10d5342e79e87ca8d730b9c35c87bc9a1311f42184d038a52140a680c495096d1d0e32782b505a21d0c1734cff8cba3d0a653c31d194d06be347836682b338a472981591c0103ee7c880fa835b06b40d7863c99fb034423d4cfb82520402045c0c9049e022a67cc177060e052a67bc6510d2d33d622a83c699e7111c23c4cf1834608ca677c5c7172933ae2fa8c5699d317142e08b8e8f8b1f143d84ce7892e132c1bc863c95472a8c2814ce58d361a42671c5e90801338603b8285015d336e05e805499b30c141a44cd78ce21afa66ac04f1f5d333e2bd8ccb8cc618f2664c0a1013e183a112c267052208948114cc184ce066c11f8226997f05d406e811c9977114c1e34c8d889a3232659c65f1e8532c6064808a995f0cec15f830a8a6314c42ff869499570cb47b24c898a3a3222654c48309a61292653c2a306cd328e0e582d699431a743484c9f8a3a0d8a64ec4950a1d326e1cc8f32992f0d8c31b8f329927123c2574c91850a0d3a646c375078532262b5856506ce040c1b043b18bb20d721d4c3a9003a0ec2641c04708460dbc1d54c818a32123c2584c7d89061d842514c79891e0d8a63ac325060131c61d0836298db19941794c6b873631a6246836498cf0e6c1fd4c258636307e0e982dc975f019c09e4b55855e0ca41734b3f891a12c259bc2b705b52be618d82d895c30e841fe4acf8e5a2af638d8750950f199408682f2950b135c7b34a6d86420c32529c5771e652936332810d09a129161cd8f32947f15e40154a398a52141251ac06707e528ce142834c940b146c4a549938af215dc0154983891e12d24a5c6410d2121be18c8690908b03d40ae484385620c0a413c1a30469207e151835e9033409c4028776902f1cb4402c7b50cd9141e24285068df30a1418386f890031a3c21647ff8a3612da3fec04701111fee01f80888fef150c24a84b48ad305d406e814a8a1314241a545638ad21a1c2b147f5892a145c29c84b48f1f0db4266878e86e708fc1b947f3806601623f7c57f0c791fb612b86908f8f09fc15547c386f20ddc31e422b80de09c417d822a8d5f147c21641bb83761abc37142e3888e0f0a0c2c2e303091cde2468362866f1cdc19b47c19f1e078a3dfc2b705ad1ede22983c88f5f10ec38047ad82f602ba08ac17d0229061602881850dc63e1c30947ab816600bc02a47a984e63f7a3d2c5210d21040e13f817f02051e8e0bf87948f431234257401182f600423cfc5a507851e761b883ae8f37115c3ae4795851a3c123c9c453099a0f1a3c8cf73202a117a3c7c45307811e3615882fc8f1714842584787888e0f023c2c2cf0e321cf41ab467581fa3c3c33a4781813e02741a6477f80520eb23bcc70120ad1d1e0bf87468ee30db41e4476f9f1e184a3b6cfe700b11d9622a85488ebb0a343084753888e0f223a7c36d07ca0eba3a6c02501be0b640ef474b86da0eba1b9c2670336264c113437186e60dc431e4747851a0d3a3a1c7210e2d0bde33282f085df0bbc31782f680b7013402d474180a23e1239ccf0909a116c61ba85b08e6702fc659440580e21012392c67d1e5106160b181848e3f058c835471580d641a202cc04d00b10156026805480af013402b41e380a2078a040c06b0101089e0378226880301c420041e780a2079a0f5c05103d507a602881e881fb013c07e40ff809e03fa080c04f020103ee02780fa87ff01c41ff42298c7e08a2387c7b70f511c363db87248dd31f0c37446738f5e19ca384c7af0f1d1c163d7876e8e031efc7b546fd8f7e1d3237bc7430e811bce3a187328ddf1d0c38f46ed8e861bb2375c7870f091b9e3c387788dbf1e1c3b646dd8f0e1d9236cc7870dd51b5e3d187948dab1e8c3c646d38f461d2a33bc7c70ced1b4639c87928d931ce43b846c18e721d72359c7810f411ac63c087908d5f1e0437b46ad8f3e1dfa354c79f0de519c63e086708d4b1f043a3461d8f5a187233cc7ab0c3919de3d2861c8bf31e6c2fc40158d5e005233ac6ad002919ce35480148ce31a9400a433785f605ac13883368c27014430945a38cba19d22d0c0771e69167e03b8f368b3b18fc33c45678c7e3bf229ac63f1dfd14560678ee2881701e4205408b80e6022a289c6410b390b6e32282da881b01e4206423b80ee08ea119c077046508d603b82348a2301dc76e430d8cfa0c32258c6430961143e33d850e8a1b19ec28844b78cf6144a25ac67b0a1902260398088810f01cc04344b38c82168a201c6410b3d)) (q (ReplayFast.packedGroup 6 0x2fee2948bfaa1bf0ca410f50dd8cc615f431e50db8a5e14a460450d988ba156a86bc52f180543562708c02a1a715e40e18512a1a319b40d98f12978719243258bc2a19f198431e4ddb8182376a534c5ef14d129b67ae813f14d91ad635a866aa19b11fc6b8478586521e12865c0f10949432602483aea18f17c44a050c58bfa194434a4f55855e1e9c7aa49a183ea2682861c0f120c1430607788a29a2f345c25550bf8a5a1a5285ec65f05e11aee2e284e10d7619b285dc6d50b51196615786590ced286e2748a1aa17315cc2fe85a892ab17c44aa4a3f8966144c1d28a3e92ef25dc85c85f517d142e62f8897792ee17b44bd46df8dbe194c241852d097d42de33182f4a07340e465450b581ae335284cd0991d89347668b8d1ca1670abc1674bbb89ae13a4601496ba16230fa49fc5f10bde24fa4b4c96912d527ce18a82bf06760c324d0c6631fa925ae4d085f50be625aa4d0c9a10bee2eea4b4c5ef0bda17c44b44943928617dc4f950b189d242be07a9060a15b011404450a5855e4292855c28f04b542a62749060969717cc5a550619a364182853cbb1187217cc5d94bb18bde17b45d84b158bda2c52852c1b3059d428e24e81490a1d3d4e7a984a8a14319f415f8ccea13f0dd4226840ca13b17b46014cf78bfa33da84dc1cf04b54266157901ca12f21a42f6885ca12b148420f844506c61244247841090df19f443750918ea20b441578a3ca11f063c0c3891ea0830c74820508d9e2619b2829d0531ed1422e2e389e6a11310442228434a10b42145c284f9123d421627984f711c5420e055834ea103185434c4c058a5e301283fcb8709ee23925fdc52d17f541f639688058c922012650c31d194141ee27984e1180940ee81d8c5ea0f30a1483bc177069941d62f68c56a0e70c84172446f88de02ba672c63f19c93d2632a83290d2d3cd62b9864b1e691e367a4878ca0df1d447ac8ef4a06340c43e5506d9e961a5a835c3991ab541a61be8f328ef306343bc506785e641960ba906381ba0532830c66d1fe71ecc38c87611fe5417e1be83fca0bb176481450138546404a82dc34505e5416610c824d042d415e2fe8b94a0ab17f45f850538bfa289a5b3c4dd09e62d9a789cf130f65414624c863ca09f171c7b34a8589062a12826c5ed16493de60778f789fa33f4409d4ca18c7e3282825c8431e924062824c7c50cd917ae2b985fd0bd5411e1928adea0870e1479750418546098a81fc46d0ac12a1607a8a84a07b1744289503b8bda3152542c64d15093cde79b8ec4a0731d9c3778f469eb70abc07a8f5b1d8940de1d2903383b60ff2717ce211c5e1a4c71550318f6a3bd2817c0f517e940b60e783fca053073c259502389ce13a45c85017839e144a809c1cf04c540460c488ce9eef03d47bb84aaa0173ffc5a9500983520a0c11d50078bda3032802c18f16ad400627384e909a62e0247dc4dd11f53ffe2f68b4c9ff70a941314ff98bda30ea7fbc5ed17d53fd651385fd145d3fce7a984a49fdf139c27489e89957288c2f68a2a8edb02fc3b6422b8caa32aa0b5c16b0455016e05f805a9f9319347e4479580e61e527c2c0371f0935fe3218d7e99df17046774cf381a233ca202c44108093e9621c8fa499b705e466d4f9b82f23e6a6ddc17b1b753f8e1948f4c8e2b02cc38a4fc780da19ec0388fc69fc319ec33e8151004e3dfc055841102ee00226afc31f1abd3f6e34d8cfe8a1305e42844511850614427ecc04503bd3f5e036806f10850a1e22b8287015d1ade35b8eca9fab0afc1784d1d81e234727e9c5dd0a69128e167861b09453e3e7c780549fa304f408d4fcf847e054a754c451050e18320f5c17f0a9506760ce81ea9d2b3a5475485e91cf13f2e7e58c4f0be62f127e5c5ef0bda2ef27e4c4d70906130a7e0c51d09613efe49588f7070e24127dec6650cc60f124f2c9e501ea2db2674c66521412e365c88ce917191e5606387949f73066413a81e28ff7031c3fd4faf891e143a7d6c57d00553b4e3248ed30d293ea61b687869f4b0dac20a83fe9b7f16bc6df45a18352168266dc44f0a16152a305c03119b506860d081fa8c131824056860a9f47136426f84e517c93cd679a866a9f4314841b14f9f890a128a7abcf570d293e6e285814c99ab058c0608cd49f2f19046bc4f8b8c6e0d8a7c4c5210e6d3e1612480809f071d842534f819fc2118a7bdc2211d7d3dde3b386ef05a93dc6326866c9edf18dc1fe4741833a1d027b5c26f1fdd3d9e3e28ef49ecb049c0b181949e7b193c6888f469a6f34dc3a84f378f661c647a34f358cee1ec2794c5750a253c4e38c82d49e1b148459f47ed88561fb2784c48d18e314846384f078c921a526edc1991bb53c161928f5c9dff1c641674d638cbe358a77ec0f109551e1615787849ddf411414a4eed86420be2773c5dd06a137966f581271bc93826092812b1c113b8e1948f4d1dbb0d5c764c6f70fa1381e38c82d09be319943e14ddb84d21d026eac6370c7606c26e7c2bf1b9b0c641864dc9833209dc0f2476d88be1db43ac4dc3807e031c0344dc1803a008c0148ec306c936fe22a83c29b770a2484a4db98a163c920f5c26f03d509f613e824f035208d26d5c51b080e1fda6d0cda10c7936a62f78a6a9b4f2f142fb89a8978317bc5e04da58bde2e8a6d1c5ef11ed3686228837b0819) (ReplayFast.packedGroup 6 0x440e0868138876f0b0c1608575076e35ac881897ea36b317c2f78bc68f8b1f146b851b384c6098414f823aa36314a47a651af80e601e421951ad80ea01e425b51ab991a0b8c21651a9822241468b784d0988b044417a4c3192fe414260acc15188a149461851a7820a0bd28d2c1f320ed468e1d08f32a34315d4875c66303ea43aa8cfc577072a3cca8cec579038607bc16081b0a33718e431582f2a33315e40e181ef0361465e17a82f303e60d324afc5f112bd465624284a8a327148c2b248a5864a2292549c17f0699296e52d8a92a1b715e40e385129803436c6008c2295532aa45ad5191857e44f224bc665092d463e15b8cce96ef13dc5d04b0596ee135c2768b049c1314e464e4de59c1237928c6c5390ac9462e1ca918989220d8a565c5f70be22b2a4a6c5ef1299461e03a80771e2d461673b8e7b04823802349ce831d1e1a4c748518382fe0c328bfc67b22fd460619282fea2ff25fc6be517d889215328bdc323137d4476316911c9afb12546be414f829e14328bcc27b046545de0ba8116a2eb0ae416c517381ae03f28b8c2850475424e849800894df0bd4178817b022d296e53784f314b53ae675c84b6a2df114c1e14b558caa2d52554caff06462aa28afc409085942d67438e9f0d263a8a531c0db19a9297603884412169296e52d8a5d09d2298a35cc6490d723d42758c66312fe18f252bd15f14ad237e46f8eb0a2d70bd4895c0e10c7944468b58e98a0a319948284f578a2618e416b499f85760af4015497f85823d5a4b2c965133a139c4bf499782fa04ea4c7c99f132e14944c74f57858600aa23bc44908ed2dae7ab88dd09ee2daa7abc4f109d22382768c6491da12aee3248f5694af2aec1968a569d0b15647424c018a5a3002800d111200244ac5f2516d9ade0b5c15d802aa2d73a743498e84a2d3199424c82c30c792c3e08682ee961318ec1784a93952629da50fca1f161e2cac2738b46943f287c27684e91611290e7a48a430d2d459e74383551cf5459619282fc918b0c8c462490b9216245c297890ca2c724748b0c5251229457e1948a43864a290a8aecb3d0a522d1a818c70d0f95354e6948ef496df40c4783495d821a354a481c4e5120921ee5fa893909b2305a43cc87b09da13c443c487b92ba13e443d48e5920613b427888e492072dbc27c890297972f2c26b84f110f92f2e4b984e510f5257e5e584ed09ae257a5e5c97309c225725bbcb0309c22c7a5b4cb6909da135c5bb4b69979613845b4498d92fe263426c8884a2b719248acc64d1831455e2e08a26a2ab1a6c6595153813e02741a7515186da0f122e1c5c318b53bb63298eec954714bc551514f81f2390279cc5231fc52d9619483569547121c79c4387870e2d9234ac6530a5e121c551869496cb0e145b2514d88e211a4057491f923e1394601514b89ba13dc487514989ba2f3a4f7c5f313dd3eb6330863d0af715ec7d65147a1ba00aa776c7691d9a121c29784c10d3203dc77651458a5e26128a1c52f14d945061c88362a27f1f5c2604a6d8f661ec43ba8ecd14da140a824c6492091201610f88050f95206626e8818838307040e8802aa27b19947b0513b8ee63d3a4d4c5f50bda26a27aac64f1ea944e627884d7121944968928716a26f0e1c1c28b628d5b05b43568532a26b0abc07882d0928f251c2f885ed134544ce294852d17fd01f6294807ca2633f8c7a590b2921714a4296890a88df17f44d3446788ce11ba897c371075908a62ee8228a25b1f0c1e44ed19da219b2895c4f516e520663268818a25333f406880ad0555449e2eb82288807074c2014497892e18f2892c7730a05448e6b58f3299233c5c648830c9a3b03c468e5121889e103288fc3811e5d447624a90eaa20b068c882494389e2430a49fc575080511fe23f866c875724fc4a14029803600a41d54d0380860852665c6410aea332a4ccc4851a05259e4b38998a2370754259511987260ff2888d1112001445e27484ed09e22382889cbf30be225f2888c4eb09de2e2a549ca9309ce298a7f7c2af0c9e0b9250fd1111645277e4ef89e9143e139c50449dfa2263fbc27989dea227278c27689fea22313cc5814a6f94de13b452e5001924a23a427389069d73113c2a64b67a22640045b391109d6b3ad42ab8eb8a22b0b141854231836208c40575113a22e44548895117979a2f942708b6aa22b135c2768b78a2272e2c26a8c08a2232f4c26d8b72953f1924327864b153d443e2bc81c307f94436186830f00ee0b12885c07500ee0c3a46fc4f709ba13cc46f4eb19d62139427c8b789d632384270890c9d5f15542ac8eae9d5b3ab42ab8eb0858b0b14163802a9497193c3268a4aa113422421951098866441e065847ca20b09ec11a510383aa100a880c6491a71369e63085f1135d25b66d385ef0be225b287fc45d09e6156a87ecc2f0be2265287dcc5f0be226b287cc5cd06a143de2f88948a1eb198c0fa90f38aea17442de50f189020d8a76ecedd0d2d43be2978f0692cf17c42f78966a1db16fc64b50eb8b7a43a622a83c09da714b426e8ed2a1cf17c44cd4d658ba63592872c5d30acd438e3338ef1a162317a63cc51918f10dbe1b78ef0a1c3313c2e38b96928f313c2fa89a892531ecc38c89290bea22064a38d31110124a654b8d31125126665d985f713312df626e84f316f9))) (q (q (ReplayFast.packedGroup 6 0x17a43ab87f9080140ce20a91e89e7f02fc1ec8465202a015a51dc047243d229e18881770615229645288a688ef03d48604429819610a423b454b864a0ca451d414f8a96053c0574dff81c6052a6fbc58d16d92b6653c8ad906462cb20e0c1c105b521ce1f18f3290b3217c42c8d0c90cb07d410c48598b7e21640e784b3073220b242cc82510e616fc2e291c110c920f60e9903c906f17cc2f78858905b20b42f7886a906b20d426b84e9107920d641a84dd106d201e24184d709490c4e03c807700ea0c3c189868f0c7612da110cec51e7e3afa03fc22100f201cc03b807500fe37fc6fb83f90286201a815c521074246ba811c39b0e6d3e2e28e8c669dff01e4039843090e73bfc439414f8cf6029c051807900ea053a77fc0a7004616fc77f91e507913e1e03980770d120982773c65b1dcd3bfe32d85bf06a135de32f83509a0b0afc8c34ced80ee01d415f8310903f0c7440f480b80ee01d418c830e8fbb1f74435822110150b8e64682e3086132b629083a11f162b823ffc02709361ffc8fc84b493cb0c6429d822f222914ee01581492219101e203853b096923961d39032811309840648088906715e40e38ae085670acc07482d08e2b40ac38a4831945a48645fa402d87a200b2338d15714450dfe3c48eff0c321642118c0bf017a35da0cfc199033e0b3a06cc64f1a2242ca030c421019647fa028c5ed11c9005600a80ef01da190c3228a06802b005402880150c8603d448240518c8a227a016cdb70092487a00ac02d175e017490f89e51b3a18fc5d7802d00c2017491386410bbe0834103820f1a42169400a8d8900721904321864509422f3c41989fb10620dfc0da8d3b1ada09a40f286fb01d219c200ac0390b4a1a2c31186271b120f346c88d3b1ada0efc1de851508f201440cc82692046104c8d781e50df63e1c3558f85195a10846c687f500e20dac00a80d501ae03640158ced1a0a08c47be52279b122ebc3219226a4530f541ec8db2a44f12845b84f8f833202ce13481e4805b31fc5d7802d023e279491386410c7e36746c485df0b4a487c2d785b3008e01246cf8d3b195a34846e480b31f1d489e63f8baf0c8612841ea8b70805b27943208643005a00c401d8c950e9e32126e3c5550ab2371a912c4270ff947160b79172a0c702fc8e250238d161a1461ec5410ac92886345868502fe15924efd06319212596322863f0c86277c3208965036e2fb48118c3c93cb28844f2522380861d2a90fc6410c861d2a4f2d21f0c82190c4f292230b8e2faa4f2c6410c86191427689e50c8a03d484552238c862dc290dc4e909e2248a510d21b077618fc9128c5b0c821914911922701ea2882913d2230c8a03d48ab5225a43e170491186410c8a03d451152238c82190c910cbeb0b822fc290fc63f0c86191490ecbf501ea28b290dd21b0c8a03d4507521b8c862f4290cc0f11271458e345868508e615aa485c90b22c6249a90bc66305f142ae1918ebf06ae08748555215845e0c423bfc01b0efd1a9e05e86a6986330c401551cd8cbe0d728c1c179230505b602680bd04ce05b2351c48f057e0524351513f8c8619ec8e64ab78a523c1a45fc653227e1a620c8c4830ca6087c29684d3227d05ae17d84410bd205ac55b8191117d484e2468a4c9e773cb42418f3aa4230cb415a82fc9e37092405b8f1a9bf3056c6fc4df582b605546fa520f84ea07a2584c62d1611483605980588db7059406186daa417111c1e3520983ea084a903c52107f5411e5999047183137e60aa8df88e271aa4389520580460eb28fec0db01f9377e0d68232847f47f411f83cb1bbd480e27f814ca40309041338290a3ff111423c4ddf9a5a3ea268fc3e31f5108fe7e080b5047e04f4696815b02ae01ec34f83530a3a154424985650a12377c708802f0262015c36186a91eca065468f815f022d47f634f91c2a3ef00648fb51fb856a0bfa8fcc179029547d60be811a847f1a7c28e91f5019e15aa112c19b047e08928fbc027075947d628e8b3f23e90a661338298a3eb147434f856b0aca11241f7847907221e1a8f9c0f7026d3abe32f8ee69d5b3abc7564f999f32093c0d845cd8aea1734289517781ba45da8f8c11b0232027400c8068a3df11341ba83c88ab7110c21e855aa07b15d481e42e9809e014417451ed9b8608428f5c17b0235381e0788e069ddf02f47778058a3a70ac48e951e988721182868d0d10965479e02481dea3cb19741a851218c72144a402c4dd10092f2e0e982da86f718dc28784b706f644824c6cbcb1319463e322918ea3c70d0404647cd8daa1f3263ec4d718fa3d428f0d10d01ba00aa685c6551a163d32838c04d20e105c60b884bd22e51f4e0bf87d2a3bf0f8c3c751dd81ba3e6a7d7c4a10711102e06584450842022400e840a9a2b14647d74ca98ea2345465451db817a01628eccf4b0ea1475e07a8f46a3ab0ac417f51d389ee46da8e8c72b05f9473e1588676a39b14643484cd799ae016263ecc7d0f65472e18f873ea0270c7480951c78242471a3cac17f0f293e1605b8f8499e70fa46794e098a2e38228bac31722e9472634d8f428b37013c2cd4c898d3e32228e3c16322e547161e8803500ad0a9e153829f015d470e28e856aa383073c79451bf81da1d42651c31f194546f679990d31ad546ee07a8750a3730ac48dbc0ed1a71) (ReplayFast.packedGroup 6 0x8f47984ad5a3ae2b52798cf31207f41d46304f31a01612547988523193a12d409f856909a2198432e8375089a0f0c8fe903f0bda4a1c515503fa51240fc5de52878bda4a1c38b87b12166162c77a8c5ea50f1ca49468af6a3fb29d454c8a4113762a7455280f523f93cc625c92870f921f2c38c870d195646941578b551dc63cc41688fdda38e030413486e39fba1b8a946cf6b25194a1e7f191a5953217b4550517f8bda24d25dbc935163b17b449549218d1e2cfa469cb1d031e2eda13ac27504e2398a152c29d054a053a1bdc8d31686061c49041258cca12548d6917f12fe04941bd91a505e90ec664083b0a00b248c0c788d49f2b40146234739892a32742b4873887634a1c7ca86890cba0ec27cac5ef06324a4457b92930bde104c18e868f0d123e545ab818f231a311a7cac31d17e613a47ca85230a722d1462480f523b347647825293a5264a5c2f790af17e54a5e2f78c5ea52b0df425552938bde4a4618f8a2aa51f0c94824528da01a26ea4b5ca2317d642bc62a48d992d62fba462c8c511b14a1e344831f0be6320494385392517288c5f58c3b216233fc62a5289969a063c61d528788263e5624a868f213e12d27b5c32523a90bf68fd82fd02d23e547b5523da47a12da0a8c0e302a14a16243852f097d436629690d8a4f7401c6094a838c9e19245414c37980230da1a3c0ab015a029c162897f068d1b7e26a86dea4670b0c919410182c6040285fc653217d1ffe20487fea40302dc900416d80de05b292dc0bd1ee5447631b911ca41b188c93d455d8d3e496a214c55d0851075e18f81d6a28314848a044078a2e101a0b8c02f2419048e0918170930714644c14f7d82ea3df2941c4550cf63c8c6d88008a503032c912527f8a3a0fea8b5c2c322d546ce18e91b28d77193435d511d89364472551c6531545016e098805a8e9b00643a6515f8a36457a6bec67b1af9355628f8d54a1bb0b0486e4fa984be3ea421851fd8b8241ba0d0c1a1043105a60b491fca4fb05dc670435b86b20d6c348527b8c5618e43189236a4f3147c23683990859234e0c4818f11a549de3b883f2a4eb0e741b252738bb20d420d8c1f7036149c608b80e11f81446e2ed911aa4df0e64814c5db205149b62ed923ea4d7073c656526983ea0bba933d06b24cb22941d552638c823b62930c51f10dd497e191925d82aa47ea8a7c4e5229d1ade07786b7100d496e28e8564a4b3050c1928f62a1370c74151909aa4af050c61a5255828630da929cc5b0bfa317a928c51b08120e4c219524f889611f25eac0f5165924565ea84f112293fb60378fec9d0b3a1474350cf8aea433a169c2b105a5493610881fb851207ea925c62f1e85492615f8a86a48f0ad43d351818f921c64395875102aa4602694cd291ea147462f191d0916722cc2de524596da13c44715137a26e2dc41c18ba2a48715bc32b861ca483190481b917ea47f0e642594f639eba1f2439587751ec548f60a5815102f212d2671c44119c547362e991cc85f71a7c6c1422581820d5417d82248a6710fc2aa85329cff133473f523b83de44f28c7c1f3067e2c3a76bc10d0cca07d476b82f50c6a189c31c83bd1d62017409d41c18a3a12c431d8491092607028a3c2b7231e451a629c5f30bde314a91cc99303b20ff291bc7c30789267e322899f212618f27b0c66103ea3d84587810d232218ec31a86270c7213443c0845302fe0ef40578eb104fe01749168210971b300462545c3971a170c2e385c51899170e2e18c54a46b077414b5233867627cc06e82f2a37b123424890eaa23746f486989931ad6446a82dc109057e416a8b6c31f22d948c61d18fa097fb17c45fe522f8d121a3c61e522d808204e27d1c64918692f4e07780ed140d27f607780ed13f92f367d18bd309e213dc5e64bd39f462f4c604522b88da3bea5e9cfa309d62f4a913cbad0be6309a90fc525183144e66109133186923ee18a836091e324e4478913911fd23c627488fa91db23b447884e911f142f634e8d63217a08141af474184de1d028dbc0d11ded3d7e15791b6895703d47af84aaa4330e541d3916ca01f19f4807834ca40f0e5c9034a458c5629128a1c48722853d2e7a58f4ca3ff17c44c246b9865a0ad407c84e50d7131f61be8c7c9c0f0abc70387b31d9533be0bf854c83af075c16b48b58d0e10b47f48432916718e431582f0914b073c81e436f88460dba3d7c8a511660ca419688b48e7f030c3d7431b86361cfa671c36b19c52e365c68cef173547e601a83d116d547a61b6802aa3830de41fe4ab586da2ad27fec0d11ff91d1e1a987469f233e4407e4dcd8822103428d850e8b7708ec6e682348b6f16dc2dd863ca257154c21d8f3ea22f10f413c8fde9ffb0a047fe51158176443609880569f233e447b950c1817e41c2800c0df22553c660b2826b0e01352e0be811696d702fc02c4b4f818a11923a0c06f0e8107a678c81e895e7142c7914acf959e475255ac3e51b7d2aa68008b6b222e13e427988fe94a337e46a548d995362d3c1918af2918b2314528832d156923161948325147922ce45288c511b106860d0821a914b22944594a5794ae2aa2559cec51535293e527832d1565229e18c88a6a0672cac07a89da92df17cc4b74c6d88ee2422092c97f18d9044e0898d7482030494080437381820dca3abc4152066)) (q (ReplayFast.packedGroup 6 0xc7c0a08319063a04947ed822506322902112c6890d1e089419287390a4614fc17f91d91516050c47e8f6a85ff0c9429f8d2d05fd14fe4da879d13790bfe07a8a7702aa16c2112ca8d137e14fc0a182b10ea21c5c3b9872905fe15942918503090a089229fcd2d0a7d246e15a87190e560b448fd81431a5a225a47ec7310de61b9c3e890810a050976039825c9147050c5ee80f51429225e5ef80f5142d05064e1814082d717bc4fa414182821c3c092831f0d1e1a24696816b112e15942918187123a242447e88a2912f0c7c23bc47718da03b4505416b863e04943878141139a34b444b88310e72148c192816b02aa3d8a44bc1410e1e0c7c09289cd1a5a1a3c3449193064a246c4e78187112d273e0c388a0923747640c389071236050c2428d871ed5225e3ce8896939b1a2467f41418d1233fc0a049c595ee17bc56649b1932626c245dc11101cd06160428efa82831a3c3448c3d1a5a1a2434789c302420c640928f7f0e1e0c7c0c28e0f138a37842b5804d00da0c6418f81850316061c0ab88b7118622ec6f984ed0282102c12982592502389470c8e131c460dac0cd803d19ad271618f8319024a3dfc0c28e0f138a00fc6a349c58d1e1a242b580cf1f19270e0868136936335fc1b6897e8e1f34b438748d39f461b2a387c70f0e7108a61148b06900308a4555470f863a2d6418e812516762004291870f0c3612140a188d30a0a0c743448cff1656200429189b106061bcc3e88f070bc22c9a4d8c5e7164d234e18f831d13a21a2467f8b2b1002148c3bd86e70de61f3c4218f070bc62c9a387c801063e1a2467f8523063a234c59589d10c920ac40a185030eee1dec38786f31086179459348d390020c7c18e852313b2050c46948fd8286121489287509117050c242888a91a7140c07a8abd0eed222e6c391fa90030c6418e8ab88f3b050c7b1474f839e3f2a090c6890d1e04842b54713863e0c6483a4599936203d451b453f937e03d453c428d809216643a742259a5a2b62090c319024a48bc7bf8e530d121a3c2b281571c0204840b0853f0a82148c08f855106320c7411e807304ae032c0578265026e04341a491671cfe030414887130329048639c84cd024105ae4fe88fd01ea225a090c319024a1ce42a08f7f09720c74347868902d60d241a6827f05be0994146856b02b2102c0908e111c16387c71b8e3500da058406d80c108823ec20b5c7390a8214fc347868902d615aa0c2c79d1e62222a0b5c319024a3dfc25c831d02b201cc205825304b2095c06580af04ca061414581211c2238c47058e371c2a38d470d804f033605aa090c1551c7639647278e5b024229720c2c22502aa38ec72b8e4d030a3922112ce111c62385470d82251c3d1e7607680ef13891ce634786890ac91c6e8bd89cc8a871c6c2a145b19e0a407c7b54543a0661d444ed43b1864647ea152d08b1459049639c82a51d5e0a946ba85390a460c6464083b1063e0c742a181250b62234c1dd8bc310021e7458884e916251e762df866b0f623b343ce8f05174d200656084e9158d1e764e18f0513f116c6469879d0b62063c588479d96261e7456345b18b7e42c44fb41258a860a946ba85450a72148c18c873919020ec424a868f235a0c7c18e868d0b62436c5dc8801076a0492476c6390586448a092c10d0cca04948cb922d2241200640088ed11a613c45bb480191a62f0c33687b30e32200455688c9237e273a5dcc6831ab6332c1618d6a90031e740c78ac68f3b2ee49478ba68b633f2c2a1c2a51aea14e4640831f0d1249bc40042278bc6089a275cc4709d62fd2152cd750a8614e429183190e72320424a868f235a0c7c18e8689054a33fc08685b11a020dd43ce8639081a4904400ccab251617b45f98ef118851e76646810d0d1233fc33284950d064a1c6658321251640fc2f68b97209e317a2d8c5450a8614e433284950d1a1a0c2858dff029635f43e1801922de15d4943879d0f0211f44008fca854b0c7c6ba853919020ec434482a519fe2aa48fe42a59aea14e464083190e72125434791ad0d1a1a0c34487ff251a229486e91cd15520a942d883af12fe00ac2198cdb1e4d16c618c868f003248f47cd8158854b1ce494681f5092a1a3434188a50d1e0c643ff8d750a7215142a182a5190246b412c8dc30106021410a847d075e25fc2d88800a51b1a3c18c87ff1aea150c1e144ab870a12aa5dcc9c3251e27e25d3cbb921622e9a4fbc9cf138627e44fb83250f8941f683e8f6aa50f1a3434185b705f147f647b89f517a62e8c8308bc69aeb1ce424a83190d1e32742b48d7497ab2f547a89032a30317b457b4f4b8bb2405a798c0f501da22da39cc3b106320c7434786891e622ae439c818f231a2b1a39cc6890d1e1ce47a5507595ae03d44e44f4b831e2baa798d0751e620c6418e868f19020ec418f918116b247f41968b11139e4a1c07a85231e961d428fecf3124de0c643478f31114a36ac3ff83c2a3030c64347907523fa3cc419192870a46460429c818f1891460615a91811fc54a1e24a8c9d096a04fc2b48fab09a23c040d98375089a3c441fe83e50a2547f618c831f0762063c347868913ea1ce450e5075863a295418c83b1031e1a3c3449075231a299a83ac68f0d122a4439cc7ff0fea14e42b0846d0e713cc664083b1063e0c6418e868f0d12) (ReplayFast.packedGroup 6 0x1bbc92148a3971e0e1e2fa8962844f2dcc1c38b908447089c11144cf860e3dfa1e4c4cf0cc60f2244bd001022d22360ec8f56911703c469b481d903a0b5a421c0ed0d95207631d8fc0902f0abc68e4813891e0d2a408c3a10a42325a400c5d707360d743438c968f9f197493947cb81de201a357c6af0ff51e968708c5e8ac31a1434585608ee7156475b47638ee63c343b147739e520eba3b1cf2907591d0e8b78a4c8e6b2c1459a84d516551cc603580711bf51cb618c830a8e47193454146cf8872106422f86cf01011c6e76183628e27125c618470f979a23c224ec49d093600aa232c43d08c91c3627c84e112211c1e7638c47182e134c5fa46e383de084230ac1291f21179e18f8d5c88a3135c481440d88a210322a2c149093a039a143c077050d150e019876c860b05dc1828dfe8a57435c61f45278c861e92282cec51d9e3d22255d16f1e010ce62aa8eb485fb151464e42d3892a1342138c5c304b3177c750422997a603d444f4055806202ec0958054844f12e446f8b8b09be23a2112d25318c5088e46f8913170213d460441518c5e18e42de414182822efc2fb89a4828317d44b741258366406206dc0db007204944e68223044e0c641128aed0d1e0504611814323761c5c3948150844b063c111c0db063a2d14092831d044e00e418c868904462cf455885a31642089459c822909ce12aa112c223024a0c74344831900722cf42d18b211562089c8938b0709ce4a5482e422380720c745ab8689063a088c2d18b2884470c7411383190d12088c27382251002050c8dd855522761c5a112c49f0072036c092831f063a08f44ac8143044a3d3c2a187768447089c01c831f063a08f411189cd02862562111c68919fe121424f8959103a40cc1118d2323aa210c3af876704e21dcc37785030a0e0b4c293852b0bce0634129c19b1fd9089e3448cff063e00e45164225a2ba2d6a111c72d0e621d8c3738d230aaa3d3a0a8cf6b031e312a0a0cb3f17c903fe0c3892281fb12341b180ff242500e601c818f02a100e60a880fd00720c74854814082a3036c18e8b4501fa00e40a887510e2e1ca406d81250446050c61042239ed631220ddcf851f663f920a8c31901b62bac0c78921063203f401c831d21522aba07fc36d22dd03f606d831f06320c7407e89c7031e270207ec31f01b62874092831f063a03f40c789d481fb0c7c18e80390286063c07e892113a213a46918f411e9d03f60c7852913b903a62748d228073248406d831f01d20c7401c82250312063c4464039863204941118151021a047c07480fd097208f46fc815504a6096471c8e4b1c8a035c07f8039033606ea0a8c1511efe05dc543422593fe03bc44c422381d203f418f831d01b626cc0c789b681e7005c90240e98d1e2cfc06d831d05fa03f433380ed01ea292446580e912ba287a074c31d05fa03d4593822505fa036c092831d01ea2c8c590870d0e1e122c30a80fd047a205c0a180e901e6204440982b123aa0c0c13882230dc619cc28287070e6a1b9c11387cf1e0e060c19c470f8c2a0c740a182b1164e205c2f383028e1b0c7417e80f5044a0494590814301b62c8c38687b30cce0c7c18e8bd48e1b1dd428186e38a522cb217ec0fd0d1e2cfc07a8a7505fa1a3c59f80f501da257448245b18b9e3ca229fcda517e50bfe2ba83fc85fb063c3478b3f044a036c09282fd01ea050c5eb42fd81ea089406d868f167e0bf483e8be685fb1a3c17e8b3f01fa199c06d89c314b50bf633380db0d1e0bf459f8aa885fb063c11280db024a03b448b814320fa249a112c68f167e1c4a07ec68f167e0c6418f9075063a03f418f822501ea2762112c31d01fa05064908b288243276407688d481fb12e411e832302820c8c15a864f0e461cf417282e71fba0d5a06dc125063e1c3c7ed822505fe0c8c06d80fd05fa03f469681210c9e0c8c48d88970e461cf43d981431fde0d5c3358fab03c20a3c2df81b304250486191868f0d1214fc50b8121141514fe19182fd8b620506395925c81fb34b419186890d1e03f450a8a090243464c44540fd81fa03d45fc40fd864615942918fe30f921cac45191fa81b7089438782ff06460ad4344868f063204840a08fdb024a12e418f80db01fa0b4438b87191d9a1c84394873d1d7e47ec7eb92550caa290c7f18b552042110c139812714c503f65188a150286403437987d123263f8a06dc2250e1e0bfc19181250d121a3c09084b9063e08f407e853f05fa28bc2d8872b23f6216419182b5097215942b585230a823b547718d0b04ca036a2d8c68f0d121f24386453f8c9e0c8c33587b30f6215943958ecd0a4647ec7828143142d0bf611e84b902421c3c11282ff01fa14fc32783230d121a3c18f85b109f2171c17e86e30e1b464c78246e3944a229451442fd856a1f243e5872b0e1a0b9417e82e68b6308f425c81210e1e089417f80fd063e279a29fc31f0b8a279a07ec323056a1d0c16887170e321c84394873d1fde47ec1ab826901b7058406d812701821b8c07e42ff9a5a1c3c11286890d1e0c6418f8fdb063a050417f871b024a14fc2d8471b95fe272c7a387170aca3b3479c45b1863a050418c834905fe388229fc64f06521c6c56c8ae9055e12147a386cb0e2e1c742df86770dba15b42c184a920d2231217fc319063e34b483a42258e1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc218dc6490b8e199c2788a1f070d0a961d9815d024a171c333860306360eec5ce8abf054a0efc48b858b1a510efe0fa88590b7e463c89e8b0f02a20d041df8cc9015d0ece0ae81250b8e21641d983bb094d0ece333815d024a171c1d98b9d0c9212bc47389a3070d12be42c8f60894f3d8448b43b3877605720e0c5ed17e5057609285c10cce20648ad815d0b8630440e083b313f2170449884e50d3e03b48dc908d15ea06dc19d881f134d0706092815d0b822d440e0818712610706092815d0b822d4460886670b86206442c84a717e207048ab84c515ea12fc6168c5d0a5e23ec31685f3095d13162e08c1122b6199c25f8c2d090e16143e48a1718b912fe6498a14894f057409285c11822135c3eb415d824a0574504815d094e0c6c65544a7897e129c0ae81f50cc620642628583056e0bc417a817b24e1160e0c389d8898b129c0ae89cd116512fe253815d024a227c8e585f51105129e0ae81250b8e199c5d78387854a472c1c3415d824a20648ad85c70596129c30184bf16fe2b7c5d7891101da1d4438e86d90a7a190c28e8c8117fe050c0ae85f50b12362c6bc898a897f04948ad84bf09ca268a25fc76b094e180c092915b0b7e230425f84511902246424381430b0a24ec0fa869513c2131225fc76b024a129c30188c1056207d48ad85bf0b06241464089191276121c33189dd0a5e18e425f476b894e180c40c869f03ea198c09285c70b7e276c5d78b9d157e097c4fe8b830a5e1e741c38321103d129e09285c7094e2dfc5998baf030e2442253c1250b8e206448184a709ca2eda262c52f090e07d43b587c90d320c8490b80f70989285e2978f04894f04942e388191206456c2538c81142e268c46a4a17824a20648ad8f710f661ec438c8a17030e07d433188c112320afc776893a894f171c48184a7150a28a60c38904920716fc5d78a8516e2240c7e04a1f81e219b48468d390f66163430d8f828b0b1c6415890190b0a1e9a50bc96f142d129e46a8b29090603c43268f710f661d84253908c8faf3dc43d987610fad285e80c8585239d206609285c110323104608864d09ba285c49889a313f1285e40c8667175e170a50ac5f31e3927e68ab91cb0bea269a40cc1250b8e27e45c481f516fe2e742df8818934703b44d149f9975e07e44fc8c071246193450a860306362bac8dc8a1c942b248c505c1871689282650791cb0bea262a4fccbaf03122eda4d1c58b211922ce50386b7113d222e15f833b20ce27ca3ebc5891e5912fe32486630b7a17ec25f87d71e0d160e24185828a7b2f44507891111162b7a253c58d094d07e60fc8c0709ca248a0fcc4f709ba24420e8c5ed18250496333812503a207e42e1895d1a5a03be5f5892b01de13c471441f983a2049429e8b8f093e24ac27c8d2d0cce07e229ec3bb03a1127e42c8ed683a3315c60681d11256139424f8c271ab219343b49284893f24ac35b89f883a304940e886670b860ecc5a68c0d18ae127c613852f24b22bc429e9175144514f6092866703a2170c24f8c5707662d346138c0d0a5e49645788a8517d623ec3168fc0893f199c60689f9093e135c0fcc96b2396268c2f88c4e83a307e460681d112561394326860315e246e418d8a2283f307444958187169907460e881250d3e22cc57885bf03f2198c606885918ae14f45c781f509c2276c12f89fd184e050c4ee89e10d2927f628b911d247914f634f8d550a7a2ef4613852f0f3a17dc190881f134507465a68663181a315c5d78b8f03ea13840e88c270a5e277492c82bf15e107466068baf03ea21642df867b223a07445118a8513f332045f543b390b216fc033813b021227e476a8a350ac61edc1d9877093f30cfc150808c91f7019c42c85bf20b623ec0f981ef1daa28d44fbc39d13d33b0c7e048fb84323f54147832106ae3b247ae48b3867623ea29ec5170ad6159429e8ed483f30cfc0fc88b3011927862fd815083a3198c0fa89db0c8a07448a349dd8a5e121c17882f5064203dc45f48b38cc609fc14088b293b70b0c8d348198cc620144e385fb064222ca302c3251da104960928c3a8c070cec4d04125824a206462686670b860afc4ea833b0c060624495460398ae0f2c42d885d023e019c5438c0d09ba271c6f58183031a181430190029033268419d89d4824b30ec33381250b86273440c4125824a4a224eac18f169920664e08fcb0f42324c40c49cda396251a092c5bf15e230ec4e68b8f09e6315c7a889470f66472c15187191446049490449cd8b7e2bc461d89cd00ce0c6c62b892b144619248e949cf8772183a4e6c8650546251a4e5d16b14dd07460e88b36938f14b426e8aba895f12bc78f49c197d642c4511481995e2303440c8c26847f23c45c7415d847e05724dfd1f51c810b4e29c82d2937b0554403488b89e2222a4dbc5ed17311ca61968ecd0e523d3429191fb027e34524dac2a323da41021b3c69f06cd1d0619682b50c92141476287b30f621ef411581670e561c8437b844324220b9481080c10e8126ce34f918c934b0ab4543496f89023f0240cc143103125662468fac92433b0c258491da46200aa207c29d081d0a2e04f828b00d2085248dc9e9111e13944f048e39722238c2728b7a922f239c27b8b88920718dc8de48518552214247ec2b9194523c62f68b968b07160c2c4867891d3) (ReplayFast.packedGroup 6 0x2d940b38292807300e4028838707660c6c3f180f70e862a6a3f1c0f70b8e29943a1c64f055e350a028c0390e86014447647438c9200e407b893f0e8500e601c84a7894e315a01cc0390fc324fc48b823e8073047c4a3823d097224fc01c89dd1ea21ecc3d887bd0e323b3439086f7169a3f8c282844316ca059c060826d052a1c447da89f90fc61f847e649f99e8e45cc5aa49dd81ee2a6201cc03905460d9c4e0c9c1187524fe2e3823e922f13b45f549039e6e2a6a476d2450ea713e427689008e87288c54c8beb12560abc69f449781420aaa15bc02b1326125a152c3a103ab0754145cbc118b1070e24c89a2824b0e6c28e90ec81ef049407b82b707360a2c0e1839b05490ade0e180f7024a16fc15b860f127e467c8d04605939228bc30289d88c1f279c2e28a268517074c4fc41c38386049448180f6838703dc09281c30742183c0eac5c50ea5070e3a181c301ee07542e28b9716fe2e742fe84e5157614bc63c8b8283ab1d0c8ad81c3051604942df8b9509f207523a1c0f7024a31ac3a14897a05225b23a1c60f0b8a1d0c5cb4753922e2e5a3a1c0f7024a3c2448b460f83860a2c07b812518b22e5427c889703860a2c62e8649024a16fc0eac0ed21a1070e14580f7024a21642df860f03860e6c0ea893b126a24c448885fd138e248c64f84b30922124c25741d58736019c529875283870a2c307828b22a21d0c2e28b9d172e17f45bf80f7024a21644fc81d503863b0c4e38c9f17111d0e14580f7024a31643a1889787422f023a1c28b024a27e40e789ea8c1f03dc0928c6b01ee04942df860f12621714473460fa33e1d0a145c0f7024a16fc2ba893f0516467c87543b7873205aa152ca2b205210ba07bc12501ee225c15285c5076e183c09280f707320adc48a460f824a03dc44b82a50b8a0edc81482b701ee14f6515842f8be225121dbc2b713cd0a9615b8a26851743d42df866303ea11546d88859076e0bc2082c5f7179103de14581050c1203dc16589fd17ee2fcc82a8bd109ca3b4455d83210a462f4c717428b928603da082c0f7023e27f48ad82cb024a190442c85bf0aea07d487a928308aa183c4ee82ad076e0afc145853d054a3b2a07bc89713fa049407b810517e217145b88a090a7d04160828a8518310416476842f0b7e049450485c510b225b488d81cf1492019c082813a941347bc93c442f8b8a2dfc2178b96922f17bc5b1442f824a16fc2f8842f12c523b660881250b7e27ac217c1cf18fa12ca07bc89713fa03dc5f18bf717e6415450440f7912e04942df842f122e03dc2e28a37039e2922217cc5d18c217145ce8da70bde49bc5e440f793fa3b1c44b812510b216fc48b8a1700ce10bc4b6911b020a03dc80b8321233503de4768c1301ee310a476c5fd1da110be092864110b216fc91f926f0732434c476911b03aa3ccc08286370c6218ac17982f503e610bc233817701cd10be8f7912d085e02840434a178b8a2e245bf8b970bfa271a48bc9fd1d8e456c09285bf1822310429689eb039e12cc1be8f3a912f27f4092864110b2198c2ba81f521ea4a0c6648d9708aa02bc6d88281122e225c17749178b7e198c0fa857510b2276c1098917095d28264e38bd093fb049450b89fd127e29342e28a09147e25b48e5891494132e5c4f391cb1411293651391cb13d528fe332885913f6446c08882d293fb04944fe81cf147d290e84f87f493fb04944fe893f0b7e12cc1be8a430b8a296c52484f11499296e3258a490cda1ecc3b08efd149b2dc491f853e949324d447385ef247e23da521cbf1128624c251fc9fd147e444c2788a36942f049450b8ec1024a27f450b81cf143e28fe88990c3146f24d42f88882942f04942df8a17247e27f450f8a37239625b251bc1250b7e285c91f8a37122b24544fa4a37942e04942df923f13fa14fc83080f1146323dc2f78934943f486c5f184f712090fe64fa8a2b07f2284a50bc12513fa24fc15b86671552182450b88e716e2279c5ce8b9701e2415c71b4a178b8a310451390b117e127f64ae812513fa073c49f89eb0b8a28565cb8a098be2258a4fec95d021a04942df8513095624fe320857521ea0ef4941916913f912be0ea81c300550a2e140893f095e0a2a4fec8590b7e40f486981d5005527ee791927893f316fc25949eb98b217c44d349e1813e02b423d49dd8cc6365c6d88897242d27362ba8d2492070e6c48149b78682042417749a38cca46a248bc36d1e650ade15b8bca922b17bc5154743891a1d0a484c665091a2062481c5bf1e6618dc1b248fb9bd604ac71448eb87263cca45fc8590b7e22ce2598393147d12ae2bb84aa81ef14b424188bf01ee04ca44ac5170d2114ae2958c1c911f2df45c348198c8618f434084b08faf301469a479d86fa3cb23b5d14917c11b661a18345015d162617882f506861eb22c2c521096215362908ec307460fea25bc54d02f212da2c1c637096113165bd84d716d912fe27884ed111d11fe324852908fd12be0248d02894f171c4db449f893e224c27289fa893f135c2788894877f245426b84e512110ece4f585c714490e1e5ba85c717dd0c6e49785c711d50a960d9901c82bb3d4436f87ba824b199c092815d054a170c2e08667063617044ae8931128627e218dcbf10f422852152c15d024a171c152849f07762e74473831b1a5a)) (q (ReplayFast.packedGroup 6 0x75e18f8d6f113a0ff431c81d684b3129c01c866704b129de8479011168129968c483c48f07176c3c142bb8bb60aea255c57509551196062846494c7194c942402d879600b2267c177099d15062a08562948b175c52247ff8a361ffa475c57711d51cc6036873094bb12448a04a5384d23c6a3abc4390ead27963278f5e8a67059c299473f81823c6229dc1670e7d00b61ed802c86270c4c29d4929a216478244ecd5f2471202e40589e4894f20f425380391d4238a42e88d8f0bda2272463c5d51d411f8e01c89290cdd129e3f189470ba2129a3f1c83d114a1f8c51588c71e6e22bc5298a9694b703b445547e38bda1f8a463c0ed176d22e645c84f109da231a45cc8cb09f22c0a45bc8b709ae13c445c48b7916e13945684a5981063fea529c5ed030e2d4a526c0851493098c130829d047520f62f3883c947f19140eb912e907b20f44a34a3589da13e44824a318ad61c3a50dcd23133305544cc4a1997d625ae8578a22923f452c48f4949839e25b2092c2a312d900e601c812490231a2412d47f58bde2c6a01cc039058d1e0e2368948807300e442c85bf0577074c15d82da8b83315c2e08c5c8e3b019c1db4717989e313462b84038bfa141215ecff514550aee31c82bb057a35ac201425584aa32c236ec5271f9519c607c8fc88b1729d427888b08a8b25f47bd8ad6876f3f440bd813a858f179c4a34125858e15142c580390f0619c40928a2b144e281c44f822909e228bc30485fd1c6d0b1e2a2858b007219c451582c70b7e0edc51a458b8072162c2a292668b1732ac2a2c7830072151428e812507f60e5c7e545458b1600e42a28bf10b822fac889926f0a7d15162a280390dba1c5c1148f3709e225ac9378a368e2f03dc4a188b08dbb151407b8a1909e228c22a2c7830072162c16385bf146a20442a285bf00720b1c51a858b17e217045f583990a7d1516157837d007203d48eb8d170e2e1c7476687210dba12a424287f50732244480585450b8217b462c4545989a151481f47f5a13e25843fa8bad0bde30ba408c5bf00720b1c51a80f70b162a8440883991b51275634f856a8b1700e42c5906b117d25ae2788bb68b1700e41dd858b111a17b45f98a851825244634f8d548b17199c2c5896a88a311445e884f1122125261cc8a34917f22944b6478380720b1c45f894913aa1e8483591ef0f05275645f803912920e6c44b8038929322fc01c85bf12922754760923e93ab24544a4c8bf00722754937894893ab286c29f84e913a9286e07b8a1994063cdc07a853e940729ac2f78aa0917f00e44e088be929303dc4a4481181ee2a642e08a9c858f280c50c85bf1022280c01c8a190b7e48fc23682c701ee3b044a4c94917e6438c6214949a226439c2f880f509d23cdc4a44a19858e25b250bd0b114e9280e163894693fb29ec27288aa93f32a0427288b086cf0c74151836693ab2ed42f78c429383481c7e5458b81ee162a45fc8bf138217b45f984e9188522365f584d7181917ee50e84e9140d0b1e44689d5007211b4903803924de22fc16385fb0b8227024eec39b2051275644680391f963ba481449618a7e135c4accbab0bde304a476c319192122364768039240e223249fc2af148123b6452803911da11b47e548ed80720eec4528ec7117f03dc3338cab12d6162e2c585ed21322a82446c8a51f951dae1348eee8c1f00ac1c6871a8a572fec29542c7858e170450c84e91401171e5dd876a8b8b2fa48588c38854b192c152454586523d242fe85a71fde28aa163ca1b1405075616385448073199c2df803903aa170c4ac831f11190a96326864f14f9075601c85bf03aa171411f85c7039e0a9425945c7942a171601c85c50b8e31340ea85bf127e073c25983a10515075601c85bf12b2258411f860f16e2073c80b84b306fa00e447682af047e256c26b84f111ce075445f8b7f139b041c255496192b200e407b85bf0b8e17146268a27153a2fc40e782af09da12cc1be895b81ea345a4acca15127f171401c89ea91db03dc53045fb97e242c462040398bf6229401c47a58bde296201cc039047d026604c895b0bde258204cc5f10bee2d8201cc0390b8e02642fd87a509c222946968c0c8f4b17ec45285fb007202642e380f7189e1e943f1cb4d0fc32a6442d885d047a014462b47a590b20c746444741a4ae2bf22fdc96d0b7e00e44a385752345026604c88a50b7e026401c84a78aea468c4b644a389f213cc49140998b8e30ec4a389d50b8e00e462b85c709e603dc54c864f013224ac76f87b109462bc447e8f5f1445128e766832d23621ca461340998b8e0a8c27980f71532193c2f38a230cda0abc3d987b10e321c8485288590b7e086c109805d03c207c476182e50642026425843878c86256201cc039114a0e1c88943b38cda1ecc3b087190aea3ccc794837d0366128a1c3c38709da28521c3c387036600e407b8ec1213243dc5504387939a00e20aecf9f142500e601c80f70cce08fc3d285c7070e315c6068beb1532217442d8947047a05745a6805186521414028904882bb08fc18e82a302ba0d9c61d43878b8e0c6e27084ed179d00e63f084a7127e00e44a380f71532072c76287b10e4223f418d40518c02014218dc0f7153219242d285bf15e20ad41968ed105ca17ec0f081511e421d045a640519d8a1ef437b85050886) (ReplayFast.packedGroup 6 0x17b453441e78bda27f204cc4030132079c327805100720a4c33587b11d9a12fc2f88879110e3d242fe83bb10fd12fe04c81e700a2199c2f8898c85270a4c201c09903ce193c028803909e2100c33587b11d9a12fc2f884e8897f13c425f44e990f226047a485fd077625e225fc4e50be225ca201c05109e202640f389548133079c04c8a368527079c2f888768133079c02884e509f213dc14984030a3a12fc7849023013112fe02881e709ca17c44c54403a3fe3c244b3429380a213e40f3829300a21394803429391461e844b441e78c9e00e40f3831f0526100c0ec84bf0cd61ecc3de872b0dee42ac2744505946a239a274c4e9118112fe14988d488072c74149c1e708060a4c02884f1030e12fa274c1d9052d12fe0ec8051117217bc9368b108807061c149805109e24132149c18700a213e40f3840303b232b41498a788807014427c823f0bde100c3d08b14880701442728658852707641cd81d683cf014401c81e70526100c27488930bde17b425f889124de226a274c64f0cd61ecc38c91d71209100e32780390cd61ecc28e8d2d07f617b42018f8b074217bc47784e111b5100e38c8667116213842f788e3240e23ca149c1e70c9e014401c866b0f661c64149890523ae13a2149c4030a42368a0f3c0510072079c0c384f10c9e14144e841e783ce014427c84e50c9e00e4333866b0f661c641498d2d13ba34c448d4293807234b4327866b0f661c642f688b083cf014427b84f10c9e00e40f3850513fd079e02884f70c9e00e433587b30e32079c14985210bde34c44f841e789ee079c2908bb08a0b0abc42144e989d22262261cec30c76220411781e120e61cb2201c3fb167e237c2f6839b123d0ece0e383fc852713dc27c84e518ce2cfc5bc41e7967e13dc272909c837b0e4c8af40df831e2152028c0df1542037c02890f68243290454e8aa7064a33da028c03900a2037c09080db047a46942c081cf114a2324261828f1d42397c10782051bd639bc0198199037a1bd47d381e71f72192c35a412194aa037e06f8121030e24d2090cb5301bf193c01c8121107a19a43d887bd1d9a1bdc06f83b30be20a4c6d343b38232037e06f84a70243037c02881210072193c33487b30e320ecc01c864f0cd21ecc38c85f10bde100c4a24121824200e432786690f661c6428282291e8e061c44f422984522f4c48245058072193c06f86690242014445287b11d9a1ecc38c82bd0bde100e7a38f0901da23da090c0390c9e19a43d9871913b204847a342939fc614142018b650bfe18040b3886310c20a4a2b8cbf708062fc21d9c5f1222628dc89a8944857b0af47a48a2e854b182475141198be2255a06fcfff0bda037c41e871681bf17b44b580df107a15c47ff40df8072193c33487b30e32037c2f68a011b1e3d1a06fc0510bda34b453b405180a2037c08c8a73115e1adc53f411981be304c02880df023220f41528bf3126a00e433487b10ed219c208cc0df1456014408c8a73128622ba08cc03901be19bc3d987191456014480d8f4681bf00e41d9883d054a19a43d987610232037c0288a6114ea2a042ed87cb1159176e2b986e10d7516ee2f68a5e876704640288a8114ea1adc542888882373af410841198232046c1d942e18906193c17043b39d8a1ec43b485f1146e19c44c5411b82360ecc253c31f183d0ece2dd811b823201441148e288233014406f890502362f4206fc0391192469406f81190bde17b42f888ef121e49bc43e4119830e046206fcec50f661d8402883b301be24145db85db094d16ee08c883d0ae317b438b44a78f3a3baa1d9c4a70906037c2dd85d50c9e227c7aa8571076624aa2ddc0391262227c1578f3481bf046401c88c701f200e42dd80df1c8516ee8a788fb23d6083c8b344a7823201444828ec50f621c8407c8a0716aa2fda08cca55007204642538ea10ba216ec08d86588b7717b446744a79666014452580390cd21ec43b487b90daa129c46588d109060b862b98f350b560b847e444a780a2292c01c86690f621da407c8fc91651046e47d91f1229d046652a84a702323ffc2ed81d3247e1fd208cc03900a222ac06f8e4302322c7c466874313a5046607c88d481bf046408d8cbf23d647d406f8025004e038405480ab0b7637343068e949157176c59988d50bda2c9470389d680a300e402888ab1193176c75048b1941a34c448748ab93820142440cec30fc708bc6ea46598bda2cba240c4810961130e12d82631d7a47b2028c05114aa22c4028c051148e129c15280390cd21ecc38c87e30bde22ac26186590be224f232cd09913ca06cc65688c88987130c0c780fe898714744558051148e129c15280390cd21ecc38c87e3007219a42f784c313d615cc44f8a830cb1130e33487b10ed21ecc38c8d3111020e8450780f9098612047d048818f661c6469889f48fc728ac44087e3213206cc65685f711e919663d890f10cb129e62f78b00948f014445581d3195a25b2455c051128d09662f688aa80a309640e78a7900a232b41bd900502d6061c2f789e5148d014653c8259094e0a9453d805114aa22c60c388b080a3147401c86690f661c6402882af14fa3cd469885ef21e22a0e1d088f694fb27944984051847a1f9c4ec87e500a228ba53dca2b1542279449a48f593ca23d253cc259113b073c18f8d5f2432))) (q (q (ReplayFast.packedGroup 6 0x88602881c514ea2a0454289ba8393014404c81c90232072e87b831f03a907260288a9100a226ec0288a17038b014408c90f724d6026208cc051234902666d48051823207240e280510c9e00e411080990cd61ecc3de872b0dee072c14b82e715ee318475f824320410a5e201864f007219ac3d987610e5625ec1738951076204fc0a1815521fa201c7048988844307240e280510c9e00e451581cb01b219ac0d987b3195a1c648eb9112839707144b641c9928e07163278051038a0c7c04c88fd007219ac3de86f70f661cac57b81cb215507160e280510c9e00e451582af039249ac11086ca8393014451582af038a193c01c86cb0392088607a8bf2839328ac627803901b21484157864f0cd61ecc2c384810f4d0716028864f013200e433587b3038a3f2c395831f0f7a1bdc0ec90ab15ee23f40e2c64f007219ac3d9871900a228ac338811901320144515851d1f820fec7e583a7007203640d9864f0cd61ecc38c8f47055e1ec4390872b10d6130c92f8af682330144621818f01332d4c028c099023201440e281c91e12088414b85510c9e00e433587bd0dee1ec476687b30eea1d8425c85f10fb61f646d38b651e923f8c30080c1030211bc2ff85e120d61ab44b184850a0e13b40aa84a4852f0a5c32780390cd61ecc39582e70a890a5e01c91130c9e19ac3d9871923ae10ba110c051023217c40c7899a838b251c028c1c90132036c0e281d50072014408f8099023207140e48f090c9e19ac3d88ecd04420a5c45282bc852f193c33587b30e32475a110c4b90c9e19ac3de86f70f621c8476687b30e3220e45fb8a0716ca3d245aa8601056617fc66a41c58c9e046401c866b0f623b343d9872b044217b481f81c515e1088611088fd0c9e00e433587b30e32475c6554221839202647868ff6838b3afc2f18f488233046404c81c9038a036c7ff81d583b20b5c0ea8639223107560ec8d5f05ae45b431c9036838b02640e480391ffe3c240e241c992da0264327803901b61fd433587b30f7a1cac37b8fcb0392076485585ef052e2b320e4c64f007219ac3d9871901320724696867102d507262a687f48133193c01c83df0cd61ecc3de872b0dee0b8404c81c903aa131420182210b16257a110c403063e076485588fd15ae135c56f41d78bda22320eac0390cce07542018b67106a0aea0eac1d50bda171a0eac64f0cd61ec47669207094d07264b682e101323f2c6af82bb0cb1026627b81d70392026417086450c9e0f7c01c866b0f661d84395896d0a3e162c2f891131a1a28544c58f2f100e0df492f89530cfa0c5c15c8297246a1a4439288b5027e32fc1fa822103aa102477044f7928e075e04c82e107be13dc327803903ad13de1ef85ed0fc1088632780390cd61ecc3ba91130a0e43f20e4c09905c20f7c01c84f7044215c4327866b0f6617c42dd818f0be226144a78483039116ee0c789748ae30f7c17084f705cf074c14b42218c9e075e33587bd0dee1ecc3b0872b063e076485588fd15ae2b7c0ec81d68393193c0e441dd87260e9401541d783ae3cb20e4c2210bca491a04cc2e107be01440e485e7013214741fd83a1128d026601c85ed1f82124c2488099113a077418b82e70be22532173c64f0cd61ec439082b5064647cc17341dd913a20746868ee081333f0431d86330c5a14741fd81dd12d20c7c04c8a3e83bb20dc41441c985c213142b88cad205614841d081c903ba1c6a2b8c3df05c2131444e818f12cd131616382e1898a0b842b885bb0806281c26b8a0e8b7705ac2b8c2e1098a193c01c866b0f661c6402880d9036616ec65685710f06475c274457181b206cc2b845bb8c9e00e433587b30e3216ec338d1d70a7d16ee01c84c505c216ec7c586598bde18364ac84e116c516ee327866b0f661c6406c81b30b7617bc8eb8ba109ba2e7a2ddc5ef0b76176e1cd8f6f06c916ee2dd84f309c22ea22ddcb5d09ba2d7a2b8ccad0cce49b45b344e997a213845b842e18ae210bc262857109d2229401c82e1140d15c626284e907be15c485791128b1741ac5044571a15e22942b842e18c9e19ac3d887690f721b5450782e1144d13a626284e9080605aa274c4c5007203640d98cad0b1613a42b9903d0515162e1ef8039098a03640d98cad0a9b17bc0c78bb4898b00e42a6858b098a17b450684d714011316327866b0f661c648eb8ff686370c6c262458b8a9a17b450c454d8a9a17b47e58c0d240e138411f454d928e17b42a683df1956147432780390cd61ec439082af01b213a40d98fc107f63f2c42f85e50746130c1108af08a9b0f7c27bc18f1ff113a64b78f54894f17b42538c0309e62dea253c4e1170a437c5c943df9ffe0f7c253811887bf00e41ef81c4897f20cc2a68c7087bf0f7c08c4403a0560e84638910f0a990f7e7ff81cf07bd075e1be81d687bf32b43fa42598642202a0f3c7b90da60f7a0e2c9d90c9e19ac3d9871923ae2ca204cd27f13ee071440e4051813224d404c805109e2079c0c38b2683cf079c02884f709f2061c04c8b0b16861e8428e8b1920462d2a0f3c05109ca02640c38b308133014404c858b0132079c12c84031e1217bc4544403813227e40284259813209640f3c09900a2162c02884f709f202640f389f91e12100c28e90230f49100e78485ef14cd079e02884f90132079c2dd87a10527) (ReplayFast.packedGroup 6 0xd9232bc4d50906195c33c47ff84be3ea4219457b821204ea0d6c5190af502260d680888feb1754432457b891e15ea3f0c155204d1d5e160923a8233190c33d848f0eae48c415f8118875f126445d41e983d20a4200bc01700460ebc8d747ab815a0f023abc67b0c86123c3ff90dd12391cd62c0900a880f147c8d68407015d097603b825c8e2f009416081ef14dd1b3e6f687151c0516461be85908bb7014401c85da872f0e5c93f45db8bb61ade2c0903e8bb717b40e989a90bb63bd43d987190b0228ac35b91a523ae2fcc2908c43167e0a8c60988050642023235bc367135103a65098a07143a2664074460d845233422edc58103a6176a268c38509a1176e01c857d0ada06cc06c86b68b570ac449f458f81ea0b542c78f528afb034c511456d83923f2a0d8c57d0361051652288008017403c055867d069207d43ae81450015144e1b58756895715d44e644a387961cd219cc523067111ce276866881a717cc4fa406388e6018c069437b8d3e15920e4c8bf005104964068970823718ac4ed8992817302e436740298052049408d85db0391046e014837b024a176c014811b0956128c3fa85ef20fd0dee09280291a5a15b40e4c60d0bde25642708b96824b00a4092839b112d049628981d3024a00e4014864106f61c5c5e4828b12da2f0c33386a10cde1ec476687b90daa1ecc3958719039216ac28c886e8e2f199c350866f0f623b344b6828b01b644fc5e485ab978a17f45da8ab717590dee289811b024a00e433787bb0dd600a41bd84ab0bde1eac4ac8b9721b2310a1bdc5ef06f5144e01485130adb0e6c7b78c9e8a27144c5e48513005234b41458bc50ae617f44ac86bb16c5144e3d581d3023600a409280390cde1ecc3d887690e561c646968641122a17bc5a9895901322bdc531867d057e1c5c6174487a0f6223a0e4c56d0392121c2898099158e2b2485f456d9632063c5d94487890e02644f641c98bde0722014c83d00522582289c18f13e1121e56185ef15b9039e24391ce805320f40738029143d039e41e81d3007200a441a883d12da00a4282902912da046c67682bf0cfa00e441e80290a0a290c06d86650c820e7c044822f0fc235ac38986491dea1264088856d0f72039c36a81e10b560a2a014c11b12da00a429f828b205200e4325866b0f661d8438c81d3122a0df407a8f528053036c41483fd0a2600a441b91030ff6292241ec1d3007214fc3348914906f46441039102906b14fc48a84f104522714837893a906712341ca89a309eb0e9c4d844aba42604348b784ab09e90496092883283630b040d84833823620bc4b6831d04b6098c80487fb042120be19d808c905304342554251854609423d5c5ef18c105760ae8a068cd303d468d8ff30cd1046e028896d2082426c45282a302351c363868b7f09ca239a38ac7150f5520760bc80ae901b17dc4d747f596c613cc5da47ef975a17dc4ca47e1927613c45fb45058a0a28d42788b708d731a7c35c44d189da3e7a267cacb12a50be61b881a681cf0be426780e686970d2c83284d084ab229c0a641a7834e1fba022c04504a91f7e76a856a8fb3011c5244781a29a3c0a0ffc1ff0f0201a22f3c45324ed089e1c0822680ff21b440687df105e01fc42642b98efe0dc42bf41d38bce251c0e982b88f031e0417847cba0ee2a4c28744e989d2135c2768b7e85732cdc15c474395e217d44a9454b8e86152c5274717991a260c8b78ce719750d3e185834f02ef0c2c0bb8f1685bb13bc5fa42db987617d44cd42b985ba0c7c15c82dd0e2e0b6c344924a8f4f265c7e84717858e0b7418f87168f4b02b4841479d97ee41545f9474395de2d241918a948c23027c05086108707115430840898112096a1c0c38307022fb208dc7fb023517069108bf487030e041c28bbe87070e0c1c28ba48a831504441435f8b82318a16ec35f05b913ae50f84ea8e4b06240c38b468e2f014487d46f5924a063c46b46e18a3e339235cc67b11291ade2f98a6a892f02b424b46b5819a098a338c0a9013a0aaa32cc9370bde23e2319c2251d4d17968128c288b8f0ee405745bb8bba358a2c5c2251d7515ee75c850e89d713ac49c4571978e17cc62a454d8bea31522a2cc01171a30dc2928c1a8a8317d449544f7953e19aa163cc25058d13d61ca83fc8387009c0e144c592560e1448244c3804e0eba253c4ab07f9120609b8dc283cb37240f282691d0111be5788c5712562a6435c8c0c87bf1a1c25843b793e60cec8bb82ee8763088c138435f8bce0ae60e9894684470ae411142bb85762e5a15cc8df05710c5e290843285cf39bc0948e3c85c3086c2d9821085af02d47ce42d3876e0d82126c24d2209065605d8194857b49341af42b9857213d426d8912857324942718c088167066452980b2852f0a5c15c42bba0ae2e7215ccc07189214bc89c4297a266487c89c4243844a0a92110c5dd0b390756332810d05a5072e4c9897f1afd072685c8b16838b13e4270890e82430afc3ff897e8233333c2bd8eb081333dac0aa875080a301445508051023204840e580988243014487b805103aa071408c81c90072048453a89bb04422982090cda920d60e642368a9f24561504335807b0f661ec453a89bb14aa1ba476680f5108a1b2c090813f055a23b2110c4ed215d0756110811900a243dc18f81d51b51)) (q (ReplayFast.packedGroup 6 0x2ac005864105da45ac7859199045e28ca1b7d26f039e0ff41c98dbe84a349bc4528c8c801718c433d8683114a073c80b860907fa002c004836f04c6083c006400b8c6a18a433e8251201e0d240058c2a8763073c52443ad8a421c6a1d0cd8f0bb620c21a7ca570bb623120f6c03f0abe095c7f441ab83da06ac1a7435f81ee176a1acc06f0f510d0655283378bb62a6215dc4ff0a8d0ade2278562853742d423b8e2884e300e439342138c820ada0f0c27103c22e6c109856d16c617cc2fb8b8f039e258a109c1e11736084c190829b16e203d415d86690a0a13a479e8b9d14c219244d286ca8577078401c8b9a853723c42018b8e847f1e343a8421391e22e3c4128a15097e07845cd8039142a23c45c78641104a2dc44a180f50cd2239c79e84e914c220a481b8b9d0c92184c83786cb05762afc156867d0e26071c0f441e1847e2214530833703c2196c87c41e1851e0cfc58681d313ce078410985d91df1084e2918b9d0d0e1a6c5c4852d0a522dfc5c18495191a12d20f0cb9d06520abc14d913103c206cc2ec8212867f176429a4337942a073c53083370b9a0aec30482a31cf90cde0e989e7173a195458683290f0a3b740d985cd05750b962d1848d07bd0a6e32a82e520623d3214cc5d90b3908de38c8761046d09c60e989e6848b1d8438c858e846f0b4430d90ca84671bbc37980988447076c40541f783b6071c01541f38312282a0f4c67d21ba07dc3f141df80921f6208bc5450bb6045c2958c0e83bb097c90591510859012e0ee804a835b16bc67a419d88721054399415188a645bc78890f2828300d405d8056822f14ac2f240fb804e0eb2062ccbb2416158a049c019098500a69368028811f0e84259405f80be06740498141067e0d0403280af1daa114c2b1405f828203141db80fb01261a7c0ce85bb06a6207c02f820f04520bbc8bb8b0919a238b40479179004a437408b8d4b06be02ac7798e2e80bf017c34f881f05de478c08b802503be0fb41094141833a024c07d80c502820d040a88851086e0d64151833f1daa0edc2a885bb079606b407b82291bc2389c716820b1c2615b42098542835b10dc1e5883119a2385c6f08e27076207a46f283b9035907a6668917705da045c3a68e0f1bbe384c03681611c3200cc13790c082a303ec06283b7043216fc11481e901f605440ce414186a60bbc8bb814103e608a4047c2df1c2e3884707808f1c3107ce34f881f05de0edc8bc80251106352c39c41418d3e207c17791e30465031607d8093033a07cc0f7855107960d4c11180650406478c76a80af086e050419d82291c3a389c0628b4f0eb6188414d8299047a167c70c422383ea16ec0a0833b1b7637940d680f7045207a671488b7077e41bc24f41ad906224cc48388c3125a22844898483056223a43a841518b7620c471485bb10f5050634f881f128d03ee049819d0a3a3f0493f862d09260e7438b860e812706742dd80fb033a024c2dd81510a4206bc151820902810546321805f124207bc1d884b081270674049866303ea1fd42ea871705460a8410b81df003229bc4e78150812706742dd809301f71c3c1148e28812703ec1db8093033a190c1d882a30b7607a41a08359046e088c19b81ad0a32052c012884c846f12c4290824483d3200425840fb812608140ce85bb01f61c3c7508e2901ee20c207dc093040a06742dd8c810a8e09c407b8ded1d4a38b4095890a812706742dd83cb011a03ec11b870f1bd639ec19d833f06a6024c71482ed00621c5c8ed904503d108de0ce85bb01f60864046833b068216fc6408236876318b431d423786423dfc4068547052e39547b3874081f7023419d819d0b760f2c1a98dbb07621c3c049cdeb1cf602f407d8de5012608dc7b941af8d0e06ba1d8c08d067636ec1a08c81066f3dfc44342718c12151c13840fb9c8237ac16f8de51c52182c06b80fa84e30a5c31942458ada15c20cec19d04771a7c6538946828315b40a042338422045c012801903bd088e3a6811683d339bc73d82691bd6084405e8291047a33c47ec9184833b3d14111835305be08ec6e18e0104e20cfc19d80b50762169433181f50e2e39bc0ce823d054639ec13481e8833b0d4c16f82331cee06747f88711240239ec104820f1cbe3a8412280f7106909c6111833704e108ee7a28223047609c2309c0f70e4d08ee33186030e2e0cdc19f8613047639da309c1f51cde37ac16f86131f4e1af402a8e28866f07d473786630e2e180c2d2835305be3a1c934808d241e45dc15191790dfe394c19b8e76910f151c6f2890b1caa055471548858bb235da2c5c5470b150ece1d98637193d06c611781b091071a7c1b0404b80960ff22cac9930b2a2932440c64107260e942c9887f92fe00ac3898fe1075d162e2a2858a90fb006c0ed808523650ece2bc83b28c6f18dc4728ec290f319ec28d8ca0907b199441e47cd8a5a1f3243bd09b246608ea1d7c2c3075d21b611286091c6d1f3632990c50f9a42e2435ccad0391126e204849a90c317442ba88eb21d5175e2eb8d7690bf48348a88f32909b479c1b1404b8096264a421ca2501ea2fba24dc49b22be146c8be84b4907b0b0c6224837857e0cec18a90bc906b26740c48884901b311c0c4893890031a3c34383608b1718242c5463b8c6e18ec4e546798bba47921d6c78b075a) (ReplayFast.packedGroup 6 0xbe25c80811cda00bc21c8e6b099a38f402b80631bce0b9c02d40639cce0d1c06683e71cca02341aa8b0c80b7379c02d86bd1f761c7c0b480d501a1016e6f383471f85015e0408e6d005e133471e8e6f087a39d455a8e7309720d1c05880631bce0b9c00286e51f6a156436486f109f63d9407b8746805f39bc01780631bce015c02d40638002026c021836d058a25fc7b6405b805e379c04a8347000a3c3c3618fc2800b058c25c8001068e020473680b102021c7c0b482df000a391c66c835300c900be733802f1bce03340468e6f005e379c0668e6506aa09ac0b2805b1bfa0d1c0408e6d0ab2018c0938095899a38f2031c06b05ae205440780630fa900be0b2805b1bfa01ac25c8001068e020473680b1009a00bc7378065222a1af47dd870104ea0c9c0ab8cfb1c8e38f4184856880b7020473680c70192379c732835502ca016c73740658ab204c47f59114800302047368001053a37f40328e69012a02e469d8d3d087a10e473a8e6b098e132c2118da0817339bc17a8de70262020473685591e7e001404a84b905ea379c7378001068e02c42668e3d02c6185204ac0651cd239bc17a8de7053a37f409880c91cca00041a380a106da1edc1e085a507ca39cc92d86c50d6217241af85ca80cb39bc17a8de7053a37f409880811cda15640648e6500020d1c1be81410d861b1c35486c108ca067473a8e6b06ea019404a819506a60d54733915319d2097c3db85af07e5015e0978e168007032410c4001810239b473880010aa639ba000c0811cda39c421d8001000639ac1ba829d1bfa031c0648de71cca09b40328e750eb210347f3842300ad000e0408e6d0876000c3ac8fe705da031c6f3805580aa385a02bd1f91cd1000e1a380811cda02c422f84191bfa03245a78e64800302047368e71087600046fe80c7019239940328de7010239b41a380b103e601343ac87551fce14ec001805680cb0d1c0408b4f1cd9000603580811cda39c421d8347013e0af425c834b0a7601340008de7019a39940328e6b017208f412482411cba209c7314065809a379c032825e86970d1c0408e6d01621af43aa845f083a10647348e6b04be39bc1f38de7005e443215ece7102ce01ac0408e6d08760d1c058834b0e021ab43aa84ff08be104c20c82bc86970d1c040804d1bce01942b18822868f02047368e6f07b20bde6f382f5818e0bb614e8dfc857b3c94735429b87aa0f747348ab51ce503467cd8e468103020473a80cf01a208642d78610810339bc14d8e6901a2399413680cf1bce01340658dfd005e01ac05883d5222a1af40408e710886059c3804081819e032c6fe829b1cd2379c01783d5222a02040ab8e4681031afc35586bd053639a40688e6504da033c6f3804d019637f4017806b01620af439f87011cce058c71e80dd0102106c8ee8e6a810302041208cf91cc50af604e809f013611047358db90a16453478a429d82b6385a14dcd1f07c602841b68f1101a2399413680cf1bce032c6fe802f00d639bc098829b0f1e38f414e84411cd6107c772853908e90a760b180b11f6d0a6e0678de71cde12e40688e6504da01340658dfd00d602c404e8e710aaa110c0b386ad02ae13fc1a58e4684a3379c0f9c12b1c2d05460c788fe8237337c66e8690821700e406c408f839e0722025c0f71ecd00de01b804b039e49bc45281510965012e320800b039e00dc259804b24c6023c053c1f32009023e0e780370966190400586910856029c28d8d0f24c6012c1d290170c56104c11e810b06ba023a085c11f0072014408d82030d9d023e0e7808f114a22cc80b926f05d9012e18e82a3014d00de93781cf114a074c00586410bb200dc025810b063a404c34892630a4e343c042851b13260af425582508217229401b85930aee49bc085851b2355042e45280370b2615dc937829d0216073c14d8cad009600dc2bc85d924de229400592631a1e1654176c4ab057b2d9c2c5410b8c8221bc28d800b0632498c0e7829b195a22942ec804b006e164c31c926f04862d9c253810d0216277a14dc8a5006e164c2bb926f0536147c8d5429b914a00dc2c9857724de0a6c14ec68f23550a6e02585d924de22940e9800b0a4e09464188aa910d9012e01b857924de073c452829b01b6343c025859504a2070c02842518af2426c8b8881e8097073c14d80db1a1e00dc2bc862b24de229402590130546426c042822d1326094443b82bc80970a6c06d81cf1a1e00dc2bb857924de2294028804b04c602140e189928097073c06d8d0f041e081441e802b010a012a14dc8a524de00dc2bb83c484a3370c10389db194e014201bd26f039e2294005864107fa00dc053815181b64542053c6910856098a01bc6410016073c1fe87ed053a094417a80a701560d1c176836f041e2b842ec926f03a6104c11e80370d1e036c2188b67236e0a6c7008deb023e1c5201bc6410016073c1fe87ed0546176417a80a7086e0bb41b78205041e0e4c81b926f114a104c348842502a2454417b805118c6089488890b51c0a37bc7308ea70aaa00dc1dbc3d90ed90bde4bf82f6868f002c320878104ae3b6217ac1cf07fa0e4c93788a507850bb60e783fd072649bc45283c3040a0a8c0e783fd072640dc937834705da0edc7de82f4876f0a8c3d242ed840a0a8c3d29037039e0ff41c982a3068e)))) (q (q (q (ReplayFast.packedGroup 6 0x7473480130a46015c7358e170002099400884b9005e379c1f584470f0e0f1c0118377015e39bc0278dc121ca12840ba8e4705d614045b48bdc805f0994009802f007e385c000844707d239bc739812310b238f409780ae807f00740298de71cd2004c70b80031cde04f42aa84a107aa238493f88dc802300fc71e8e1700020154731827504e6399c73a801100ea01cc6fa4055807e38f402a8e6504ca01dc0328e7504f2399c0bd853680cb385c0808ffc80ab0004135826704da399c7318e7500ee004201fc09104ca015c735801d1cd20dac70b803b0026059c038800301ae471c33a802f1bce0a746fe8055007e399202ac197041239740cd8e63049e08d201fc26b04ce09b47338e63017e39d2017cf0f0d86015200ec1571c2d004e02b8e6b1c2e39c4737803f087211047368e75003a004c6f38031222a1af47dd80651cd20f8c3c7836d1c7a00bc8e340659ce2015c735803f087239b42208e75003a39bc70b80131bce00c488a86bf0d4a1af4381800109420dac1c4841308360fdc6fe815500e6391c0bc82871ffa398c7328cc1215a3972009ce7100ae39ac01f84391cda110473a801d1cde385c1f580131cd21284027817d099a1e4c3c381ad0ace009c6e08e7316e603dc08e404f9c2e04dc6e180d0803b39bc00083cb0536379c0098e6907a639cc0d68dbf099a00743f8403f9cde39c40328e75007e0a6c6f3804f1cda0a740a58dfc809f019473a8e6f007e0a6c6f383cb1ce2013c73480138282004a027c0651cea39bc01f829b1bce037404682ec807f019473a80dd1cce05947378e7100ae39ac0388e17000200fc6f380310176056c13a80b9050d00fe0328e7501ba399c7388e170002021c027803f04ea02c4143404f9cde39c402b8e6b1c2e013c71e80b51cda0a746fe81311cd2128420a8114816b013c71e84cd1cde385c8ef83eb0f0e39a46e084a11041021e73884571cde385c0018d3b1a7a030c05a80c11cda37f473280731ffa083c0be8e73041204dc94081ed1cba12cc6e18e6919fa163490384a1120100fe73880651cea115c06e8e6702ca015c73580711c2e00044d58621053a37f4039803f02aa021c723823d02f202bc14081531cc9056e026816880cb385c06880651cd239bc738816302da379c0a5815a82db00041ec92251cd9058e06e8e6704f2059473780571cd601c470b81631bce013401880bb02d33dd488a416380ca39a40988e7082b74a04736413187ce1e3c240406581ba399c13c81651cde015c73580711c2e12840818de700ca013c71e815b1bfa023408a84130ff5045602b8e6b06d6385c01d83890e8a1bf41ff84ff02aa4194723408d86fa39bc1e683d31cda0234739406580ae39ac0388e6f01ba399c0b282790206379c1be8e1700ca0f341e98e6d1ce60344046c3cb1cce39bc73884291b86083c1fd81371cca0234266879306aa174c251406580ae39ac0388e6f01ba399c0b282790206379c70b84a106fa39c403280c3016a03047368dfd1cca083c73983eb041210a472e84b307f637da032c0571cd601c40b282790206379c1b58e17094200ec7ef874900ca0e22081c04d07aa02ec7ba808081bb39bc73880571cd6385c000817f026211246708e6302d239a401d84a106d6040c6f3813d009a0f5405d80810d7a1afc7f386fd0d4a0e2420d8dfd00e61e8c73a8359080a05840b184ff1c8e38f47be80dd0db20452081ce171ce2040c73a879501a1040e0b48e7102fe0004098844919c205b4081807500e629420b6c0571cd6398c2f48e69000239940b683f1041a3974660870b001e32dc671416d9cde39a473983d307d607820b4ce170262055e94080d0826339bc70b80031cda15640988de700623cfa098c29d1bfa39bc7368559018639c40a5800100e61e8c73a817f00ae39ac2298131015e3384132827f1cc63994232875b0a261acc734860706da0f9c3cf414b9cde0f2c1e68dc31cd205063c781368263015c000879502fe33846b440cd896e151a03cc4ff0821015e70b805700f22bcc7384079853a37f41fa81311cda033401f8e6f0aa610ec03c8e17000600043fd8413084639a401d84a1079a050422f87591f6a1d24382812307120e2c27e8e3d06d2176c2268569079225fc2c441418262030c7364131853a37f41fa8421026239c43fd80cc8263142c20540cd9cde39ac70b8de70062000c066912b1cd904be70b810182ea015a066c001088a033423d8e17084203460ad8dfc819b39bc6f3909f08da107c02d8e68819311740f040c7879a39ba05fc0011c2e112c93e80568173385c058c17900ad027683190150339025631791c8810300d488a406380060f2c1f38de7017e018a032c41308361fec6fe40638826108c73584390f21016e1ea81e0805f12e425e83c108a639c2002c3eb1bcd000e70b812d1cdd000600280811cda000c738843b0002027407183050296399c18481731cc60a746fe80c70192379c732816d0aae0d5435482510329000e00180059c8e055470b4003800639a41a3808105ea09446f381410d7a1bf40008e6d013a038c0a68f9b005d000e17b80050142014c1b683c107ca0a740018dfc80af0554723402f89fe016a002c0811cda12e40178e6900ae0bd46f390630d7a3eec2668e6f1c7a001473391c51c2d016e7d28e6a80af133473781271c79) (ReplayFast.packedGroup 6 0x3047a1862d1aca035c5e840d18d3a3be406085bf1e8618b406880d30f1603765f18bf70f9a2fca069c69d19fe35947a1862d01823be42ee85d901a6035e8a8836481a72e8c2f98bea818303d4060869d1e8618bc57c8a2e81830304068c69d1df2176411d40c18d3a3d0c3178af9018203d434e8cff141d030607a80c10d3a3d0c3178af919fe3d1450e84d30a5a034444f80f9137e3a7a068c69d19fe3d148f98191064204dc09e8361197e0c746618a508183030407a80d11e8a29d2068c69d1e8618b47a2878b140503067a2869d1e8618bc57c89ba817303d44dc40918182024493d840312b1024627080b9018207841cb8fcb105a02444b640c181a2135c5f985ed01a2135c06081d717d1034606081d71825030627480b901821e0c4b040b99d8e034406990a7240e02e2068c0d310d603440e7896681a713cc26e8b7f240e2562068d207080602e624385ed0171031e0f084f3017103060fc845101823e2c38640c1818224ac2728c0c818317b48bf84e5182502fe0e9808e817343540f0407d817201f405f85f10fad02fe8a289908173263c2f88c1480fb14b42948bfd00f902d60a888ca8127009400f8585012502c6640881301f6053204fc0f70cd50276835886081230e6c1d9408187aa0202014d03d0051023e0048a2c808301040ff408d89b6079a045d1e51fa1021e1cd883280cb06640f24063890a35348ca4057836621aa01bc1cf006e072202ac1f51369013e151882e808f24ac2778bea807f318c1928b5680772b840e4402f845622f2002c2df1d3637b47508e031cf200041ec800480471904867401d87de0682004c53d003a28bc01c8ef50f623b340178a13156e43bc50e8a0f01b6008c004401d9456178400e4009945e00bc1388321001200ec1fc801c807700ec6558641007e3b6434f860480470fd400eca2f0c9200ec4e4802f1426008c50381430a0e1ddc3bd87b50de619ac806801c807728ac01d80230bf600e433787b30eea1d8401780e9145d00ee01c867d0046281c0178a13090a32ac32087e90076014415f842f063228bc3248ef50f66450c5368761141e148c332816b1ef2227c0868f011e461f0c8b4803f03ee417c0ae403b9956190433e83150d3e3b640b5402f995600ec01781c8807f32ac0118a0709da17ec93c81e08077008c503803b09da17ec27884d703c2227c507891103aa014201dc0391456146c65584130c82008c50387e50fce1fa401d803f05f628745178d710f6217c47668945009e26ec0318a0f008e051c17e40479b560c54320851b05f6011c02b8055193a02bc153852301063d3413183210445018e6b887bb0dd61ec4766821f0a5a3b4c36f8333066a43342ad877880af0c54116833d061d011e28d86411b060bec0a48047013e02b4116829f102207dc1c981bd09360ed423e40478292013c18a86410a360bec33d804700aa202c0fb835b0df2096a02ac51b072606f4204849b24a2119c3fb9106809f190428d82fb0cf60afc4f98caf067605240a3822f008e202c10983930935011e0ed8085208100fe655803b1456146c32086670fd20144217886f0d4228bc01f8147068a373a01fc319057e00fc396822f045a45340de8313074a061201fc2bf007228ac28d867b0c820c841a187c520a645342918575199606f48519037093a07dc0f4403b939200ec4dd82b5007228ac5178d71065a1ecc8e88f68807728bc01d8a1d1456272401c866f0f6610bc3dd86eb0f621da43b08cab0fd2063c4ec887d024200fc190832f0c920b7c0118a070fce06240c68183113e2a1c5078483100e14b44e380eb0982156c2cd403f807219bc3d88ecd145619ec655821f20a6283c24a8cca807728ac01189c9007219bc3d9842f0ec21cac28d8cab0cf613fc3208a070fca1f9c2a88d7913b228bc302928f064a17fc30085e30316060418089bd0d5900be0e783aa8047008c1d5802f1446008c047402f81a6008e6558a2b085e1fa425f401d81ee26ea009c143201900461f29150800b1dbc0b8400386721dcc75a400180020a746fe80031cd2001420987fc800b00140098e6d0aae148c008856310a5004600980051cda155c06180571cd610fc0b380711f020a746fe80031cd2011c00880730026148c0008d3b1a7a099400e8e3d005e39d413680231cc900be1b68765156a115487486610b6a02bc3d684c9133e18f4089810f0ec60b140d282c88047099414e8dfd000639a402380011a7634f413c82731cce398c045824f08560d6c155401d9c2e00140098e6d0aae030c02b8e6b087e118c3ac8fb5024639ba001c011000a0a746fe80131cda155c02b8e6b087e385c001836b082a02746f380c703a600ec1be80c308be1d643a4838901ea1abc4f140118026001473685570186015c735843f1c2e0f2c0088e6900760dac20a845f0eb21d247d78e6e8023001414e8dfd002639b42ab800100c61ff2002c01100ae39ac00e8e69002610fc0b380711c2e39bc0818de702aa391c01184ff000a4194027400580ae39ac038801d1cd2004c21f81670022040c002402380ae39ac038801d1cd2004c21f8167002239bc0818de707d639bc70b80571cd6004c00e8e6902aa391c038843f02ce00440818de706d6000402780230a661df43fc83ff088e32da011cd3b097232fc2238787078e0ddc85085688023)) (q (ReplayFast.packedGroup 6 0x53630f86270d1a18fc13f827b05020bc41858a57044a36ba0a5c61f0c4e09fc09c414183321f043f9413d989e17f462b400d8972003209cc2f100a104d602b80d8816f02dc124829082631714515412f83a60024114906082532b542cc410d89da0432092c51f002e11b477f412383a60022090cfd91be50476004866917d504562ed866700120d044f2892a82271d4c8428d2d0389043e2be9099021d044601c856d03660364087c293152d040e04f84f6813b0e548e0403b8c6e071c0d84005813a040c04f87b30e3200140e481b320322b32002c103013e1ecc38c81c90366406401d80050ec22b5c56f911f03c1041628f800b1f2d00ee08185750076229408785210209043e04f87b30e3206cc80c84ce820b00142ba918b0ba243aa081c1d3013a499204fc0f71dea040c8ac809e8207040c00c80f71dea26bc08280f71dea33aa082c1031e12040c00c80f71dea049407b8ef5020904362798be28207027c32580f71dea317407b866f1dea2fdc27683bb1739018e0318dda8203018c88b40fd80c61b6a07dc06320e103e6031870081c3018c7ef406d80c619ca022c0631f6100360368d94800b15d42e78f330b620f9c006838f000a21641cf897f199603dc2e7856701c212ba002c5cf21ea16e483580f91ab60f9c10b8865008a093400240f98b9e15d443940e181c2379409c893881e3145c4d940eb8f4a33ba074d0b117b5037e5ec80dd81ea234a06bc9950bea309a069c5ed185d025606984030129034e33587b30e3240640388ad2812b00e433587b30e32406457285ef158902262fa8a10810f073c014407181ea0b547d18d1080df03c411b406d802a3342035c5af0bbd017e0e9805e80d3112440e406380c601a40358ef510e901ae01c806280d3425c0e987b30dd21f9c43485f10fb601b40358845107249ac069405f8032017a031c069103601bc03187da80df037c43885f5010d018e031887100da01c403580d700de213c42b80891076141c3bd86ed108a1fac18f809505b1022643880d700de215c34d8063011101be06b885500c62124438869b00de1e5c37387990de618fc034806d00e2141c41c851d10de0372037d09710d201c403785eb114a218a06bc18f00d2206a031c87510d2018c03480d701bb01b4037880918ea206a06bc06300e201bc39786d70bda17ac43180d70fce037440440d790e2035c42e40dd90ba21c4036806f0b9a06cc825406380c6034c43440d783b21732069c5ef1055018e034881b10e2146c031831919ca037a044c51d238649fc7e092811dca15942848730810f16742ec885c80d3011c43840639fc23f1a02ac2d5011d010601582c52429007e031802a8033123433280d7003e009c06b8023003231a4332848d0c860eec17c4027804e015400c802301ae1994246864300d201046bf8379034d0106332867d00820032034c02700d219fc65340698032008c06b8665091a190c17c848d06c61a1c65340278032073401381f51079009e03480270a42035c1c38d2d1a1101a6246863101ae199440c405581ae484c229805500d20ef4043867b212634b40f54087891a190c2db913c80d3484c229864301fa0f0c3408df0803f18c440c401998d20064786801f021a008c3bf91f701e60db401580430269007e00f80558f42009e0118fca80331e8401180d70cca036c2468643167e009c63489090d020e7400c8d0f070e022200fc06900aa34b400f8b3f0a4215b406940698046007c2ef8f0d091a01a41b18681010d01a6011801f01ae03742e1806881bb199432182b91afd01a606d848d0d0208e41b1804300d1021e01180d70cca036c24686431afe1f0c044402393ba123401183a706c6007c3438521006e46d2011c0db039e343c06b800b1afe15dc24680230386072a00fc01f0cfe168a00fc0dd003e035c06d848d1afe008c2cb8d0f010d037659f801f01ae199406d848d0c861a1c340852106ba35fc1b885ad011315fc0d3801b0111035e31c80d7205a035c7c48fca81af035c16082c301ba01cc01583910c6a13d47e540dd9e1a3f2c16082bf01b60ec206bc2c1057e036c0ef40699b861ad40344027871a31a200fc7370d0e33fa00cc3e70032044409a8de5176d00661f3801912ba074c16183af1fc212640118111073215b41cd8eaf10621824112886d1bc6383409486588033009c00c801f004a19042cb887e81a71c9437a40d1874203066688cd30d21018e0d281a304aa3caa023c1d3008e0cfc65540478d3a33fc7a180c101ae034c07480471df217740f08bd10bb230341c2856f055e191c03185f517fe17cc4c588791755011e34e8ef90bba034c02380d70b7e359467f80eb1976034406e40eb81ae1a7477c85dd03c203a415780eb0d3a3be42ec8c570bba011c06b85bf1aca33fc65d80d118761f3462740eb8ade0e1432b40e98d3a3be47a285d92349034e069869d1e8618b41b2404781a61a747a1862d06ca1a7477c85dd0bb2034c0608cff01d2388c0f08047098a0e142718bd081d3030471440d38d3a034a049c09323ed035e34e8ef90bb21a746b280d7194e269a06bc5f51899034e77c8d6519fe17748a840d18d3a3be467f8f450aca1a3c0d7820f05a50306060869d1e8618bc57c8d65144e03d46b280c117e21a747a1862d018235943c5828a81831a7467f80d11fa6) (ReplayFast.packedGroup 6 0x28ec632403d87961904321802d006a32141b690c8806b00540168c8b079a323a016c015005a00d49148dc4806b00b41e586410c860ea400a80171a8a00cc345836d147643241718cb51a561694059402d879600cc00b86410c860f441ed802d1a9e35041d48a3b051a2ad42098ca51a3200d46a8402d87a200f40168d890c860a3201ec03307b20f2c00b80770c8218fc10a85df1a5e16941ec83d107963e3c37d86ab1b6a190432183a908263e1451d8cb8806701dc6b64017802a364401e8077002a31fc11880170436190431f85df079616fc03b8d6d1a42012412587f30d8e1b0401980771ada1904777809704da09ac230872718a50126320863f0bbe348403b8d6d07961fcc36386c10066190431f8645011e31540db8eef012e17cc230403d802e08046ce80390c7e054200bc0170b66367200bc0771ada005c13685b91b3d005e00b8015007a0f2c0f881f50c8a01dc11885bf0c82364410d80490e121b4438886c7052a2dac0b8823d00620482024c3cb0b4a172c2ed85c8807b190432181e101420f6c6d9874b0b720ea451d80491b96104c65a80351a55005e00a86410c86005c0f080a1190a0ea451d874b0b72104c6328049193231bc01ac26d0375005e64780150d161a1431f8643077615ac3834015802a16fc0548016802b005405483e9002f01dc10d4015806a02a403b868b0c821a1431f803d0bbe169400a8c7b18de005c64284470b5e16cc64c8c731f1e01a405986fb18ca1fe403980cb00c211e4643841319c631dc14287d30ac9005e6378c8f00ee31ec34586410d1a190c1d484270826005c1318c6500b23e1423484710d9a28847f880af1f1e0a2463940158152078422380151a5e0f546938fc50972056a00ac6410c7e00f403b85df0b4a16cc2d78447006a01340328fc5147612e400a809b199901960f080350c8218fc01e85df0b4a16bc2d9804d07aa02046a08f8f1f4e1af403f404d888e013403b8d7b1ba6352405e826d00ca02cc37d8ff119721fe40658061147611e46de8db50826338c2208d6101c2057c670403d992a00f46e8408180ee31ec1ea8d72806b020401a409b998e02cc6f9408180ee02a4170407f8c7e190c35384f905b901a603b868d08fa11d452c80cb00b235ec6a480b3197101660f08643021a259201ec4470d161a3434281e102123f1425c8015023500d601a80a9007a32546e88ee90212182403b8c951b0234cc6d68dd71bba02f4019826b02e6110c07d4035815201dc34586410c4e1a3431f86430c4a112401a809b014602948d6825d230e053c092856d00fd00d603b803d1b0232540548d33017a3ba46db803500b21b1431080690429016602c8081017501a603b8d811b5a0d5413586270d1a3f3c0a980b71ace08f465e82830a22032c034830c807b190431f83e90bbd00d601a8c85007a31ba054c0a91b120124068c6410c860f8c3a540a980ee1a2c320868d0d0a18fc32180a91b3a03046ca84a10b822fac5fa88650bb502a663f83e902720782035c6410c7e0fa4035407780ee003408b80a903c204ec06884551f8a04cc64240a98152364403b800d01a211547e2813b02ba0782068c0d100ee190431f85c3027704ec1078d9c8277045c63f40d1822e0344311861f0b7a003403b81170d16190431f8643040607f464c8c9518de00e409d87ff0752089c642413b8072045c006807704be321c320863f147609f46428c770b1a17a4628411780ee078408b813987aa365208bc0770d16003408b87ff1476362208bc0770c82190c1d48d8900ee078408b8cf307a2364208bc6410c8601dc1d4811703c104ce1e98c8e822f02ec084c3dd07aa36da05dcdb507ae374201ac0350066349a054c203041e01dc00686230c3e111c90590350b7902861eb83cf191501de34680a110b201dc0ab8d0e80ef028403b868d0c4e461c3ee8d5681430284102810901520034346868502560b4c054812b0142082c08b8109079626dc05d412b80ce02a208bc5d50141042605085d5040a04240a5814c8213028410582050baa02a403383cb001a04cc006868b0c4a04ec05d817d02ea05ec084850f022e059a05dc00d1fa204ac16f800118fe34846ca80bb028200cc04b826f04ee355c6cf8ffd1d521e6c6c88d8d1b8e105c1db41338d161a142b287a70af61f7a095c61f0c4e0bc47e840d1841e31fa054c6430c8a1832050c63f01423674054812b127203dc068412b98fe1a2c346868502560302054c00d0d161a1431f864307d628c46ca40a1801a019c05480a108a61a2c31f86250772113422a84b5026615141128dd88267024401c8dd0814302ac05080ad08d6171c2f38560815304cc30f86270152458c0b181690ce21f1c7c9813882d302a4033868b0d0a103c4cb856482c702a432086850c7e35542b840a98152103c3208946815304cc006868b0c3e189c31f86250152058c82d81091b3a0bcc07b817f0f9615146cc41638266019c006871d02c5059e32086270d1a18fc6c28d9923060d3a0b1cd850c82189c346863f027605d4186834e8267019c09982a10d1602ac0b18ed513a9058e00683b90d1618948f78453096a0a5c6cc413385520a84346868506c21eb409941178c8218fc08b415d879e3622068c68b0c821a34342863f0c861914068415b802a33120abc20b1b39054630482251b3d))) (q (q (ReplayFast.packedGroup 6 0x1d4c2ed80310f6601bc4bb400f8026176c0f081130026009400785db0065003e006800f0a3a005c00285db002600240128f510f661ec438c872b0ed200d48598d2d05f6006c551852f005d006e4c3801b15b500d638c85db001a147417d8a5b2121003e333834103c2176c0128013002e0014842803518760abc32785db00621ec439082e90f761bac76687b30eea315c29491b1156e11fc87f83330ab603f400781551472140c2f0848b080100d62ed80310f661c6448187511e6e00142ed8a8f147a440429483150c360ab45364017858e176c0098017006900c67a88ab2802f34b400b85db002611ba00bc00d0a320bea009c0131902004c2ed81e1002e0434078831a802f009400b864f0bb619b43d9871923ae2faa00bc2c70bb60094538801720c1004e0f085db004a00f400988d90c92043401880050cda1ecc3b0877514362faa009c5db007a0b1c0048013004a078428f837b0a46245c00685db0082210c00b822b05f61d0a01ec03d0d3e470c2ae8043210e15740be813680873c3400940418cce010201ec0130a422cfc01e40419e6e0d0201ec5db0012009406385db0e46001419b8f370cda0b6c3d987750fc23032009c9690013176c16381e10012004c01e84f3187500f62b681b30bb6043a01ad085022900ce54d89e5125d004e1638009002607842ed810d143100c62ed8a8f1eb62f8a009c5db001230ec2908413004a0784018803300260012019c0310cce176c1a0848f03c213cc7a887b11d9a14843948a5d167e48c401a8033181500d6803803395e2096410f401389e63d443d88ecd0f661dd438c8649047a176c333852908fe2adc34c80c308b609e40b2834110b63d1c07c87e10bf22cfc80340098d3e0c7401285db058e00e40048a9b055e193c06c86cb0366210c024856c8013003401c869f063a00942ed82c70066002476d86b9000a00d477a8f3d0f661c6439580131f8204a201ac00d004a0c7401986b9000a147c6bc8fe10d3e00242ed8a3d0286341a019c5db022100962ed82c71445006e1239210800b43f400d8035000a1a6c6194005803630cc01a80050012009491340058096006c619802503a6284c00290e51859001601a9155000a30d41a48651184e2a2457385ab0ade0c8c1198fdb0c3a1f445ff8e8709761a62012c299006900861c281e08037013448c80330042027c00d80250f66309c1228bda804b008400d8bdb01ee00cc01a90af00e213b40d981e113f615b2010c035008600cc00d8bdb007a42bc276878303c1006e0e98035004a176c04f80f70f66006c2b681b313de1c643c482cf0c32164493f401b8036212c2c2401b808200942ed82c10042160400d80d680832b9c01980250bb6027c3d9871920320ac42f68005186a2cec3de86f70f661cac810837322c900960e98a13004a01049358041006a15b40ed81c7109627a2020c4030fdd009606b80431082489c2c282c1013e1ef40028b3900362b8c1198c3480371614012801b14ba08bc02088a7240e02c2026c1870097001459d4035800a2cec0c78c20800b001487e4009801a4982002c0350012001434f833b103d002606980590096001400485230aba0132025c04718660014082856d036630d4324803501ee0252002c0051841002601a8047186630d40258321000a308434f881e800b00d40238c33013e1ec47668c350012018402b8065218a034c6168005184d015e0048551052e00d40238c3301ee30d45b7804b04f2018402b823d0012027c3dd86eb0f661cac0e98a1315ce211c5ff82b120de354c19884dd219a156c0aa80c304a60c0a030c06500c230ba032c0090aa20a5a030c035008e30cc04f87b11d9a30d486286031859015e0048551006a011c6198c3500fa012c190805713e632bc83285a105dd015e03281d300d2015c0304069a18e28aa032c1d300ca265401a80471866027c3d9872b186a03dc2fa8ae3056241bc6a98155048e0c0a032c089128101660238123186500260238c3303a6002401a805900c2006406b8057808e30cc61a8649006a03dc02b809480c3011c0748c32809b011c619803501ee01345714059806a1994445404d8562037a024cedb1f8100d602380351866010e2ed8c26806b011c01a8c32807b15b40d9810b151100d60198a8900720abc09a80dd17b500ce0e98a128063176c62b401585be0142006c00d02560052006c0150066364403b8d6d0062367c0f08d950c8218fc3218035088e36241e98d9d041a081c6908001001a482c12f83c116ce16946c6836901223e3c22083810df6104c3fc83ff09fe01dc6b6868b0d0a1594031815f0a9d00ce0f08d95079a00d46c44031806600c400a80671b2a18fc32184ea806300cc00a803d1b3a010c6c880311b29010e067924e807b00cc0f08015006a36241e785151b2100d600a86410c86488a019c0330d161a142b54033802a0fac03580150066362402180d0806736740f083d31b2900c600a8ab507da3624016c3cd03c1005e05c8a70802b18fc322808f00ee005463f8231005a078401980170c82084410c81b30b7e175400082690062047c7b986bd0d8a3e9c31082950a9a03640f181031eb2067a018c63f0c8a023c34586410d1a1a1432180c100621dac2fa8d9a805b00cc00b80770c8218fc1e5802d18e600d4642803d042a31bc2ef85a50166) (ReplayFast.packedGroup 6 0x27602082cb0e7a1cec38c87611d9a01541688f530366185c1be869705fe018204dc06b00a6010401b88a5065219547a3806120d901a6786809b05ca01a204dc2e51e12005a04bc403002d024e0498e92812b01dc03240939d3214047284091a2a61e9423e4005827e0012046c3d303c1022e1ee81e08113136c0f0408789ce0782002c50f0009021628680048103051c002407f8a72001203ec149000901de24a800480e706a403940759aee022a039c1ef035500562ba86630029001e0038938807f001c01f4071800e4872037c00718b501b6003824280d7001c8174069800e15c2031c0071f290186003822480b3001c60b4053800e2d5a028c007135901260038c468083001c6314039800e2bea01bc007154900a60038bf4804f001c00b8105207500960038c5e8047001c87d4017800e46d2009c007207500361c991c080130c1c83c400780260024201800712d900264a38007800e1d3c2b64007802600249038027000e073c0df8017001a161403a8d1319da200c02c8e52802f004c90381e1001a138441f8584800f008c0098009013e1ee436980f7240e0784290800707f60df41f04007802614840128eff002e0024903802700a6001c29387ff04ae1b8c2c24025802629740049207004e1e1a011c0130012481c0138090802f00a40098009004a07d47c3802307460e444bf8017240e009c29085850126160c85b8211023241947cc809102b100a60098009004a07d433185a51f0e008c1d1839112fe1a240308017240e009c29082f10126160c3d590b70002046487590650f5a02441078e53086e397c0208e7a804b004c29092070012009c0ee40238026002490380270a42097c2168a5d0f0d006609e8c4c802f100c00940158cfa0afc01240138026006400a80870046078200ac0190026021c00a40138026003407740138032004c04381cf006e005c0e48f8700521d5c4149017110240b2014c019002622940e781c9010e00dc34381dc8027012402880290072074c006801303c22574048811c8093003401480190246074c1b3813121623fe2014c019009207840148023839e22940e48023020a04343ce82a480472fdc00c8029002e2294011879d0c25008e00c80291652005c006832500462b5a024c019001a021c5f54029801a2faa00fc555226100666d380391dea1ecc38c9113024600640d980f505a9006601c91130032048c014847303c100664bb8049003e0062024c0f50245007e27681e1175e04bc2788540803341840914017810e005a004d2070011003600685811f95003600681230bb6027c3d987610e3217b4034400d801a26a42ed801f00c60e44037801900920f12031c9a9001a176c04f82bf0f7a1bdc147806b049e32bc031872c80d726a400685db01ee027c3d98123003e0df41bf81b307460c642908261045e33b4490406386420d5c39a401f8a4226a400685db00c614844d4800d0632176c676806b14ba31e47d090890926021400f406b9352003418c85db19da098c12d8085045e0eb2031c2bf0632018c127831102ee204c7d04063862e425421a400d8bda048c2ed809f0f6626a4006801900d500362f68c130bb6027c3d9876100de078482185ed17e6048c2f685db013e1ecc38c800d0ea22bda006c5db01ee048c35b809f0f66018c63c837d06fe161c0da81b90bda01bc0f08719056619343d88ecd0f7a26a4166867709122bdc1198735063a00346218867100a060c85f808d00da030c08040638246176c04f87b30e321ec40029181203201c42c3806280e301c42ed89a900320742038c5db013e1ecc002876100de078426881c080df17b490381230bb6027c3d9806b8ec21c64034c58f17e5019625a800480c71934073406194b215b202fc4d503c101660a18004809703d4567403b99020012011c04b004600ec4528bf10ae6175c5fa8039013e192c3dc879d2175015e1fa85ea8077012c01183190cfa07840278b29007622945f8857300ae2fd401c8bf70f3a1c9c35d832117a2492451440578dc2369201dc023009e00ec452865f057e19f43e7803c80772f8c18c867d17ea027c45287b117ee1e74350853f1d9a2adc50280048047073c4ee8023007602741e2404b989e2fcc025804d845e4672025cced0c6e31c401d80230096051415f867d0cbe00f2025c023182633b462f81d3011e072404f81b303b61ecc3ba804b01da24d44f48c430fc2001428c86a3231600aa025cf13013d00ee67682bf0cfa00ec66540498bda0c6433e80490dc2310c41b818f0e6901262f685812076012c0248bf280971604676903b013e17b418c82bf0032304c025903f228600143518118809716045db81d3011e03b418c858119da40ec2f6801918260afc04f903f22860014247864d03a6023c048867d0dba42340d9825b00be268452c822d0d420d142034049813e1ecc2c0824503a632aa018c51f0061010e517893b154e306440b8bf680830584031400d801a1ae201ec00d246d00d600685ac806700343894031801a35e2017c00d0f850096006863c8037114c0664017839e005a004c0090806005c4a48008802f00244358009007240f400a81030f721b543ce8a9f17e62fc42b985a8802b00e40f0801389da074c3338669011d003e28d80048013176c0048015153100260f080250012004c00785410bb6)) (q (ReplayFast.packedGroup 6 0x1ac00080071dd2111c646802280070004003800900ee000c005801d001a003c194801708ea00140e9801117c6281c5f58bd10aaa007c2fa80551d1206cc4be868914b23bda008c0030016002400e8001000e01dc006800f065200140158087187600847748e82801f31240438bf6801b00147438329207d002e00291a480130004003802b0011000e00080070056000c004c02f2415000e01f802b001200d4002804503a6003a000c011000200bc001800b189200d41948a9080170044000806700d200140e9800b18ae2a9c5fb800d145d002e0008067002201a400281d3001600fc022800f8066012c006c2af010e00844ad400b8022000c00283292349000e00080670022001401580030016018c3ae854900323a8c0168e908017000c0008067000a00ac00585490c120064759802d1d55002e0018001005e116400284531d5a30ea001c00100ce000c064806900aa1a1c008845900563a140318c8d0a9210b45d19137010e3a32001c001005e17b46214001804a00c40008035004a1164005803101fe00060088025004e1164006800f002a0144344802b00063ab4031875d003600042d380128037011c03781fa802b004422c8025001647d40188073001a3a1c7428e3f024e248a007c02500621164005802b002a3102006c01b001a0c840128027007618bc0288689002211640058031005600dc1858ebd07ce1dc410c9059001d00de15d805900ba018429284df1d3d006e006802508b20f9c020400d804a009c01d862d00a21a1c018802b23de003400d8064801b0094013801108b2002c0288687005647bc216803b0c1218b41b183210062001415d80370642074c02186931f7e00340268329150100de0e990b5008500960159151002211640158025078e32ec22a80631d3e158c85a8557189100960088459005600b41e38cbb00c6158c01240118056013c01b805700d619fc0298011007200b41e3803d015a02ac01282bf009100e6008802b006e014c0028e8d00120f1c22a80391d45004602d802b0022014e4e1806b0051009622a84531d1e1a4c2a98c48803b00ac0044005800a009401d805f0056014c31580711e66326c00e800b0051017e012802b00da217a00ec9e100ea007200ac0151261005e02f808917c5005600b801480ef005c0484075802e44a2002c885000901ce00b80ea80e33d2c002406f802e01ca036d1e5000901ae8aa800480cf19e40024063802e1e92030c0170a95017600b87ae80b735dc0024059802e411a02bccb30009015667f800480a7167400240519df20012027c65f0009013600b8b328097005c5944049802e0d32023c0170691011600b8b4c807f005c52a403b86a2001201ac0171689003e00b84968017003c0024007800a002c1108679007e001c01d8034806f3abc0024035800a005c0e98035007e227c0058221006d010600285dd0cf243941a88ef90bce18b48f7868700c900fe002800b001f177433c80671dce49dc05580748017001487280051d2e002c6c98c8d007e37a402d808b1d163a6c2a491510156114c32e8cff0d0e025404992030932041c071800e807f00140048e970016017401f83831d3a01048a88e8b011a3a6c2ec80388083001401f83831d3a1f3c3a580391d1500fe00280ad078e15243e78e8b0c123a7401cc01900421e72005c00521ca005c0e98035113e002c0048037816a03d4713400b800a3f6c0624007806a002c00340359d2e04b47134009801201a48a88a648067005c4ec403184420012017cfdb000900ae87280048053005c05340278bba0012012c5d90009008e8848474802f011c002401583262d42009cea30aaa3a9a005c00b22c2249a005c52f0015003e017803520a1003626f84d917c50026002868700123be2005c5291219002600285dd000a17640048365092201a400540098a4212b407991f70efe00248f4400b800a17742e983c4801349d41b2800509621a1c7a1800500d2196c8a840058026025c002400785763a62002c017002602fc0048029000a001c01c8143007e012a003c0230012001a002c00d0046036c0058009001e252c00280070071001603b8029007e1a84025807f0009002601188a5001600c4937800900d9003600680590092005401c8025031e014a012c029009200942f88051009e00dc0e9808f00e240e200ac00d0092016401481d3011e01c4654400d804a17c402c8051004e001c01c8041007e194c00686970bc6074c0478071047d003602987c90fa21c6439586f7001a0264047400d863e076485587bf006d002602480870051001e00980bf012e00a404d82bf002e01ac02980410012373c396821d045a0054003805900c6120c00b8025001a1d9c3cc84a500be41ac93c805700dd003600b851f027e0c6468282cb0dda1bbc422805500f606cc0418433001a02ac03c8080800f014c9248187000d00566e7813f009a0c6468282df004a0df41c983a5005624a406a80e500fa00548ca806f0c1201843af86511c1a38cc34a8ecd02de0cac298818b00890026020805300d6005c014809b009a0c6468282bf0cfa0c841a28343013a0d5c1478063030e147c0038083074a0e640048059105200ca004c37d0642120c329805f09523ddc3af81b31d9a096c13186990012320c291852f0109020e8a6851f1df610b404182b7015d) (ReplayFast.packedGroup 0 0x200c40148baf000300ac00180570d0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29186 : (runProg 6 (evenMask 217) (s29186,get4 s29186 0) p29186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h108 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s29186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4392,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1000 84),Z5376,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1894,Z5794,Z1894,Z1894⟩,⟨Z2840,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z270,(R Z4780 u117 117),Z270,Z270⟩,⟨(R u71 Z1165 71),(R (R Z5478 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R (R Z5992 u28 28) u92 92),Z2083,Z2083⟩,⟨(R u126 Z3198 126),(R Z7729 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z518,Z4862,Z518,Z518⟩,⟨(R (R Z1471 u30 30) u61 61),Z5587,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,Z3505⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5276 u127 127),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1723,Z5678,Z1723,Z1723⟩,⟨Z2560,Z6526,Z2560,Z2560⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4473,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,Z5403,Z1032,Z1032⟩,⟨Z1954,(R (R Z5820 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2950 121),(R (R (R Z7128 u28 28) u74 74) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4797,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R (R Z7764 u28 28) u92 92) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4885 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1553,Z5609,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R (R Z6362 u28 28) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨(R u65 Z840 65),(R Z5299 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨(R Z2611 u118 118),(R (R Z6568 u28 28) u92 92),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4628,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5428 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4823 u56 56) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1276 121),Z5532,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R Z6104 u74 74),Z2212,Z2212⟩,Z3353⟩,⟨⟨(R u14 Z606 14),Z5200,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1585,Z5632,Z1585,Z1585⟩,⟨Z2434,Z6418,Z2434,Z2434⟩,Z3619⟩,⟨⟨(R u84 Z892 84),Z5327,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5744 u56 56) u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2668,Z6664,Z2668,Z2668⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4697 u56 56) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1127 u118 118),(R (R Z5451 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2053 u56 56),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3058 121),(R (R Z7530 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4842,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5559,Z1355,Z1355⟩,⟨Z2250,(R Z6168 u74 74),Z2250,Z2250⟩,Z3427⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5254 u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5659 u117 117),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2501 u108 108),(R Z6478 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3708⟩,⟨⟨Z917,Z5354,Z917,Z917⟩,⟨(R Z1842 u35 35),Z5768,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u54 Z2722 54),(R (R (R Z6738 u28 28) u74 74) u92 92),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4411 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),Z5380,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,Z5800,Z1902,Z1902⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z7043 u28 28) u74 74) u92 92),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4784,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),(R (R Z5485 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),Z6008,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),(R (R Z7738 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z525,(R Z4867 u127 127),Z525,Z525⟩,⟨Z1490,Z5591,Z1490,Z1490⟩,⟨Z2334,Z6260,Z2334,Z2334⟩,Z3522⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5281 u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1734,(R (R Z5690 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u54 Z2572 54),(R (R Z6538 u28 28) u92 92),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4532,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R Z5411 u127 127),Z1047,Z1047⟩,⟨Z1965,(R Z5827 u127 127),Z1965,Z1965⟩,⟨(R u121 Z2954 121),(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4802,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1225 84),(R Z5508 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6056,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R (R Z7768 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z555,(R Z4890 u117 117),Z555,Z555⟩,⟨Z1560,(R (R Z5614 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2404,Z6380,Z2404,Z2404⟩,Z3589⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,Z5718,Z1759,Z1759⟩,⟨(R Z2634 u35 35),(R Z6588 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4639 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5433,Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R Z7328 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4827,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,Z5537,Z1282,Z1282⟩,⟨(R u99 Z2230 99),(R Z6120 u74 74),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3372⟩,⟨⟨Z644,(R (R Z5219 u56 56) u120 120),Z644,Z644⟩,⟨(R Z1601 u127 127),(R Z5637 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2450 u127 127),(R Z6434 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3635⟩,⟨⟨Z899,(R (R Z5337 u56 56) u120 120),Z899,Z899⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6680,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z1135 7),Z5458,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z5960 u74 74),Z2058,Z2058⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7589 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z446 14),Z4847,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1365 u28 28),(R Z5565 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z6188,Z2254,Z2254⟩,Z3452⟩,⟨⟨(R u7 Z716 7),Z5262,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5664,Z1659,Z1659⟩,⟨(R (R Z2505 u80 80) u108 108),Z6488,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3716⟩,⟨⟨(R Z942 u20 20),Z5361,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1850 99),(R Z5775 u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2735,(R (R Z6843 u28 28) u92 92),Z2735,Z2735⟩,(R (R Z4304 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4429,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5391,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1923 u117 117),(R (R Z5808 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7064 u74 74) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z312 7),Z4788,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),(R (R Z5491 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),(R Z6016 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7747 u28 28) u92 92),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z535,(R (R Z4873 u56 56) u120 120),Z535,Z535⟩,⟨Z1498,Z5598,Z1498,Z1498⟩,⟨Z2345,(R Z6280 u108 108),Z2345,Z2345⟩,Z3547⟩,⟨⟨(R u16 Z775 16),Z5285,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1743,Z5696,Z1743,Z1743⟩,⟨(R Z2584 u58 58),(R (R Z6550 u28 28) u92 92),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4553,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,(R Z5417 u127 127),Z1060,Z1060⟩,⟨(R Z1974 u118 118),(R (R Z5834 u117 117) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2958 121),(R (R Z7141 u74 74) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R (R Z4810 u56 56) u120 120),Z334,Z334⟩,⟨(R u57 Z1242 57),Z5513,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6068,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3326,(R Z7791 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z564 16),(R (R Z4895 u56 56) u120 120),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1569,(R Z5621 u117 117),Z1569,Z1569⟩,⟨Z2415,Z6392,Z2415,Z2415⟩,Z3595⟩,⟨⟨Z859,Z5313,Z859,Z859⟩,⟨Z1764,Z5732,Z1764,Z1764⟩,⟨(R u99 Z2647 99),Z6600,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5858 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R (R Z7357 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4833,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5542,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R (R (R Z6130 u28 28) u74 74) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3382⟩,⟨⟨(R Z650 u78 78),(R Z5231 u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1605 u127 127),(R (R Z5644 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,Z6446,Z2454,Z2454⟩,Z3668⟩,⟨⟨(R u84 Z904 84),Z5342,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,(R (R Z5758 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u84 Z2696 84),(R Z6694 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5467,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,Z5976,Z2071,Z2071⟩,⟨(R Z3118 u108 108),(R (R Z7594 u28 28) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z456,Z4852,Z456,Z456⟩,⟨(R Z1389 u92 92),(R (R Z5574 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2258,Z6200,Z2258,Z2258⟩,Z3471⟩,⟨⟨(R u7 Z723 7),(R Z5267 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R Z5669 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6500,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3732⟩,⟨⟨(R u84 Z947 84),Z5366,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1863,(R (R Z5780 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6884 u74 74),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4457 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5397,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1928,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R (R (R Z7108 u28 28) u74 74) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4792,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5496 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),Z6026,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7760 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4880 u56 56) u120 120),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u126 Z1535 126),(R Z5604 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z6350,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨(R u1 Z814 1),(R Z5294 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,(R (R Z5704 u117 117) u127 127),Z1750,Z1750⟩,⟨Z2602,(R (R Z6558 u28 28) u92 92),Z2602,Z2602⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4579 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u117 117),Z5423,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5839 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R Z7178 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4817,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),(R (R Z5518 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z6086 u108 108),Z2189,Z2189⟩,⟨Z3339,(R Z7849 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R (R Z4901 u56 56) u120 120),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨Z1578,Z5626,Z1578,Z1578⟩,⟨Z2428,Z6408,Z2428,Z2428⟩,Z3613⟩,⟨⟨Z884,Z5321,Z884,Z884⟩,⟨(R u99 Z1797 99),(R Z5737 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2658 99),Z6628,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3862⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4680 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1119,Z5443,Z1119,Z1119⟩,⟨Z2030,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R Z7384 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4837 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5550 u127 127),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2246,(R Z6152 u74 74),Z2246,Z2246⟩,Z3388⟩,⟨⟨(R u14 Z657 14),Z5245,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1634,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1634,Z1634⟩,⟨(R u16 Z2472 16),(R (R Z6456 u28 28) u92 92),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3691⟩,⟨⟨Z908,(R (R Z5349 u56 56) u120 120),Z908,Z908⟩,⟨Z1836,Z5762,Z1836,Z1836⟩,⟨(R u84 Z2707 84),Z6706,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R (R Z4241 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4772,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5472 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z5984,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7650 u28 28) u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z503,Z4857,Z503,Z503⟩,⟨Z1393,(R (R Z5583 u117 117) u127 127),Z1393,Z1393⟩,⟨Z2262,Z6224,Z2262,Z2262⟩,Z3498⟩,⟨⟨(R u71 Z746 71),Z5272,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5673,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2542 121),Z6516,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨Z961,(R Z5372 u127 127),Z961,Z961⟩,⟨Z1879,(R Z5788 u127 127),Z1879,Z1879⟩,⟨(R (R u54 Z2795 54) u56 56),(R (R Z6922 u28 28) u92 92),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4400,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1002 84),Z5377,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1895,Z5796,Z1895,Z1895⟩,⟨Z2842,(R (R Z6999 u28 28) u92 92),Z2842,Z2842⟩⟩,⟨⟨Z289,(R (R Z4781 u56 56) u120 120),Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z5480 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5996,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),(R (R Z7733 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z519,(R Z4864 u117 117),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),Z5588,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6252,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z5277,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1724,(R (R Z5684 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u54 Z2561 54),Z6532,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4485,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1041,(R (R Z5405 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1957,Z5821,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R (R (R Z7129 u28 28) u74 74) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4798 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),(R (R Z5505 u117 117) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6048,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z550,(R (R Z4886 u56 56) u120 120),Z550,Z550⟩,⟨Z1554,Z5610,Z1554,Z1554⟩,⟨Z2401,(R (R Z6364 u28 28) u92 92),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u65 Z843 65),(R (R Z5300 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R (R Z5714 u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2612 u118 118),Z6572,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4633 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 Z1080 54),Z5429,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1997 7),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7255 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4824,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1277 121),Z5533,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u35 35),(R Z6108 u74 74),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3355⟩,⟨⟨(R u14 Z609 14),(R Z5204 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1590,(R Z5634 u117 117),Z1590,Z1590⟩,⟨Z2438,Z6428,Z2438,Z2438⟩,Z3620⟩,⟨⟨(R u84 Z894 84),Z5329,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5746 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2669,Z6672,Z2669,Z2669⟩,Z3875⟩⟩,⟨⟨⟨Z185,(R (R Z4699 u56 56) u120 120),Z185,Z185⟩,⟨(R Z1128 u118 118),Z5452,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2054 u56 56),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3059 121),(R (R Z7568 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4843,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5560,Z1358,Z1358⟩,⟨Z2251,Z6172,Z2251,Z2251⟩,Z3428⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5255 u56 56) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1656 u80 80),(R (R Z5660 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6480 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3710⟩,⟨⟨(R Z938 u20 20),Z5356,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1845 99),(R (R Z5771 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u54 Z2723 54),(R Z6747 u74 74),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4412 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1009 84),(R Z5381 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1919,(R Z5803 u117 117),Z1919,Z1919⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7049 u74 74) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4785,Z296,Z296⟩,⟨(R u71 Z1174 71),Z5486,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),(R (R Z7743 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z526,Z4868,Z526,Z526⟩,⟨Z1495,(R Z5594 u117 117),Z1495,Z1495⟩,⟨Z2336,Z6264,Z2336,Z2336⟩,Z3525⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R Z5282 u56 56) u120 120),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1738,Z5691,Z1738,Z1738⟩,⟨(R u54 Z2573 54),(R (R Z6540 u28 28) u92 92),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4543 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1049,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1049,Z1049⟩,⟨Z1968,(R Z5828 u117 117),Z1968,Z1968⟩,⟨(R u121 Z2955 121),(R (R (R Z7134 u28 28) u74 74) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4807,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1232 u120 120),Z5509,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6060,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z7775,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4891 u56 56) u120 120),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1562,Z5615,Z1562,Z1562⟩,⟨Z2405,Z6382,Z2405,Z2405⟩,Z3591⟩,⟨⟨(R u65 Z851 65),(R (R Z5309 u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R (R Z5722 u56 56) u120 120),Z1760,Z1760⟩,⟨(R Z2637 u35 35),Z6592,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3840⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4640 u56 56) u120 120),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u54 Z1089 54),Z5434,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2013 71),(R Z5852 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R (R Z7333 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4828,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R Z5538 u117 117),Z1288,Z1288⟩,⟨(R u99 Z2232 99),(R Z6124 u74 74),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3373⟩,⟨⟨(R Z646 u78 78),Z5222,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1602 u127 127),(R Z5639 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2451 u127 127),(R Z6436 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3656⟩,⟨⟨(R u84 Z901 84),Z5338,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,Z5753,Z1818,Z1818⟩,⟨(R (R Z2691 u20 20) u56 56),Z6686,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5461 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,Z5964,Z2061,Z2061⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7591 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4848 u127 127),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1384,(R (R Z5569 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2255,Z6192,Z2255,Z2255⟩,Z3456⟩,⟨⟨(R u7 Z719 7),(R Z5264 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6492,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3718⟩,⟨⟨Z943,(R Z5362 u127 127),Z943,Z943⟩,⟨(R u99 Z1851 99),(R (R Z5776 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2745 u61 61),(R (R (R Z6844 u28 28) u92 92) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4431,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5394 u56 56) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1924,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z7085 u28 28) u74 74) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4789,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5492,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R (R Z7754 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨Z538,Z4874,Z538,Z538⟩,⟨Z1499,Z5601,Z1499,Z1499⟩,⟨Z2346,Z6284,Z2346,Z2346⟩,Z3548⟩,⟨⟨(R u16 Z777 16),(R Z5288 u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1744,(R Z5697 u127 127),Z1744,Z1744⟩,⟨Z2589,(R (R Z6552 u28 28) u92 92),Z2589,Z2589⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4555,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,Z5418,Z1070,Z1070⟩,⟨(R Z1975 u118 118),(R (R Z5835 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2959 121),(R Z7144 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4812 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),Z5514,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6080,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3328,(R Z7793 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z593 u74 74) u80 80) u92 92),Z4896,(R (R (R Z593 u74 74) u80 80) u92 92),(R (R (R Z593 u74 74) u80 80) u92 92)⟩,⟨Z1571,(R (R Z5622 u56 56) u120 120),Z1571,Z1571⟩,⟨Z2423,Z6394,Z2423,Z2423⟩,Z3596⟩,⟨⟨Z864,Z5314,Z864,Z864⟩,⟨(R u99 Z1792 99),(R Z5734 u117 117),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2649 99),Z6610,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R (R Z4661 u56 56) u120 120),Z141,Z141⟩,⟨Z1110,(R Z5439 u117 117),Z1110,Z1110⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5859 u117 117) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3030 57),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4834 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5543,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2243,(R (R (R Z6132 u28 28) u74 74) u92 92),Z2243,Z2243⟩,Z3384⟩,⟨⟨Z651,(R (R Z5232 u56 56) u120 120),Z651,Z651⟩,⟨Z1606,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1606,Z1606⟩,⟨Z2459,Z6448,Z2459,Z2459⟩,Z3670⟩,⟨⟨(R u84 Z905 84),Z5343,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1832,Z5759,Z1832,Z1832⟩,⟨(R u84 Z2701 84),(R Z6698 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4724 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5469 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z5978,Z2074,Z2074⟩,⟨(R Z3119 u92 92),(R (R Z7595 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u14 Z457 14),Z4853,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R Z1390 u92 92),(R Z5576 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2259,Z6212,Z2259,Z2259⟩,Z3472⟩,⟨⟨(R u7 Z725 7),Z5268,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5670,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6502,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R u84 Z948 84),(R Z5369 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1870 u108 108),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4459 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5398,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1931,(R Z5816 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R (R Z7114 u74 74) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4793,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5498 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R (R Z7761 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z544 u67 67),Z4881,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u126 Z1539 126),(R (R Z5605 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),Z6352,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨(R u1 Z817 1),(R (R Z5295 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R (R Z5705 u56 56) u120 120),Z1752,Z1752⟩,⟨(R Z2607 u118 118),(R (R Z6560 u28 28) u92 92),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4587 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u117 117),Z5424,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7184 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4818,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1270 121),Z5519,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2190,Z6092,Z2190,Z2190⟩,⟨Z3341,(R Z7850 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z4902 u56 56) u120 120) u127 127),(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨Z1580,(R (R Z5629 u56 56) u120 120),Z1580,Z1580⟩,⟨Z2429,(R (R Z6410 u28 28) u92 92),Z2429,Z2429⟩,Z3614⟩,⟨⟨(R Z885 u20 20),(R (R Z5324 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1799 99),(R Z5739 u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2659 99),Z6656,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3863⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4681 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1124 u118 118),Z5444,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2035,(R (R Z5866 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u121 Z3046 121),(R Z7394 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4838,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1338 u74 74) u92 92),Z5553,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2247,(R Z6160 u74 74),Z2247,Z2247⟩,Z3390⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5247,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1641,(R Z5652 u127 127),Z1641,Z1641⟩,⟨(R (R Z2475 u46 46) u64 64),Z6460,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3694⟩,⟨⟨Z909,Z5350,Z909,Z909⟩,⟨Z1837,(R (R Z5765 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u84 Z2708 84),Z6708,(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z4774,Z247,Z247⟩,⟨(R u71 Z1158 71),Z5475,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z5986,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z514,Z4859,Z514,Z514⟩,⟨Z1461,(R (R Z5584 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2267,Z6232,Z2267,Z2267⟩,Z3500⟩,⟨⟨(R u71 Z748 71),(R Z5273 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5674,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6518 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨(R Z969 u67 67),Z5373,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1885,Z5790,Z1885,Z1885⟩,⟨Z2825,Z6926,Z2825,Z2825⟩,Z4377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4405 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1003 84),(R Z5378 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1897,(R Z5798 u117 117),Z1897,Z1897⟩,⟨Z2843,(R (R Z7000 u28 28) u92 92),Z2843,Z2843⟩⟩,⟨⟨Z292,Z4782,Z292,Z292⟩,⟨(R u71 Z1169 71),Z5481,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3200 126),(R (R Z7736 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z522,(R (R Z4865 u56 56) u120 120),Z522,Z522⟩,⟨Z1485,Z5589,Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6254 u28 28) u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u16 Z765 16),Z5278,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1726,Z5687,Z1726,Z1726⟩,⟨Z2564,(R (R Z6534 u28 28) u92 92),Z2564,Z2564⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4504 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z5407 u127 127),Z1044,Z1044⟩,⟨Z1961,(R Z5822 u127 127),Z1961,Z1961⟩,⟨(R u121 Z2952 121),(R (R (R Z7131 u28 28) u74 74) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4799,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),(R (R Z5506 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6050,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,(R (R Z7766 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z551 16),Z4887,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1557,Z5611,Z1557,Z1557⟩,⟨Z2402,Z6368,Z2402,Z2402⟩,Z3575⟩,⟨⟨(R u65 Z845 65),Z5301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5715,Z1757,Z1757⟩,⟨Z2613,Z6580,Z2613,Z2613⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4636 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5430 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7310 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4825 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u35 35),(R Z6114 u74 74),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3357⟩,⟨⟨Z625,(R (R Z5205 u56 56) u120 120),Z625,Z625⟩,⟨Z1591,(R (R Z5635 u56 56) u120 120),Z1591,Z1591⟩,⟨Z2440,Z6430,Z2440,Z2440⟩,Z3632⟩,⟨⟨Z895,Z5330,Z895,Z895⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2674,(R Z6674 u108 108),Z2674,Z2674⟩,Z3880⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4700 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,(R Z5453 u127 127),Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z5954,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3060 121),(R (R Z7578 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4845 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5562 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2252,Z6180,Z2252,Z2252⟩,Z3430⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5256,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5661,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6484,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3713⟩,⟨⟨(R Z940 u20 20),Z5357,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1847 99),Z5772,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u54 Z2726 54),(R (R Z6754 u28 28) u92 92),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R (R Z4301 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4416,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1012 84),Z5384,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1920 u117 117),(R (R Z5804 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7052 u74 74),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4786,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5487 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z6012,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3206 126),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z529,Z4869,Z529,Z529⟩,⟨Z1496,(R (R Z5595 u56 56) u120 120),Z1496,Z1496⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,Z3545⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z5283,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1740,Z5693,Z1740,Z1740⟩,⟨Z2576,(R (R Z6546 u28 28) u92 92),Z2576,Z2576⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R (R Z4544 u56 56) u120 120),Z35,Z35⟩,⟨Z1051,(R (R Z5415 u56 56) u120 120),Z1051,Z1051⟩,⟨(R Z1971 u118 118),(R (R Z5829 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2956 121),(R (R (R Z7135 u28 28) u74 74) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4808,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5510,Z1235,Z1235⟩,⟨Z2167,(R (R Z6062 u28 28) u92 92),Z2167,Z2167⟩,⟨Z3323,(R Z7787 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z559 16),Z4892,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1566,(R Z5616 u127 127),Z1566,Z1566⟩,⟨Z2407,Z6384,Z2407,Z2407⟩,Z3593⟩,⟨⟨(R u65 Z854 65),(R (R Z5310 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R (R Z5729 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u99 Z2642 99),Z6594,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5435,Z1103,Z1103⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5854 u56 56) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3021 57),(R Z7339 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4829,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1296,(R (R Z5539 u56 56) u120 120),Z1296,Z1296⟩,⟨(R u99 Z2233 99),(R Z6126 u74 74),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3375⟩,⟨⟨(R Z647 u78 78),Z5224,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1603 u127 127),(R (R Z5640 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2452 u127 127),Z6440,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3661⟩,⟨⟨(R u84 Z902 84),(R Z5339 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1829,Z5754,Z1829,Z1829⟩,⟨Z2694,Z6688,Z2694,Z2694⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5463 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,Z5968,Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7592 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z452 14),Z4849,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1386,Z5570,Z1386,Z1386⟩,⟨Z2256,(R (R Z6194 u28 28) u92 92),Z2256,Z2256⟩,Z3458⟩,⟨⟨(R u7 Z720 7),(R (R Z5265 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5666,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2507,(R (R Z6494 u28 28) u92 92),Z2507,Z2507⟩,Z3722⟩,⟨⟨(R u84 Z944 84),Z5364,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 Z1854 99),Z5777,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6846 u28 28) u92 92),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),Z5395,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1925,(R (R Z5813 u117 117) u127 127),Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R (R Z7091 u74 74) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4790,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5493 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),Z6022,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7757 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u67 67),(R Z4875 u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u126 Z1530 126),Z5602,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2347,Z6288,Z2347,Z2347⟩,Z3550⟩,⟨⟨(R u16 Z783 16),(R (R Z5289 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1746,(R (R Z5699 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2590,(R (R (R Z6554 u28 28) u92 92) u108 108),Z2590,Z2590⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4556,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),Z5420,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u118 118),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2960 121),(R (R Z7159 u74 74) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4813,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1248 57),Z5515,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u74 74),Z6082,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3333,(R Z7844 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z594 u74 74) u80 80) u108 108),(R (R (R Z4898 u56 56) u117 117) u120 120),(R (R (R Z594 u74 74) u80 80) u108 108),(R (R (R Z594 u74 74) u80 80) u108 108)⟩,⟨Z1572,Z5623,Z1572,Z1572⟩,⟨Z2425,Z6400,Z2425,Z2425⟩,Z3609⟩,⟨⟨Z873,Z5319,Z873,Z873⟩,⟨(R u99 Z1793 99),(R (R Z5735 u56 56) u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2651 99),(R Z6614 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3860⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4663 u56 56) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,(R (R Z5440 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5860 u56 56) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3031 57),(R (R Z7359 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z4835 u56 56) u120 120),Z387,Z387⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5545,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z6136 u74 74),Z2244,Z2244⟩,Z3385⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5237,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u16 Z1614 16),(R (R Z5649 u117 117) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2461 16),Z6452,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3689⟩,⟨⟨(R u84 Z906 84),Z5344,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,(R Z5760 u127 127),Z1833,Z1833⟩,⟨(R u84 Z2702 84),(R Z6700 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5470 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),Z5980,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7596 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4855 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1391 u92 92),(R (R Z5578 u56 56) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2260,Z6216,Z2260,Z2260⟩,Z3488⟩,⟨⟨(R u71 Z742 71),Z5270,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5671 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R u84 Z952 84),(R (R Z5370 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R (R Z5786 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6919,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4461,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5400 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1937,Z5817,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7118 u28 28) u74 74) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4795 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),(R Z6032 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),(R (R Z7762 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4882 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u126 Z1541 126),Z5606,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),Z6356,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3569⟩,⟨⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1753,Z1753⟩,⟨(R Z2608 u118 118),(R (R Z6562 u28 28) u92 92),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5425,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),(R (R Z7217 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4820,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5520 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6094,Z2196,Z2196⟩,Z3351⟩,⟨⟨(R (R (R (R Z598 u74 74) u80 80) u92 92) u108 108),Z5195,(R (R (R (R Z598 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z598 u74 74) u80 80) u92 92) u108 108)⟩,⟨Z1581,Z5630,Z1581,Z1581⟩,⟨Z2431,(R (R Z6412 u28 28) u92 92),Z2431,Z2431⟩,Z3615⟩,⟨⟨(R Z887 u20 20),Z5325,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1805 99),(R (R Z5740 u56 56) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2661,(R Z6658 u108 108),Z2661,Z2661⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4683 u56 56) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1125 u118 118),Z5447,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2041,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2041,Z2041⟩,⟨(R u121 Z3047 121),(R (R Z7491 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4839,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1340 u74 74) u92 92),(R Z5555 u117 117),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨Z2248,(R Z6162 u74 74),Z2248,Z2248⟩,Z3422⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z5248,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5654,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2482,Z6472,Z2482,Z2482⟩,Z3696⟩,⟨⟨Z910,(R Z5351 u127 127),Z910,Z910⟩,⟨Z1838,Z5766,Z1838,Z1838⟩,⟨(R u84 Z2712 84),Z6710,(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z259,Z4775,Z259,Z259⟩,⟨(R u71 Z1161 71),Z5476,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),Z5988,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7696 u28 28) u92 92),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z515,Z4860,Z515,Z515⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2268,Z6240,Z2268,Z2268⟩,Z3501⟩,⟨⟨(R u71 Z749 71),(R (R Z5274 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5676 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6520 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3752⟩,⟨⟨(R u84 Z997 84),Z5374,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1888,(R Z5792 u117 117),Z1888,Z1888⟩,⟨Z2836,(R (R Z6961 u28 28) u92 92),Z2836,Z2836⟩,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4408 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1006 84),(R (R Z5379 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1899,(R (R Z5799 u56 56) u120 120),Z1899,Z1899⟩,⟨(R Z2848 u56 56),(R Z7037 u74 74),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4783 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5484 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z6006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z523,Z4866,Z523,Z523⟩,⟨Z1487,Z5590,Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6256 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5279,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1729,(R Z5689 u117 117),Z1729,Z1729⟩,⟨(R u54 Z2567 54),(R (R Z6536 u28 28) u92 92),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5409 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1963,(R (R Z5825 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R (R (R Z7132 u28 28) u74 74) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4800,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1222,Z1222⟩,⟨(R Z2160 u58 58),Z6052,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3320,(R (R Z7767 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z553 16),(R Z4888 u127 127),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1558,(R Z5613 u117 117),Z1558,Z1558⟩,⟨Z2403,Z6370,Z2403,Z2403⟩,Z3579⟩,⟨⟨(R u65 Z847 65),(R (R Z5304 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5716 u127 127),Z1758,Z1758⟩,⟨Z2620,Z6584,Z2620,Z2620⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4637 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1083 54),Z5432,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5850 u56 56) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3018,(R (R Z7322 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4826,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5535,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u99 Z2226 99),(R Z6118 u74 74),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3359⟩,⟨⟨Z641,(R Z5218 u117 117),Z641,Z641⟩,⟨Z1600,Z5636,Z1600,Z1600⟩,⟨(R Z2448 u127 127),Z6432,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3633⟩,⟨⟨Z897,Z5333,Z897,Z897⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5750 u56 56) u120 120),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2680,Z6678,Z2680,Z2680⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1132 7),Z5457,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z5956,Z2057,Z2057⟩,⟨Z3071,(R (R Z7588 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4846 u56 56) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1364 u28 28),(R (R Z5563 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,Z6184,Z2253,Z2253⟩,Z3443⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5261,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5663,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R Z2504 u80 80),Z6486,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3715⟩,⟨⟨(R Z941 u20 20),(R (R Z5360 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1848 99),(R Z5773 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u54 Z2729 54),(R (R Z6808 u28 28) u92 92),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4303 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4421,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1015 84),(R (R Z5387 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1921 u117 117),(R Z5806 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z7058 u28 28) u74 74) u92 92),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z298 u78 78),Z4787,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1182,Z5488,Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z6014 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),(R (R Z7745 u28 28) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z532,Z4870,Z532,Z532⟩,⟨Z1497,Z5596,Z1497,Z1497⟩,⟨Z2344,Z6276,Z2344,Z2344⟩,Z3546⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5284 u127 127),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1741,(R (R Z5695 u56 56) u120 120),Z1741,Z1741⟩,⟨(R u54 Z2579 54),(R (R Z6548 u28 28) u92 92),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1054,Z1054⟩,⟨(R Z1973 u118 118),(R (R (R Z5832 u56 56) u117 117) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2957 121),(R (R (R Z7136 u28 28) u74 74) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4809 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1239 57),Z5511,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),(R (R Z6064 u28 28) u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3325,Z7788,Z3325,Z3325⟩⟩,⟨⟨Z561,(R Z4893 u127 127),Z561,Z561⟩,⟨Z1568,Z5619,Z1568,Z1568⟩,⟨Z2413,(R Z6386 u108 108),Z2413,Z2413⟩,Z3594⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,(R Z5731 u127 127),Z1762,Z1762⟩,⟨(R u99 Z2645 99),Z6598,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4647 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5436,Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z7349 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4832,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5541 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2235 99),(R Z6128 u74 74),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3380⟩,⟨⟨(R Z649 u78 78),Z5228,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1604 u127 127),(R Z5642 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2453 u127 127),Z6442,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3663⟩,⟨⟨(R u84 Z903 84),Z5341,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,Z5755,Z1830,Z1830⟩,⟨Z2695,(R Z6692 u108 108),Z2695,Z2695⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4720 u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5466,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,Z5974,Z2069,Z2069⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4850,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1388 u92 92),(R Z5571 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2257,(R (R Z6196 u28 28) u92 92),Z2257,Z2257⟩,Z3469⟩,⟨⟨(R u7 Z722 7),Z5266,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5668 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R (R Z6496 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩,⟨⟨(R u84 Z945 84),Z5365,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1857,(R Z5778 u127 127),Z1857,Z1857⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6847 u28 28) u92 92),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4453 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5396 u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u54 Z1927 54),(R (R Z5814 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2941 57),(R (R (R Z7097 u28 28) u74 74) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4791,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),(R Z5495 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2123 121),Z6024,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7759 u28 28) u92 92) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u67 67),Z4876,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u126 Z1533 126),Z5603,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),Z6292,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3563⟩,⟨⟨Z811,(R Z5291 u127 127),Z811,Z811⟩,⟨Z1749,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1749,Z1749⟩,⟨Z2596,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2596,Z2596⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u117 117),Z5421,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,(R Z5837 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z7169 u74 74) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4816,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R Z5517 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6084,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3337,Z7846,Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R Z595 u74 74) u80 80) u92 92) u108 108),(R Z4899 u117 117),(R (R (R (R Z595 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z595 u74 74) u80 80) u92 92) u108 108)⟩,⟨Z1574,Z5625,Z1574,Z1574⟩,⟨Z2427,Z6404,Z2427,Z2427⟩,Z3610⟩,⟨⟨Z882,Z5320,Z882,Z882⟩,⟨(R u99 Z1794 99),Z5736,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2655 99),Z6622,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3861⟩⟩,⟨⟨⟨Z163,(R Z4671 u127 127),Z163,Z163⟩,⟨Z1116,Z5441,Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z7366 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4836,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u92 92),(R (R Z5548 u56 56) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2245,(R Z6148 u74 74),Z2245,Z2245⟩,Z3386⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5244 u56 56) u120 120),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5650 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u16 Z2463 16),(R (R Z6454 u28 28) u92 92),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3690⟩,⟨⟨Z907,Z5346,Z907,Z907⟩,⟨Z1834,Z5761,Z1834,Z1834⟩,⟨Z2706,Z6702,Z2706,Z2706⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4771,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5471,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,Z5982,Z2078,Z2078⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R (R Z7648 u28 28) u92 92) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z493,(R (R Z4856 u56 56) u120 120),Z493,Z493⟩,⟨(R Z1392 u92 92),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2261,(R Z6220 u108 108),Z2261,Z2261⟩,Z3495⟩,⟨⟨(R u71 Z745 71),Z5271,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5672,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2541 121),Z6514,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨Z958,Z5371,Z958,Z958⟩,⟨Z1874,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1874,Z1874⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6920,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4467 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5401,Z1025,Z1025⟩,⟨Z1951,(R Z5819 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2949 121),(R (R Z7124 u74 74) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4796 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R Z5502 u127 127),Z1210,Z1210⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨(R u126 Z3306 126),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,Z4883,Z546,Z546⟩,⟨(R u126 Z1544 126),Z5608,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),Z6360,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3570⟩,⟨⟨(R u1 Z825 1),(R Z5297 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,Z5708,Z1754,Z1754⟩,⟨Z2610,(R (R Z6566 u28 28) u92 92),Z2610,Z2610⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4600,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5427 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5842 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7248 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4822 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R (R Z5529 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2210 u35 35),Z6100,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3352⟩,⟨⟨Z599,Z5197,Z599,Z599⟩,⟨Z1584,(R Z5631 u127 127),Z1584,Z1584⟩,⟨Z2432,Z6416,Z2432,Z2432⟩,Z3616⟩,⟨⟨(R u84 Z891 84),(R Z5326 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1808 99),Z5741,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2666,(R Z6660 u108 108),Z2666,Z2666⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4684 u56 56) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1126 u118 118),Z5448,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2052,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2052,Z2052⟩,⟨(R u121 Z3048 121),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4840,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5556 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2249,(R Z6164 u74 74),Z2249,Z2249⟩,Z3425⟩,⟨⟨Z705,Z5249,Z705,Z705⟩,⟨(R Z1654 u92 92),Z5656,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2488,Z6476,Z2488,Z2488⟩,Z3707⟩,⟨⟨Z915,Z5353,Z915,Z915⟩,⟨(R Z1839 u35 35),(R Z5767 u127 127),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2713 u120 120),(R Z6732 u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4248⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4779,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1163 71),(R Z5477 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),(R (R Z5990 u28 28) u92 92),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3195 126),(R Z7727 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z517,Z4861,Z517,Z517⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5586 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,Z3503⟩,⟨⟨(R u71 Z751 71),Z5275,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1715,(R (R Z5677 u56 56) u120 120),Z1715,Z1715⟩,⟨(R Z2556 u117 117),Z6524,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3754⟩,⟨⟨(R u84 Z999 84),Z5375,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R (R Z5793 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2839,Z6976,Z2839,Z2839⟩,Z4389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29186 ok29186)
