import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33173 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064886702087) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 8633886968994110799916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 116561454579844) (lf 9150666042126304673878) (lf 116561454579844) (lf 116561454579844)) (node (lf 991345) (lf 1103503967650562116) (lf 991345) (lf 991345))) (node (node (lf 352267) (lf 1116991671687872519) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 8265006135112823734324) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 6124985642184786214924) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 136348770959460) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 8634085132875273601078) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1130534358286712852) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293453) (lf 7010483408616565243930) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 123158187999296) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 1103500666968145956) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 7969876249829001691198) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 10470121500) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 864785692495446060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4765294601) (lf 1117015860944076896) (lf 4765294601) (lf 4765294601)) (node (lf 9224444023324234301610) (lf 1103500669920936016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 12214951990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316686594672459788) (lf 1116991671688183860) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6375989319) (lf 1130522262853320712) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670933) (lf 8264898035527627112476) (lf 14295670933) (lf 14295670933)) (node (lf 7986405415) (lf 131953610063926) (lf 7986405415) (lf 7986405415)) (node (lf 9076798001593970114710) (lf 1130512368188047382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244315) (lf 972865486348222496) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 7084369471799921393704) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 9150539935839179931724) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013430876934635680) (lf 1130525563401519142) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 864785690750451719) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 1053936877918961708) (lf 22542605918217) (lf 22542605918217)) (node (lf 729097) (lf 1117024657037197412) (lf 729097) (lf 729097)) (node (lf 13503516619794991923246) (lf 6125012661583527231496) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 1080969471201902599) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (node (lf 131956429430928) (lf 855760903269236748) (lf 131956429430928) (lf 131956429430928)) (node (lf 1007723) (lf 7453367388276404027404) (lf 1007723) (lf 1007723))) (node (node (lf 963870385950048390) (lf 100066027552796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362526773) (lf 1035930175722438714) (lf 4362526773) (lf 4362526773)) (node (lf 15101272277) (lf 1130514567479771162) (lf 15101272277) (lf 15101272277)) (node (lf 3326247) (lf 7453250307880231714852) (lf 3326247) (lf 3326247))) (node (node (lf 10805813393) (lf 112161460944936) (lf 10805813393) (lf 10805813393)) (node (lf 4362575921) (lf 9150666036628746534988) (lf 4362575921) (lf 4362575921)) (node (lf 61029808365639) (lf 134703462531120) (lf 61029808365639) (lf 61029808365639)) (lf 3514795))) (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 7084369478396991160372) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 16845283376) (lf 1679437) (lf 1679437)) (node (lf 16175186156) (lf 7231979435594699227144) (lf 16175186156) (lf 16175186156))) (node (node (lf 5436219409) (lf 1117010364392734806) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 8855301946572114755638) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308436063486623812) (lf 1130488178797658132) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3252619) (lf 7231979442191768993812) (lf 3252619) (lf 3252619))) (node (node (lf 118757994430600) (lf 117658213859356) (lf 118757994430600) (lf 118757994430600)) (node (lf 33539064422427) (lf 918839883811356736) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832738461) (lf 1103496268653133856) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 7453340383171314171946) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 1116985074618499112) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 8855473099850629562452) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 1130517868430622782) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457393)))) (node (node (node (node (lf 286727) (lf 810733704162213916) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 8264961094718503436332) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839118407) (lf 126450683117658) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 1130514570432561222) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 864791188308672523) (lf 1400971) (lf 1400971)) (node (lf 8633913991695816810634) (lf 8855301945472603127860) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8117504253868195217548) (lf 137997836484616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 1117019160754192486) (lf 1220629) (lf 1220629)) (node (lf 4094074917) (lf 1035927976699265078) (lf 4094074917) (lf 4094074917)) (node (lf 119311441649815) (lf 1130493676490096662) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 774711501595705384) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575917) (lf 1116998268758032448) (lf 4362575917) (lf 4362575917)) (node (lf 53332287299617) (lf 1130496976098770982) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 7969903271426765963326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 837761898996252712) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 8633941012189639344172) (lf 127004935774371) (lf 127004935774371)) (node (lf 729159) (lf 9150639026026098540640) (lf 729159) (lf 729159)) (node (lf 15906726093) (lf 1103503968992739416) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980775231620) (lf 102263910252602) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129753983303820) (lf 9150593965840568942644) (lf 129753983303820) (lf 129753983303820)) (node (lf 6510223437) (lf 1130534357481406472) (lf 6510223437) (lf 6510223437)) (node (lf 16712130775) (lf 7453205258689818394636) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822230220957683957892) (lf 7084324429206577840156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841255) (lf 864793389747929146) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288983) (lf 1130522263792844822) (lf 6510288983) (lf 6510288983)) (node (lf 3490077) (lf 7969849211738563002400) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 100066832859176) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 13690945612) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181492323) (lf 855777395541000234) (lf 7181492323) (lf 7181492323)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 94564040146951) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 123156845821996) (lf 2751782921) (lf 2751782921)) (node (lf 58829979623499) (lf 128658296356966) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 7969732104954111623176) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433735) (lf 963882476215304203) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 837769592289312822) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 1130512367516958732) (lf 5704933443) (lf 5704933443)) (node (lf 2056379) (lf 5682272796012252938260) (lf 2056379) (lf 2056379))) (node (node (lf 10805764233) (lf 8633913981795782049820) (lf 10805764233) (lf 10805764233)) (node (lf 8120705079) (lf 123157785346106) (lf 8120705079) (lf 8120705079)) (node (lf 52232909905995) (lf 1130534358689366042) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260715) (lf 7969849213937586257956) (lf 3260715) (lf 3260715))) (node (node (lf 123708011454621) (lf 116559507521576) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581246) (lf 9150548947436481200212) (lf 1581246) (lf 1581246)) (node (lf 61029808136231) (lf 134704133701680) (lf 61029808136231) (lf 61029808136231)) (lf 3506533))) (node (node (node (lf 1368199) (lf 819754097556504628) (lf 1368199) (lf 1368199)) (node (lf 11342758024) (lf 8264961099116549947444) (lf 11342758024) (lf 11342758024)) (node (lf 44535388872717) (lf 1103458883646619656) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 7969849198544423469064) (lf 1007715) (lf 1007715))) (node (node (lf 10805715081) (lf 9328951386) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645356941328) (lf 9150503894947532996662) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311307415701) (lf 1130496974890811412) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 7010483406417541988374) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 123155772080156) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 8265096213702441074752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 1130525562998865952) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227961) (lf 7969903260431649685546) (lf 3227961) (lf 3227961))) (node (node (lf 12013854883) (lf 126455112319016) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 131955623329876) (lf 15235375299) (lf 15235375299)) (node (lf 843877) (lf 1130522266477199422) (lf 843877) (lf 843877)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 963856087935844363) (lf 548875) (lf 548875)) (node (lf 6641602578041397330052) (lf 100067101294636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1080990361923141722) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355992207350703931434) (lf 1130522267014070342) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 42334217805837) (lf 100064886997046) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 112162266251316) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 1130511267736879112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056518695862450) (lf 7969660049559096819724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 1080992560946429963) (lf 12147925139) (lf 12147925139)) (node (lf 134152566751396) (lf 12214632502) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976533143) (lf 134700241125398) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 7231979445490303877146) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 94569274638376) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094009373) (lf 126456722931776) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 1130507971215212582) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260747) (lf 7674737355146901635140) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335443) (lf 1080956277062172679) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 112161729380396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 663621) (lf 136354475212896) (lf 663621) (lf 663621)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 12483387450) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1116991671688265780) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 1130484879725854732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 7969732107153134878732) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044682629126) (lf 94568469331996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 918836584605384762) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 1130493676758532122) (lf 8120901717) (lf 8120901717)) (node (lf 3277089) (lf 8191237162221244547104) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 8855274917277769089064) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550638) (lf 1035940071327170636) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772442819) (lf 1130514568553513002) (lf 15772442819) (lf 15772442819)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 1008900880973791243) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 9150620983040286703660) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 9150666053121420951658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235950) (lf 7305658325498614562824) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2214731789) (lf 1080976068271767563) (lf 2214731789) (lf 2214731789)) (node (lf 1071961176664260774) (lf 9150422830154240180278) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916739) (lf 1130517865075179532) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 6272586620770541846548) (lf 2007277) (lf 2007277))) (node (node (lf 14563942549) (lf 864776897073512476) (lf 14563942549) (lf 14563942549)) (node (lf 8120606761) (lf 8855473085556978401338) (lf 8120606761) (lf 8120606761)) (node (lf 12765696389844703002698) (lf 1130496975696117792) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3457325) (lf 972868784883105830) (lf 3457325) (lf 3457325))) (node (node (lf 1008911880453062800) (lf 1035920280117788712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1597507) (lf 1008922871475208276) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 138003205521456) (lf 135805726941383) (lf 135805726941383)) (lf 3506539))) (node (node (node (lf 9740061023700435124228) (lf 954862082686615563) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747488291) (lf 9150404814656219037748) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724082885) (lf 1103464381204840456) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 7674737322161552801800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 1106010) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 9150539923744552026166) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1103489670777962516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 7969741119849947774998) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 8634112140179386712092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276715) (lf 963875880085143616) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 134701180649508) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 972885277557686320) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 9150666016837537234984) (lf 1351717) (lf 1351717)) (node (lf 6778626117) (lf 9150593984532266614870) (lf 6778626117) (lf 6778626117)) (node (lf 8121016361) (lf 1103490773510832196) (lf 8121016361) (lf 8121016361)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913685531148316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 8633913990591875072044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 15704342618) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411765419) (lf 1130517869235929162) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017453136398098442) (lf 1035927979182309430) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 116560312827956) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1130514566271811592) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 5903651734897633214476) (lf 958517) (lf 958517))) (node (node (lf 12147990677) (lf 16643981323) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1130507970141470742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277079) (lf 7453223284083444187168) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489084564) (lf 8855247895680004816936) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356244511) (lf 9150666030031676768320) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764496) (lf 1130514568285077542) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490125) (lf 8781560015069509140550) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 11274616843) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 963864884297777196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565257) (lf 15435874404) (lf 565257) (lf 565257)) (node (lf 62129856929871) (lf 6124994647185017716744) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385055) (lf 1008911878976176192) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 1130493675819008012) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712122612) (lf 7231979437793722482700) (lf 16712122612) (lf 16712122612))) (node (node (lf 12282159251) (lf 7896026204447548293148) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 9150539925943575281722) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 137999044444186) (lf 14564384981) (lf 14564384981)) (node (lf 3211559) (lf 747687701318516772) (lf 3211559) (lf 3211559))) (node (node (lf 10625612834976808796176) (lf 864783494143279144) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356260913) (lf 8855473095452583051340) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 1130534359763107882) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 1053936880133685292) (lf 13221666949) (lf 13221666949)) (node (lf 3288670217) (lf 128654404042796) (lf 3288670217) (lf 3288670217)) (node (lf 112163810721930) (lf 137998105485324) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584210993) (lf 7453250292487068925960) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473609) (lf 1035944471856726100) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 864791190053584950) (lf 62126769446957) (lf 62126769446957)) (node (lf 963886882651390098) (lf 1130525561656688652) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3187075) (lf 7010483405318030360596) (lf 3187075) (lf 3187075))) (node (node (lf 972865490509791368) (lf 9150503880653881835548) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1405189058732671016) (lf 9150666026733141884986) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 15101305037) (lf 1130511269347491872) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 8191210143922015158310) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1053958868151599188) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 1103489673596534846) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260783))) (node (node (node (lf 756683911430455428) (lf 1008905281906409524) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 9150422829054728552500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 1130491476527284232) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 5534689831825006821388) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1053965465221333003) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1008906378532306998) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1130517865612050452) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7969849206241004863510) (lf 3293449) (lf 3293449))) (node (node (lf 85772310036618) (lf 9150638988642703196188) (lf 85772310036618) (lf 85772310036618)) (node (lf 1126004372998013082) (lf 1053947873035239488) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15034212566) (lf 1103490771363348516) (lf 15034212566) (lf 15034212566)) (node (lf 3277119) (lf 999917870841004080) (lf 3277119) (lf 3277119))) (node (node (lf 55528357437477) (lf 7527082324569524437036) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289221) (lf 9150621006130030886998) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584129065) (lf 1103496271069052996) (lf 7584129065) (lf 7584129065)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 756690508633669660) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 9150395803058917769260) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 131955757547606) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121098281) (lf 1130525565414785092) (lf 8121098281) (lf 8121098281))) (node (node (lf 614411) (lf 1116991672963498036) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 864790091213045812) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793800333) (lf 1103475376321282056) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 819211) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8855446061760190873654) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1130488178931875862) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 7453205266386399789082) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 6715389554328785485864) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124077) (lf 1035933474257403968) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 1103503965503078436) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506497) (lf 8191237178713918963774) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138823) (lf 774711497837576203) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 8265006130714777223212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352519) (lf 15033204832) (lf 5973352519) (lf 5973352519)) (node (lf 9224435015574619766954) (lf 1130525566220091472) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7526974222789667537028) (lf 864793387331960839) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 12080332852) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1103503963624030216) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 7969687071156861091852) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 9150341751067296202780) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307680295) (lf 136351656640566) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 7231979448788838760480) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 7896026211044618059816) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 116561923440716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 1130534359494672422) (lf 1859683) (lf 1859683)) (lf 3473749))) (node (node (node (lf 1409392645) (lf 864785690750451723) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 1116987273641672748) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 16107044964) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 7969687068957837836296) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 7453376395475658784780) (lf 1007707) (lf 1007707))) (node (node (lf 10805764245) (lf 7084387479601361141788) (lf 10805764245) (lf 10805764245)) (node (lf 3691421737) (lf 1053944574500356154) (lf 3691421737) (lf 3691421737)) (node (lf 16711885013) (lf 1130517866014703642) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 909817289648767012) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 7896161319033439420456) (lf 12953329821) (lf 12953329821)) (node (lf 4362477601) (lf 136353133035596) (lf 4362477601) (lf 4362477601)) (node (lf 61029808365607) (lf 138001997414448) (lf 61029808365607) (lf 61029808365607)) (lf 3375461))) (node (node (node (lf 581639) (lf 11543085067) (lf 581639) (lf 581639)) (node (lf 92919873962120) (lf 7527091336166825705524) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388921925) (lf 138001997799494) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124990160) (lf 7305766411889671651336) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9731940489) (lf 1117010364661170262) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 9150449851752004452406) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486623764) (lf 1103469879568367636) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260675) (lf 8191210134026410508308) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1035913683048022044) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 9150503900445091135552) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008927826794610844) (lf 1130517866417356832) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3522869) (lf 7969849217236121141290) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 11275108392) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 126458065109076) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 972881980969123902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023)))) (node (node (node (node (lf 548871) (lf 819740903416971292) (lf 548871) (lf 548871)) (node (lf 95119098552453) (lf 819749696892747820) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912860231) (lf 131948912345178) (lf 6912860231) (lf 6912860231)) (node (lf 61030076801099) (lf 1103496271203270726) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1663115) (lf 864791193341919286) (lf 1663115) (lf 1663115)) (node (lf 8633913990596238000266) (lf 9150449850652492824628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707800064226900869260) (lf 1103486371437723656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 7305577262904345001996) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509573) (lf 15435874315) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557072917) (lf 1053942375477182518) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631495) (lf 1103473178237517846) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 7969741122048971030554) (lf 3293455) (lf 3293455))) (node (node (lf 10478020867438799962132) (lf 8486276985408123666472) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575901) (lf 12885721152) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315920) (lf 134701314867238) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 7969930293024530235454) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 864783491727163403) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 9150449846254446313516) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973270537) (lf 128657893703776) (lf 5973270537) (lf 5973270537)) (node (lf 15906726061) (lf 1103512765085892696) (lf 15906726061) (lf 15906726061))) (node (node (lf 139275) (lf 102261292744715) (lf 139275) (lf 139275)) (node (lf 1062944631225090188) (lf 123157382692916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965261) (lf 666609718516678668) (lf 7583965261) (lf 7583965261)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 774704903854850076) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 8633941019886220738618) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 1130525562327777302) (lf 8120901719) (lf 8120901719)) (node (lf 3522845) (lf 8191210140623480274976) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 7084387486198430908456) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327662) (lf 1008918473428697164) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15772475619) (lf 1130507971483648042) (lf 15772475619) (lf 15772475619)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 94567060422700) (lf 10000343173) (lf 10000343173)) (node (lf 335911) (lf 1035922479141126188) (lf 335911) (lf 335911)) (node (lf 58829979639883) (lf 9150666050922397696102) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436268774) (lf 6272640657369000624136) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95667176423558) (lf 112156897542155) (lf 95667176423558) (lf 95667176423558)) (node (lf 12819226791) (lf 837769592960401462) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 909804098797781004) (lf 5704933395) (lf 5704933395)) (node (lf 208915397509180) (lf 7010438369321756573716) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 14563942551) (lf 9150422815860589019164) (lf 14563942551) (lf 14563942551)) (node (lf 8120623145) (lf 1035930175722520634) (lf 8120623145) (lf 8120623145)) (node (lf 52232909905947) (lf 1103472079396962336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309867) (lf 8191210142822503530532) (lf 3309867) (lf 3309867))) (node (node (lf 12953329809) (lf 8265105207707556298792) (lf 12953329809) (lf 12953329809)) (node (lf 12953567392) (lf 117661971955796) (lf 12953567392) (lf 12953567392)) (node (lf 131407143526599) (lf 138002668585008) (lf 131407143526599) (lf 131407143526599)) (lf 3539301))) (node (node (node (lf 1630343) (lf 864790088797028363) (lf 1630343) (lf 1630343)) (node (lf 11342741640) (lf 819754094939258932) (lf 11342741640) (lf 11342741640)) (node (lf 1495239061920104516) (lf 1130480481410842632) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1007699) (lf 7305793433487435923464) (lf 1007699) (lf 1007699))) (node (node (lf 14026940553) (lf 128649974726663) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 134700106907668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3416479) (lf 7231862349700968775702) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 1035913683048103964) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 954868680830386240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 1130534359092019232) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277113) (lf 8191264189316566958122) (lf 3277113) (lf 3277113))) (node (node (lf 15235080355) (lf 8855491090059883266088) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 136353669906516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098343) (lf 1130525565012131902) (lf 8121098343) (lf 8121098343)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 1008892087766876188) (lf 286739) (lf 286739)) (node (lf 810742502202319010) (lf 7084387488397454164012) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117661100425350) (lf 15435874394) (lf 117661100425350) (lf 117661100425350)) (node (lf 130307900137643) (lf 1103503967784779846) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 80999653353768227677749252) (lf 1008906381418037302) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350187) (lf 7896161325630509187124) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 1103490769484300296) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 8191020978444014092300) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 1117021359777448042) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751380) (lf 8634112154473037873206) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804653068439) (lf 137998776008726) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162391) (lf 7969849208440028119066) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 6715425583125804515368) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 8855491103254022799424) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 1103489671985922086) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342667) (lf 7969885260326791331908) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 1080956277062172683) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 954857685714108460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436383241) (lf 1053968763756265572) (lf 5436383241) (lf 5436383241)) (node (lf 1080994218401956012) (lf 6124949611188743929864) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 253963) (lf 918839886428602432) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 12080414772) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 1130485979237498892) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 7453232280287582666764) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 810733701544968220) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 8633995063081749282874) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967257) (lf 1130494776270176282) (lf 8120967257) (lf 8120967257)) (node (lf 3293473) (lf 7674737335355692335136) (lf 3293473) (lf 3293473))) (node (node (lf 6375858207) (lf 9150422822457658785832) (lf 6375858207) (lf 6375858207)) (node (lf 105015844192430) (lf 1080976068271964236) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442787) (lf 1130517867088445482) (lf 15772442787) (lf 15772442787)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 94564711235595) (lf 11074117765) (lf 11074117765)) (node (lf 3288670245) (lf 126455380754476) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385855918090) (lf 131957099724906) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407344877742) (lf 7453232278088559411208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 102266795671606) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1103500665357533196) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 7010456383720266088468) (lf 2007261) (lf 2007261))) (node (node (lf 14563844233) (lf 8633941003393546321948) (lf 14563844233) (lf 14563844233)) (node (lf 8120705065) (lf 126456320278586) (lf 8120705065) (lf 8120705065)) (node (lf 12765696389844703002650) (lf 137999447097376) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3506477) (lf 7305766428382346068006) (lf 3506477) (lf 3506477))) (node (node (lf 1335331) (lf 1053934678895706152) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 134705073340464) (lf 135805726941351) (lf 135805726941351)) (lf 3539307))) (node (node (node (lf 9731907717) (lf 954862086377865268) (lf 9731907717) (lf 9731907717)) (node (lf 58827831894059) (lf 100067638165556) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301387) (lf 1130485978969063432) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023669) (lf 7969885227341442498568) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 737291) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 116560447045686) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 1103490770289606676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 7453250300183650320406) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957988797898440714) (lf 8855473069064303984668) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015911211163) (lf 9150548936441364922432) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 137999715532836) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162431) (lf 972886377069330480) (lf 3162431) (lf 3162431))) (node (node (lf 55528357404707) (lf 131952670539816) (lf 55528357404707) (lf 55528357404707)) (node (lf 6778691653) (lf 123159664394326) (lf 6778691653) (lf 6778691653)) (node (lf 843817) (lf 1130512371275055172) (lf 843817) (lf 843817)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 1053928084040663068) (lf 1138821) (lf 1138821)) (node (lf 810742502202318980) (lf 9150422824656682041388) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436399685) (lf 1117024657037197402) (lf 5436399685) (lf 5436399685)) (node (lf 129207851638955) (lf 1130522267282505802) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 86321394720901) (lf 1053942377691824182) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068316686594672508964) (lf 9150548929844295155764) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5302214727) (lf 1103496267042521096) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 6125012663782550487052) (lf 2040053) (lf 2040053))) (node (node (lf 14295474325) (lf 16644137080) (lf 14295474325) (lf 14295474325)) (node (lf 4228309031) (lf 9150639002936354357302) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571222) (lf 1103489670912180246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293463) (lf 7453232291282698944544) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084556) (lf 9150395800859894513704) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96111964126363120197550110) (lf 131954281152576) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1013431976714764448) (lf 1130517866820010022) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3539277) (lf 7969930297422576746566) (lf 3539277) (lf 3539277)))) (node (node (node (lf 872488965) (lf 11275427880) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 9150548925446248644652) (lf 1384489) (lf 1384489)) (node (lf 729169) (lf 1080992560946430052) (lf 729169) (lf 729169)) (node (lf 61030076833871) (lf 7010438362724686807048) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 105559827677195) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 9150639001836842729524) (lf 4228243499) (lf 4228243499)) (node (lf 131956429430988) (lf 1130494775330652172) (lf 131956429430988) (lf 131956429430988)) (node (lf 136905708437720) (lf 7453340366678639755276) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14429642899) (lf 819740900799725596) (lf 14429642899) (lf 14429642899)) (node (lf 1107986125593821334) (lf 116560715481146) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930391) (lf 1130507970409906202) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227943) (lf 7231871364596804927524) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884652048) (lf 9150449844055423057960) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592305) (lf 9150621000632472748108) (lf 4362592305) (lf 4362592305)) (node (lf 7449927751) (lf 138001460478000) (lf 7449927751) (lf 7449927751)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 1080958476085461003) (lf 13221798021) (lf 13221798021)) (node (lf 401449) (lf 9150666019036560490540) (lf 401449) (lf 401449)) (node (lf 128656552321162) (lf 137998776573974) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129856716849) (lf 909801896485978120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 1117009265149542484) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 8265006136212335362102) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972369429) (lf 1130534357749841932) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195139) (lf 7453223277486374420500) (lf 3195139) (lf 3195139))) (node (node (lf 118757994446996) (lf 112160655638556) (lf 118757994446996) (lf 118757994446996)) (node (lf 1405189058732654632) (lf 131953878499386) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101304989) (lf 1103490771094913056) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 7453376409769309945894) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 1035920280117870632) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 1080980466318475348) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 1130511271360757822) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3285391))) (node (node (node (lf 1138699) (lf 98962757812235) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 7527136372163099492404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 1103472077786349576) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 5682263784414951669772) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 15033171979) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 1035927976699183158) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1103500665894404116) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 7969876227838769135638) (lf 3178765) (lf 3178765))) (node (node (lf 102265051635850) (lf 128653330300956) (lf 102265051635850) (lf 102265051635850)) (node (lf 1126002723126591642) (lf 1116998268757950528) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1835231) (lf 1130512369127571492) (lf 1835231) (lf 1835231)) (node (lf 3309887) (lf 7305793463174249873470) (lf 3309887) (lf 3309887))) (node (node (lf 55528894308389) (lf 810742496966901804) (lf 55528894308389) (lf 55528894308389)) (node (lf 116561924366530) (lf 126458199326806) (lf 116561924366530) (lf 116561924366530)) (node (lf 991333) (lf 1130517868833275972) (lf 991333) (lf 991333)) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 774704900767711243) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 98967589650476) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561924366468) (lf 136353804124246) (lf 116561924366468) (lf 116561924366468)) (node (lf 925737) (lf 1103512763743715396) (lf 925737) (lf 925737))) (node (node (lf 1155211) (lf 12080021515) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 8486367063997741006900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1130496974085505032) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 666609713886167052) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1138788) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 9150593966940080570422) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881943) (lf 1130491477466808342) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 8191075029336124031002) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 7084324435803647606824) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124061) (lf 1053947873035321408) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018337) (lf 1130525563267301412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 7674737351848366751806) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 774711504212951080) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 864785693166534700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 663623) (lf 8855473106447699329120) (lf 663623) (lf 663623)) (node (lf 9224444022773874507946) (lf 1103512764549021776) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7527046280383705464964) (lf 864793392365174842) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119165653132) (lf 1008905279289163828) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449862223) (lf 1130525561388253192) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 6272613637970259607564) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136348821) (lf 92369446043676) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 7527136375461634375738) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1130517865746268182) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293467) (lf 7305766425083811184672) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 819747497869492264) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 963882476483821644) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 134701583302698) (lf 6913040483) (lf 6913040483)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 918828887084204043) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 11543461932) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081294923) (lf 16643981412) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090799) (lf 7010483398720960593928) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433745) (lf 12885426187) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 7084387493895012302902) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1103489670241091596) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 7674755338759085572108) (lf 1007675) (lf 1007675))) (node (node (lf 10134659209) (lf 7527109337371195686940) (lf 10134659209) (lf 10134659209)) (node (lf 8120623157) (lf 1116994970223067194) (lf 8120623157) (lf 8120623157)) (node (lf 16711950553) (lf 1130522264061280282) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 972867685371478052) (lf 3195179) (lf 3195179))) (node (node (lf 15100813469) (lf 954855486690852904) (lf 15100813469) (lf 15100813469)) (node (lf 11806208975238779502624) (lf 8265105231896812109908) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 65428391780423) (lf 134703730999344) (lf 65428391780423) (lf 65428391780423)) (lf 3424613))) (node (node (node (lf 1122439) (lf 11543863340) (lf 1122439) (lf 1122439)) (node (lf 11342758052) (lf 7896026217641687826484) (lf 11342758052) (lf 11342758052)) (node (lf 44535388921869) (lf 138002266234954) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175186128) (lf 7453340364479616499720) (lf 16175186128) (lf 16175186128))) (node (node (lf 10805715085) (lf 14362001419) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 105565330604086) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308434414017740820) (lf 1130491477332590612) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3285391) (lf 5903651740395191353366) (lf 3285391) (lf 3285391))) (node (node (lf 32437673631771) (lf 1116978477548650524) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 112163071557696) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103500666699710496) (lf 1826911) (lf 1826911)) (node (lf 3178809) (lf 7453367404769078444074) (lf 3178809) (lf 3178809))) (node (node (lf 15235063971) (lf 8855473075661373751336) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 9150639019429028773972) (lf 15235342531) (lf 15235342531)) (node (lf 7584145509) (lf 1103500668712976446) (lf 7584145509) (lf 7584145509)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 864776899690758172) (lf 155659) (lf 155659)) (node (lf 99517145063557) (lf 8633895976193365557292) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912925767) (lf 819290) (lf 6912925767) (lf 6912925767)) (node (lf 61030076604459) (lf 1130517868967493702) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 918834388870463542) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 105565196386356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132620) (lf 1130507969201946632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 15436177510) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 1080963973644058678) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 7453250302382673575962) (lf 3326223) (lf 3326223))) (node (node (lf 10478020865789331144716) (lf 8633850937998068514856) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 8634112159970596012096) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315872) (lf 137999849750566) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 8191291221909447508030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 92368305602600) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 105564659515436) (lf 127005875314855) (lf 127005875314855)) (node (lf 581641) (lf 9150666047623862812768) (lf 581641) (lf 581641)) (node (lf 16175177933) (lf 1130534362850115672) (lf 16175177933) (lf 16175177933))) (node (node (lf 139271) (lf 102263910334522) (lf 139271) (lf 139271)) (node (lf 129753983254668) (lf 1035926877187637300) (lf 129753983254668) (lf 129753983254668)) (node (lf 62128917192781) (lf 1103463281961631756) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 7453223273088327909388) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832446984211) (lf 8633850931400998748188) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 9150449853951027707962) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 1130534358420930582) (lf 6510288981) (lf 6510288981)) (node (lf 3178785) (lf 8781505950983259668512) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 8264979106917989695528) (lf 6375596059) (lf 6375596059)) (node (lf 105565935583414) (lf 9150593979034708475980) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007363) (lf 1130511270018580522) (lf 15504007363) (lf 15504007363)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 94564040146955) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 1116987273641754668) (lf 2751782921) (lf 2751782921)) (node (lf 58829979607107) (lf 131956831289446) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317913796782) (lf 747672308155727880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187857) (lf 1035940073810214988) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8486340043499488362550) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1130514566540247052) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 5903651739295679725588) (lf 2056429) (lf 2056429))) (node (node (lf 14563860617) (lf 102265050841116) (lf 14563860617) (lf 14563860617)) (node (lf 4362510377) (lf 1116994970223149114) (lf 4362510377) (lf 4362510377)) (node (lf 52232909840411) (lf 1130493677161185312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 7453250308979743342630) (lf 3326251) (lf 3326251))) (node (node (lf 15101075617) (lf 9150548923247225389096) (lf 15101075617) (lf 15101075617)) (node (lf 12953567392) (lf 1117009263874228308) (lf 12953567392) (lf 12953567392)) (node (lf 131407143526567) (lf 134704670638128) (lf 131407143526567) (lf 131407143526567)) (lf 3359083))) (node (node (node (lf 1122313) (lf 864790093830291508) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8486322028001467220020) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 1103463281693196296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 7674728314962298044424) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 128652189450330) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 8265096208204882935862) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 137998641790996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3482023) (lf 8191093041535610290198) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 1116978477548732444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124558541550600218) (lf 9150539929242110165056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938767) (lf 1130494776941264932) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309881) (lf 882809985133166640) (lf 3309881) (lf 3309881))) (node (node (lf 12013887651) (lf 9150638995239772962856) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 117654455795798) (lf 1613893) (lf 1613893)) (node (lf 925799) (lf 1103512763341062206) (lf 925799) (lf 925799)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 85768618082315) (lf 548883) (lf 548883)) (node (lf 774711505958748292) (lf 7527109346167288709164) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 126457193447558) (lf 1080992560946430042) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411962059) (lf 1130525565549002822) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000833945388945089052676) (lf 100062269456395) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 8265096207105371308084) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1130512367248523272) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 8781316788803793485836) (lf 958565) (lf 958565))) (node (node (lf 99516339626131) (lf 15704342539) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 8855473083357955145782) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 1103486372377247766) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211543) (lf 8191210137324945391642) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 7084360464600666636328) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244535) (lf 9150639008433912496192) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 1130511269750145062) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375437) (lf 7969930296323065118788) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597603) (lf 1116985075893731368) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 9150539918246993887276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 729157) (lf 1080990361923141732) (lf 729157) (lf 729157)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 954868683447631936) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 8855473082258443518004) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 1130488178260787212) (lf 123709085556881) (lf 123709085556881)) (node (lf 991351) (lf 7453250294686092181516) (lf 991351) (lf 991351))) (node (node (lf 10256777044239291965446) (lf 9150395794262824747036) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855784546461073558) (lf 112162668904506) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 1130496975293464602) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178789) (lf 7969885240535582031904) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 1117004865827799116) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130522265135022122) (lf 6778560549) (lf 6778560549)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 1035922481624170540) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 8855491092258906521644) (lf 2751766537) (lf 2751766537)) (node (lf 99740291233317385788735498) (lf 136355146301546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 7969741112153366380552) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 963886874261880843) (lf 5435957261) (lf 5435957261)) (node (lf 26941055115281) (lf 7527136373262611120182) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134467) (lf 1130522263121756172) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 7969687075554907602964) (lf 1941725) (lf 1941725))) (node (node (lf 14563942537) (lf 9150449837458353291292) (lf 14563942537) (lf 14563942537)) (node (lf 1405158271735988264) (lf 8855491099955487916090) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 12765696388194831515674) (lf 1130507970812559392) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522861) (lf 7453340380972290916390) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 11275026472) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 123159530176596) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 138003608223792) (lf 131407143297191) (lf 131407143297191)) (lf 3162479))) (node (node (node (lf 11342520453) (lf 963869282075574283) (lf 11342520453) (lf 11342520453)) (node (lf 58827831861283) (lf 837768492777685044) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 1130488177992351752) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 8781541966586139164680) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 1138778) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 8265105215404137693238) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1130514567077117972) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 972859988790083606) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 9150620974244193681436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126004372998078634) (lf 117660629778496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12913148743045081579550) (lf 1130507971080994852) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211583) (lf 972888576092618800) (lf 3211583) (lf 3211583))) (node (node (lf 55528894275619) (lf 136350717116456) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 1117010363385938006) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121098341) (lf 1103492972534120516) (lf 8121098341) (lf 8121098341)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 1080949681804935196) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 16107044954) (lf 5973270597) (lf 5973270597)) (node (lf 9224444023324234498250) (lf 1130525565817438282) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112710479126669) (lf 1116992772475125814) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316686594672508940) (lf 117659824472116) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6375989323) (lf 1130517864806744072) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 6272586616372495335436) (lf 2007253) (lf 2007253))) (node (node (lf 12147925125) (lf 6715371533333206204444) (lf 12147925125) (lf 12147925125)) (node (lf 4228309015) (lf 128655075131446) (lf 4228309015) (lf 4228309015)) (node (lf 9076770979996205891734) (lf 1130511268676403222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326231) (lf 7453250305681208459296) (lf 3326231) (lf 3326231))) (node (node (lf 990878240020267148) (lf 98967321215016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893935570974) (lf 136352327729216) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1013431976714698912) (lf 1103500667102363686) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 837764092583575559) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 117659287601196) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973352457) (lf 1117021358502264932) (lf 5973352457) (lf 5973352457)) (node (lf 110620845065368920025317422) (lf 7453160220494521352200) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 1053947873035026439) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (node (lf 123159329734800) (lf 1130496974353940492) (lf 123159329734800) (lf 123159329734800)) (node (lf 16712106200) (lf 7969849200743446724620) (lf 16712106200) (lf 16712106200))) (node (node (lf 14429905047) (lf 8486322014807327686684) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220062870) (lf 117660227125306) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272279) (lf 1130511268944838682) (lf 15101272279) (lf 15101272279)) (node (lf 3260711) (lf 7453232293481722200100) (lf 3260711) (lf 3260711))) (node (node (lf 87046201075363972919820304) (lf 105564391079976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362592289) (lf 9150639015030982262860) (lf 4362592289) (lf 4362592289)) (node (lf 7449927719) (lf 134703328297008) (lf 7449927719) (lf 7449927719)) (lf 3408225))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 73735) (lf 73735)) (node (lf 3288670217) (lf 131952938975276) (lf 3288670217) (lf 3288670217)) (node (lf 1053954476615417994) (lf 137999045009434) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7583965233) (lf 972852292208689160) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288604689) (lf 14227767307) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446953) (lf 864791190724673590) (lf 62126769446953) (lf 62126769446953)) (node (lf 46734814781461) (lf 1103464382010146836) (lf 46734814781461) (lf 46734814781461)) (node (lf 3219847) (lf 7453232284685629177876) (lf 3219847) (lf 3219847))) (node (node (lf 118757323341960) (lf 9150539909450900865052) (lf 118757323341960) (lf 118757323341960)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1130512368859136032) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 8781559997477323096102) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 1053934678895788072) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1117009263874310228) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 1130512370872401982) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935))) (node (node (node (lf 106507) (lf 1035926879670681652) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 7896071253637961613364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 1130493675550572552) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056439) (lf 5903624713299868942348) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 128649974808587) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1116992771199811638) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1130525562193559572) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 6125039693076896153626) (lf 3195149) (lf 3195149))) (node (node (lf 837755303000948874) (lf 9150666010240467468316) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 9224227823600260169882) (lf 12885639232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034212566) (lf 1130514568150859812) (lf 15034212566) (lf 15034212566)) (node (lf 3350935) (lf 7453367415764194721854) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 8264952087519248678956) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 9150639020528540401750) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8120999977) (lf 1103500669115629636) (lf 8120999977) (lf 8120999977)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 774704907143184412) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 819749696221659180) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 15033172058) (lf 1630279) (lf 1630279)) (node (lf 991273) (lf 1130534361507938372) (lf 991273) (lf 991273))) (node (node (lf 1269899) (lf 837769595577647158) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 8633941016587685855284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 134699301601288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 1053968765970890854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1103472078725873686) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 7453223280784909303834) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 8264916056523206393896) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575925) (lf 1080969471202197568) (lf 4362575925) (lf 4362575925)) (node (lf 53332689952801) (lf 1130534359360454692) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 7969885257028256448574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 819747494782369803) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8486367059599694495788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436399625) (lf 126458870415456) (lf 5436399625) (lf 5436399625)) (node (lf 16175177963) (lf 1130534362313244752) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046286980976582794) (lf 954865381221548043) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129753983303844) (lf 8634085131775761973300) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 1103512759717183496) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7010483400919983849484) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 6862963500321660567580) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170161703) (lf 864793389076840506) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401685) (lf 1103500666028621846) (lf 5973401685) (lf 5973401685)) (node (lf 3375389) (lf 7674701306558673305632) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 9150404808059149271080) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 117661435084876) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 138000118186026) (lf 7181475939) (lf 7181475939)) (lf 3539285))) (node (node (node (lf 2483200005) (lf 954857684640038923) (lf 2483200005) (lf 2483200005)) (node (lf 3288670247) (lf 9150593961442522431532) (lf 3288670247) (lf 3288670247)) (node (lf 58829174317131) (lf 8855491124144743727206) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192058031) (lf 7453223270889304653832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433739) (lf 12886040640) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 7527109351664846848054) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1103490769752735756) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 8781559983183671934988) (lf 2056427) (lf 2056427))) (node (node (lf 14563860629) (lf 837755298638151708) (lf 14563860629) (lf 14563860629)) (node (lf 4362526761) (lf 12482986042) (lf 4362526761) (lf 4362526761)) (node (lf 1117015867454570708) (lf 1130525562596212762) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244331) (lf 7453340379872779288612) (lf 3244331) (lf 3244331))) (node (node (lf 106113677893777) (lf 9150539916047970631720) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953567392) (lf 8634040113371674230868) (lf 12953567392) (lf 12953567392)) (node (lf 65428391780391) (lf 138002265882672) (lf 65428391780391) (lf 65428391780391)) (lf 3457381))) (node (node (node (lf 1237127) (lf 819754091852234763) (lf 1237127) (lf 1237127)) (node (lf 92919873962120) (lf 819754094268170292) (lf 92919873962120) (lf 92919873962120)) (node (lf 42336231399437) (lf 138003608412254) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175169744) (lf 7674701293364533772296) (lf 16175169744) (lf 16175169744))) (node (node (lf 14026940557) (lf 6711623691) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 8265060179407863906358) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12544308436063486509076) (lf 1130494775867523092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293443) (lf 7010456384819777716246) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 10469720092) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 7896161332227578953792) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 1130522264463933472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211577) (lf 7674755355251759988778) (lf 3211577) (lf 3211577))) (node (node (lf 11476983971) (lf 9150620980841263448104) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 9150666041026793046100) (lf 14161633475) (lf 14161633475)) (node (lf 8121016421) (lf 972881981371777086) (lf 8121016421) (lf 8121016421)) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 954848892238331932) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 9150404810258172526636) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1053968763756265562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 1103500669249847366) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42334217707533) (lf 954863185889493046) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 9150503893848021368884) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1103489669972656136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 1080992560946429959) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 1116992771199893558) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 1130496975025029142) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 972862187813339162) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 9150359772062875484200) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074909) (lf 9150620994035402981440) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401054597152) (lf 1103486373450989606) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195211) (lf 8191327250706466537534) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 92365687947275) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 9150503889449974857772) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352517) (lf 131956428636256) (lf 5973352517) (lf 5973352517)) (node (lf 16175177901) (lf 1130534363252768862) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 1116994971498381370) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1080962874132430900) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 666609718919331852) (lf 7584096337) (lf 7584096337)) (node (lf 16577781943) (lf 7674584201973245181964) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 9150359765465805717532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 1130491477735243802) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 7969876233336327274528) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 837761896379007016) (lf 4228112407) (lf 4228112407)) (node (lf 105565935583406) (lf 123158993305676) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504007331) (lf 1130512369530224682) (lf 15504007331) (lf 15504007331)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 94567328858156) (lf 13221568645) (lf 13221568645)) (node (lf 3288670245) (lf 11543543852) (lf 3288670245) (lf 3288670245)) (node (lf 99739700883462732043010058) (lf 136354877866086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436268718) (lf 7010510420318724866056) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1140957193) (lf 1053954470104891403) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 8633913996089433210934) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1103496267310956556) (lf 14430150867) (lf 14430150867)) (node (lf 2056413) (lf 6125012668180596998164) (lf 2056413) (lf 2056413))) (node (node (lf 10805747849) (lf 864776896402423836) (lf 10805747849) (lf 10805747849)) (node (lf 8120705077) (lf 12483067962) (lf 8120705077) (lf 8120705077)) (node (lf 50033349713947) (lf 1130494776672829472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375405) (lf 909818389160394790) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454609) (lf 117659019165736) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581216) (lf 14227816532) (lf 1581216) (lf 1581216)) (node (lf 127008828350631) (lf 118755510911024) (lf 127008828350631) (lf 127008828350631)) (lf 3457387))) (node (node (node (lf 2751602697) (lf 918833289358835764) (lf 2751602697) (lf 2751602697)) (node (lf 58827831877675) (lf 8855256909476329340980) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 1130484879457419272) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 7969876220142187741192) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 136348770959450) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 954863183272247350) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 1130507970007253012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 7010510428015306260502) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 10469802012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178115550791936065562) (lf 116561118134336) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 105784551419033653416149022) (lf 1130496975964553252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 972881979022753840) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 128654135607336) (lf 15235113123) (lf 15235113123)) (node (lf 5704884293) (lf 1117010363385856086) (lf 5704884293) (lf 5704884293)) (node (lf 991335) (lf 1130534361105285182) (lf 991335) (lf 991335)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 85771235917852) (lf 548899) (lf 548899)) (node (lf 810740302977712260) (lf 837764094731173932) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 126458200121478) (lf 1117021358502264922) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407411962027) (lf 1130534361642156102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000834017446539126980612) (lf 100064887078966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 9150539922645040398388) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1103492968507588616) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 5682272791614206427148) (lf 958549) (lf 958549))) (node (node (lf 117110136283283) (lf 15704612970) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 9150620988537844842550) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061571270) (lf 855766400827375638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227927) (lf 7969903251635556663322) (lf 3227927) (lf 3227927))) (node (node (lf 720662262378037388) (lf 810740298614734888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244527) (lf 128655746220096) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622460577) (lf 1130512369261789222) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457357) (lf 8191327254005001420868) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 11275395112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447494) (lf 116559775957036) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973254153) (lf 1117019159478976612) (lf 5973254153) (lf 5973254153)) (node (lf 62129856929895) (lf 6124985639985762959368) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253959) (lf 105562445135936) (lf 253959) (lf 253959)) (node (lf 7449485359) (lf 9150620987438333214772) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 1130491476795719692) (lf 132505178579089) (lf 132505178579089)) (node (lf 991321) (lf 909804095509233676) (lf 991321) (lf 991321))) (node (node (lf 84023517546408279781031942) (lf 7527091322972686172188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161190) (lf 954865382295502906) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043093) (lf 134700509560858) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 7969930276531855818784) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 7896071247040891846696) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592317) (lf 13691027532) (lf 4362592317) (lf 4362592317)) (node (lf 13134604253569890156580) (lf 1130525563669954602) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 1053936877918584843) (lf 11074183301) (lf 11074183301)) (node (lf 335909) (lf 9150638997438796218412) (lf 335909) (lf 335909)) (node (lf 129206375243971) (lf 136355548954736) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584211025) (lf 8781397851398063046664) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731785) (lf 116554273030155) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 7896071254737473241142) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 1103503963892465676) (lf 14430134419) (lf 14430134419)) (node (lf 137455329968348) (lf 6272613642368306118676) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 87970997764232) (lf 105563585773596) (lf 87970997764232) (lf 87970997764232)) (node (lf 1405189058732671028) (lf 128655343566906) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15101305045) (lf 1103489671583268896) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 7969849215037097885734) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 9150593959243499175976) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1035944469373681748) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 138004682096688) (lf 135805189808295) (lf 135805189808295)) (lf 3244399))) (node (node (node (lf 11342585993) (lf 98965375369268) (lf 11342585993) (lf 11342585993)) (node (lf 90067113590792198824411146) (lf 837768493448773684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1103469878763061256) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 7969930263337716285448) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 123152013983755) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 9150548930943806783542) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 1103496267847827476) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7305766419586253045782) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 126454307012636) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004372998078618) (lf 1008911876090445888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15034212566) (lf 1103489671851704356) (lf 15034212566) (lf 15034212566)) (node (lf 3244351) (lf 972891874627551280) (lf 3244351) (lf 3244351))) (node (node (lf 29140078370853) (lf 6862999537914772619308) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289283) (lf 14362116182) (lf 117111747289283) (lf 117111747289283)) (node (lf 925797) (lf 1130514570298343492) (lf 925797) (lf 925797)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 1116978478823964700) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 7527136367765052981292) (lf 56628540137507) (lf 56628540137507)) (node (lf 581701) (lf 16643981402) (lf 581701) (lf 581701)) (node (lf 9224444023324234498218) (lf 1130534361910591562) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112711552966797) (lf 12214255627) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316684945203691532) (lf 1008905279020679220) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449731147) (lf 1103500665089097736) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 7010456379322219577356) (lf 2007221) (lf 2007221))) (node (node (lf 14295408773) (lf 7895963154052764991516) (lf 14295408773) (lf 14295408773)) (node (lf 3691307031) (lf 9150666024534118629430) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061472918) (lf 1103490770423824406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195163) (lf 855771894291759136) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489035404) (lf 6863008542915004121128) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11732417495893935505438) (lf 8855392030659290234956) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1013431976446263456) (lf 1130522264866586662) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 837764098019508268) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 1035922479141044268) (lf 2751782949) (lf 2751782949)) (node (lf 663561) (lf 15704342628) (lf 663561) (lf 663561)) (node (lf 13503521126143398363182) (lf 5903651732698609958920) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 81605370723245044590002182) (lf 1053947875249963072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 131955422757008) (lf 137998104920076) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056315) (lf 8191210129628363997196) (lf 2056315) (lf 2056315))) (node (node (lf 118209782145171) (lf 9150404801462079504412) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1008908577555562554) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 1130512368456482842) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 8191102056431446442020) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225552) (lf 9150503887250951602216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 128656551526476) (lf 35738356162593) (lf 35738356162593)) (node (lf 6912794663) (lf 138001863180336) (lf 6912794663) (lf 6912794663)) (lf 3490145))) (node (node (node (lf 188423) (lf 11543085063) (lf 188423) (lf 188423)) (node (lf 335881) (lf 136350985551916) (lf 335881) (lf 335881)) (node (lf 128656485138570) (lf 137999850315814) (lf 128656485138570) (lf 128656485138570)) (node (lf 1657386792661942320) (lf 999873890375565320) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 1035945568885194763) (lf 5436088337) (lf 5436088337)) (node (lf 62125695639569) (lf 8486367065097252634678) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972254741) (lf 1130485979774369812) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 7453250299084138692628) (lf 3227907) (lf 3227907))) (node (node (lf 118757994446984) (lf 9150548916650155622428) (lf 118757994446984) (lf 118757994446984)) (node (lf 34638710399003) (lf 8265060184905422045248) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832803997) (lf 1130514567882424352) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 7231979454286396899370) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1080956277062664232) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 14227898452) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 1130514569895690302) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342703))) (node (node (node (lf 221195) (lf 1053941278180196404) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 864790090541957172) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 1103473177297993736) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 131948912345099) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 12214550582) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1103512760522489876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 6272613645666841002010) (lf 3244301) (lf 3244301))) (node (node (lf 102264984453258) (lf 131951865233436) (lf 102264984453258) (lf 102264984453258)) (node (lf 4362575931) (lf 9150593972437638709312) (lf 4362575931) (lf 4362575931)) (node (lf 1827030) (lf 1103496268921569316) (lf 1827030) (lf 1827030)) (node (lf 3375425) (lf 7674728344649111994430) (lf 3375425) (lf 3375425))) (node (node (lf 55528894275589) (lf 810742497637990444) (lf 55528894275589) (lf 55528894275589)) (node (lf 112163408068740) (lf 128657222615126) (lf 112163408068740) (lf 112163408068740)) (node (lf 827433) (lf 1130522266879852612) (lf 827433) (lf 827433)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p33173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xebc0629040a0bf417c38550338d9240ca832c6c920661c446dc903920ca0cbc6d182b903b20c646b5905d20de375c839c06104860f0c11081b90e6e1fb43965071837202fc823872ca0df41946b586cf01a2035c66d8ca9010a01244fb80a120db05140cc5065a0721b24344867d06760b2c81850438d92021c0bd5041a08206140428cdaa0731b24520c3cf075928e6344867d00ce01a419d9038940f1b64378807090c304bc42fc22110971c643ed873c909304bc03882758e2609ce3f686f0816f02dc11d8a4f0d921a2433e867504e60ecc13a83110626015c10a81df1b460cec1248145195109d611d8213140a07ec6c34273816e0b2c6d182431bad02de05b87111b72020436486c710be21245208a1704ea09cc42583ad075e288418c82cb1b46375c110873b0dc21c1c43083c31ad6281c09e8a38940f212427a857f1c5e40f483480be90c341b4425c3b50e2236e4364885f142e1b1c5208273109e212405b8081109621840628dd7208a410c7138d6b1f8638bc81e9069209924c6230844e90970f3c6968931076a1c446dc86c910be285c3638a4104e6212c4278849016e02046eb904520d6389a498c85f05960ea46d1831f140d217e05b87111b72020436486c710be219450e8a5904e624c41da8861018a0b2c1d48da31bae284482290431c4e35ac7e18e2f20ca0c7c69649318d920eb45168dd720da0f0c6b58931027a28f2498c6c9143a21944fb8d4902ce24c427a857f1c5e159c0e28a48a0db1b241d782cb204a0eb2430c3b50e2236e43648a1d0d8e2964139885f010202dc6eb90451c4e219443083cf20d703b406547118d921b1c0448710a0d303640a48ca8a0cb40f436380c7055e0b2c4fb8da31bae3524030904d0a9a411406990651c3d419e23a845aa0cb116c713847519b540b607780f52059418e7e18e26a0c3017c097505f84424166374873ea0a70ebc165833aa09f1cfc05f86e90e1527de364904e8e230b1c144421b838a15ea0b2cfc31c5d02de36480b701721c446a481a91a5a086c0b2905f07661d5c18c832f0db2368c39b822120b2414c0e98db9104a3fd210dd05d1ad61c446a481a91a5a293c0a1823b0d1219d44fb83130427084c00f821a93ef1b2434486751b0e0c540fd89fb02d227da388d05d1ad602cc0578a4f0d92021c0bd817f031e06040c8801d006203bc6808cdb0086024c37e86ff0dba1b843ac871120be08ec10a8d8703f6043a82fc0b9015e1b240b283af076a0b846eb505d8d9206840d18d491a5a416e043904ea0a71b2411d8165075e414c1e75059817202dc82bc1d90441414e8298d49035206b469690559c5e15fc7e185050a22389c71684231c2d414e0439053125741442bd8e2e82cb02e405b86c9018e0b2c16390511b46375c6dc8e2f03b215fc2bd84f502ca0eb418c82210e7a1b9438c892b1a9205fc07780fd026634b2495c1a9027a34b20b2c0b9016602bc1da905305c235243ab81a10db235ac3a181c904ee05a40b2892aa0a71b240bd817f039203f46b581a31a59414636481b1035a34b46a4904f81fa05fa826c2e1209702fc824c757208f1fb438150458d8e038417087570db21c0c05f8493092a40ea821c6c901ba0b843ab875d0db21b943818731017e40f4717857b0b0206f40c0904102f63522820c181030606146808cdb207f0144050503d8d8e128424e903b9c2e3cdc70f50398d9203241d950378d9240d606283b28fc301a416581df04611bb637687e0a0670314818c3cf075d40be0278fc6a05b40a46a4502b81c601e2814c6c9204f021c0bf50258d1219f419d5023839a0f3a810c6c7203f0b3c329501d8d9a1b1c1d486530cc1406e34e85370d7540660f481eb0d213fde2b08ff6a02f150c7ff5015827a0cea809c119201b1a7c806501181da0742377c6ef201f1fc4365500d85e60c4a3f9c7bd0dd71bac3f986caa017078c01b477f8dde1dfa804c1190d360bd418950078382046c0cc50058d3a133c29c855f023613b2801c69d05ea048418950018d5214fc7ffc69b0d751f9e3f386708f431fac3d04ffd82061a427fdc69b0d4e1ae27fcc79f0f571ffc3d547a98ffe1ea23b0c7eb0ec13fde0e3809d03353fd616382849fe70b141434ff18d2e149c26284e09fdf0ddc1bd808903c20b1c1434fed8a22142c0834feb87c2116279bc08b07c2117a79ac69f06213cce7998f35084a3cda799c43b08523cca7f4cfe91cee10947394fe9887610a47384fe785c63f9639b87ed0ead0dee364837a9fc714442bc47738fda1dca7f0c7db0e313f7e17a83109fbb1b2c3e287eb0fed078e0f181e50d213f6e03584129fb315642464fd7892612c27eacfc31f953f4e2ac84909fa318c436b46bd8d361af27e7c59509813f3636386c916ad147e0888207006d116604584588a33147c34085189f9732642a68ca49f7f022c1ed8fbe9f9301ac1ec84149f8f01947e2c0eb00f13f0e2ca857a9f83019420a4fbf88e211627dec5610dad3eee36184490aa23ee636587ab1f6f1ffc3f84fb585920a227d9c1e705093ec636587510fc61fe27d7c5590dad3eb636184490aa93eae2ea8fa49f5304140bc44d389a2134c01b4fa78d8a0bc41ca837f06d13e960f382c504713e8e3618567099a15427d0c52b0a662bd27cfcb730a522dfa7cec2d905352eb625584af1759) (ReplayFast.packedGroup 6 0xb2c36483af07660cbc83d9068909f421c82887110596002c364884f1b4e32f415b807d01a641a41d783b306320cbc68790312122426483dd0a920f5426602f9098a12312642528db31f8636da818c0ef01ea40a469a484f85961b24427903093d734fc79b8d40909f429c00582bd0102421c82882cb00d21b3436486c7075e0ecc18c832f109e32cc8488291197242cc3318cd10cb642d4635825913d609bc4d850b581d24172859cfc319b212940d890b118d601347e350b180be036412c80bf0e061c1c36c86e10de21c5c849c071000604ba848c05f076a0af4040908905ca3344076825b104a032a172c0e109320b92844c1a9215232d2427c295109e26440349091049e03a4684905d809a01e2427c295076a0204034805f20ba06a44c88259109e03b4074908909323272427c2950d92032c427883f02ce070c403505d80d242a44c8825920ba31d469880e9009a424a857c6fd215b1fbc3ac50a78016421c16580690d9232fc83483af07660c6419790a71a26017c15e80811f86372c06a8499215234e483f90ab81ea4262853cd13057a02046ea84a5214e34e4854c1c32085429e0d8805f01ea42a438b90a70dc2061c3838ced017e033c0a78c88a15306c483050a78e2a1c5c36e86e10e3e1c1c0b780bf0a9a03346e3808b019541a61659068a133426405f50a58fd21c5a851c0dd07864132850c3c31ab9427e0348078a13b1c5c84dc7e90e0d426638490979fc204ba844c2b721123274172c0bf0cb61c2c17290958dd21d7a849c23b1a72096403c8c74a1230964639508fa11a351c0d88d02a11b06a40d68d2a80130adc36382e1209a1d5c004805f00c61b646878d210e863cdc13c860d1a45422e03f80811a69422607080d91939421e165808500d2421605680caa0ff34e40d48d12a0f734d40d48d0ea07f34e46b98d1319da03d483c4195810a065481f507980be0c2c1aa812f20c61d92837c78f08a1418e3f68712a0bb093c69c504780e202fc82386f08e471f6c3915053815a0f3c822c1c3014140b60e183ce815b1b2405649398d9209bc4da42738d920eca05bc319076a41da005c27300161b3415386c9058e1b1c8318085051a009c05b80ca92570acc03086c9017e413438383b50dc20eb439d83190441218611d8231063204ba139d0630016375c1518db90562020414786c9127206048218d4920a609cc16583b3075e0cbc1da83cf1a5a41bc02f81a9195203640b2427390c232a46d182731ad641e481c4273a0c6002c6eb8861195203641518db91b460764030905305620204042828f0d9209cc1d683b5039a24ac0b242739b460184344867d06320cec110907b04e61cda0b2d045209a389c81e816490c3418c00582a31b72368c0ec9053127206048218d491bae0ac482e8061029234b4816831f0352218282ec9390302410c6a486890cfa35ac81c81830676051468050539bae414c1218da2a0a7375c12c906f195124e66eb893919520964831905d1ad642046a4907f063224e4654805d0016375c1518db90562414c36c87130e6e415c6d1832f1a5a40b4841c1a9025d414e83f90630016375c49c8ca901b241746b582a31b720ac414786c90d1219f4378875720f60b841da9052a1030644821507fa0c6002c6eb89391952036402e905d1ad60a8c6dc82b1051e1b241d683b3076a0b2c6d1825903b20b843ab875b0db21b8439b86f504420c7c83d8d2ca0fb00f4038507b80ba050c038803d1a0124e682e8d6b0d921a1c33e906f1b4641ec1d68149038605540e68d2d1c5a15ec18f8e2f0a3613e449c507ba0ba35ac83786890cfa052419d506fa0c6014c03280b704c201e282ed0630016375c1518db90562417406e906f0596368c0ec907b063241ca83dc1b5207141e6831800b1bae09141518db903b2018406e82b1051e0f0c18c907785c23f9411050758fda1cda837c1b520d31b248185063a0a2002a82ac7ef0e3d414636686c90d8e0aa41568089058e410205bc00b0d9a1b2436380c1018a02dc15482ad2083078414640b78d920314056c3af01ca0f3a005c7111b7202dc8208dd7052a336c07287111b7241046eb80b7052a336c04282911b0e014c05081911a92060405b87111b7241046eb829519b602141488d8700a602840ca8d01014a0ac404080f3015a002c696805f035241d409787170dc21c1c05f8fe3207a387c717849320c5002e05680b70e2236e48208dd7052a336c04282911b0e014c05080a500163f8c70f854d20a93f8e3638f3708ee11d470b8e070836389a005cdd7052a336c0ca8d0101e60ac404086c70016387c79b84751c2e389c0318495043638bc0d6816f0f2302fc372c71f02e71fbc382400b9bae0a5466d81951a0203cc23082b1010a020436686c720d2389c3318493001641447178fe30f221b94391817304de30540e182d916f13f8e040844f07ae385c0e28fe2801705bc38f87230dba1b943828791017e002c227506988c23f0c2408e2f1c0e40f40d6906e815b41046eb80e11c4e3f0c71780ad1a5a41a46eb40ad8aca02bc05680b70e2236e404086c70d0e19f4095902d20ea04bc38a86dd0e3e05b40b7826f0a9a387c79b8e170a4213f45ff50758d920c6418f83b30596368a837c3d502de113c39187db0f21419636c872d037541066b586c920ca060482183cf1a92)) (q (ReplayFast.packedGroup 6 0xa441478081214e1b1c79b8865056e33346a08d991afa387403086e900a612940d687390e761b74370871f0e0e1f5c05f863d01c209bc70c80850d8e3cdc4328d41056e039c05090a70302387425281ad017e05b406e80f31abe065467a44e9839e1a1433e85e309d225c43638b5104de31224b9cfc3079d25c64b884e90102073c427867d0d0a178c432800b05ca0adc11d86cd12e634cc0ec86e90e6e1ce436c86dd0eae1d1413c860d1a82419c3318d4301c2196c52049738d9a073c33e86850bc6002c17289730cc61964626497389d225c40e7884f0cfa1a142f1886500160b9415b823b20ce42e485f865912e641b452950bf8d8e183432c8c46a1731b343304a539b32326437480d91fcd25c627481cf109e19f434285e310ca002c17282b70476414452990b912e2020465d8cb5196e1ba406e81a1209d42e625189711991294e172800b2172294c24c84a5094638347e18e14a1730364069814918d5294e82884e9039e19f434285e310ca0b9411d800b0d9a42e43318a53052a332465a8cd10cb6109c4b9906d18d542e64278865056e3f0c4b18971852a294a4b1c081197632d466c90bf0dd113a60e7884f0cfa1a142f1886500160b9415b90c9217236bc64284a301b213a465e803b084e10ac2108db31b6a36b47df8db1029632f469a908b0d9e1b1c0cd8d51030a43344b8844912c543360d08185017e0254865c7030fda1bea274c4e92192073c85c8c851b5e021421384211b6636b4073848100aa0292274d0c9039e42e46428daf10ca1b3c3669051054e02140298427085610846d98db51b5a039c2408405014613a425e8597033142e636486c701120b1c14490b920a1432636490c9058e0ebc0a483cea193073c33e86850bc6219400582e50d9a34d483686590cc225ca863c0d305320b8a608c085009202825a8c6c916a525ce3648c1116a2059c4b9506d8d9e052483650c58d9e0124025819ca187127c2518e08a183019c06550bf8e7606b485ec6e121771c1c05f50b9810a1b2436382c705120a8c13150a98fd21e2284bc6b71b69421e39f87b90f15290636486c7188e2d4413782e2909f01840318d968dd3076411142e58476073c0058d8d109e0b9405580cd148242ec6d390970dd2372c06f81491aa51ba602481d910ca34e404282c121521ce439f86dd0dd2421c3c58dd5216f41a403090671b8e15fc85384f52167370c2e483d7081d42a616090b30632052481c50979b1a42ec6d381d910ca34e403380cd01560b04030823b1912035c06d8d531b963f0c1318dd500a6421c36e8739044616e42e48dc31f92105c6df8509086e3742843c08520d21d143c790671b8e18342a6827908a60a3c23080a4a0cf021436390669483073c6c6800b109e42ec6d381d91a260b9405782c100c208ec4fb831f2102088469c873d01ea425a4fbc6c90d1219f419d8a4085cb213c04281cf1b1a002c85c90bb1b4e42f406482e5210e42da172c1d920d20b04030823b0d8e219469c82e5044616e42e48dc31e6e42a46e380bf0c1a1c1436e878f214e37542a6845507a21052172c8651a7241a416080610e761b8438380bf13ee06b41728d52a17b213c0428a39210942ee04286c90d8e1a2433e82c705120a8c1d783b306760f3c0a48262a1731b24363807f010234e46d39029058e00c414650b79a2641a41608061047602fc38386e10e760c7c859c0610d921b1c110905703a6369c844c2c70519421e04289f720fe29768408d52909f002c83481cf1b1a0b0403086c920a232fc388807d1b4e29741d69087211202fc1d980c713ee354c859884ea16b07242bd50b390ca34e40d682e59baa3f0c1728dca93ef06840d18d3913ee344a854c8651a7206b46ea90a78a2215fa844c1d90582018411d87070dc21cec2de8222a10f32fc0e78d8d001619f433a80d1019e354c64490250d7205542de8dd10d6e313a818c1491a254096342867d0bb529760e7800b14ba372c6c690510e22369c0ec82c10476018418c82210e761b843838cbf00fa41a4344867d204a02fc0688d5320620cea834c6c7093e128c81fcdc71e6e370a818ccbf00fa3f0c6ea84a5017e033c0a48c88a04b40944328d39035a06846ea8fc31aa529766c690510e22369c0ec82c10476018418c82210e761b843838cbf00fa035424c80bf204a219469c81ad034237541728d5290cb021c4fb42e58af615fc2c985111ba2108c6e141cf80161b24165908720a240c40e783af07660cbc1e782e5109f42a483f42e5879e01a4172829510ca41ac36686630cb22972172c3cf211232ca0e7c00b20620af4040884f0476421c8288711059601a43649069075e0ecc1da8319065e40fc0e78cb305ca0a4465c826118d642c424c84a519a23f0c66c42e59966017c15e808110ca0b948358cd0839f0ed414a80090932129443280cb01da073c2bd8e22a07f0af4040823b0d9a32fc689903f1f86198c6e58499214e32241308d73052e195c52e503f9a260af4040823b1baa12948538c8904c240fc6b990292086063c077907919d9429e02f803b2123033c823503f847609840a7903e8013020414a80d3001141ee79b8e14a063213c84390510e22002c6d38cbd206241a4069807d056e08ec16586c921220ebc1d983b506320cbc687800921620a6464282611add40c684390510e22) (ReplayFast.packedGroup 6 0x38c60850db81f240a286cd0d921b632c40c18cb4a1b706240c28ce0a1b333946978187196d434e6af81a31a4542d68698d030342341265ccd510342068c69a88651a1d05ce05f81730e892b365668cb9197941f62c8851ca08b128c24f849900ca435c6668049205540de3638db11e6e36ba68ec6c703b224ac49c89ee988f022416386c90d8e0a24146828f03a624aa58ac6c708b6435c230803b01292c4e3f4873a95f703640698c6a959b0a6414a8d6e927b1cbc37ac7e90de91f5e030824520f91b863068d988dbb1b1c24f84a306cf366479b8d9685cb017c05f909d026d00260e7800b04760b941b386e10dba00246cc46d989ea13f42bf8da080131b1c79b8d970946343402f87d7056e1b24344867d067627dc1d6890f076a0b1c85a8d890012020465d80bf20ce1c0c6cd86d90cb61d5c17346dd8dba0d9c00582e5039e1b2436386890d0a19f419d89f7075a243c06382c716263cdc22f85e300660f6c814893d1a423474210841d18e60554694496381c202fa49ec6c71e6e0ed411d86c9063e258c6d78d350b922bec5668167038624f24b1c061056e415c39b86d90eae258c07080d321ae172458c4b13839e0d9c33e868906761b8400582e5162a348a4b1c2b70d920b841378ad28e871ffc3b746dd86ce073c36486890cfa1b7419d83ac8dbb0d9c0e786dd0e86258c68747438dba1b841b381cf00161b1c342867d0e863cdc2f18b1312c63622589c6c71e6e1a2433e833b04e60b1c5898dae8e87258c6d846dd8dc20d9c00582e5056e08ec0e786890cfa020419d89f7206e243c06387431a46366402f81d9063e415c39c86dd0e8a09e41478291052a35f48228ccc8e87073c33e86e100160b9436386851e6e178c3a14b138b920c7c58947438d9a19843a18c46a1af1b1c0458f3708b6332423a8e0c988f1b1c6cc8f370cb2365c2dd8c46a1ab037406c8c78a1a7068c0d48d2ea1a31d1461dd0ad05c51d0e36686c70d0a19f433085db0cb216f462346e19876002c24f836705ca08ec0e786c90d1219f419d89f7075a40dc48783b5018e0b1c8688d0f0dc200246598743051e0a44684904580a641123a1c60d056e08ec2de8a408dc3002c1b381cf13ee243c16390d11a1e183417286c70dc24204828874319651b86057800b06ce073c4fb890f058e4344687860d1876127c04182e5056e08ec3668d03211e3f0c3318d250cb61b82868c1cf06ce19f4344833b1876002c1728b15863e2c5265cc29119712c5636686850cfa19842ed86590b7a2c52867c6c7163930ee005836705ca073c36686c70d0a19f433a89631b12183433085db0d7219646238c510bce30ea85ac1a9036234cc6d090b52085258e163890f8d921a2433e833b07650d9e0e786c90d8e243c1b344e99b321724704436789d2073c1b390cf12c63662864d0af012d317e3f786fc982b412c1714963839e002c3638f370b76365a3ebc0e101a6366c8338cba8e870a5452c46e183b2018436486c7182a2d543a181690db202fc3ab870705ce1b841da873b075a171618c90568b831b1c6998d410b923cdc69f436790ca13a40e7800b06ce16f4699436780161f5c27481cf219e18344b18da1214e365c2e285c118be183436486c72192153c1b3836116ad433e00585bd09d10d9e35f8fb706ce3f327dbc6710d963edc3f247438e061d0c05f816904f943263638c18a17f38348538e22a13733248538cd892c71b1c2a68c188fef1fdc36547d790ca422c274800b05ca0adc11d81cf0d921b1c6c48d3500c217246d78f37214e426c6d88db7093e06b42a680bf0e061c1438386d90dba1b843ab871f0f1e1cec3eb896304420c641d683b505ce42e631b8c1892c70a3c36385c91b5e3cdc6d8849f0d9a004c00b81d502de11542278d6f030218dc0488c1d11ea32f433180e700a602823ebc061093e0adc05f87050dba1e3c38186d90eae24ac17180170c6e1152274c86500160b9415b823b039e1b1c2748f37214e1f5c4b18d891b6e34d46d884a519eb020c84d8061214e36dc36481ad19ea02fc8268707076a1b841d6873b0632089284dc0dd01b235440a48c8499eb429c6db854d035a020c0308865051e33d405f80cd01b2034c6428cbd20df41b46084cf5851e020c03086c90e0a1c1c36e86e10e3e1e3c39d822504460c640098017206e0ecc0b7844f018e06042308091014e32f24b1c6c90d8e243e04482c705120a3410182648faf13a4853886500160b9415b823b039e1f5c487860d148234cc4b18da09483020403081d90dd209e439c89718fde1d124b1c00b039e08ec17284e90fae243c30686c70d0a19f42a685db181d243e04090a70d8e3cdc4328d411b3238740d681d9094a24ac06e80d91abe052464c47d78102429c3638f3710ca0adc11d828f05220a5448786550cb60b6416d87d71a82366470e81ad00c21ba4252904e91d7426c39d47d784761b1c24f860d12e21f5c0308a4111d51f5e11d849f0c1a25c43638963010a1f5c370873b0dd2366c6998d6d01ce153402984c116f202840e4c1c9079d1f5e3eb864092e3020466c8d851b42388c042805300c2039c05286e908c2120439c8e030dba0f54837490fa14e219415b823b12e2127c306863d0fae1b8439d890f1b42312603086e8921f08ec36686610d8e243c60a86e9148315346994971852a))) (q (q (ReplayFast.packedGroup 6 0x412405f5171817e1c0c3f6875707860b9a4f5c6c7093a12844f55049a0920b9a8b7c6c7093a12846ef8f371bb945b68b682c1058636428b6cda3057e37ba8b5c4211c0d41ee83d8e1ca2d30efc5be51679b5a108481b516580fe365465d8041030a02528b1c32722c30c8c7db504fa09e088a8afc60d183144c6363849f094644c2897d12f017d456e8ad8224a2bb18346d5515b9fca0b9a8acc90f1bd5455e06c88488e03024c380873ea2ab1b2457f8395168d454e02e8241007e01c28a8c36507351bd637a875aa29f035c12282b3109145362dc8652a2970acc69c5149856a369a8a3c2bb056236ea8a2cf3708be38541ed84211c05450e2ea865299cf00ec01e8cbb20a6339a8a0c4211b290d9e3638366a27f10e46f9513d858636e289dd11d0d9a195433085d51b5e370c6ae8ddd0576036489cc3bf05cd44de18e8ddea26b04640cf5133863a36aa424c05d21261ee439f822100260014424509380ba1be438d9092a07b129481e48eb91d60892898cd5f1e6e3572897c709225b1f6c3bc512b893a02fa894cdbb064a344a893cb8d1655449638582770e971ee43a550418d8e1b246b98da701124102891cd4906ca36e2890c1e105511e363be878ca197432c05f50f18e0a02fa372c365017e1b940b6410fa1e2043a88fcda706ca36ea88ec089196924f649e81b8a2371bd437f511981ea04ba88bc36504ed445626685670aa5442e2b38c22981330242248bb0a20b020413b42738fea443c13991052229280650080bea20b2194344867d2102414419c4273a20a445c13982591ae54416887808704e608ec33a86890d92446488591050421446604386c9003a05fa88bc25504e532d636386c919694456887806d10ca436c0ab511380ba035c0d181b9025e4294397511185960eba887cd3904b609ca883c4271a8543ce344867d066d1c063dc8700a19f070c0cc501d839a168265ac1e7058a0a32373c7b90dcd2ffe290814b0a2d283600e8049033e05f2500c7db0e111fd650090ce8f5b1fd43d64a0184e61b1c500834b18a928063638917183209cc33a86890cfa1b241a186bb157a14fc2a2831317fe15dc61581110232159c0be8d468fe342943a3477f8e1602fa1b6cd3b10ca3462139c6c713de05ee139901d06da21943f88d19140235540d1805f1b761dfc36786c70d9205fc0bd8031004a00cc07c819f196a36ac5068c3b1bde43cc24f910188be377a879c2b10102428a61dc6cd0d8e032c32780e70ccd28366dd8dab0562020406e877f0d8e117c6ef8a0d059a364452081d90b7209e432587450caa30ea506cdbb1b560ac40408a0d1bdd32d64328d190346017c36386c921f60a3404f82af0592116c6f78ddf0106283624f90a294031dfc3f88cb510ca346402f8dbb0d8e1b240bf817b210200c401980f90302330c677807d01a6010c04986fd0fde1c143ac8a01051a0abc164845f05c637bc6ef865b093e378405f8fc3036237aa500c6750d1219f436686c7055228a419c8313141a0d045004cb59b761b1c36483b5079a05fc0bd9081006203e40c08cc319de01f4069804301261bf43f7875905c20abc158828d1b551fc64328cb50fe21a2433e8338996b1a2433e8339171b0ed43878fcc8fe30f2436386c90fe1216632d8b5486db407442c836d1a65216642c822d1a7234ec33a867d0d8e0f2435c83bb170a441c5c648599a7234ec36386c907920eec3f8c70f16550db680e821d07920db23bfc6cd0d8e022404282a910b10db669c901d1a761b1c364836d203a34ec344867d066e1c3a3b7c6c714b11c3e36390cf072a2e5a326c77f0edd09ce1398fcc86db0eec59542738d1219f436386c90e1e43dc1b6886504e60cec1d7822d0c9a00221b6c36d0ede1ffc3f8838318ba43ca387c70f220232d469d470fa202443c88991110e1d444e18c827310ca0c7c68c510d9bbe127c6f750fb810e1b1c364910c8e1f219418c82731a32017c043828f0cea19f436386c91b22444c6ba826103be323414586b91b7643e46d580d9052a01c466186f320a61fbc677870f01e243ec1a083451729444e814831904e6021c14786c70d9200c41458dab052236ea888c31904e60f22887d1011a760c64139d0f704e54436145910b806240a2884c1d305150db6880836c996b219465a5105862603e40bf5101a2024412883c5e7172944161c986c71a720f241dd8b96a2070e4c1e4510187261b1c8818395172e021c3649100a20721941c98cb4a2030f2c0e1817a996b1a2433e86c706722c721b6c3830cea1a2435f86c706d60db41778abd0626436c3648d3b21ee32d41d750ff852234c287ec145067543ee04386c920a633bc087818102f5414e04386c920a543e604386c9007600f46618cef20a703e40c9817c996b43dc1478d39052a0a4465a8d3100a6021482950f7859e00220cac0e5032943d61b586ef8dde1dba879c6bf0d9543c638787ef0de543be69a860d1a8140ce07490329f973f2c63a50ed8d9a1b1c7e190eb8cce193a874d01d04b6264280ec6c900120b3c1d9901d00120b3c344867d0d920cec1d790e1079d439e342867d0d8e43962ef8652a1c70ac41598d88a1c305241345021884e36ca80ec009059e1b1c3649021076608b4326d01d0c99408636483ad045a408286fc42d1b5d0d9e250849d06cd35b61288d6ca1bb) (ReplayFast.packedGroup 6 0x10b470a91431b420764374904f0e76112c3f4874704f91b7e1388e1d0a9e319c056807f00ba1afc3638e2301b6124c36f82af059a0b3c1648dd51b4237ac6db824503b206ac82780bf0b721c14383864b0fde1fa432a87450e76305413e90570526183c8b14fe5848a0b9c7f290568ebf093482745a9865e44648d342718ebe0b3c138842d234109c6138875f018e15340d680ad00fe1b1c2d48f3708b611c4216913ea17b017425090bd1b29439e06c80cf197d365602e873b084236546df81d9048a088a866c54d22cd16a616482cd055e01746d88dc71b3209142d48647085a38247e484391bed16a60ec86c70d92192c2dc82230e761fa45ad87470eee09dc16c839e84e31d7c16782712342109c6f042718ebe0b3415780c70a9615340d680ad00fe1b1c13885a91e6e117c1ed90cd084e10cc6f950cda19a3832865c245209d16a602e86bf0d8e319470c8dc71b32036c24b81d9048a02fc82787030e0a1c1c2dc87ed0fde1fa432587570e8a1cec32a82e304fa088414985a922c509c63af82c901921534138475f8a9a06b403f805d0d8e1b2486586df0c9e194c32a85b90dfe42146ef8db11b8e0ebc06c82b104ba0ed4173875b0ebe1fa43dc873b0e161ba405f8d990942450c70450858d8e4212866c4211bf5432e2a680ad0d8e1b7c32786ff219620fc842c08b08be00a461d483f8dfe421441f80cb00d201ac873483f9b8e1b34364883ea197153421690368dff1b1c3648089051a009c37f483f810a33341548295107d42166e38db107261b3436480ed01ce357c1e68ccd0552417e14a917698771b1c045908508b51bfe36686c70d920224144828d019607848e346df8d9a1b1c8754271a06e452486640ad82d202b413886ff01920b3c36f8dea8dff34ac36386c90dfe37ac1d983af06320ed48ac911d1baa36dc06c82590562424c3dc875f1257193c32a82e68dff1b1c36483650dbe36dc0138023051909c60b3816900fe017413886ff094e24ac15782cf059245f46d5916f1b76033c01d82952196024a495c6ff0d8e193c495808b08b6117c25b8029019524ae138854d015a377c487914322f51bfe13886cf0d9a1b1c37f808b08b6117c1ed8491011a24ac167917d084e4682495c6cd0d8e1bfc045845b0d9e117c1ed8491005230ea37fc2710a9a02b40b4807f0d92469c6ef8e19059e0ecc24b8319121e44746e38db1056242c2138c54d0d8e1b241b291bd004e008c01480c9051a462a056c16900ba1b1c3648067015a1b7c6f582cf07660ebc18c832f076a3684124864f0ca619542dc82711ba91b7e03f86cd0d8e1b241b28db7011232d41648289238a0a346d08e1d03a6078415f8d8504821b7c8e48e228dbf017436380db092646fa056c06700ba1b1c364854d237a02b48d082cf07660ebc18c832f076a417c32786531e6e19542dc8d99049a371c138c0d90566456a056c067237a15340b5816702d201fc02e86c7080e128449580ad094e417c8be8ddf019e00ec045845b08be11841e880950dfe1bf43f487ef0dbe1c1400c8271017d417e342867d0d8e1b2416783b30ca60cbc2ef40ad82d2153403391bd080e1284495807f0d9e1b34363905f0116116c22f83db0922023405682cf084e45f2056c6cd0d8e01fc0b4854d0942417c045845b0d9e117c1ed849100ce032c21380ad1bc1417e02e86c91bbe386416780db07660c641978d9905720764124905f017d24ae03386c7125643946d88dab0116116c167864f210b12dc065492b80ce1b3c36686c71256022c22d91c508be36ac1ed82cf210a1242495c07f0d8e1b246d88ddf1c3202241638cb50512036c1468d99051e074c124892b1b8d46f62a6816900fe1b3436386c906ca46f48cf8089196a0b24144828d03a607848e291c12393032c8e3c0e70559471636480890d8e0b248e1c28d006a117a8e0c05d0d8e38646cc8d7d01b6125c15f8241237f194c2dc904ea37b0d942a6816702d201fc02e86c7080e12848669149094e03b48728db1235e022c22d80cf0076032c2308095055e432a8a4c54d0d9e1b3436391bd0116116c22f83db0922039421380cb059236ca866c4a1080e153403f805d0d8e46fc25390e51b6235448d7808b08b6035c01d846122924332872c6850cfa1b1c0448cb5059243928dfc54d0d9e1b3436386c9237a022c22d845f006a0f6c248808d084e46bc164828ca37b109c70c51bb89ea04c28dcc4391bb546de8a18dc2a36b38bc27e8d2ca36715346ea51b199b6419c713517d9bd63784661854d22f946be6db8cbd1b6615348338db0a2bf457c6ef5187a30e464a8d6c6c923570d945a3470d8e1a02fa8d4c36523131b1c3649188a34f34ac2a68d22a34b34b424f8d22a34740dc24f8db8a0771b1c81d51a18d8e37746f58f370a9a377a8cfd0370a9a36da8cec42107b6376a8cdc4fd02614666230845aa0434474810519780ba04c28cac27321df43bc6a451938c1a115289ec2bb227946462108daca31f13d48c6c0f50261462e22f8db0a31318345ab51438d8e450a8c3c2bb06ca005400b8175089a09f28c2c365165d460e3638639172d430e8618e170936387a8c0c185077e255a8bfc703017d45f68338ddea2f710b47045179885a37728bbc3bf06ca284a8bad147056a36aa8b9c0bf182a1c0c3f68757227236ac1488d74a093)) (q (ReplayFast.packedGroup 6 0x38b471385910af50af615e8829a23a0b34305d14321bd0af60d5835f057a152c85383631b12369c68785c7848a170e19288488a97087c8728dae843f101c24d821e86bf0ad415f8d8c857b06ac03f805d0d8e02fc38387e90f121cec15e839f1b5e0d7c164914c873f15fc27a81ab00fe429c1b18d89015a343a1b1c6cd0d8e0b2432786ff0ccd0d7e02e86c70d92365c6d78dc301120b24146824503a6088a15ec57f09ea15ec02e86c7057a0f5c20785b90856109c32982c9064f36cc2c88db4857b101c10fd0e51b6102b607a832505c9026604c80ad0d8e20a2056c099015a03646ea40ad815a02647178e1d093e01fc0b1805d0d92087c6f583271b6e0af4306835f1b420b2c1d98319065e423c85591a686bf02b404c86c71baa002412289ee864f017436386c9011232d416387111b420a341d983af051e0b040e981e106320ed46c2824104421cdc3f6875705c2375210fc0ad013238bc10f911d235236da10fc0991b4202b4717849f00fe06ac02e82c3017e1c243ed87790a9e319c35f8dd5048a087c1d1839f1f9a0c9c19183b90c163eda10fc07f03560b0c1b1835f1c0607720b5c089058602fc38387e90e761c0c3f6875718ce1afc36386c905ce30541dc828f0516074c82782210b8e170c8b04099815a05ac04c821f0a962c5406780db039e45f258ac099015a05ac10f854b12fe0af4045903d035a01fc02e86c7017e1c0c3f686fb039e36ec8d084270b5245f22a5c1ad00fe0d942a5808b0d8e117c1ed82bb04da3cdc81e805d0d9a1b2405f8b150e121c2c3ed87b90ef21f7461d839f18b2419c1548a1d16b618fc6f782d91b852d6e36486cd0d8e2d5c31b866116b537be31f82d9084236fa6cac0cd019531661dd8dca98771b1c3648f370d9a129c3318b5b0cb6109c6e14b15a07a0aec02e80bf0e121f6c3bc8c3b1bad16a614a91991fc5087e0b5854b015a05ac04c821f0b5225fc04586c708be0f6c1578f37207a06b403f8b15217a2d262e491408b5309b41c982d0843f05ac2a58099015a087c4bf82bd0d8e05ac79b808b207a06b403f805d017e1c0c38387ed0fd21bec39d8b15084e16a48338fbf08b6117c23080290196365407685c922ca353a58acddd1b2e370c0048e148b530af402e86c91b3637840ec85c907660c64113421f815a05ac04c81ad00fe0d9410f86c90d8e2d5c33e8f370d0a178c5a9863716b61b348428662843f087c06780db2361087e6d182bb207a017405f87090fb61de410f4099813205ac04586c70b522c54163845f233a468258ac5a9162a05aa59ec2b70582363258ac6c701161b248e1497f801637ba2d4c16b01161b1c22f83db219902660b5808b0d8e117c1ed8099223a46448cf409982d6022c36385a908be00d415786c91bee0a2c04c854b81b2036c87390671b95026614780ad0cfa1b1c0b58f370d0a178c045845f07b6116c2a5903d035a058c36786c90d0e40844bf84a720ce02645ab8b530c6e2d6c2598b490ace2cf429085170296051c0cd90d91299026603f805d017e1c0c3f686fb0d8e022c22d84610d7e059c1b1835f01322c5465d8c59197e172412281dc92ff1b3c36686c70d921244331809f12fe059c5ab8b530c6e2d6a4bfc6c712fd40868b58e169bef02b48cf8db9084e37dc06791ae8b5305ac84685a9223a467c8108fbf2321423604586c70d92033406780db235e0a3401380ca8b5302b41c9916d0d8e05ac045903d035a01fc02e86c9017e1c0c3f686fb0b52470c6fb4fe38076025a4bfc97f12f618dc4bb4df7815a40f403f81ad072645b402e80bf0e061fb437d867d0d8e05ac79b86850bc6022c364919f1b1217245a98167084e46bc01d9199012916a6045807f0d8e1b246dc8289051a0a3c01a81e108ba361c2308fe3007e025c66d416b8a9a02b481e81ad00fe16a40b58db11bee377c16590f7227e42326fbc54d02d636c42d482af015a40f40d6807f00ba0d946e380d918cb02fc38487db0ef230ee1dd839e82d716a415780c7015a153481e81ad00fe01741638cb51bbe36646e380d9017e1c243ed877902d6087e18d83a282d702b481e807f035a16a4157805d0a9a371c06c80bf0e0a1fbc36d80c7196a36641228e1f058e377c0648c650a961afc0b5836306be07742dc84e91f9237dc0208417082a13d41e884370032386c10f850905ca469a0eec0bf0e0e1fa439d904f044a07741938fb68b5302b42a68e1f187636c415e903d035a01fc02e85a9227e02fa2d4c0ad0a9a387c61d8db1057a06b402e86c90e0e1fa438b873b228a16a46ef51458e121f6c3bc8e1f057a06b41b2839f0776371a61dc0ad0a9a387c81e81ad00fe30ec89fc0d91b8d42366cc8dc71c2b091468e4e038b8e170c7db4c3b80ba1b1c3648089196a0a346cc8027006a074c0f082c11afa090482785b9082a13a22d4c3b3063230ec2d48d9898770174124905684e30c6c6cc40ad8d8e09c405688298116451236fc08b0d8e117c0148c3b0c9d02b613880ad00fe017470e86df055e0b3416782c91baa36846f58db701b2076412281ab10523854701844b1f99380e02e904f0b723f2421c8e029053126c2df904e8dbf1b7c1388e1d015a01fc03686c91baa1bfc12e8db7227e06ac84681a11bd6019c6b483b301da0cbc0658269105144fe158825d01b21b1c32985b900ba) (q (ReplayFast.packedGroup 6 0x1d2618d8226888b36444bf80998b92304a013c099088a02643648749004e0b2c0e783af21da0f3a013c749223a10b401386c71bba36ec79b8b3322ea44347e64749936210b404c857b0afe15943a48dff1a3a3f0c2c88fd7214e27da81cc72d037d3f5e33e86870a3a04f481c4d1d8c6a002403f86c71b36372c706875f048a3cdc0d48e19093e34746238db29bff1d2431a842d004e1b1c6ee8fd71e6e44323a4c099004e25fc3a48e0312e725fc16786c912e60eba3a4c099004e15fc2bd89b1085a160427a807f0d8e36446ee8dbb1bf63cdc853836321c606846ef8d191b563f3422580f503b2465c38987190fda1f6c39687490376059c13e49b1885a02642bd857f004e26c46ff897f0932073c6dd82b71f9937fe33e86c90d0e0b345998ddd07660cbc59ec53d0a3926c6253842d013215fc27a80270d9a1b246ff897f09323f5c3318b3d001240ec8538503121e0b1c83f865b210a06a40b48d0d048a26c2842c49900fe017405f87070fd21c5c0ee843d048a34746da507f80fe058c6c6907f1a2603d418f82e4a077129c36686631b2e370c122865b13e53f5e8b68fcd885a02642bf84f5004e01fc02e8ddd214e346407a81a91c3702fc84e81309bff129c6ff8e038d9a1b1c16790ea9bff10b404c857f004e3774281843d1bd137ee6f08fc31aa937de29e85a096b715ec5ad83d107ae08046f7c6c718cf022c22f4a399472032a5adc4a30afe13d42bd805d081e10ac2e48c66804f0264013844581ae036406d81db9aa63f0c6e54027804e0d940ed844516b5367e36686c7094e126481d8c5b859a43aa5adc08b0d8e026422f83db1e6e37cc13681630d9e1b343648dc30866435c706808d052a3f0c1548d5d033606144934445888a02640ed849504f7022c363845f07b609ec2bd4b498b2210ac2108dfe888b02640ed857b01161b1c22f83db08b6118479b8027057606ac03f805d017e1c0c3f686fb088a37cc0208dc30866435c14a8096888b109c13dc42b084237fc2c88dfa83b7009c1b281ab013201740ed857f0af613d42c08b1504f638248538d2301ea04c438987ed0e5a11145998e1f093238647e18d5f037e0efc6e34b33859a450a222cd2307261a2433e86c91b320cfc1928ad284f7026401381db162a15ec2c08365057606ac03f86c70d92127c249844508962ccc62d8b5b1692389c38987191f8612cc3f687db1ad62d543968749037e09ec16c8dd696b70b345ad4c5b8af60e4c344867d0d8e1b2462c90a7067e2e3459581cd079931661c986c70d9238346e18fc31aba0f3461dc3bf16552d6e36686c70c9e12cc3334b158af6126c10041db804e0aec0d5809900fe017405f87070fd21c5c2168b152352382485381db1a452c562168027057601fc0d5805d017e1c1c3f487170e061fb43ab8393013215fc27a8b4916b6077458a80ad1c12429c6914b5b8d8e0b348a1864f0ca6370c876825d22752d262bf84f500ba46341dc4b15813215ec2c0857f09ea009c15d807f0356017405f87070fd21c5c38287ef0e8a1c0c3f6879d06ca159436386c903ba076413e8449015a0ee439a864b0caa3f5c3af84b316691d7e85f8d248e6b01742dc875e8773385c8538d2c815b06ac03f80ac840310ac2138e1b0b223862013c1ab013201fc36386c9004e110c0458f3708b6117c230803507b60ee41938cb5238a0a2c14787352076365c6e18df30932091402090d72192080239ac6c71e6e128c81043b98afe13d404586c708be0f6c1e88f37072601741938cb5238a45b405f87070fd21e2481083b90e6a365a1dcc05d1692103a193c443064e40da013c1ab01320af458a80270946430c24c849f2346429c70c8089196a46947e186dd064a357c8a78dc6804f2c5416181ab013201fc02e80bf0e0e1fa438b8027223a0ee46d790a703b6343a1dcd11d064f15ec2158427064d009e58a82c300fe06ac02e80bf0e0e1fa438b809918b230ec0ee80271c12429c5ad8d22804f02640d582c300fe017405f87070fd21c5c0ee854f004d077602e8d97214e34340edd18f0afd009e04482c300ba02fc38387e90e761c5c38187ed0eae0e4c344867d0d7e1b1c3648027019215fc27a8735214e0cfc63182451b3e0a2c14782e105c60ee45c68637209e08940ed832518b607726cfc7070fd21cec02e803503a6088c6bdc5b90829318e02e9129026a344a39ac0890e061fb43ab86f10d8e1b246e1824504020a3c14581e122a635ea100c2c305c20b8c1df865b1aba3f0c706402781121b3c36686c70d920a24146828f004e074c0f082ad040215fc2bd80cb0dfe140c07285a084031c1c3f4873b0e061fb43ab87350586017435f8c631b8635ec122803f0402088c170822105da0e1c7014c3b858601fc0d5805d017e1c1c3f4873b0e061fb43788407187636642748dc7048a088c0028070987701fc61d857b0856109c633cd9f0b22366a61dc3d700ba02fc38387e90f1230ea62cc2c300fe06ac02e80bf0e0e1fa43c48db11b1231646d790a716b6343a62cc05d07ae30ee2e4840f09ea15fa58ac099057a0e4c344867d0d8e1b246dc8e1f011232d46d18b152186124c22590a71c4e0cfc6968fc3171a03d41928d6b159e059c8894b159b72022465a8da3072645b40d5807f162a385c8538d2d16b715fc07a832509ea0b9258ac42b084e) (ReplayFast.packedGroup 6 0x128c24f856f1f8634741e691311e6e45a46ef456f8d8e41ea229c97f1c5e3f0c1e691691ad50c9e00a903d087e1b1c7138e230946127c68e8f371c310af68348dd6843f00541b18dab043e40dc221849d057a36da10fc4a1043e0c9c6db416f9b96369c16486fe802b009c4e8801502de002412c89d4813336cc163809882df00544e8843f004e1b1c36482cf075e0ecc229856f0ca605bc034822d079e096c416906a82df1b1c00a82cf087e1b244e8816f0562114c2b7864f0caa0ebc1da8635072601fc02e89731b4209740d690488adf316c6cd445393a205bc1588015088b1b2416783b306320ebc1da805d0d8e091482b87370fda1d5c49541dd8caa193a0b7c015059e274421f8099147e182c4e8843f002a0b3c04c8a3f04ba1b1c32985b90dbe36c436483b3063218d41c9807f02c60174342867d1b1225cc2ef90e311d633d484740998d920ecc18c83af076a01743638db3011232d4388828d1b360a3c0e98245056641da00ac9d1087e009c03f805d0d8e384404c911d22ea02fc38287ef0e3e1d143c781dd088a15bc8d68de112fe377479b8ddf11da18348c98453002a005c230816f04f2060414782951986039c053456f888a077421f8e1100fe01744e88099223a45d405f87050fde1e3c38187ed0df6009c363856f1bc225fc7eb8ddf0116419c2d48cc28adf37fc222c9d1013244740138dab07920eec5be41dd887e384403f805d13a2026488e9175017e1c143f787450e3e20a40ee8b3322f107761668069004e01fc3648365115205d40098277052a316c06580e7166610b46644099887e38444e8802700fe0174363893122da02fc38187050e0e1fb43f787e90de21c7c3a2878f0e7602640ee84451bba36444bf8f37048a377c37491930b720f54227cfc91bb51116013843f22da384403f86c70d920d945a18175002609dc14a90d7088a1b846d14445887e384403f802706ca05d4001805d048a01c20eec099087e384403f805d126245b405f87090fb61edc38287ef0f1e274401386c703ba37846ee8d911b5601ac79b86ff048a377c06284451f92376c1ea844f086e118420b8de9097a13d428185810ade37aa222c089017e1c143f7878f0d8e1b242dc904f03a6005c145844f051e118460a8655097d077604c843f1c2201fc02e893122da02fc38587b90fba1c243ed87b70e0e1fa438b8027088a368c6cb8d8903ba366c0358da10dfe15d42b880c509ea16048664445813210fc708807f00ba24c48b680bf13a2009c1228b5b18c611145a080c90b72381c12287030fda1d5c344867d0d8e306431b903a9c0f385c7e48e07086e105c85e8e2c98c7026449889d1004e0b446d7806b11ea032c07683cd22d235425adc6cd0d8e36cc3318e27168242e460e4b41811202fc38187ed0eae1b1c36488eb209e0c640e9915505160a3c17044458112274436386c91681026621f8e1100fe0174498916d017e1c1c3f4873b13a2026422283651b2225fc12285c90dd111160138fcc813319f44988685080e178c0138099088927de145828f18290266013843f126219f434284070bc6384403f805d22da02fc38487db0f6e1c1c3f487890132368c5ad89f68133009c21f8931208219f434284070bc6384403f805d22da02fc38387e90e761c0c3f6875713a21b1c3648245211a022437f80c50132195460a82e7051e4554145831903a6088204cc67d0d0a101c2f180270132009c21f9041080e01fc02e80bf0e0a1fbc3c790211f7e387c1eb8c62a11b02646dc4b41851a2d0414450418cfa1a1420385e31b3602647134931887e384403f842d1262451c6ff8ddd1b22076439a8fc9237124c64988c0f86c636aa498cc0f087e384421689d1004e01fc02e86890cfa0ad405f87030fda1d5c1b190371b120914498865520770b9c19b9154926301fc02e80bf0e0a1fbc3c780270d8e193c32580c50e6a12fc00b89309c2306ac0d08dfb1c21318e2278461097d303e4e8843f0d8e1b246cd8db31bc20afc04482c9051a0a240d58b4183a60a3c85549d1887e009c3638dcb18c640ec6eb81cf001236344e8903f147e369c306824913a528fe16386fe93a3073c6c680091bae1a1433e86cd0d8e1b2420385c90bc6303c5a089d104824104136860d04de371c51f9067055141066d382c7208140ee6318393087e372c03f805d0d8e1b2431a82cf0dfe0ecc3298da7063216e421691b71b1a25cc12682b91baa06b44754c63887e372c013807f00ba36ec0d590851bae0b0c05f87050e0e1c2438587ef0fd21f6c3dc871f0e8a1e3c38b87b70fba42346e1903f18c644748c38da698c701ac6dd8dd7058606ac0138d8d18c6375481d85751b4e13d42b886ff0b020314866c4c10caa18fc2dc8416a11b4214013909d223a4232842c0270d92421281fc6c7207d43261479108a17b13d428480ad1a5942ae03f805d017e1c1c3f4873b004e0914826822106324552631c57f0a2213d4631508586c6421284ec4070cfa1a142f18d8d0132375a62dc6cd0d8e316a846c6c9210b447c5a3507f9baa13f4689503ba35a36ea7ebc3d723253f363648b469c2306ac0d68dea9bff009c8d648eb91d602fa6f9c2b920ad23b6363808922ba23b268ec57b218638347df85911be610dc7084b499f7e2d224fbcda10aea103460949b18fde1e3a22dc08b08b5))))) (q (q (q (ReplayFast.packedGroup 6 0x15fa126c60b0d92021c0bf80ef10ca101c861801504e601741268083017e1c1c3f4871704f60a4c30691b502610a4e02e919b1b6d09ee2278d2c849b01746d88d231c3a020427e8e1a839f371c6d3860d1bad01be203809922da0934432883f013245b4126867d10ca101c3438737013245b4126808710ca20b4364817f01de101c861805d052602fc38387e90e2e1b6404c916d049a219414986c9010e05fc07786890cfa0cfc4168407218601bc0e790fb051e09ea149c6870cfa101c29086850bc6020c70f8d231c3a13a427e88de84f70914203867d0d0a178c02e86df209a17245a8839511d5073e6e391291a2641fc04182e480df0934432882d080e430c02e882900de073c6e3808103b213a4865424d880e19f434285e3218600543668d491a72350469985c9049a06940138d2f1f86198c6a1865b189909362e48083002a34e412280d900ba0c6c4754099802a1b24216809900d2316c1668b331a7e021c821817f019603e43074099885a00541498865013206bc0d981a5004e20fc682857f0a063f0c694843d0ebd02662168293010e2194821882d0d9205fc01280f90d460b24077835f00ba09ec2bf84f5049a36246868d99010204c438987190fda1f6c3788709013202fa126c42d0526021c432882d0d9205fc012803306be09341b38245082a22a21b3c4151b85093613d857f09ea10b4149808710ca410c41686c902fe009407c86a3059203bc1af805d0b72093412285490dd202040ec873f0e6a1ee437c871b0132348c191c325026d0266344867d067e00541398493089602642b78fc3079909368948d13049a212213dc42d0526021c821882d0d9205fc01280f90d460b241af805d04f636346c48ce71b4202041b380bf0e060974503427b885a0a4c0438865208620b4364817f004a03e435182c901de00cc1af827b048a152445484150646170c69148a98b863482191c1d9010201742dc87350dd2127439f8d2b0f720c94849427b9b8e370c8948d1304f6020c172832309ea1062351c6cd0d8e193c06586670c1f1b3c45445498b86343a191cda704f6076439a429386be005469c8d411a7e34cc06c8245052615fc2888d03035e170a149c01506c634d40ec82730c1e020c69c824501b2317402e86bf0d8e1b240138d4713d6413c05f87350e0e192c3f486550e76305482b829304de1a8c1918b470a923eda454c0ed01ce067a2e3cd990b8e348a41fc0150cfa1a1c0d781a5004e34142bf857b0b261472416c0d701b22974873482987ae126c041835f0d92021c0bf80ef10ca017405f87030e0a1c1c3f687ef0fd21bc436d87170e761e3c41486d99a1a1b6409848298d92021c0bf80f901de219402e81d9003200f46768cdf048a0c9482b478f8d92021c0bf80f91b4e33a43eb8d888e6f15fc59e857a8e17451c8ba8da6813302646cd8cf90fae372a37fc05d1a5a36e46d18e17035e0c940ec85a90e321f6c39e8d7b044d1b86364808702fe03bc432801504e60174041849f0c1a36246878325025e1c643ed8709017e035c0678d51210232f20e7c015004e1b24043817f01de219402e8db91c5e16a4040903d0e321f6c38481cf017d1b7e364808702fe03bc4328015004e34b48da8da3064a0b940e7c0d7019e073a305c015232905be04082e480df19f434284070bc605bc03745a980ba34b410f8da28ae306bc6968d23089f1834687421f864a04ba0e7cd6b2102336a0b7cdb90b923622037cd891a1e0c9458c4027835e06cc69588651a8d00563638027002a033406c80db02de439c6e5808520ce44fc0e7800b001228fc6d3860d00de274a0e7c2cf147105be0e78027002a036406780db02de372c363821f198625fc833915e843f009c8d681cf804e005406c816f21ce369c0428cb5213a23c46e181cf1f9236fc20b8c0d086e0fcc6e88539179d073e00a80d902de439c0428da7196a40920b7c01501b2421204cc0db01b2372a00ac027002a087c04c800b039e002415e86dd048a275204cc21f002a10fc01386c70d9218d416783af0766194c32783b50632195404c816f0dbe113c034822d079e03b47e180cb04f6096c416444f872602f44b9827b088e0d9c6d0444780ba3f9213dcdc7093a37520b7ce03043d02661678635072605bc1b180990dbe36c424e89731b6d087e01386c9043e46ac13d4327877e2c9a13dc01504f640f421f86c7221a25fc6f58f370946347213dc21f002a15c413d806916660b3436f83271bba126c6ef43278d8e193c36f80270d920d9441f8b431152111c06584b7166109ee193821f002a02ec05e805d04f616a48b78d911bd63774122857f0a2213d468c80f5232e1c4c38c87ed0fb61bc439e80710dd201042dc844e8b53009c2bad0f3079215ba13dc571064e087c00a849b094209ec6f58ddf169215ea13dc0150942126c21f802706ca15d413d8b148aeb09b436686c91c3a419c1548cd9052a285a2b8c21f002a10fc01386890cfa1b1c3648de118b60d946cd85711c1a3cdc70c849d0ebe42fc192833f159115c600a843f0936128470c827b1c450c9e00a843f1b960c9c16691b70dbe126c6e343279b7610fc6e58015004e1a2433e83271b8640fc24e8dd51f86429c1e6833f0adf45545be4327802a10fc24d84a11b8e09ec6ea421f802a10fc01386c7043e40f415e832708a6) (ReplayFast.packedGroup 6 0xa4c6e58d631c4603748954293892602fc07080df1aa509ce071906e84231b3c2ce8da71aa236dc6d983bf0a9a161c5bb4201879a1b3c344867d0d9a12340cd82110af615fc2d08505067e0802108c6cd05521b3c364859d04220d94139854d128e2cc459f8b27142e02440db8cb684231b3c2ce8da7197a35446db8db308ca0efc2c38b5e81430d7c0d5807f0012320464e8c8519120184070849306ca076405f87050e121fbc3ed871f0e8a1de413b828f052a0a446358c7d010a014c108819501ca31bc05080f3030205b2108c365035600243678c7904220efc2bd857f22a21684192850518e5086e306912684031b3c36686c9091a066c149836504020d9c1928d9b1a9e086c65d43678d923414692821b19650a4e6d98d511b1232f46878465030a0c9449b42738d9233646b48e2304370614232894484231b3c2ce80090d923f2c6528c9d18f2161c59f42018d8e1b245678ac908922b1a0eec4fd174905662328ba8821f08ec03c40af863602ba05bc54d234e0c946d040af863a343204cd0ef221d01be18d8da2802b0d942a68fcc801709dc00981d902ea36642a68da080130264004806f0016021c165806920861b2414983ae801701bc00486c905960ecc197911d040242d4847824d0c15002636386c9016e022c0ac80b7011601bc00a86c70d92002469a82c72385002600a8d391a66091436380b71e6e34fc221806f04e61a1433e80af001600242f185c11272262c8289067220d02be10080af0172111403740b780de1b1c36480b7010e05fc01890890d9202dc043817f003a00c4432806f002a09cc0ee800b0012073c10d908120a243a45668211060e043c30682951999043e364808702fe03bc821818121b608040578ce90f1e00f4087421b840200541398cb90c1a434a0eec06f10ca0b3c48740b7840202bc05c806f002a017436386c91a6634e412281dd01121c44163828d051e0ebc1d981d3016d077600a8201015e02e403786c70d92182c69a82cf075e0ecc1da831903ba111a100c09900de080436482cb075e447410d8367205a410a1b3c0151a6a0ac469c421b80de080436482cb075e01a410d808720860a4e1e781c70195086e03782010d920b2c1d9832f0632447400a8d410c16422c6818d392162126c5998d3e8403080441680d9002a34e2100c06f0d1219f43648201055e0ecc10d88650675086e00a914b1a65080603786c70d920804043817f0062422410d806f002a09cc02e806d0d920a4c0058009039e128c24f86dd0c7618e481b8245136a09bc52942938d920804043817f004a410c03790db059e032c3078e0284370804037821b058e0a4c04080831b610a4e00a827300de080410d82c7059e073c00590f700ba02fc38187ed0de21e3c3068e151b31086e432890f00dd08060378393002a34e46a08d330402127424f84931a8e25cc6a14201848a00546a0808300de017436480bf188e1c1c3058d350fd20b3c39d85c5076501be00a86c70d9201bc69d808702fe00cc880801500de0db469d86c9010e05fc0778025006220b487c8273010608046c8911d1b561c2c306897f059a087c10d81b1034637ac6aa824d9f86316a10dc05d043602fa10fc49b1666377210dc05d0e061c1c3f687e90de21c5c43080708403020c00a806f06da34ec364808702fe03e46779043030220b487c8dbb0fae1bcc3f786fd040206c40d18deb1aaa37ec8408cc308ca0252100c06f1b7600541b68d3b0d92021c0bf80f919de20b43eb86f10fda1c4c38182b3010603bc02e80bf0262127427a857f1bd501be04c806e82b305fc019845e81331b1c79b80151bde00cc1ed90291a7a108469f406f802a09cc04c8201223a182c43285710132080488e860b0d92021c0bf80f901de00cc4168865227a01bc02e806d043638246918db10102087c05f8d9f207a38640ac8e1c843f01a402e87070fd21c5c10f421b8132080488e860b0d92021c0bf80f901de00cc4168865002a09cc0e7913d00de01740368083043602fc861849d093e124c7178e2702b315fc7e1850302b1086e00a8273223a09ec034805d0e0e1fa438b821b0c1a36bc10fc13109ea104a10dc7030fda1bc402e8d01007a0974038420180de026400a916d04022194821821f035e0694013821b1a09087e04c806f22da08044168865043e171c81f421f813245b4037820110ca1a2433e833f002a09cc126821f057a127424f844b0926114c713421fa1f60a3c04186c9010e05fc0779043030220b4432805d017e1c0c38387ed0fd21bec37887170b52087c1498ce7012632ec03882a31ad90a4e041805d017e1c1c3f4873b0e061fb43ab86fb051e0054139824505c6413431b9155209e0894224800503aa0c9404b8d09054632ca10fc05d1a26087c6c6424d8d92021c0bf80ef0066009443286e10dfd080600a8d490c1634e46a08d3f1a66020c24f8201035e009c8538d028403091406c8089002a09cc02e86c70d9202fc38187070fda1fa4378873b0402340c19288eb044218dc0e989f68403091406c8015040203dc3eb8ce0840301ac044801500ba454c0388d31007201040f0803707b234f2037c099002a09cc037911d0c16219441685710c1644f420390c3049a0a4c100857a85271b24043817f01de219489e801504e60174041827b017e1c1c3f487172376)) (q (ReplayFast.packedGroup 6 0x15343068e2e815b0f34005835f035601fc00480ad193236646e38e1f1abe01841df80dd016e3874087808d0af6080439887db0e121d7405f9045230608ec89c410f9abe1b3c666819b02e102de6af81ab00fe1b2481e80bf16fa2cbc38181670fda1cb40dc40ad879a002c05b80ad021e0a8c1dd8d4f0d1219f419190a7067e34141928ae4864735ac6a786850cfa178c2228d5c85470d7c0d5807f077e03741518da30dba15ec10087310fb61c2405f805f109e429c68642a381ba0efc0d5807f00c20a8c24f8549017d0af6100857a8547018406e83bf035601fc2bd857f09ea080439787310fd21f6c38b8709017e126c1dc80f5064508062c081be821f0f3400582a3064e0af410080e300920e7c2ba81ab00fe0374030835f093e02fc38187ed0eae1cb420983bf00ca153c0878079047606fc89c858102d71954260410f893e018403281ab00fe388c32d810f02d511162e48b90873f104c7174327801231e47e5916885470f34367819b05460af62098d6885470efc209817119b102b61af81ab00121b3c6448d8d1aa60af46eb806500c2104c6ea80ad0092038c2bd857f09ea14f42d082a3064e429c689912900f203d411d885f026d0c9e33e86871b8614742e490b7210e0b42151c0890d8e1b240e981d505160a8c6b942d180c21d22056c061035601fc65f80d1017e1c1c3f487890afe13d40568d13214e42ca05bc3cd00160b441b180d500ca02dc0428444816f002c1e683630d9e1b3436482a903360c9c1cf80b7079a0d7c2bd857f0b02113a193cd51230232f20b8c18512ad035600486c70d9232a46428c790c1a0d9461d40b7879a02dc193815901aa0d7c0b880151b410d8e36386c9039e447c5ab400b86c6002a222c0e301950e7e6a7905f19750d9e36682a9001232142d48c88864f0c9c10040b7879a3624193821080171a2433e86c90016371c6d88365066e0f2413880a187762b12005c0a1073e3f0c1b38571088a17042ba857106ca03b47e1835f0356153400587ef0eea0eec7e181ab22a2052405b400b80fe1c7c3a28447001517067e180091f9615d2222c36506be06ac03f86cd0d8e1b241548445052a034c50b883d143215342258da1017e076489245719f86114a1b3cfc306cd0e7e1af81ab00fe1b1c36483cd073e36246c68d4f06ca0efc06e88a316562c9c225854d017e36842a4c7030af61fb42c09038873f0f34050835f035601fc03083270af615fc2c0859109ea113c073839f06ca07642a48571009215d42e08d6707761b1c3648b2b08922c9424084351ab1170603280610d8e1b241df80dd165611242258b250966192c03c85b90476413a2b8c59100121b1c3648c79194243541df8b2b164e11242258b25015a12046398c91214e107464a454981420184193835f079a15fc2bd8581089e0e7c1b285911aa637442ba83bd0d8e1b245958449164a120421a8dbe873f15ec2c88581079a0d7c36386c91b4e35446da83bf01ba15d42a48b2b0892112c592839f090236bc20e8dac8a9306ac03f86890cfa059c0de87310fb61c2405f844b0a961c3c853833e889f13d403081ab00fe1b3c36686c70d920aa40cd854906ca07642b8844f0b8232dc14a80d3143209dc22581728b8316a41b2844f0d9e066c36386c9077e03748bb8b2b12860a5422590d9015a051465945a980121b2463c905f18d515c61b286c91aa632fc0c283bd128515260d5807f0d8e369c65e8d51030a034c1df81bd12a6253c398844b1401117e38480be864f01841e6835f035601fc36386c902b20c9c1b284530aea15346b483bf01ba2cac22580bf0e121f6c3bc854888a7104c6ea4327811a129c8d7857482b31b3c36686c90552066c0ac8365064e113c2a68d6920be3362227c6c9164e285c1df8295196d0c9e3648d53197e37540c2854d128d05666d38cbd1aa236dc0c283bf0a9a253a06ac0090d9232146448c791f960d9419340a186be06ac03f86750d1219f436480a101aa366c6c48d8d092603841b28159040215ec2c9844f08be0a3c19b83c90d760eec451904d158a0d2c596444f9b1a36246cd86cf0d9a1b24154848d1976119414a8a148403104c6d0415981aa36241b28d8d0d9e1b241e68d4f077e2c9c2a682731b410356050820102b215ec2c980d5089e114c22f454986364542274c49312c5117e07481c51821114e0ec836500c20d7c0d5807f0cea1a2433e86c9051e09dc3a38745066e1aec3f487ef06361cec3ba915120ae0d4c568444f86be369c6d98db501c2113a06ac57f09ea15ec2c9856506be1b3c36686c70d920aa4246845306ca03546e58cd1052a286450b84491429035624980d5197e335407080ad1966108c84d40d589260d9436480d508ca02b450a82952061114e1af8da7197a36cc6da80d3089f124c1cf84231b5d0566030835f035605641b3836503b2104c711849301d201fc6ea80e1017e1c143f7871f0e8a09dc223c28f182206540c08cfd02db03cc0b64367882636da0acc6cf0d9a1b24154848d02b20d9422283671b96388c14a854d142d111666c84138a9a15d21b3c6c908ca285459882952365056665e8db71b6615340ac420181420d7c36783cd040205c4139c57b1bee15fa0b8c0e300c206ac03f821106ca07641b387050fde1c7c3a28277051e3044139818102e205b407a91a686cf) (ReplayFast.packedGroup 6 0x5c413086b907920a9c06880b71f86199c126810f02920ce40b28172821f1b1c36481cf1bae076c32b8b5481a31b246e3810f1af902de344867506220d9406880b70d923614087c3bb0522284a068cdd5016f153405b40a182da0d9400a800b223a1a2433e86c902e20f240a4833901a2043c0b981650142348a0b9c6c91a5a0eec18e8ac481a30b34344867d0d920ce42b790ed234e03446e380a1a26e0282068c6c90a9a03446ea825b133d05c60b68365002a002c88e80090d9232240b883c902e60eec593417380123f5462d41718012322464c86cd19520c9c7e18663088d05b6005911d0e1606ac00a908b001219d4344867d0d9a32146d38db102da08ec13086b907920a9c6b78311077605c40ca8ce906162a2c0aa909682e332f456680d30ede2884420844b209905b600a8009001644746428da70cea1a2433e83c907760524687833902aa053c89986bb06262b8c4d0835114c1034618e91a6816f1b245938b45069e29d200ac00b223a422c03480090d9a1b1c00a8c8d1bbe36ec6d580b712fe183406880eb01aa01e4025804d009243141538acd21b224b206ac97f223a36ac6dd8009191a1b3436382610cc235d4153865905222952068c0151bbe002c88e8dab211602dc4bf860d1aaa36ec1e686cd0d8e198c6f0865b07862e4a05bcdbb1aaa03740d08009191a447438586c7059a2ccc10f8ddd00c6316c3278655083e376c0278fc7047609848b94015879a002c88e86c9002a371c6af8db1077e461200ac3cd0016447403486890cfa1b3436480d501a2005407580b706ca09dc0b6807904c2198415384bf02e230448368339021e05946b582711b0d05c688e86cf0d9a05c42478165045a3f220b6c6cf001644741e680d501a2005405b836504ee084407586cd02e609841538c11033205b433e868720da054c28e857e84e30a448bb417381aa0d9413b81728437051428e421186ca44740b98261231205c20b9c0eb213d05c636682a90d92375c6b58acd22ed05660ef8214816f03ac0d583cd223a1c2c84580690d9a369c6dc8d51093e03741df80b7009201e411d82610cc219644609172816f3544367819b02e232f200ac00b079a447406880150d9e09ca00ac211002a0d946ea8d69077e02da068c00b079a03540d5911d0e16422c03486cd0d8e0b34599821b094e03ac32786530caa0564138836504ee3f1411d822d04c215bc1538297054605cc14980d11aa6034c65b40d181ba034465f42a38936112c62c42978d92018c45190a11b8505ce07586cf0cfa1a1c0428c11014a066483684b302a605ca149c0bf0e061fb437d82931aa635cc65f8185008a0a5c0494293959a305213bc6cf0d9a1b1c364804b0092431402790d9091e251c4a48449128909c66d38d510a9636bc06e8063017e1c0c3f68757227208ec129905d1add056616680eb079a44740348159010a032a10dcc5b0015035688e80090d8e1b246428c8918f20d9c1b280d5077e2ccc5958b2718b632542248b250902107c64841738a3a15da0b6c16d1ad236dc1b283bd016d05b62a691ad1aa20ef45be40ad82e609f2005c00b1a6634ec69c86890cfa0f24222406f889645a2005c00b1bbe01bc6c88dbb056601840048c8d00fe086c121816d035202b20b6c57b0b0206d46fd80e10926002464680e909d21c0c3f6879d0cba305425881c5051e11940b6421b9bd61a2433e83370a9a36440048c8d0cea05546f486bb0d6e2bf418f80ad82923462037c00b1b2236ec15980611bbe01fc6aa81a101ba01bc88680bf0e061fb439680ad07860af2056cddf1bd615344bf8dbb0d9a198432c8c1c80df36ec6aa80dd03420f346c882b300c201fc1e1824304e237ac13b806f017e126c6ee80ad03b2303a056c009191a378407582b300c202b432a821a80df037415986c70e061fb43ab82e70caa01bc32782c91b5509de6dd8d5501ba0a4c38187ed0eae1974173427180fe1b1c364849d0a9a413445b8b2716f20a3c1378fb51b55086e06e81a1001232342bd857f214e160427a8d1901ea04c438987ed0e5a1d5c0dd82e303020614147816d9822330a056c1a100c21b1c32585b90afe429c11184f51a321cfc07a87b90e3604c2037c7070fd21cec38187ed0e5a03740d082bd05660184363865505ba192c2dc86e8801701fc00481ab06be002c05684131f8601bc64c8d991b8e387c70c80610932038405f87070fd21c5c0a48d2304e24462037c00b0d9a02b42098fc30cc61a2433e83c900de05b410d833707762e6c32d839f1b35086e13683c90d9a3f0c36786890cfa1afc6c68c61066e15d418d8ae5171a0edc22486cb0ff21f8c3a88aeb091a023414e86c915a60a8c508416d801602b42098fc3079201bc344867d06c60cdc0b283b91b11059636386c906ca086a037c35f035601fc36386c91bae368c71380610926038405f87050e0e1fbc3f4871f0e8a1cec0b6808900de0eec1218165219208820b6c009195203a40d5807f1b72448c0ec8277051e0a5466d8c11032a06040b68d00888f002436386c9190a32741b2860d10b1104e344867d0792104c6e3833704e20c8a209c3c90d1219f422984131b42111619b83b987760e7e18d8ae4864f00246428fcb23590c8e1dd8ae4854715bc0b38941013e2baa087c6c70d92073c88f9126816f1b1c3648b271656))) (q (q (ReplayFast.packedGroup 6 0xa1e044828685130224144439f81123eca145c08905150dde364837686fb1a7427643798d8e188a1bac06b0829050603381408147021405140a7810a029a1b6c69d09e50d9e34e84ee86c71a74275435f8d3a13c219fc6c70c410c9e363862486471b1c30e43138d3e0c4a18bc69f062d0c4634d86b885c71b241be42dd8d920de215ec6c906e90a8e0438fa882f3021c0bc417d810e05f214bc06b082d0a4e3538ffe84f71a7c7ef427787c23f6a139c0691f4900260048ca084e30024644424d8012321210fc00918d508460048c8c83b70b3c06541cf927a01c20bfc5b1006d05ee3f1875082e718c41534171856a03741df82e082db0c6c013412fa15a1d12087c035043103460128033082902fe05f81370e36024c1d140bf8ada44bc1d140b780d61062057c24522ad0286852877681271ee43bd4027857e01840d59151004e415a037c1a900870c7c42440278e761fa43bb40158efa1e4a005c0151b8e0f24344867d0016219419c8d23226e0c8c6ef40158016058c344867d10ca0ce43fa808700121b24037817f004a005464680e9004e44746d5860d013225fa013c00b00de420400a8cc32086063c677804302c60db402f8dbb0d92021c0bf80310302020c344867d10ca0ce436686c71b220c7c12180271b560a34164897f0cc2196459040278566034c82b82950e010056037800b21021a2433e886506720f243668093002a44741548027015e02841308acd063a2842050c00b10ca0f24037908102c61a2433e83390fea005401380930d92021c0bf801d04220c7405040af8016219403781630d1219f419c87f5002a447404980e90d92021c0bf8025039e026616680ca804f1b3488e82a91a2632cc68783bb02d9005600581630d1219f443283390fea0f242b7844b00de024c364808702fe03bc821908101061b3c33a86cd0d0e0054057835f014212347e18155004e1aec28d81c5016e04bc38c87db0e1202fc06880d301323352068cdd51ba213e47d08af6816f19f433a86bb1a2634a404cc3bb1f423e7a037c0830016058c344867d10ca0ce43fa83c900de05c411d809906da35546dd805f034602dc6c8911d04c21c2c6d58d750c1a0a444bf821f214502de1e1816306da068c02f80830fea1b2418f82b315b22b1422590a3051e09bc87d8daa813305c411d800b00de020c0b186890cfa219419c87f5079215bc2258099223a0984385810f205206bc38581630d1219f443283390fea0f2407780f9016e03446a68ce507760c7483c40d1835e017c18e80d0816f06bc6a98d7319da0c7405b410f810621946828d1303b60efc0b9409980161a2433e886506720f240b8806f013205ea068c6c901ba0efc82680bf158a1c1c13787e919d21c5c087409990ca058c3fa809901a2021c36786750d121b24821817f006203e40cf8313013e08620b8c00b02e201ba108c6cf0d9a3f1c24641718016034403280870d9e1b24821817f01f240ac0cf406f8d1219f443283390792021c0048c8d191231cc03782b507760c740b889a1196a090c640417b879a2194344867d067e020c11d816302f615bc225844d10ca00541af81db010e1b240bf80ef01f208446a78d4d19ca0c940ea804704420064373873e84231b24043817f01f2410c0c081af06be219400a821101ba0efc8384211802a36346768d732252075442f810e83b721946828d131a12069406e83bf209a0a3c14890fb1a1d01be041823b02c605ec4328009191a32246398093056a017c0d783cd21aa31e40b883bf21f60a3c037904c8127020c821818f030242044328009191231cc57d8c6b18de0ad402f81af0086076c04986fd0fde1c1427480bf193a12747e18ca483b70024147829521f632120b9d11d0d8e018c45e8d21166609ea0b8c8650012322486a8c7318f206bc1df817118de03c4004886518e6017c0419043030206e439787310fd21f6c38b8709026202fc27a849d0afe32920b8c009190a3224366905318d60aa40b6c2951459059606e808309d216248328702821f03c409740d58066007420040a1814215ba04cc0990add01e6032807881a3012c04386cf0d92283205bc3bd20f102662248099063a2baa050c44915d502666868d05077a0c6c56a401580be0184686400b80121b34005911d002a34ec6a08c751a6a02641668b331a7e126c1eb8d39014202dc13083c91a620a9c1dd8291145902de69c800918ea34ec03486890cfa0f240a483bb1a060ce418e82311342077c1278d30814334e45998d3f00c634ec88e8d350576002463a908b1a5e069406e83bf014208ec13090ff2099028688e908b1a7634bc0d28b331a7e018c69a82bb1a72037405f87070fd21e2438187ed0e5a0efc1e682cd001231d403486890cfa02840ef823104660ce42dc81bf029a103c2948d44814334e488e8d350d9a34c4153829104a6261200ac00b223a002433a86890cfa1b3400a80a1191a377c6d58dbb016e098435c83c91aea0a9c188829101a215346f5824d12fe183406a40d193f6290c1a78a20816f028400580151b7644746d58ddf00123234344867d0d9a1b1c0a48339016e25fc30680d11aea0a9c148824f131903460048c8d01d201a482e40b79b7644746d580690d9a0b3411881df1aea0a9c148824f1321028600a81b50016447433a86890cfa1b340b683650142) (ReplayFast.packedGroup 6 0x22dc56288be9137022c0448087111e224c4468891113614bc562c4491ed23e241b28f169173223c2978892916b22d429788b894eb0214043855b038a066a436c86d11160d3c434486d86920d1443648c391720e544494835805629740a09005110e02140438a750386050c0ce86d50d52227446d88c30d2e0e541bf82f10d8a022c0448341068e220c41a831706260824346885d06f207bc4894a75805629740a08085010e065c08c86a9113a220c1a083cf118529760428087028e052c0cb4887818e0ecc443483f907e1fda52ac8bd09c1221e1e4888694a73b4c0c48e9e914b060c0c28e86910f00ac0a08887200222ba443c8a50692221a377c055014907be13786ee83db07b40f7869094830204158877e8b27164c2be4a3f893e0f5c2e4840e947303d44cb4a219e4606147884a19823a0c5a2b9c5830ae5285e50b85830b123cc250bcf970b0e3cba50ac37302f928362d385b6940f274c065808706f5280623284631d1127ee193862908b127de07680e51d1d27ae2ea823893a7022416380ca93a33cdc7f5899f8c520eda4ccc103204d265e02f8e1a9323016c01b498d8b5a1abc348412f85620b8409791049317007c03c497f8cb60b9a4b9c0fd0281258e281829692af0dcc16383aa92a70dcc20b494f874a0bec15e49498ac2027c0cf49478bf22ac24a2c6030bea265a4a0c9990bfa2aba49ec5450d7924e618e8ef0926f131429284e29263046418947fd8abe1ff2496c68312570484189490f8d060c4a478c55706c523b607c817c91d70b1c1d848df8c4e1b5a202c3e106e90fee1fd80210809230607380a488ef01541fec47707b60ff245ec5c709d91aa63548ffe915315d423648a385ea0dea432c2f50625213e179884e90c31ac419c485f899e0d9a2d4c4eb0b52184242cc4cf06f91d3e2b7874e909f1ac409e83388f7b1a7c36b458b8f7a162a41fc7a109c520f630e84ee905b08243c248298ade403a3ffc12506291ff608d837c8ff704340c647f98f361fd630f829e8fe30dbc3a187268fdf0bd415e47ed85de0dba256c08300fa12b23f4c08301021fa2256c4ad08d91fae25c80ca8fd3169c30847e7898e15523f2c2c706e60eca3c5c0610f1642a482c90bb0fc7003c11147df8106127c32b47dd8ac23fdc065808503351f6e02a80a28faf0d941d147d588b6319c1ed8fd28f9f0ad41df839a8f9b1a7c10b47c78b560c8a3e2c55b033d1f0676385c91d851efe02480a28f7318c424747b7818a1c3c2d5864e8f670c7483047a582060bd40be479d877e06940e7470781f2063c0be46e98426085417b83128ba30a440eb87068b670ae40ec8365064a1ba20bfc5b302fd172e2e585d10d211e661f283e30d211b9604082bb0dc902b604082bb06ca02b23cbc32501e2114c42590608f270924229478f87ba0ff23c4c4cf06c51e1e3f8827c8dd31ba413e478585e63cd204ad11b01291df631483788ef70c7c22943a181260e823bcc23b00f11dd618d84528ee3157436b476f8ca2193c2d583788edb03dc0a0476b807a01c23b4c06703b51d8e2dc83748ebf013403c475587ba1002377c6ef06d11d461ec8fda8e930acc2de86590c791d1e42582248e8b189c1bc473f8a220a5a39dc31f089d1cde2ae837c8e6b14447ed473187b2140c7ed472b87b20ff2394c03507fd1c7e0f182148e331a6c36b4717856616f432c8fe704451c4e27e81368e1f0b3c328470b89ea16e405b470983c60862374c6e90e8d189631284ee8e0f0ac486882788e0b3f742db470381c601e2380c3d907fd0f7e1ec840087bb0f7c1ee86908dff00ec0e746e385661b8a37ed0590df201c237dc0ed09791bce2e284ec8dd32c4c229433d8ee60e8219ac3350d060cf2373c6b706b102fe0d980be8dc70374839410f8042043a370c061209d1b7e03088ea8a3f047428f46dd8102445a36dc2b522711b663648fee8d9f068c8cb46cd8346453a365c07d1fc51afe15c8a4080e3017403846118d8218422a8c6c30aa116de34a85b684430184110409780fa025a13cc08104f105d603f817488a3020c228440f80c6103a113c061044d088e0308222844b0184112413780be04da098c05f026104ce02f8132826b017c09a409580fa0252186c6990619139e34b84e689cb1a5c27244e38d2e138a13ec08104f91156041845486d31b141b445558d8615522a9c6c30aa50dbe362836e86d71b141b544e18d2e138235dc3891f391ae63f587e68d471fac3e246718fd21da232bc7ed22fd18e63f687d48c4b1e1c3c246238f0e1dc2310c7870ec5187e3c387548c3b1e1c395460f8f821efa305c7c10f65171e3e087a48b8b1f043cc45c18f821ca22d4c7e30f9d15d63f187968ae31f8c3e344e98ffe13a22b7c7ff0f9915b63be87de8a9f1ee43ee454b8f721db22a4c7db0f6d13ce3ed876a89e31f6c39844b18fde12c2277c7fd0d9513b63fd86ca89d71fe436544e98fca19c200cc6e3003112c636d8018839f035c02e81ce88bb0d940d582bb0735114e0308df2889f03d402f9082889b157c80344478d864452222c6a9203510660448ff2882f02247fa441581da3f3a054c0850151029604280a4862b1a7c18a441380d23eaa118c06904610ee6045845c876f1b1c30f423980d208e211ac069046908ce0348232846f01a411b428d81120a32142c0890509)) (q (ReplayFast.packedGroup 6 0xe1c1c68842917707f445d48058d32020c03e80a7199613ac1c7838d1009303e0fe829e91f32114041807d010223e4315885111ee240e1c6875383fa0a7c3a988d18b8a0fc423748cf919e2114041807d0fa21714255c4ab08d9233e3f48902915322a4275429d9f620a72422c90300fa02042fb8c0f108a18b4314891110b61f4e3f481fd071a1fd43e94845981e01f404088d1108a189c0fe838d119e1d3e14f874f0fd1303e317863111a12f3e17d8336974b077c11a49fb93f60eda37ec6fd04492e6e347833a8f3b00f43ce4b9385ea0dda5c6c76d02c12de6148817085ab076416a4b77871e0e4450148839106240440f88d3021a0fd46784b5f8aae0df25adc5f716a12d562fb85ed0c0230da459cfe9085a22ca5a8c6050c0227825a4c105204d2d1603280e303b52d0e42581348f7f038c3df4b4183c2085259fc69107ba2cf62d7803696670dec1d9441983ce1062598c2bf06361b7a597c18f05452cae06b8070964f18a42d8845706452c9601e80d900e12c560ef823895f70e1c1768fb68e9b17243a64ad38cf219cc29048b983aa22e23f9c7f30b1d2b3e0d180dd132d2b3618c89568d9f13d43674ac980fa020c7594ac7887210fc7c84ac5887237c2452c8a51cd610c47384a5d80d601a435685de914b10944524a53864a1b3204bc299012d28e61378fa691eb036412282b30cae265c378800300e123a621484351cd5231e21c84411f25230e0ec86e0917f0ae462448b9847a221a45bc1a3037d22ce21f84411f35229620f8e6c91431a2c33f851c91371a7c7de45e1857e170a2eec5e10cfe1772449c55d10b122460d48a38911f05441e7488d898a1382445c227109604da3ddc6ab06211ea63d487ba8f9f06943e7488785661b8243fc1d50e9b0b041114029804200a4017803509a60d9a35fc0c50ca514be80c823085bf0eec12d82e685b715340ba42d7835203d409b42d58572089a13cc0830c1a076413c86e104461afc3a082db0ada18f213cc2d504f21d344b8856d21e20b7c31e42d585ae0b54297863c90f31a7c7e848778c2a0fa41dc48738d921b5a26ec66d09ba16da437c055015121b62ca84bc90d30c5c41ac14f079d2086063808b011219fc3538808903b220c086881e90373bac18f8f3a902706d41e7453b8a761aa20c2c08b010a00bc00d86290309203e2e384e0901711247d1448d8ac21232404c379064e189c3284807a20607ba401c6430cc1200608d819c830b1004247418383060e5c1b281848b47021404485a28fbb04240ce45358aae14d442c47a7893e18fc297c54f0efd119e277861d03190616042808708ce0e5a0c1c0890a5e060c0c281871dad060e297808501123a0c0c18ea48aa311242a8479f898e138a376c26f08923d8477983251e99188631087a688cf119c1928ec91dca062474b465f807601c2233c085010e3bf476781891d350026004802b0282119c29f891a88cf00ac0a0800908cd168e31782a888cf1aa448d400980120e4c1e484668a5f021404480871d3a3bfc0c48ed088cf221c00487dd11410eae0428089055107be362838303dd00260048399818e0dae1d983c8855713ac376865e82171b140f7402384120aaa004c8870f3e008c405886d070a1a4c36284ed09de188c004831305d60dac0b385a28013182c2e388870012031c1d5879f0046202c445886d010a021c0848143028e048444783990ab2168c4468167098e1f9c0858e9e873322e444981b71e510e5e042808706c3200c297410b88ce1392004c023110e00ac0a080c7010a021c004853d028e052c40388090756042c1cb836102ce14ba1cbc0871016222c4498167036e3c02085c809100e00ac004814b029a051c0a085390a7a141401188870116021403d80871186203c4058801111e222c0b381b7072e0e647668e991e063c1471f835302161274848480f8f3e20260118821110e00240a3880f100e052c362838502ce0f2c1c98808901f0bac17882ef062621a2404c36b0c461a4c27748078bf623a2004c00911e9200e4528ed9030e3a9a004c0090f3e22823eec395118d002681180088a5f294c7804009876a00ac0a087dd10b2008c4438085010e0f3c0a4800902ce14bc44788b91daa3a8c721810d0216033c401835500e2152c37c4803818e00b4043823b049208c4785452f805605240a0885900120bc40b383850d261b1488190f48013202c409880f0a5e440c00482f10d261b141a2834b1012200c34f83170dae082440b8807070607bc40d85f50c4e20723eec0c707661f72406c4c109191f760a183cb0fba048443647dd8b46050c08486930046221c362879f1016223c445838502ce131c27685c10c16062c2a981b70aca166c449479f8692231a2d1c5a311211a86015801b0d3e1a7409445a3869222da1b0c3491019008e443802b0282297441a88b3113622cc41a8693005629740a09005110e1b140638023010a021c1d581c30fba29d40cb810902320d8444788691126224426383810a5e20fa1b0c6930d8a022c04482f10d420d14439886f10f221dc263852f09c61e7c2e384e906c2168c1bc887e86c31b140458089010e11247b48f1706c213b244dc89b116b070c1e548b3810a021c36a819b0286067244dc08b00164014044808710da1a7c08c83130dae29d4346856106f2226c1a488b51166) (q (ReplayFast.packedGroup 6 0x13145f74c5d868a2c4262cc52d07e61382629c6c91f7931360b1826d06f531262638a5494130d145044b01871a07f45804c47956617ec5614c3b8bf62e72614c38909d930461a78b8097db0d4c4ce4bcf8ce619dc2ec4b8d8bf62aca4a7c2fb129e0e943558419066d2d1617d8b2f8d5e0cea52ac69714a92c0627585710ea52ba620c8bce95b30d245414ac980a602a2337c683062117160fe830d0cde1712544c2fb074a0dda2e2c53109c511be04884ed0b8a11ba542c341160929be1a08ae8932b0d2c4ca4a6984d61efc1564a67868a2c724f5c3a5079122f645e84e692ff131441f49158d920bec4c6491186822bf2481c99b068e29c247ec8fd153123fe2628bec91fb2dbc1a78bea909b031442648f98c0e17bc4ed48f78d462832478c34516191eb634986951561162e3d6858a91cf0e1c1c08b2c91af0d3c1a889bc91a3008410b4717869e1c5a467c34515b1231e5f485f517bd22ee62985f5187d22a626a803690df0d3c5c5486386922a123d9c7b3150521164228a8090b70d2453348578d5a145a429c3f309c921463578336909b0a3401a8c66908f03b42604845869229a2417c38f070e2552414c93507162a2a411c155079d201635385d88ff30d341a089a88feb00dc18187f189ae1a423f6c4c70fce3fe427047e980b610023ebc3f31bf91f4e5c6815e8fa30e043f64625870e18941e247c186822c6a3cec79d17151ece1a48a6a8f3b0d3c622479b8d261a5c54b479798520d145804795836e1fca3a9c3f314191d3e0db818a8e2f0d1456e470383ce0b1414646f3818a0a34018817c8dcb06dc5cc46dd951229bc1a48abe8db70fcc2db46cb80b60ab22d4c6c10b4e16a2308c2ef0fe206322b9c34914e515be0d586e4815b06ac056406f849201ba021c24900850b7e15a82de898703844bf44ad892e15ca255c2bb0fad11b60d7879688b7091c38b40af856602ba04bc085168901160228096879b10b446342db835a0b6a1cfc1af0f65099e15d86dc8483037436d41858ab2061211ec2cd13d506ee06786ca83270e043a7419180921c0a053c2c5073d01ee03d8627095623fc442884500fa020c040862b1206216a04dc053043101ee2558885048201ec03e80830de6211203dc09b08b601f404188850956090442280a7032601ec253846d03221e520c9c07d0102020c75a862f083201fc75080c5050e0a2400f81e106e63ab41e681c7182208f2053c09b08b601f4041862f110a211423080a700f6129c23685751009029e03e809b0102020c22d8eb50c5e106403f8ea1110a0314143828903c20dcc75680a704ce0f3203dc07d01063b140c98ec300d601ec332419380fa02040418eb50c5e10642038ac9010601f42138e3500ca01ec3e085dd121501ee03e808301023ad403d884281570ffc1b140a7895a233a04dc8850956064c22d80a701ce1b54072859d01c60314120879b108a1184041807d010202ac04d81bb1ed63d9c78e858710a21f4c47b41bb818a090420c8287051207843fc823c832301fc04180810f5615bc3f4861111ce19b42aa40ab8106020443780a9003e0a1c7b28e5908663d9a053c2410f36211423080a500a21bbc36a807f0106029c1c688530fd221343e8860b0aaa1f9c261835f108d029e23080a500a6012405381810d821a640558001016601fc041807d01021d4c7b58f0d1e8239640c884ad1e3a01c437b84f10376161c454475388c2029402880530092007c0538419050e0b1c3a984ad10451d4e0c0807f01063c1c7a18e471db63cf47a38191048a1e7478c44ad83f607dc4294241908a020c03e8081095a0e34120474f80fe02043f6461380420ee20c9c4ab110a2114041807d01021fe40c984ad04831d4c47e4193910a12ac3fc869900fa0204360845b0482064c0f884ef0fea184a0c9c08101063d0403e8eb50d3221144148461032602a4028874e8327020c040807f1e1a01f475a81930e9f0c2c76f424188b6221425586990ff220a420c882f018a0a1c144801f03c208f603f808300fa09045648ea11d5a3adc1b9823d079a233c133c0e904cd0906422846100fe020c07180a90482064c1b9874e905f221434c884509561fe4414841908b6215c230808300fa20bc43181e10432013402d8e3508723b02431c07d01063ab4564807b1d6e08f4467826700ca210c33289d310da0f32421c2c901950f36041807d1d763adc75483cd077e22ec421482f88322114230807f0106029c052801f0092014c0288287058e1d3c120cf091e0e0904411c267119d1d3e0c0808300fa02040c888630482099c41788230e9e233e41781fd104509061208e47048a3d0a120c23d0482396a431cf3d1eaa3b747a78f1b1ca609443ce445b910a2114230845a90af1a6442287f91052118431948298d8218bc47f88290fd11fe61c684ad0c272114041807d0f36184c429479b908a020c03e862f0de723fc309c7e911a21f42256c9110c5e215a255c885122a2214422808300fa0204315861309561b0c42688e7095a07f41fa829f0de611ba256c6130c5601f4040884d11ce235c0fe87f909591bce30f879a8c2718ac1c688628957221434c86f3110a211403e8083095512b6041807d108a11b4253846f07da233c25688f90c561b5403f80810a8216841b688f1032a2cbc75086131d39245646789149823) (ReplayFast.packedGroup 6 0xa7e375869d03361a5455d8a0315361e042b384cd1f762a3c14f85f7157d233e0cd8c1e916b0814106803690b726741a289a8901717ec37545738ae60d141a78ae48f830d245b746eb833631140cd8a5f0dd633940cd8695197e2b0c5808c548f532b0c5ce83411645136626c8b628f471ac480a4781950a337a38cc4d513191bae0cd8bea8d772a0455446258c4a0d3c42d4625919e29fa2aaca2b18de280a270c7c1157513665378a8e8887244455042dd841a0c52155ccbf0d2a0aac2d38a57053a305a155c2ab071a332c16e8a0e85571fdc27682ab0c16111c57e42dd85561eba14fc62d18a5066e0cd8c23033630ac800819b053e253c80486c10b4e1a546038a4915560b741c687f6853f066c80484e1053e110c17d86c10d2a301c5f98baf099a403c22487ab0aa9110e0cd900909b22e0214fc19b20120a7a0bbc03102ed0a7e2b0844305f61b2438c84e11702301c34a86c1201e1eac5248bf3053e13342aac5550b5331342d444e1944627f226ccb0706822aaa221cb811492169c36086950712110c3fb82dd960e2fcc16e8aaa853f1b045558c2f03fa0a7a221c8b5153d0b7626682ab85da1a9435c419ba05a066a150c5610e31066e800819b05420aac6069009176e30fc5fb8ab3099a159c34c8fba85570a84543900915060e244ff42a1a0120b7435d819b20120aac150869505ba110c3ee84eb0ae2189426c84450f4628da26cc2ab03364024150869505ba110c3ee84eb0ae2189422284d909c118965488bbf146207f4506844507e62e8a16ec19b20120aac1508445143e2dba150c2a105ba1a543ee8443201e1eac3128a59101628f2312c6950fba13ac2b8900f0f56189435dcabd06821eec58e462588923e8c54e84d983fa31ca221c38712890b7615089f90d2a1f742758571201e1eac34d8a91174e2efc51881fd088e0d04506816315d60fb417d86ab192a1362155d00903362df434a87dd183229145518ba9071231d2150c69516ca2dd45be8b97151a13342b38a2d1f750a7e22182d907121a54277861f0542023435d84eb0ae2283430683ed14520aaa0cdd0010336058c3ee829f1716293c5fb8c0d0712111c30584ed0d324024559429d871a0a7214fd0090d2a066c0b186c90ac21c643ee829f0c4a0e242fb8fb905b9189651e8a45140a111c5168fb8853f0a7c5168a8c85bb30742238c02853f2df45ba829d9f72111a0cdc19b20121b242b087190fba1a6c5c58ab31886293c34c82d906822c4417d86ab15d213641c9811b194218920cdc69520121b242b087190fba0a74516819b07262ba41bb82dd0dd60bac136878103fa0a7a3c0c6950fba284451e8a45099a1a9457d85a714b1066e36485610e321a6c0cd82fb0d56405c26c419b945a1f7437583410d2a2c8450882d903fa13ac312817b036a0a84046819a8dd71a543ee8ae516fa2dd45cb82ed0d4a13342d38fb6853b1f744a28abd15822a345028a9d05b21ea437585c70f0224dc0ce8199011a06d414e8c85078924de084811b126e2a62543c387071a289214ec38905b20a72514c4a7091111ae224846a943f287c54383f31452327250fcc290f46287c29683f3071a3122377c3f50ddd27e61c389f889b31b24143837b00621362674c799016d136601a84d903d9339e2bd851a98531e8c53d47a98d8230a22c6c7a90b19339617a893085570b641c482aa99c3135434844e1953214b427048eb86f623ac1bb4cdf87122a2a66dc3ef1fe129861a08b7289c3131c270844915791e8e26384490a5a13861f784a909c211ac2ba87a2932b06640ce80e501491f7636087dc9327264c1a489949327264c1a98a6099b314cc5ea4cd58a5a2c125b4c53316d12a5654a8aa90a5a2a5a54ac5330a622a52668c53115d932ee65d8341068626ea5e2c34f06a20d144d0480d810a022c060880c8ddf131452a45298dde14b429985288ddf2f1429886ee978b2f142958bd2999b3f6c2ee4bf180ce01940ae46ef8a4e2fc2294c529179111362af811b089a1bbc0ce49f993f20e2453d490392062a2a4a2ca8d071228124a0c94512812fb65f68a8c82ef05dc1434ccb9486111c51d45838b063e342c48f2a8b0716142c18f2686073ca47c585871f1d0c061808303006d332604380850339330e5ca8b7b1f762d8a65fc6c30d82305a65ec4490b1532ee4d3834d15c532e6633848e94470e1c5114cb78d822be4573900f0f563eb265ac3db077132ce2a186bc992b157c64a458b8ace162c7d14a2d870e0e3451648b586822be21d2c3a511692b6e5408345069e2b6a654cfdb0bbd32961a28afe990b09b46424c958a8632523eec6c318310a7e34c87f709d61d840bd830d053e02343ee4ca1836a066264ec52d18931b0c6244ae985f61aac5744c5198a217dc61e4c998a863152514c387071a28a264ac11b06d91c663168718992318bc4394a23871a288a646c38d18c707f46314c89871a24ba574cae905792a161c3838d145516be35785af0d212a065428b7e922324445bd49fd93fa0e24540428786f60ddc16382868ae715cc5464c8587260b72640c69d0c5a15744394c7d887610d42148f9098c71fdc3b086a3061a318c2db4c798bf625ba63ac1fd0fee1a8c639c3f1141931be1a08a0e98d71ab43484c6387da04241af4c618c5a199a407c62d0cc51f2640787c897df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276a2fec5e70bea27922f8c5f10bfa180c61a49f1989227842fb89f0989318142ff8c4097e700fc5f94c2b859e193a614c4f10eb930661228b66982f00bc1ff4c1183da0a12603c1a51dcd2fce1288070898700745f941d7856e412c261412f83ae0a440974bf380660ffa2d9ce871cf239ec74085b31d052fbe04082b105224132560c2b105cd160e18f8ac08607160c1814bed83ce0b141184bc787c202da5e2c21302b22b561798057062529ee00880170dc1298e53d8ad5069e298a53dc349068a29ea5dfc2cd16292ebe02d8218975308ac0654ba7944600dc0888312951316b420885de8f2f0bcc3cb8a8885371a7c14d4ba382420c5a5c7c5ab0bb52c5e139826494e7016c54f47f98ff229cc1a1834d15c929ce546834714e52ade58b8b8f06822ada412c089010a0a944124b9d83be08c23c9c31f0f252e5e075806501952e061f08f3713a216ac05b4b7581120b14065471383621c4a41bc0eb0b2212f23b8c62d0ee1111e034806504d220da0b3c167088d163e06d858e95830c747a944e7821a139a417c62f0cc120a680682168e9f0e2c3a747b9905e20a2261c2b7098512ae0d584aa815f0c7c05747ad8c4e2b0204fc09f0f71011606980448f4f1a643d640bf80be02fa245c0830f4d122624586d509112da615a877f212a0b7a5b3c73d0dee01c40028222912301fc4484b6584123cd25afc14105f20c4a5abc54116bd2cf6104827a94ff0edc05385e2891f0214045848e945b0f3453f8e6e942328445164b2182720cea58ec26106752c1e3408683020d2c0e357822d19512c061a08ac281c7038c0524aeb82aa067a56dcaeb16d9233e4678f6f07863ca2422cadb10892bf603b8a668ba7174c3484afb82a609a24a7c6af0bbd14ce299894e950b2a145ce4af9897a199257ac6b119c12bb60c788ea95d7149c5b9479783be1e8a14dc2f3131909c6137829a849b14c43cb421f84e2093410f4ae98d8a1b045ab4ae78d861b145a34ac18c860eda3f8c6ad0fe12aee0538aa89557021c044837a953f022c54f4aa98bba1e0413b47118f023332126c71121d20a541264aa783c20a2a54fc3db006d2a660788130940b28145e14a918d1e0c4a299c53319a11e6e34c879a951304f43d18861059608ca518ca3114bd2a1e27e8890950b2d741ca8b2295030d4c1a489a894ff107c7394a6f89ae041a14fc29f17de2f32533c4bd0ccd29664e3852d13ad295e3578a110d21293e1ec8a22949326a44da83951379291e17781ee948b27341a68b7294870d444db4a3d9ede3d241488f62947704043484a37818a0eba518cc5504de2d72516c6b10fe128a61bc86450509045608a803694470bdc17c803694230bf45084a1f948e14b451a4a1185fe00da507c6530cc909e6160827891eb018447a4a09975e112460348d7897a198a407c80f11ae27d41a68b9c833b409c0ce49039206281e2988cd8940b0fbc5f5448d813e12324fec13d066927e608c831693272a544a2834f0682253e66a8af0928b25145b6852d16fd25162988b6892072fac2968c30919f0eec1de8f2090df097c12d824b1c9907060e080ca901f2fb456147b98ac21ee23fcc99d0ff226f2056c1d90159202e254880e90032004405480f87de14b47ca480b9976240a400cbc513250e9e1d380ca8f6717dc52d452b8a6214ac5e347978a562d9a3c0c6ad0bb51c5e06283b083f707f40fd898e8dd71a0c7ff46b98972281a35ac5e918951a962598c608c6722d479a45c58c661b5a2d4ca5b03fa2afa25ac4b3101d0e967fd8c12853f131c2668bc882ef12d4065411b82360a7c0bb82fb05ea16a214fc29f074a046c0bb89310b533174559429f853e05dc08d901309d321bc559429f823605dc14ecb8b06922c420cdc7170f6505de08d819b1889046e0cd817705ea0bec08d829d0f2e2a9a14ec29f0b5213a42af811b02ee0bec175868f053a28222d4c19b023605dc17a8aa90d1e13a42af8a4705d60a72274c6eb023605dc17d82eb053e28242d386c10d2a07f41c6834509da13ac80787f715da1ad42e3857109d21d8426e85c4853f046c0bb82f51555046e0bb811b053e16a408d819b18a916a617d8a66853f05dc08d82f51579046e816811b02ee0bec17a8572853b169c36086951919046e37590050dd6157c2d386c102ee0bec175869503360a7414f8a0f1476290c35284cd0d721ebc08d8cca853f066c34a817705d60bd417d86c10b4e1bac14e868f053e157c646429f8abe29c454d86a51542133435c87af088e046e0b1811b219d0a760cd829d02ee0bec3c0819b053a2a14375855f0b4e1b040bb82eb0d1e1a54631429d82ee0bd40cd829f154105de0bb8c2b101640144058801119e0a740bb83a514121a541c6834515ea2be426685f5160632045738cb7089216a2400c801119d24de3568691122316b459e48cf82ee066c6184801853a05dc60844198b5e00da155c3f706bd0a760bb8931155505de2fd86eb200a233c0cd8931100205dc54481630d861a546028ac3053a297a0bbc8cf033624c40bb84191586058c60284cd0555106636c837b0aee30145618a5f164610642b381fd02823cfc18f8eec9003066c467893115861b0c375880102c6066c5618a850d861a5480787ab088e3012400ca850abe1a541bd8a5f04da13bc30f8c0f011a20023c0cc6f1455) (ReplayFast.packedGroup 6 0x18a43468fff10aa233459980f30122023c2b78e4e81e7021c72080f301ea38dc0a38e388a5b19fc34180c70112021c59982e30a5a245c3ebc0c701160224404452d8012031c016823901121824329852d0ed616fc486476b9c96183472b452d818e00b411c808b1cca38f47298979064a2262246c089010e228a1a8c35108ef3fec48d435186a211dc2f4890088ef0c44063802d10421aac32982391cea16f472843519212031c01687bb0472226472880c70112021c188868316660c6c73141c3841227e2078c209054d026e0788109079e0d4404d834f06160d140e1834d8bf62dc20e1c3cf0da20d3447086671ae235fc32e81c2869b17ec56e409b86a20c2c07881090da61a6c34e86d10d3e0d341e78b7317122db443e810d16fe25540cf83f30a5a014c3b58df908ee100401a809b091a0fea3b5c69b079e1b442578667173114b634d869d16da2e241f986d3033e35fc6bb805508da10946bc434d8ed60d441a6830b01e21f5c46c808d103a0424369869b0d3a23845e48bf50a5a27340cf83f300a6247c2fa842712820f0c6ab83df1ab5250634e8dbd07be370248fc6730cf6053458e48e18ce619ec80a813d02ae098446348d99ae20f0c6a5476b86a20d04078869b0da22bdc43e8b050fae12bc3338b1e86a31dac1a8487d8da637da40ecdcd078635923b5c76b01e20f3c08486d10d3e17ec54183490fae29ac09e815b0cce14f455784af15491f5e6b083c31b911dae34f8a9c8beb31dc1e18c868377446c0dd43518d3e1a6c56140f181e219cc33d869b0da21a7c33385f518022a6c5fa835112be2dcc1a08af70bca1dac5fc45f581e2023436886670bea0c2c339869b0cf221f440e8155029238846e6851d1b0219740268c4108da1f5a40ec30b0da2199c46c843f1afe10e421f842d1bf2207470548d990fa1a6c64d8c8718f6197462083f3084a323c40e8c928beb1a6c34f88d881e3180407886d10d3e199c2f5c5fb155d03c6300834f01e21b4433381c38bf62e1a078c959079219cc33d86d1039a072c0e1896d202a04f447081550cce17bc07889c3123e17ac086897681e31b4433385ef06321a7c0168089003602142fa82a9045a08644a0830b01e125b60e58959079225944b646398eae18e431f496d9386247c1a2896c938719dc52e80cb0cee19cc16582cf0bb525b62f785fb1611259633d8aab073125660e1869d0d3e2a745e5810d12c11dae11690e1067503c663d8d7f1a0e097c06d876b01e209d4099491f8d3e17ec2f78aac91b32afc34d869f0bee2ac21a8c69b11b22564086895f06a2070c48f495f838614b24acca45069e290a491c9231b1e0c7c68a4923863a0c6c68548e18ce619e467348db8dea0b9a46cc69b0d3a1a7c4e18bc906a22a4a463c69f009a085c0f082130da20644154481d80b611b23f5c1cd0292147429447b18456098a3c0c6f100e1159624083fa8aa712043ed452d8d361a7c54d869b0d3a2f24086895e89bf25b406541898d3e1a6c34e8a95143e07f45ee852d184105ee0e583ce811b248c47086b70119025e36986770d3a1b44044801b005e021404580c106f2100465c84bc811b0234214843b088210d4291809702f6062226dc04f07bd062640e85230212062426f83cf09b6056a26fc69f0d361a74291896d0ce619ec36881490cc2076c19c83c91325136e34d869d0d3e04f44c9446d8d3a0f7a0c4c96d0da2323c6498fc9138e032a0bdc69d00ee323c64d84b707f5025e3688667021219cc34e867909660fec6f88c8f012e1efc662817b0292165428d417b896620744b6869b0da2355c3f581891fd625646fa86610c8a259204bc6d3038a166c288815a811b231c43e84db09be148c34d84290a5a1104622887d103a25b411d81090da619dc34d869f0bd217dc55f8c4b185a04344be81c50b3616843e28c4d0aca02340738163183612fc065855308ea120404f822b0f62364c6f88c8f14b61e040bd8511012e0e346078d1b08da376243ec69b0d3a21f2463c69d0a62231a43ecbdd103317dc5f345f582121b4c664869d0d3e236440c810d10f917ae34e88db0bd617d45eb48db8d3a2f6c2f38be0903b0424369869b0d3a1a7c664881d11b5238e33d88e292db19cc33c806700d61472471caab00112386491869b0d3a1a7c35b8a9b179204344af869b11c22fd447185230da619dc339869d0a5207142f485f70b422fe460087eb0456191c2ed49239246137c4e24923938a14c44b6869b0a46271434f899b021a248c084852d13ae07145ad496d8bfe25b25adc6d3033e06440b049c78c8e19824b6c523138a0424369869b0d3a1a7c298852d08822d6c5588c21188204344b681c50f8a16840c884b307f6323a4e2c69b0d3a27142ff860717b9271634d869d138a17ec4e341d781c2075a1b7c2ef04de0dba141c62b0b560eda140c28105060852639c23103d23cd2508c50304ed14be165852e84e30e0c1384729803e1ca2071ca11006d012602480e298df01641b14551899a15423d6c5ab0f59318e2af835e8f8f190c3e34c4d8da60662624c2bf04492796165823093b70b24146424b84b6095c1258f3892f325e47ad85bb1eb925e62df85bd1f3125964bc844912c9180e0758fdb005e032c1d483c68be317c44f845fd93c2266c0fe898e83ef07dc0fc8ab08be317c42fe89df0bd6)) (q (ReplayFast.packedGroup 6 0x6bc4218e95058607ac7428765063a0eec19e43a194763f020f5c13311723a1c742831d07760e843738e9081eb03d40f548438266021c0748065013104ce09989d6858310a4745413382663a044218e8314ae3a12099cb0504763a040438065196232b474a85bd163a05540278e91029239e418f82c108521cf47458fe11f921d441ec86ad0e2213d4345868d026603bc59f4b1d9d1210d44eb4b0582aa3a4421d8e8f086a40bc7444a5783b20acc123808701d201940a48e79063e0884065873d059e13cc74383bb0dcd28ee0108078917301940748899810e0b2c06547478e8e04d2445c4051d190e860d782b50776055471880d904b20e84849484381d20194256c0891085089e04385bd03b63a52070ce950cb6126407085b9055e13d42568e7900be06bc0098e81058a3a0c44c8a40802706bc02f8325001e42ec1728b130026089a007c00d001e222a256c4110959221e04081d91172221c73f823b048a1d7c7184a019d2a128c24f8e8b1d1a104479b85ab13f509e624f827892af10f4718432f8346069473c832f1d0d2136197814101fe28ea379c4271c61162650f89f68a1f418c2878319065e04d473c450f882611462168e8a82cb01ac0b28e8487ab010c740416586e62d244e98cb1195a05947468277109a143c813861b1ff9059658283731692274c06682c700be32c4656808309261c3400a81651d221cc42818e8914023f6c1ea8451006a18241464165819a017c249808308be13c41b980890b1205940df8181076a28543798957003a00cc2d58a56960b017c202837512c63a340198e91142a06040b24adb89ea2b1c2de82c0958f1cf47f0831f02690b06160831f0449152611d80eb0ebe1522558c319065e113c73c4aab884e10ac74785911d212a560d282b50cad0aee04082bb2175009e0138a951d2211047184a95804e38c409e8a951d1e12547458aa58ea22a762198e88952b009c71880b1017a04f41968e8b09421bf63db8e92865b0c646588cad0ea20a5c7ed8e890b721abc3cc8041065a3a0412486fc804f05340134991829610ac748406785663a12013c13d196232b40a480671d1e009c743832b0666093474584a30c07245c1678e94849b1e647ed4067827a12542498e8b04ee3a32013c02701d60582013c1611cfa04f409c8067063202ec74883bd00523a2c24d84a31d1a3a5404580cb059a0b247408e831d0a076412186e3004e06040bc8e7a8053180c7ed8751052e00a4126829315b50f761ee8990952701a46588cad17e601c473f803903be010401b83dd1d1129760d1814d1cf1262e1978e80930f0f0c0df450b83be39fc0f4898a83d73a0c73f8e85054a0a444c341e9995a32c401a81eb03d229740f381f101d203ac74282a50a15261e12989888a17079c74182911d223a3c73e8589006a32c46568fdb0a16167c129898694bb141c7ed4a4583be09841194a439d1e287e21384231c62275e0aa8e909387107c74446e180c21c343708015002e1152461c08111851f660d381a31d261f6473c49798102274c741496d844a1b7c83a80010f01101e12382c10b92128c31a821d080e177448584291d2205540a68e7d1cf203740d1831f0dbd257e2388cb492b303740d3828892830194075891f810e076a48bc49b092a3a34747808b172d243e2388e8886e318b433042898cb216f412382b3050e020403f800f1d0639ec22d822306e60b1c1478741051215b4304863c850f0acc03086e10efe30540e981d90a9e0a3c741863d12a6105c3048371050d2436288827685bf01ac04382df20d6032c74780e9121310fc7184415815e39e216fc5d51d02091c2dc82cf0592191c7438e83117e2c4c3ad84151d1e197416f45c38b8639e2483c2e7078639f2480c9011c620534482c4291d21240621584271d223a3c3ecc5050f6f16442bc463f892a128c7478e9503b621dc25b87b68a9308fc73f44ad858612647ed837509ea144428485b91d263a440d9863f095a15243ec48e18cb23a121e9c5c907a6128c207479d8f3a2aca085c38305e2042a078c62f01e123665c88b53072a2c62466cb1117160e545a745078a0e1404348450b8a16143c80c48b1916208da06bc0d7037122c658a826a915b2db44aa810d1515228e28a869087fb1a7c0ef821680ab015434e83fc9133153c31f48978d3a1592094c059025111b602a846c8f2b0e2c3ca487d8c862e3a42ac68d0c2e2cca41dcaf316760e545b7481d88623e6a40bc035080120262678c6a810f021c2fd89048faf0f3c116814f04d11d1608c8cc88b83022c0448744831713b42e0818a8047021404480228ed707c415240879236021c0178ffb06e915be24683988a5b1a0c34685d8811f08b41344087810e023c48d8ffb018e1eec036802d047209a20c1c42d158d023e043825f1075021e04780f31236031c044802d010e0c4435e81550d061a9c0a6815316660b8c11c81830bd224320c1c085010e065c44b8817030622b223bc6bd02a60d46487831081eb39fc2da8e8881e71eec48d408f811e11dc07987bb121103ce04785e90f762402047c47706a214b404785bf06222422047c0c7005a08e404480871c96390404786530fae1a345998e4f05c60d94458408f818e00b411c808b1ca6126c0428e33010e39040448e4b00c61dac72b85bb1212241c19f83270c56) (ReplayFast.packedGroup 6 0x3f407f8101002a3a1c00b80ad1d1a16e42e586e11d1502b630a8619015a1a4200bc02b004a032c00a8e87020203fc0198cb1195a407c32785b90b963a2c3708e8d077212dc00b46e18a2a00ac01280cb019a005474381391d0203f473d876501de126c22a89011d251156030807f035a1b7c22f83190e460ecc1ae82da87af18242d58455016e0f5c7454515827204d474040ad86662cca00bc4251d1d005600b81f901fa39ec0d5839302723a0403f810101fe1d940188cb1195a00542dc85cb1d1604d42898e83051a02b430486191d263a34250854d0dc1144e0d58765006607641b288c3117e126c39c8e8d12e2319c304827c815b0a3430b82d10d2100560198017002a07e407e8e7b02723a0407f81010056009406583bd0ca601846588cad0c120b44348861701590b46289857e802b005c0fc80fd1cf601fc3b281ab02723a04030803301fe0404015802501960ef4386801505a21c8c1c980ef006232c46568e930eba3a342a682db06ca3a0c14686170c121a4422a83d71d16145405b475d9cf6319c03086090c3202b60568e82877b32c465683bd1d26128424e8e8b1d1a0b0605b82c111450ef66588cad06ee3a2c24a8e8f077a126c74643bd8ca212dc25c88770d22144c2be43778a2202da168c01703f203f473d81ab02723a04030807f020203fc3b28033196232b422f83771d260b4424a84931d163a3428885cb178d0b4601980ff0202005c07e8e7b035601fc3b281391d0201840fc845f00560094065875d0e7a0e4c0188e8f13ee03ac73e8e851c620efc12282e70caa0b44745849b1d1a19442dc88bf1d06186414642d1996232b41684377996232b42508e8b05a3172c1ba41f9804a00ac6ca4017804a00ac6ca8e9501fa39ec0d581391d02018403f876503f20ddc3bf90bb20b242a41de84f501a23a2c2e4840f002e0b421dec1391d0203f473d807f03560ddc01980b71d16172409a8b3086ef03fc07e84a50946127c7498e8b1d1a3fb45e341f99d2a04e4740806101fa00cc2dc81f90d5a0ddc1de84a31fb63a2a1dec6090b723a5473d81ab00fe1d943bf854f0c810dde07e8e7b072604e474080ff00620a34741831b077907e62dc8e9501fa39ec0d5839302723a04030810101fe1d9400e8031196232b434885ab051a3a0c17181d906ca0ddc133828f0956230c11d82151cfe07e45a744ab81fe03f401984a509463a4c7458fed1fb50dde03f876512e243c4251849f1d163cdc746428d86ee0a321dec2d50e7a44b425541398272040407f8031196232b411c83bd1d161f462e785d70d210ef608080ff006208e411880fd1cf61d946568cb1077a08fc74a84a300c608ec03f81331cfa3a140d083c301ba1dfc84a839c8ecb00ac157802501961d9474584250f033a3c075823e8ee7009401580eb01951d963b280330a963a542ea83748dcf3a4c16d8e8c8ba7109474543bd8b9a174a1b8c57f1d250b0630a8c6682cb017c030898b1cf103d621e8e9081bf02041488c14817b037c07580bd1d2216442608371106d037e03280eb010e032c05e8e910b2204cc73e8a5d00523a2c16682c91d023a0c2be81350b7e22fc27a8505158e39e205ec2c1005302f41ec8e89005210c47474029817a0f8c01981331cfa01946588cad01be3a4407a8e790e7e14440a08029131a0ef41958e8681eb1dcc06fc5030f6d02f603283751fb6140c74880bd1d02021c21d8e8f01d62ea403280eb205e1d7c5ba80f4817b02f406f8e8f026639f409a806706ea16e47ed84f50a2239e40d185491d0e036c46188911d06059473d40bd826639f47ed85111cf2068c27a83750b7202f409a831f0e8d15261928b43189104d61238e8481bf04cc73e8fdb0a2239e40d184f506ea16e403280eb01be3a544a08e87010e0c94065813505921c6c741905905a9037e0998e7d1cf2068c2a48ada81b7036c06f86e68ee704cc095815a8ecb019c740474988723a22393c1ed05191bf606e80d90dcf39f40998e308d5700d41ba439d856e0e72308c2971d1515b612d8e848a970adc742435986b239f2279c4a3094a127c745844f9d262844746439f8de2418c1cf440b863a3a1a1cec65905cd0d660da833d8256055a184c657000a1e02113c06b010e032c4e982af05963a0c7408e8503b2089c11187410ada10e421f87491d123a3c3068fbf1d190bee03c8e30857f175405b423f885a38c20dcc4271d15063632d8e8482e305c4747818d049e3a120c6c063026639f40d1849501be0c741de823f05f61c6c85280930a961cbc15d835503720c240c6807f057d06360c687270e861f441ce42fb826639f40d1806320c2003415fc45f056a3a1211fc1331cfa037c0d18cab195e3f8427884f3089e06e41aa838f08cd05c618e81331cfa068c0b88e8103aa08fc15f82210e7a3f8409a84f509fa1bf20b8c1331cfa0e4c20f8e89205e08ec74283c705f6037415a831d077a07c40d1828f054a05c4136875b0eae1d7485286710ee613c42278355073606e4184861085f708ec18e83bd05f62b742fb85fb04820d64279875c85f7037411d831d077a0e4c0d1812b045a0cf474180a706ba0bec3e78339225a1aac3ae8b5504810cf6031829117de102c5134257863a39e2099c133047603a412b82c38ebe39fa099c149026507ae2ca857c826704cc45c8e871cf2))) (q (q (ReplayFast.packedGroup 6 0x5e05f8017015a3a1a00bc0151cf2017c0588cad1962034409f8e8101be39ec0d4876500fe04bc3bf854f21e241542ea8e95002e08ac2eb85cf0b7202fc18c80ef00660074012802b006223841d9835d0fea18f43048f370afe1b9a097c01701a204fc740822b03f1037e08181050fa1005e05f80151cf2005c09b40db858e3a1474186fd048a230a00bc0db1c6202c406880bf0632005473c805f006217545f682311d2a3a1474182cb0cb21bf412e8e87035e005c5208395212a2b0206dc0bf002a39e420580151cf204cc73e81a30162034405f831900be1d94097823b02721dcc74780db027e3a042ea82611d2a39fc742818d0786037c0eb8e8300fe1f9473d413f802a39e418f80be827316e4062822b058e3a147408e830dfa221a097c0bf0632005473c801d006201e40628231026d02c605f80151cf2102c0588e3101a200cc012802b0272032c4e982cf025d04e607580291d1e125c74940b1816204c612e8e84816302c405d80d10b72005473c876501de00cc7ed84f502623f845b38e810baa3a54279813a826f0c7c74040bf802a39e43b28033003a3f6c1ba84f50b7202fc74781371c6204cc3b980eb1cfa01e40d1823b04561d1c74041379d0a00cc7ed84d709ea0dd400a8e7901de04ec2818e93036204dc7f086fd0b72005473c8765196232b460c8e810fa217540818e951cf6129444840bf80663f6c05f8e930a063a44014895682033a4c28180f4817f036c01983750b723f6c26b84f5002a39e43b280ef196232b40d8849705ca01fc0078e7b1d02040c3e84017802e3a12056c01504ad005e00b8e7b020a040c0198cb1195a02b474080b78fa20dd2056c0151cf206bc3b280ef00660c940568777074502b68528b13026e1c2c16a4017802a0e4c1368163015a3a0400b8e8d1e6e182412385b2802f03bc00a8e79035e005c0ba8765010202b47408325017e3a4c0ec805f0066040405b84f505ca0b5c2258786820316e413c82d51d2a1cf416f912d0f9e39f2056c0810eca005473c81af00be09b40b1810108be3f84520854f006600c40568e95027216e42e789d11d1a1964306863c8273005473c81af0eca03bc01980b709ea0c7417240ad859a17540564101802a00cc0188101047a175417f8a6f016d040674a84a5093e3a4c7468b8113a21a347f64017802a39e40d7826d0102017c3b280330e421c8c852845f002e3a040808375059a00cc097ca011fb5040600a8e7901de00cc012802b0062032c05685d51d2a126474789f70ee639f47ed86cf1c6102b611c80b7063213d416b40178e4a024c3a5872116260764192826704420b4c22e40158eca03bc0198cb1195a03f407f81011cf601fc00a8017015a3a5416782c9059a3a147438e831d021bf41b28061027204bc74583771d260b0474682db093a1e42097c015015a3a5474282cd1d02090c1678e8705923a0c3ba8015015a3a541668e8100c203f473d82cf1d0e0b24741836503b23a1437e801700fe1d940198739162625c485d827d093618240974139802a02b474a82cd1d020b247418e850dfa0b3c74380fd1cf6040407f8cb1195a16e42e58e8b048e144a056c0ad1d0904be6338e8c815b040407f8033006232c465680ad1d0204bc74581390fa202dc09f8234827304bc74580ad1d020054019822b06e904be07e8e7b002a02b474082cb1d0e0b147418365002e1bf403f8765025e38c402e84a318c904be07e8e7b002a02b474082cb1d0e0b14741836501fe0b8c062801d0ef23a1c0998e7d077e1bf40978e7f04c20f1c4d540ad802a031400e80ad0476091417d40ad8dfa005c00a80fd1cf601fc3b28033015a3a4c25281391c62101c74587630dfa230c74182c716623a1a09cc01700c203f473d807f0eca1dfc82c81391d160c243a6413b88823a4209cc03302763f6a056c033015a128c39a8e8a815b1bf400b80ad1d0e005c07e8e7b00fe00cc39a8e8b0b922cc2056c6fd0511005e00a80c501fa39ec012802b017606840d58e7d1d0e076c09982cb1d2a38c47428e81048a089c4c88e8a802b03f473d803302d23a2c00a81ad0e6a3a4a00ac02b004a032c0568e7d13ee005c74a8e850cb6126428a80cd002a3a1c09c8e8101fa39ec03f82d1050d02b600b8e95095602b2168c1691d1600cc3b140ad81fa39ec0d081691d1600cc3b181391d02018407e8e7b00fe1d940158025019603343bf854f015a3a3400b8e950066319c30488e10c7905a60568e8d002e3a5401580250196033409c8e8100c203f473d807f0eca00cc2e484a30b1239f40d0877f0a9e319c3048640815b005c74a849f0056009406580cd002a3a1c09c8e8100c203f473d807f01fe1d9407780ad1d1605a409f8fed07663a4c1ae81ad0f220b6a0b4c0ad1d16005c74a849f0a2a00ac01280cb019a005474381391d0203f473d876501de00cc05b85b908aa0dc2056c0171d2a04e474085c90dc1005e28a802b004a032c06680151d0e04e4740806101fa39ec03f810101fe1d940198cb1195a005c30480ad1d1a0ee416883bd0d22185c42a8e83063204fc0ec84530e722c4c4b889b1217609f40b483d685a30ee43288655195a32c407e80ff020200547438017015a3a3428a802b004a032c0668e7b0eca03bc19983b307620d741da8e8505ce1d6482a82db05a23a4a1dcccad1962) (ReplayFast.packedGroup 6 0x3a041648e8303b20abc11d8011063605b411086e31cf61cf40c0912d013302b40be4015801e3a3c07586fd0476021c0998e7d00ca00447458099002a02d474a80cb059a0b241678e811d063a1c45f83bf034a1cf427881bd030205e40b68e7a816b00540078e8f047604cc73e8659056e02f474981a7025e30a40824015801e3a3c74580990b02005204cc0eb010e01942df85bb1d02026474a40159d16005473c800f1d1e03ac11d808700ca037c05a808112163a0c0658b750592177206fc4a101bd02d60998e7d016a3a1c15a806301d61bf454a875702d604ba05ac06301d61bf404381331cfa01944bc87691d2a196415b84a3025e1d5c32b81a70af63a4a00ac6fd026639f41e180151d0e0f1c05a82611cfe05c448240b59d0e0c740998e7d034604ac11d8e81066a16fc4448b310812152200ac1331cfa068c0078e8f01d61bf411d806512f2005474080670b7e0c7c20386030dbd005603280eb1131003e11d81331cfa003c74083c3027239e40d185d30cba1bf40998e7d016a06fc3978733214a4254560824105d20e747418e87051e3a540f3841312a6005205ac1331cfa161c05a400f801e39e409cc14d08763a42097c6fd0266241a007c5d3026639f40d182b300c2197437e823b001e10ec74891710926125c22740b580523a4a007c0831d1a01fc73d80811d0602d40998e7d03460acc37e8277080a13d42dc800f00260c643f28e86820b1bf44c340ef826639f40d380df817a3a4a06dc1a71cf902c64b180f4815b0d743e740a19cf206bc2e1405f9f923a22021ce83142a39ea012c4151c61005e25f8559098100565588e7a802300ac0128033002a39e400b8e8b0022128c250849b092a3a547498e8d1d1e11647e1857b1cfa05dc16682cf1d023a1474380bd14a638c2008c0151cf21d9407780250056004405680431d2a0284065805f13ee39f45678e8480bf02b40218e95014207e400880151cf21d94077805f1cfa068c4cb404380863a1202fc017143e3a2a021c0171d16010c74085c9015a07e400880151cf21d94012802b048e03440d1805f1cf902b600880431d02005c74580151cf21d9409780b11d2a17240098e87058e3a147418247084a22fc74787410f1a28fc1e980ac816300440218e81002a39e43b280ef059e0b247438e83035e0c940b7405fa0d6290a008c4f500220dc2021c0111d2602c41628e8301021d9474286fd002a39e402f82cb1d0e06bc32b872d01de010c73e83bf132e06bc27a82010af1010e00a8e7900223a4c00b8e8b008613d427d85931d21010e0588e850dfa005473c82cb1d0e06bc1628e830102010a058c13900223a4c0fc80171d16005473c802500563a3c8358e7d0196068c0758e31016213d427d81688163005c74580151cf21d94077899701061084056ce8d1f7e3a22008c12f016239ec056801106321f947418081002a39e40d880171d1613f4021c76501de265a008c0431d0202b416580151cf206c400b8e8b09fa02c473d810502061d940778031196232b4389871d0f1a04bc1728081010600447418e8d081e0dcc2dc87030472186c1988690815b04bc74380171d1603bc00a8e79015a1c4c38e878d214a010c74081b109fa02c473d810300be1d9401882e505760044741840f058a16e411c886111c9010e0218e84814300cc04080831d06036c7464043802a39e40d880171d1613f43b280ef0dfa010c71881331cfa037c74a8997006202040418e831d1a0284083c61913b5037e37e80151cf206c400b8e8b09fa1d942e4824701a102860588e7b002e3a2c00a8e7901de0d741b98e87064a1c4c05087ce80871bf402140db8c32319a021c0151cf21d940d8804281a31e2c53d840e8163005c74580151cf21d9403f8e850dfa02c474980bf89422a1a058c0df1d0e00ac01280bf016200540b18b07002e3a2c068849b1d1a18fc2ef40d181be3a1c0158e8501b6009400a816300660074068831907660c0408340d19d0a1bf406840df9d0a02c474080151cf20c9406f40bf802a39e40588e81063e3a1406d80b11d02005c74580151cf2009401580bf092a245c06589f71c621b3473e40bf9d0a037c74386fd017e3a5400a8e79035201fc00b8e8b0eca03bc012802b05ca13d427e84fb1d263a440ed870f0d7e1edc313866681bf036c37e80b11d02034400b8e8b002a39e4012802b092a032c74780eb13ee38c45298e7c81b71bf405f8e9501623a0400a8163160e39e400b8e8b059e3a1c19280d1094212547498e8f0afe15ec26b907c817f02c474080151cf206a400b8e8b0eca172425180bf1d0a1bf420380df1c620c9406d8e86817f07e400a8e7901623a0418f80de816304bc0b180b1027e005473c8175059602fc743417580fe005473c81a90eca017c0b180b1027e117c7f080171d1603bc01882390632109417287131d1e13d427d8e9302d31edc748413f802e3a2c00a80310946128474a8e93059a08e417f8107820e135c2bf40b1827202c416580171d1600940158781019504e600b85d2825f1bf474240df802e3a2c25180d1802a39e403f81a901de1d9484c40b19d0e058c00b8e8b002a39e4012802b01620b34068849501963a3c4fb80eb06b1034600a801702c602c416681f91cf202fe0d4807f00be1d94077845f1fc202b483040b1960e14b42ec868b020d)) (q (ReplayFast.packedGroup 6 0x23d4589800509ea088c20685b90c2100560098e79000e03340078e31010201fc0598e831cf62b34424400d9d0a00540078e31001a094412280291cfe077c740400d800e03340078e31002639e474381af001a1784740400d802639e474381af001e38c402e8007019a003432b86f1004a3a240138039007e017e73f81df000e030c060800f1c62004406f4027802639e474381af001e38c402e8007019a00348234025801e38c40208026801b005474380131cf20204000800d1d06009473f81e100520e7c0134029800e03140078e31047609141188e80804f001c066800f00e238c2012ce87001e38c400680131cf206bc00380cd063a00a200ace87002a3a0401280271d1200440408e8303ce020c7468007018629cc73f800d0632004c73c81af019a003c7188e850053418413a8bf2804f3a14012807f1cf6003418c80131cf206bc003800f1c62004401389f71cfa0efc83091130e3606040498098804f003c2198e30804b004c73c81af001e38c418c90b11d090056009821d0669004e00a8007001e38c405a8e8b0a123a4421e8012802b003c71884510022050400380cd001e38c46588cad065a3a147ed829700ce0ad42d686af00523a02009c9f702c1001e00a80131d1e001c745800f154a38c200ac01500263a3c0038e8b001e38c40128e7903620402012c0131d1e001c745800f1c62142407a401580263a3c0078e31153a001c74583d9002a3a0c04480131d1e001c745806b1d0a0dd44e980cb1fb63a1c16480e0802b004c7478025000e3a2c74280ad1d020acc0078e31048a1bf446185b90866017a009c025000e3a2c0358e85015a3a04159800f1c62091437e8013010e032c1648e83002a230c2dc843900bd005600980071d1601ac04380cb059e0052009c0131d1a3a540038e8b004a3a140568e810566003c71882450dfa017432c85bd044e122c00ace87035e06cc0d28e791d2639f428881ea8027001c74584050b7202b40038e8b1d0a009c74380251d020acc0078e310dfa09dc27a8013002a39e2013c0071d160f84012806b001e38c474280ad1d021bf44e98e831fb610142dc8061110e3a2421b8e910a12284473c81b11d2500960038e8b004e009474a849f111500960038e8b00d6009c74a849f1d1a3a140568e8105661bf40078e31048a00940508e8713a6280413b40279d0a02b474082b30dfa003c7188245004a028474380071d1601ac48f4025800e3a2c0078e310022009c0a080158a1204ea003c011000e02ec01280bd09ea009c0a04007801e38c4008842b1d2203440038319002a39e40a085050296036c7494015800e02b409b4007815a3a0400a8e8f0b7e003c7188e85048a0acc11290750de21d043c680d10dfa10ac7488071000e1f642078e7d09ea052c73c81b10b263a4a068c0ad1d0216fc74282b3001e38c412286fd0022009405e84f502820c644b640bd81a2126c2508e8d017a3a4a068ce85015a3a04159800f1c62091437e85bf01a102f600a8e8f001e38c42108aab121e12f2012ce85015a3a040078024815b02f40568e8e817b02f41628e83059a3a5474286fd001e38c412e865901de39fc2e886090c1a3a344af874881df077c0078e31017a031c034801108723a2402d80df806e0f64228406180c21eb44af40bd80d2021c06540b5801e08fa056c00f1211018623884be802b1bcc007c0151d16003c03080b51d1d018600a85d2805321347434015802a01840758e8f00520dd200ac0151d2a3a1403080eb1d1e021c03280110b72175474082b3048e02b43ad8b130446074c0ea8e7f009a00dc014c3d9005102b600a8e951d0a17547408247056601840758e8f0cba04ba030c0151d2a3a140078087026639f403280cb055e0b3416482cf1d023a0c743824703b201842dc822316261d6c5bc82c280c304cc73e80151d2a0b3c74381a505923a0c0408e85059a3a041238061055e1bf400780ad1d1e1974120875b0eae2c4c32b84530926125c1928e8d1d2639e41f08376802b003c00a85b90b7a16ec7408e8b017a39fc52280c5074102f600a85bb1d1616f474085b9001e02f406281e9046502f600780150b7216ec1d08e8a815b03ac1d04015815a3a3c00a8e8b001e02d681789c2815b00542e9402988623a2200ac56d1d0a003c00a8e810a1604cc73e80291d2602b474381a5077e02f474784990cb218d40078e8f0cca20cc41881d6815b196431a800f010e04cc73e82cb172e08c47478665065e059424c80ac80531964043854b0c6a003c0998e7d00ca12940d380291d0e0b2c065823101d605947478665015b20cc1e181d68053129431c8240802b152c0998e7d00523a4c0d380ad1d0e3a1437e8659002a0902056c4a5026639f44ac8e84802b0184043806500221d6c3ab8b130fbe088c43f8e8d03a639fc1f0804d006d003e742823b010e04cc73e80650dfa003c74780eb002a032c15780ad1d2a02d41308e8100c216f41e180ef00520e74749875b212a129458987e30efd02d60568e950cb2021c032800f1d1e03ac06582af0dfa08ec0998e7d1cfe02d47408b75059608ac1e38e83054a0f0c0778081052217444208c150c76289a05ac659055e1bf40998e7d0b7a0754111845b16260a443ad8e8304820b1c74340ad826639f40438065001e3a3c07580cb059e3a1c0d283bf059a) (q (ReplayFast.packedGroup 6 0x1a0c344868f05220f24346868318561764058429186460de41648c1084eb1b5402d868d042a0a4413a832285230f2414883cf01ca0aa2148c2c703f109f61e781cb14cd09b616783b284c30bdc495421d871e087211cc239018a0b3457c41ed82aa16720d4c5f716b104de30081ec81f722ec62840e393e217ec5a8860713bd001e02681df04c20ff403c826d018a291400386af0182019413e900d05e60514148813720661e62003c1df009a09841368079018a2914357831901d6030411f819107fa01940d485cd18b60b5416b830705e6404c071869105460b4c2bf82e105b6219407d828902a612240038f3305a20b8e20f881c85a33bec7ca8a1705a10b8613082df847e0f3a16dc04d00f228dc1484007800e3bd210ec4e7021a087216bc04d03be098410b42d584c2013403c80eb0352316c0628a450b9a077c136823f07fa085c29186af01d6030403282f301c61a4414982d48353077c026826104da01e40628a45018201940d442d589a614a42bf859e85a7098402681df04da051441442d181ba0f0c45b825b0e5e19c41aa42c5891a0eba161c3491305001e7b98f711ef23dd47bb8f0f08c6001a160c6b10a3a2284343868f01c50aee4df8bc10bf22ed2158c6950d2e2f72071caf501c502fe03f80be85570aac1588b73069626da158c349068e2732155c9a315ee0d4c56b42918d5e0a4214dc11f06cd0a4617983388513022c0d58136850f0a1c58789a506a62b72143c28713c20d1c5c4428786960d244dc427d809a085a0d5c3e7053506a635781df0bb2085c2d6813683471b145ae41a1834206a40d181af1e01068613e81a103563ba213ecc071dc909e6104831684eb0f241e781cb03b509b603c80c50461099e82d819681f71a4418980fb07b9095e41e874e848f1a0c34685da848b09342f14241808a42bc863423f81d21d7a119c01b182d08be2578794844f0e5c40f42258bf626e2105cae5069626f2101c203041600da067c0cf0cbd088e38182a48443298c26c421f985a1b944be421d8c420c32100caaf11e231020fcc6830cf61a24347872683db23c455740ff81fe05020f5c68d0d061a2434781ed0e06276c2ed4103820605f20f4c69d0ee1047e089811f006d05c607681da820b04140b840b98abe02e20f3c69d101100fe356803e83c3157415541dda0a2087a0ecc6ad1511063e0c780ba83af189c3e341d58d8e19f4342864b0bbe3cdc615800a81cf039c2a941d38d3e220a0e3c627145106fe31782ac837b0e3c3fd41b985fa16ba0d9c5fb11f1039607287da835b189422141a580ae402a0c6c057043104e605681390e220dd20bbc681173505d6165823682e3046c3188c5282df1a5c41f416d8c6221ca0b5c13104e60af20b4c05b102e08620b2c6dd02ca2b841a78b1e82cb0d041a28b98827f15cc3d4413b989e315c31b8c5482730a2c2d58374826f01845d341358aba0d8a099c5970df504c61658238825f1bac79a41058c52314a080d00d0f0a04740ac40f987e6038207ac3f307e22e7a077c0ef12520dfc49340ef87120e0c4a1406b80d6293a070c6971179037e02c875481b7036459583c311b5035e02e82450566411a068c0c103a1033607d88a881870bcc14d8418817703e40bc405180a2028a05cc0b90176150c29c8c04817702e42ae80bb0a862f0a05dc0bb0172155c29180c30a8612a465e8c1e8187150c61840bb993202e605c85fb187d02e605c80bb0aba1f7405e85570aba28243498523089212a43ca8b7d0186204c3f940c3871e0e145519003168d02ee05d855d017b17ec5db40bb817a02ec2fd8c0c817b155c2fd8c228177148c254858b0bf614e45fb40b992f615744ad855712d212a44b384490a4631e44c085370b16258205ac8450d7502ce1ca8fa70c9a0f12058cb55016217ec2f78c3481632d546208b550d6902b601a828505160b2459340a18062007410a40998c5a3eba049c6c711bd0206317866680cf1914065406195aa1e1202fc2f3023a0c5201cc13d0a7a009c116822f0f0a00e4021c4d50822147201cc039005100fe2d684110bb100e602b804d02b900a601b81111051009e17987a2804b159c60140158c5e18c425f401385de0e3c0fe836f04de303c0c3830c802314e442c400f872211ba006c6c921ee0eba003c54d03b9001623a8613118100060098e79001e0cf42b6800713ee003c7188e850372000415a8e8705623a0c15b8e9505663a0405c8007019a03040078e31002232c465685d508260ca41988ce909ea2a4c28786f08003004c73c8007019a003c71880010176003400289f6801b004c73c800f06b100161ea80051d16003c718849709323a4c74a85d5016100160098e79000e003c24a89f706b100060078e310262009400680011d02001400380cd001e38c402e90470072010401f805f1d110016008808100fe3a0c73d8373204d000609a800d002639e400380cd001e38c402e8cab195e3a1400a83b500021bc437b86f9004e13c484a8e7d05c2068c06b8657072201fc2334001826a001c066800f1c6201c401280010009009e83a9063002639e4003800f1c6200440e387930e76010a00ac135001a00540028025800e004c73c81a31cfa27dc0d88e93001e38c42198e89143e10f474587311d2100167428135002639e400380cd001e38c402e90bb208e) (ReplayFast.packedGroup 6 0xbd416b41b383660b520f5c67b03d50a8e2af82a2842f1a4c15840ff865603fa0f0c4d103c104e6053813880731ab401c40298052085a02ec05d208d035e06c80d683a71a840e940db84b2036a059c37f0165110e07684de8417082c55b441987d61a042ef43bf8d5a1a341df8324882b276c2ee43d58fae403216ec69f01be0b743aa42c5818e0b121dfc4110bc50e8e2608488860304845488b56824f049c180831687430c94197803105a50b5e16b8864872b083450c436f829e16821b5c8b104d10d3659b8aef17b228cc51c8b6a8417082c1a2886284172b7c1a78a6c824709ac1348b1505960f2208ac123041a081408a41239e6a0c5c0918324822b0c9408a831283930d3c56b411b9502082a085c3bf07920e8c333400f8d66042c05885fb021617bc1a6839500be2c24007811b03920daa08dc5fb021617bc619805f16120d341ca8a4b001e1a4c08d8b4b05e207bc881836e872b017c0d9833381e2082458b400f801e17bc2fd834d0216017c58480b906d5003e19985ef0bf6042c3498bd712d6292c5d883ef18661b045d883d5001d0e4e019832e866718b42f785fb0216017c0438b0906920f5c1e783c90cc20b3c199866686df17ec085836b86920f5a1a6c10b0bde17ec02f8b09068a2ab20c1c183114908ae606856717ed089619281270625042e085819b80be17ec14e410b821602e411585fb06d504de1b7853282170e7435b810b0bf60fe402f86b3026e10641ca413780be0e4c56e834f082a29aa085c5fb044a066c1d0813706d6042c67287c110ca04241a48693069a28944a884c5072220fa085c5fb044a0dac02f88cd0d260d245128b8502162ca2112c19b08860bd413d82250db1110e02f83b987720f221b5c05f162108ae1a28b8c844b21940c783ce826f089409b85fb00be1acc04386010886038c5868209167a0c5c79a811d064a0d240ec8b8704560daa221c225026e17ec02f86b307f2106614384158d3e082459e80f103d63cd2207c3ef176504de11285fb026e13a21cac34515b104de02f83f9026d0e4e02f8607134908960cd822500be021c1ca85fb0c022c44621839307730eb41e790230766191c1bb439387920d245c5419b833617ec27485fb0726017c3498415157a29ac4ff840f02160ee220ac5fb0726103c02f8693068a282c5858a471595103e043840c833717ec02f83c9033508962078224867b0cf42ed440f87261acc02f8693010e181c2fd840f13ba262408589af050e10360bd8328844b0f242068224881f017c2fd89a4881b017c540440b80be181c42d44098d8227ba203c925071626f21fcc3cf0103021c417808107ef05c41e443dd896e032a1ebc5ef17050f566048c3281df03bc1ea83850722284a1e9c0350042085202fc05f0bf617bc61c43a382e20f3a1b6c087138e032a172c6d10ccd049e09383a280bf017c1e9411f8aba0b941be836307ee047a172c55d09a20b9408f83f906d90aa6153835905510f561c580ee87a7181c2fd89e2866f31bc1be42258c0e089202fc39d066e017a1dfc6d50cc10ef6345850d129d0cde116813d0f4627f419b8b45048e191c1d743b98bf629da19bc08f010e0cdc03b83a901950e9e2ed85dd0b5a3f6a1cfc5fb17bd017e1ce8087066e017c1d4839e80bf17ec02f4337845a1abc0438337048e191c1cfc0cb00ee023a02fc4e9045a1abc17f80870d3e0bcc02f839f066d0e762fd839c8747045c01b40c38d5e08b417f869f00be030a17fc2ff16410e3e1c5838f15050e863608c3e873f0cf4006894f0f322c0a1cec6011885017e106805e872f0bcc80682e91e690e5643282f51e6a0814106869f0d920ce6066811106710de626a833886ef1984332862d0df50dce08c815a86e318b444d436f869225121b2c55910f10d7e32480ca86b3014c10b40c980b60b9205cc121019202e21aac0c503a10916345868f0489019603284ac85830194160428980ca0a2214dc0650535069603281a484070194101411f80ca047a0b8c06502e100e603280388053019401440cd80ca033219ec06512210ce6032893681870194061406780ca019a19ac06507b90cce032906a865f01945d341c180ca0702196c065153d0ca603283a6864b0194511430980ca1ae2180c06511690bf6032830085f701944e941db80ca076a174c0650a3d032e03280ca806f019401b42e580ca134a126c69f05e60932170c5ab14fd0b6e116802682ff01940bf42d782220b4e032863285a30fdc09a411580ca048c08a406987e6206a032c44700d2019443742a3824a1ffc347837c84fb18b43de4275824a2a4463142618d2e25fa11cc5831ded0326801892b062e09f480682f9047222d4064836a8473098480682750a861504495868f03c208e413a900d20060f3c1e4815504d208ac1d94239816208e41e7815504d102e6151892b0d1e048418b80b905a20d7a05cc2a304ea0484495868f0d061a343448261062e400c34e86d50aba085401082d301710b5616a85f30bfe30da16ac9e10bd2279a169c45905210b4602d86e8854724ac3419017024209e4151882f01c50a8e1518121201a400c1b542a3859e0f2213ec121201a400c1cc4275824240345f8856f02420c5c495868f06ce016c035837d0aba1b5480187fd05f22d5c341901704c21a74539827d054609e413a42a38d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x89c09381e11592040c033804d0aee3c547718ebf030e2602033c53900ce01ac2bd8516844f034411342e9830e25f207fc12106260be43468ba3041a081401483ad001e0ba429c839d03d2071c0bd80ff04ee050419288cd0bce2362192c62715fa055c808818e85d30c4c34686830d121a3c34f837d00ce1b5407f829085c319a433685a502de2f8a16fc3910712255216ec425083e3dfa160cbe503de2ce2151cf8b1cd2109c7c3427d919e0b9c571422b8d2a17dc27580f50ae216da10ac8d90bd223320f4c7ad0b56075c3218aba838f189c0e3832283cb05e447541dd97ee442c606413d827a00920eccae701c22faa0dcc4570ef9060e2d8832682e32f6c3cf8c0a827b04f40b885e5045505c6609856717f504f661385e5184501366188c1f0ace3012025c04b062d00ee15282ad0c561c9a014c029007620d4806403b807605c4014403b805204f4003804d0ade00ec800818306260c940ec80b0830720d4014413d90d200a209cc6830d1e045e2bd8520816f103c5ed406197a20fbc5d54029a04600a201bc7b3149900a60148689062619f4343803b079e05440a18ce6805300ec80080b707f200dc3c280b7040e045c318882d00761ac417980610d3e02e43aa801700521e5a00bc085002e2032014c2f30d3e1c6401440b7807600dc35882f300c240343c281170d3e04e40c1813d079e07a40a881430eaa02dc017837505b904f601b803b0d620bcc030900d0f0a045c34f820501721d5409e81b9010a022c06083a283731ac4066888f19cd005e04580c1002e12220c1c159004d04e601b82f300c21e1401d869f07aa056410a8b2f077a06e201bc117006e18b413e856f021500de0c180b9006e06fc09c833b01c504e60ee805707be04e20eec56f1e6a0b040df8139911e077201bc1170ade060c01d8411006e0c5c43283130d1a0bdc1608325041e014c15184110912077428481570396319c1af813913f500de01d818301720b7c02b83df037e0c3c02b803708221a7c174821503ca141c0ee42df8076104419c42a3908e119a01bc69f04d6015c1878205006e173c134418380760f3c2bd82e0822f00ec194878503060cfc3cb803b054612ec1948785201a01840c1811705e61a7c01387d10a020b7a08bc2f30d621a7c3cc84cf022e06941ba82330fa22cbc28481dc867f0bcc01d86b10d3e1e641ea8374830700ec19486b105e6018415184bb0d3e02e43c781828653115419443399e6a0474192433187f6060a194c2a301720ca419883390677122c18b433989760fec1b5826905960f1c0a881dc86630ca42b780b9054612ec01d8331062e0c4c10683fb064a10440c143318ade00ec34f826b00ae0c3c102833886530a8c07142e185c20c4c347868317fd0b860a181510a310b0622d806a854700ec34f83cf0792072c1608785201a01841798027027a0ea40a884bd016e168c5e2822d14ce1b5415142c185820f3c1e483b3059e1bec33242c18792123420640b78d620cec0ef82c1019a1e6405b42df91661cac0eec1dd088210d421d8e6c85bb28b41e688e8831f0b740c7842108663e1216ecf7f1cc2109c7bd40378fe20de401b41e78d8e16ac0f342a38126283a064c26d07f608cc3948125054603241be41dd83ba10c421c8e7684db157c2b083fa844b0fdc1e741958c860b820c7ce630836399a01dc0b9007503fe22d808b07b60892033ca9106cd00ee0338317106a00ea033c03b00ce03fc0c7417b8116115c1d040ff88ee05c405880770412081400385ab01fe15bc0bd835f155105ee2d583c90652105c0ed83268077019c1358067031e1a7c10282dd0c4e024c1e7902302f60cc401d8a670cce09b40a8829708fa065216ec067040a09a413682dd08c615bc0e583c90596032a16ec20504da023c058426d8f763fec22e41958a5228b2033c2df00cd02065d68bc117ce202c616406780ce06541e7406784da00ec088811d031e189c1e781cb01020b74033802d04290cc6313864303ae11cc33142dd96820932164c2c9050909b622a80e2849b0edc19f808b02fd091e0a7831683bb3e5421f8e6e831f117c0c78171906a408c1e783c9201a21942b7817104da19920b8c17106ed063e0c783cf04d606560e58f350f0a09ec1cc868306221a24347869f03660f2429781db048d063e22f803b061e12545b2902307920f3c102819502a209a40ee86bd0a52063c22e8331049a0b74516418f879e0c3c5b2808f0772063c36c403b86261a0c188803b039a151c23a403b80760f2a24ac45f079e054435e8057010205644378493801e27d2239c473097911d680684748493124c12182491cb9124e72a82591ea10b9e173831f06363be2173c9391ead01c617386f500e10b7e16f88688917081422e446788ce0f1a23acb5f02b911be2958c5488cf40d42604463a046151c3e9445f801e11540fcc1f918ad03fe80682f30d5e43f201dc31301fe055a000c03d0076000222ec26902620f2222dc05900b60c5a22ac6bd06221a0c447831288a717b42fb8c38804b009461744518d1a0faa227cb3704de28ca225c26f146907e62fb8c44837f211c1e74025804a3072051c1f9014606fa223c3bb04e10396072816086f7155c0908a9106f90cae05d837a85af2dac5b88cdb16c10b561928f3483f318bc06281f9054d074e34d81d28563) (ReplayFast.packedGroup 6 0x45205ec4bb0192005a024c04915d502de2d68418806f005401b80a382320d4201bc0150232022c08a83db006e005c25e86fb00ee058201bc015011604541ed82750a8e00a400a89310d0604640e1808b022a0f6c1f38021075a00dc04c818f11821bec13381388133053408b4067871624ba030c0bd178500ee1cf8bea802f31f41718f95084a3e4a00ac015091a00a4158803305ea079200ac01716ca1a0c188801700c22d943448365002e082400a862f14d10056030801701622d9434186890d1e09e4104869f14d20054033803a802b1b5406287b1002a054c1b740678f7e09aa030c01704f208245d18b650d061a3c01483ad00c2019c07880990146003c38180a904c6054c0a28ce681470e540bd81d706650266014803680cf005c5b2868900c200a443c83950c62008c1d0820917460eb401b8067001e02a404c82f70412028c058863100461a34347820908220efc1f58479044502a62a385290aee01347c740a38c62276c1534067802e08241ca806116ca1a2443c863100460e84346868f02f606e459380670133120c156406787d6104c1324061802e08245d18b6504f200a41d6839500c2003c0518a8507f612ec5028f7f01022eb40a8821f1e45018600b82090c5629a201bc1271509005e00b893d006e005c01483ad0d3e019c04c84b300c218b4005800f0faa2a1486e821080cf019c01480a901a23112054c029002e0c041fd8067072a02a41d682150bf617a41938eb917762944048897480cf00a400b8301042e00dc0f4809307f6019a049c00f150a02da033c029001e2a141ca801706020eb41938087074200d414580671ebd01ae3fb88f701f1019e0078a30806f005c01b893d01610186180839502f6061406f83a1040a16c40c34037802e019c014806100d6003c00b8301042e2a1405b8301042e2ba407787f70d46003c542803703e231543a985f717d100de10b8f3505d603ec0d481ef006d01ae1ca817b0b56037c102818680c3005c49e806080cf1514149406180c200a414e8c4480c3018435e80b1002e01841bd829307f601ac0f88029072a02a407783ad15ce019c049811d0626040c07f853107e63ae47708f110bee0ba208ec1f115ce08ac33686950fee1e840848853023901ae01480610526005c1bd869501de0c5c0848ae70fee1e8403580ff0a620fcc27284c7183d03fe07f8af2823b17ec40c40ff80521f045f54093950a14c441d406b87f603bc1d6806b150a0c9c7c040618052005c2a285410a4603bc03081f100ce17ec0d140678bf608ac193866d14aa2062030c029002e15142a0852301de0c5c084806b064e076200bc02901de0eb40338061002e2ba435e83112002148c34186a706263cd408481f1154e024c46680ff0fee13bc3d08623069a05bc3cf88fe812703bc57486950fee1a8c04940ff8d2e36a42278bd8812717a417086db17c5005e03080670126037c102820d002e05ec188867f038d037e36383171e6a047434786830d1a03fa049c0930d7a0182049c0610126086c102820d065e2084188409380c214fc09b806707f600a434f80330042024c05480df1ff60a5c25d83ad02fa04f40c7815302aa0534003836105ba08e449d413d875a12ec0c785e902a605541b0897681bf00a41d68137004202a406f80610d3e019c049853f0a4603bc18b8109027a05c434b8bde82e31fdc3d082d702e225bc1178c22827b15dc01483ad07f63fec09e8f4b0aee16d409e8f82843719bc79a4137826e0182049c563012504de0148ffb042903e65f28bbd0dde2ff205bcb4d161e30f4178822680c303e40f8802900ce03bc09b80610346085c62a87f7188a1a8c3a98bea80c304dc03080f9041a081405b817b038e16c448d832e816f04dc0148a8500ce018407c820d040a0eb405b82c1043502de07c806707f601840f48029026e2a141068205075a02dc34685b106260cbc1ba8153018212f40c740b7826e00a403380f915920fec03081e9150a083410283ad038e170420283a1006605f462280b7064e17a40c78eb912ea055451042c18b62021c197421b87f607a410281c7080a02dc63e8f8108623e2a09bc02900c2003c0f480d081bf1b14660894d166a024450e40d18bf617bc1eb8349161102de25e80c500ee0daa030c1f9005203e403383ad001e049c00b80d109760fec09b8f811f1617ec05b84af00c1005e363820d040a1a7c0bd8629030e1a3433f85b10626037c00b832e830f18a43be82c90645034603385470052003c09383fb097603442d580b081a300a400786c7075a1a7c06883130a0e054c0c740d181f22b24014800f075a0c3c08185fb01a205541b0896e81a308341028029031e14247f5815701a20d541d082850306104432840f9830e3cd417b868d0d060bac344868f062e047408881090052019c07782c1042e0c9454281a30436078462a8227120603e210dc029150a047408883ad038e03fc7f5832d188a0c9c7bd8f81085614a410d8e60864f0fc41f98ba0864b00a41d6800f038e03fc7f5832d024e04dc7c3841f1f010b0618b810900ce07e401480ef026e01aa113cb4d03de29320f0c2c11469061e18b815304d5049e2fd88cc80d72b9c03540ff8d3e05ec314829080d71a4c3fb87a10bf618040b8406780520eb40908ba306260814106868f0d060be407f9017150a)) (q (ReplayFast.packedGroup 6 0x48a050c0150281024e1fa8092809b01342fd81dc81130054105406b83fa0bbc1c0826f141a1f0c3e587430c3e111c1b440399cc6108c7334037818a12f2017c38f01be2542013c11711ce29e200bd0dd159209aa00ac7bb002a017c622401581e6029c01380150f0a00e40634015814e404c01382f30f76017c0838015201a0e5c0908785006a005c01481150c5e03e4352802f065602ec13f828d0612199a017c1f1005e1a54502808100d6169c2374027814e1a7c09380a1201a1e141078207006e03341cb884f004e031c48a9110806f029c0508785201a042408a87bb024e0bcc34f803700be041c3579013072e048407c85ad13ea32fc2bb804d04be096c04486c90f32253c0038e5e81130a7c34a802f201e1fdc3d587a1011214a427140a1814e03fc00ac0a72026045409387bb0d3e00dc02f81070d5e04f40f880a107a600543648865034a03ec0bb89f5028a21ba00ac7bb00be005401b86950346028c52f84ef16ba187c138825b13e9028e35787bb00be028c62a413d8f0a029a093c029014d02264ae80891671029e3dd803700be029c2ff899a814f1eec01b880f13d61eec01b80e307f200dc3dd80e3014e017c01b87bb0bfe263c09389b282732ddc6444137946a043449740a783661abc3d680a710f9049e4f682ef0d2a201a092c5251391047634a8092822f0dfc1c08a8a82031cdc1ff836681e7017c0794037810e00da047c08f14060e0c53c408f871a0e0450d403780be04543dd80370d5e08b404782ff00ea01dc0808647019504563dd81148127024c334866b0f9216da08ac5f700be315a083c7bb00be00da081c22d165d0406357822d067903fe01380fb800a0402051c1d704ee028a07cc6c70356075a04ec6291fb20c8c3be809d00c903d60a98155129103c601a88d081df1ca45d740df871e0e1c49940d181a20d140e440d194fa0d2453240cf8c4e200a064c1fd01223aaa063c0050f2d030e26882d0817b0e2c12b409f813e1c2205bc4cf0a720a6a056c6c5136902a60dd80ce814b05040ae40a38c4e065204fc0050d3e1c7a04cc53910bd022e5b18b9508922dea011c921070a26b2006c2c31309001634f8023001a1b2424682f5000a1abc1168b2f201a1e1407b8205066a0b4c1448799016d0036011800505b6008c014869f000a0bcc357822d10a20b1400683af01860b3c122402f805e25541c28b2c81132f245e6816717a501266f383bb1b9d008e00287bb00460122040c6950e0900be1c5837f1295006e00d802f0802123a033c00702b9008e02f8004802f1b0c60f401585be28ac16f806680171c0c20a400987620af2002c01519ca00544988005002a156c17c8119038a409c0cc4005802a339400a80d100120014011800b16ca03c40f583328017005400480a3000a008c007801707b2002c024c0371889005e01a828b0052003c1d6827501462a146228017007e00de2f48c4e802f14a42a38f81002e3d8a011c6270b62008c1918b6506660f84296401787e6005a011c021006600d45938627049a0a1406288d68013005400480a30161005e5f2844b167100260028009164e003c7fd81f8801714b44984009801600241ec801504ea00a400b83ad0046114c6214023897617dc2f48bb901ea30942548f7e802f00a410a400b80120f941ec801504ea022c0028029075a104425d800b001e3fec2948547150a02047c5400b804200cc01a832303061b543158285018a02940644009802a005c01483ad0012002c011869f006d008e0048015004624c201bc26d07f6049413c85c480471a3c2284009800a0fa40044017804200142d88017064618ac0c180a7006a0a1436a8015018a029413480bd02aa44d200bc0050b620026004880507b612ec01483ad042a0b747bd84311f0900261ed83e7002a09d425d8331002e151c49886830131001601483ad002a0014045800b001215843a2811507b209d401b83710052003c1d6864b08223fec54280a880130054002808b00520eb404f8115005a0224004823d0e8a1b5401180ad001e01247fd891311de234c42e88af0dda2272056c7450112031c36a876f03ae0dd204fc015000a022c01a83d907ca08f413a809f015a037c35e83110d062bec18940df806a276c0788029001e2a1401a89db07b200841d68a051efa3d7c05484110d7e12f40528f7f1d723db42328295145d02b60e181c6813f001404f8ffb20020a5a04fc015000a0f6413a8029075a027c007864b150a1044054409f802a046401081c30d3e001404583e507c600a41d6800b12621a0c14886d5132a0f6413a80b1005e1044324854712e607041b9408b81160f8408a409389d6038452a857109b900de3148561091e027c08a85b1015a06e2002c029075a00140058015006e158444d8093090a24c408c82f90339024e00a893102321a3c3468cc907d60452002c037002a037c00282a10cfa0c42002c0150116045401a8107006e037c078802908ae003c1ed8275006615841d68a85126204641758217033a0784049800507e60b747bd40df802a022c08a84570066193c16680df03aa226a06fc56108f6032608c819c809304540638652806f00dc00a89310d1e1a3402480c901bd012600a803712621a340e1868f0232037c1fd823304da40142268973009209a40ab82cd0381037e1f580d1810e) (ReplayFast.packedGroup 6 0x4c600a81df00be19dc33d869b0da209cc5df813102d611741db800f0276058a09bc5fb0b51017e0ba805f190e10fc6e4405f82ea017c09b86590cba38942ea8165885a382a09bc05f02ea097434e8171085a10fc7058df907be17541fd846d00b638942308ccf026e35fa02fc1750d3a326c32e805f047605c42128c8f19260fec23683df0baa1184634805b194e31ec09bc2b70481017e0ba8c9b0cba1b4c368869f13e6094c63d81df07fa04dc109805b092231a41548c8f17da11a402f8164831b03b417d418b859631fa0c4c5d50d5608f20c3c3cf027d061634e8a070311060e0fe8a8a82eb1a6c34f817f02e904e634d80b081e3016c34e86d10d3e084c07887cd0806120409c413b8cee1a6c3688273076e04ea0bfd023037d05ee34d869d0d3e01f20bbc69b0d3a1a7c3ce88fd07ea014a0bac01f0bee1e72036c06d02e705cc5628c9282e7107c2168c8e82e310e40b7c4311935059e05d8d8082cb1a6c15d4163950a37b20aec31d15c5056634d804c827f1a6c34f811a827b1a6c34f855480b301641ef41218ab2006a06bc1b1024100ae34e81e3005606341b3407b80f6035a02ec07b00b9049e03d8b68824301ec4cb401980f60062082c07b0961040604189f481cb2e7463940b7926233944cc408981120b54103832e8113083c50c4083816e020c1a5808901ca040409040e5820a0392090c9470215041605b80891ff600a42f98605156902de05b81018052039604183470bfe2e2a05bc08301120d2c05b8ffb158502de0418089068e08ec00a80b702ea0f2454640b7810602241a380b704760fe4109824a816f17fc5414099925a405a044c343010700542ff8b1080ff020c4ea801515fe01fc1a18aa280ff020c4ea802900fd020e0418c1f181a17a41d24083800a2a8c00a8ca480ff0d1c5be407d8f3a0fcc47e407b802a01fc03e807b069e0d4c4338005104d01fe03d834900fb01f4014801500f617ec44a834510f501f603d801500fa2224435834b000a20aa03ec07b002a0d14444407b80fa01fc4428005107201ec1a388c480ff01f403d8341118901f600a889e80f701ec49e891880f723ec48c802911e61af42a1807b2002148c34d807f010601f404c87b50c3a188c0728193016e040446a87ed037a0224629881082031af42a188dd099a400435e854301321ed43118193016e18743d787a100fe01f40de869b18b2336c40a81051195039604c87af0f4221d443884cd18b221ea05bc0990f5e1e8445384c718b222aa04cc07f01061f9c7d188d4811340041f788c8807333dc675865b19fd00860728535099e14e404c802102c2013c08083d90af6145c42b8683062602242f4879c804314d4802802101d20742010c535200a0d5480880990e5208cc29c8127016e005426783b102f215ec010810107b2145c42b8683062623ac04485e9119a00e205bd0050f7e14e405b80e58242046a05bc0e50131008629c84cf00420cdc05b86d50d9504e689082ac805f1ee42fd802e826f077c1ac4127824e130a097cb19068627a2091c5e91621027e00281228057016c04f401d828200c4015801d0725049e018802b023e0352091c0150555046e00a813e822f00543fc411581da21b2085c5eb157d041e00a81ac81f31b5408540bd802a264a05ac0150169022e5508a9b01162a3a049c5a70101022e2a88abc80df003c04581ad04421124270405781f229c2029c0150441014636b867b0579012600a89e50791007e00a81648013002400f80491492014c0288e6880a70024006801f009229247ab8f6f00a6233c4de405381b20acc0a187071df201bc7894051801200340a78145119e0b9c4d04049801a09240248009001a05141738ae4809300240068249029e233a00fc009001a007c7b78f51063626a4004801f1ede00347a8831b10ca09240a788cf15c9007e0048b9302c6219408482f5001a0144121801f0776012446783c30782378c0a18aed05ce062c48e401f90ca09ec02b80090fde00344d082e70eda007c35489ba80a3219413d805700121fbc1ae8307001a3d5c1dd82b500a6007c02840538d66014c004800d1eae0b9c77881af07361ddc338835680a71aa43b6405193762b8c124814505cd007e140800e8013003438b83ad0ff209ec004875f049100263fc83ad10ca044417a89312006042413d805703e20b1438b811b124a101c4e489f5003e0bec004401f8d2e26f41d682c7059e23ac0b1801f0812098405e89cf0a76276200fc69702fe267c4f1809313810036006801f025e1fe200fc115001b045c5f6801f173a2e94166800d0506124a006c11717da200408387ef1492007c7b78f63001a0a5475e805302b1007e40089f9022e2fb408387ef149228f400f8231018a0034152817300a20c5a006c00d131d007e412801f006a0b5208bc11704b62fb440081070fde3dbc54285fb050d045e08b825904aa04547a24117822e0a4c11a8237003e031403c41179cba093c724811585262e92083c3ad0fc209ea051cffb014503fe55f838116b103ee14c80a8819b001411f824680730a8c066803880130bd400440f9927e043457840d1802a034454d8a6115ed03ce11e8035057d037e00a8200819b10f42158f84818f04dc50140bb8bfa02ec0fb81fb140502ee4f081f71499029e09c8b771269028e35e83cf02aa))) (q (q (ReplayFast.packedGroup 6 0x1941fd8055059a014407a809d12462b4409e8b1b14e201ac5714057803600640e286d303321a6c34f869d204623f40228001101e01dc33a86d102b6076c07e806500a2409a00cc01b0d361a7c34e902311fa0114000880f00ee01d400a86730cf201b406a83df025200640aa81490a3a03442938cfb1a4e015c18e81db1bc9006634e869f0d36006c8118015003222b402b869b0d3e2c0200cc69d00021a7c34d801b2046203c03a806d08020f4406a812907be005447e879d02f616046758ce319e603741e1806315c62a2c4aa82ed00fa148c29e814d043a034466e81ff03ea04b445b84f1003101f62148cfa80db006c34d869f0d3a408c47e80450002203c03b817b1b7a01646ab83c3115a33c40a2805f83b600b202cc00102aa053c03e40458d3a1b440908a750466074a00dc69b0036000434f8155079e046a016c0150d3636f46ab8d1b1bb20f0c0ae401b802a000434d869d0d3e006c03b802d008a02f2016c001003601dc00a869b0d3e00b42fd879d008b2594022402d8002006c03b802d010a011434d869d0d3e05ec3ce8dfd0bee0fec02c801e805b000400d80750cee19cc34d869d0da21a7c669802d055a001c02f817b0f3a37f42f483df0bbe313a02fc6d10756000400d8077008b076c1e4402d9b9a0054000869b0d3e00b46c08299140604f418583cf029e33ea016c69d0d3e043c10c8401005a37f4218817b044a388200dc08300021a6c34e86d10d3e0644463840b055a29640b3400380021a7426d400180061104001805f0d361a7434f8165003631c400084b302c631b409880bc8003006c63880030002017c34d869d07f6323c20e8a0519261cfc48681d7001d006e0b2812b0006148c0af801500021b4c34d869d0da21a7c2ca81150a5202f4299801b08860f2418f818a8007000c64f804502e6000c64f80010d3a03540368c710a0a0282036c0030d3a1b4436983fb0036327c0228c9300c6321c02f86550cce19842388481096e325c63481db0936034c64581af024d016624082e480071a740018439008a37346fe83fb08da0f642308cd30fd2097407d8d80808b000402f80330b220b92019c69b0d3a140c2a340038d3a000c1fd806c800701b4230869d0d3e10b46e081650902331c00180a9051e0a640b48d788007370411d825101e235e2000c00302ca017c368801511c60004112866080031a6c34f869d11fa017c0198003008a00041fd80590296050c03ecdfd19e201c6293808c80b336f470086d30d361a7434f8d57034e0f0c02c8cf1028e166c05e8dfc80b31a7c34d879d01061a7401e81cf030205ba000c05f02ca00cc00180450da61a6c34e869f096602f40008dd31b7a37340a380d508e212040a58dc5033e041c0bc854d1a6d000634e869b0d3e059402f84b3017a12dc0198003008a020c02c800101ee051c6fe8e291aca120409481a70786334c0c086fe80030594019800301061a7c02f8045096e12cc34e869b017a016400a88e302c2151c28483dd00e200f4000848119e101c6157865501b610b46ad405981b211840a581431bfa33ec0e88481007a2c940c0809519a501160bd8041002a238c0418655076a0f3c0e5814b008a01c415790c0808b10dc6e640038066059402f86550ce619e402284f50a362b4c02c80030082020c29e809702f60ed41e483cf039606340a880cb055e0b2c0388d111b1633ac6d281b11532212c3c9407181b201c2001c165006619cc33c80450a362b4c02c84f500fa36f406c8083002a346c0d880af1b26062470282b7094a035c001805c80fb0114569869b0d3a1a7c1ec87e904d6102c08040598d3a374c041805908c210e4700846d07b21fa466b80fb1b05016634e83fb0266016470040458066059402f804500fa38a40528e130d361a742a3842109660fec70040a58d361a743a882970a8e09dc70081d70966003c502407d808a00cc2158e130ea210dc70040458066011403e80a50856347a052c751086e346a03ec04502ca017c03e8d26808b00cc0b2805f0da206c402284f909fa005403e8dcd1c1e02bc6ce80f30cc101f634d869d0a8e1a6c34e869f0966408c2cb83fb02ee1e746de8d57078630ea022c15920461a6c34f80d080671b4c339869b0d3a1a7c33c8ca3006631c40228c9f0a3613e4294859b039a0342022c165008a017c34d869d0a8e12cc2cb83fb191e01661e78176808b00cc651816515a614f427a8c7103621a6c34e869f012e016463b81510df631b42308a990e2a1c6c62f9059008a323c03e80ed01060f240c680cb19060b2c3bd8c7e808b321c34e846d07b21fa4634804518f50166643869b0d3a1a7c0da83c3079e055c5b7879d07e60164647403399460594369869b0d3e05ac64f803309ea02346368131028631dc2cd8585016900ce0b28ca3006631b4098813e806705ac64f80150212023405284f700663f6c649416b828e052c1e7816a82df17ec456416b8d3e1a6c3ce869d11fa17d463686d30bf60fcc4568c8f0aca067a0b2c2e500bd058e34d869d011a13d4294413182860f3a02fc13100be098c34e816302ca323c0ba8c9b0fd20f642128c9282cb05d40b7816382ea10fc0b181711bf1058e0ba843f02ca1a7402f813107b21fa413141318d36038a02fc69b00be17c4098826a827704ec16c801e82771a6c34f81831711) (ReplayFast.packedGroup 6 0x402a808b00360fe402680070f360fcc0078529003e22342e384ed005601da000c08b0002008481189028003015404583f909ea005c000902d00360134003879b00ca017c01980450fee13bc3b0861f0c46004c016802b819e0062010c4f5003f0154045800707e60fe400b902d003601341da80e1012a047452a804703fa07cc26484cb00ea04143b38070802f01f40008050801f408c045400180720054012800f0002007c00b400f8d8601fa000c01700020c1c007803a803f007c00b8699060e021404787f6803f0bb402440178036311a000c5390001004601680770125000622280070bee021c267804f000a00041f683f1026a0d8c03580f900a500062228015009200842228019000e17dc04384cf002200b40f380010aba030c19b82fd03d20152000c04f000a133c010844500321ab4363802b000e17dc8028017003e042c035813700b201a4064809100023abc21d8eb0803f111400c864303ae00fc22c4011809e00140108445000e17dc043805b00b200d400f83410022015a00fc4450042001c2fb8059099e04d40008c60802303e42228019005e010c02780050042007c00880ef028a09aa02dc445000e169c3608021009e001402680370101013e222806280431114043804f01c600841fc80c30112203a027c4450032021c02788930186047c089820304520992027c445000e17dc0108054809b02340428039a05a013201bc1fd188d00be26783370155009e2938260801f311c086803880030004003800b8bee0152000c0630002013c02d826a8003027c000809b010e0ffc380803f0c8e002c2bd802e801712e40654001813e02740738063000a026c25383ed0ea200042ab80070f4e130c394832d03ae00b4005800f00da01fa005c1d700ee00b40028655004e002c050807e8003026c031809f002a027407380050caa129c1f68037000201f401383b3000e1e9c2618729065a0c140be81d700fe0a3401680a18b4e0014036876b0101000604f809b00c602742538007000a0fb42618729065a075c03f802d0d2a01b41fc8000813f026c23f84b706d902760318005013d01b62d386c3010a0204275806d0aea11aa04dccb30031025e1a08ab880130014004400d802a0032021c6ad0085009e013809680e3020c038408f8ec20c340fe800680df03ac03783110d7a1a0c0a9875f062a045a037c8230d79009e01383f9011901b603681fd00dd00861fc80208117006c08d40638106018a026cce5023500be267853910ad006604785e9000d000604f80010f4e008401686c1005e13b4305804d0116006403f802d099a027404d409fa05a046a04ec4cd070e3eec0304007800e311200dc0070035026e0038cc2812f001c07f408b800e022a04ac007018d023e0038c4e804f001c013408d800e023a042c007014d01f600381a280ef001c65f4075800e2202038c00706b501be0038a2e80db001c547406b800e2f02034c00712f901960038a9680c7001c4fa405f800e28d202cc00714b5015e0038a2a80ab001c62b4051800e3012024c007164501160038b388073001c4c04035800e280a019c00712b900b60038c54804b297c003c015000d00062ae8000803f14e43c4401b800a040200cc09f01a10006000816c801f000464840078336001c2fd8c5c800f00a45c6400381062922000c01900021a6c34e86d10006198c0078007009e0f7c5e780b0801f000c00d852300021b4c217817b079e40740a7816319ed001e00c86d10006198c34d869f1bf238146de80250cb6408c00f4003802a006c000869b0d3a1a7c07580070006003c05e803902f623f4298807100b201146788d57028a0f0c68d802d01962b8c18f82cb1b25003e00c86d10cc205fa003c01b0a460004339869b0d3a19e4003803302f61fac1e740078002006433b86730d361b4400780070bb61984058400f803600d400784291b8100d600d84291af100ce00d84291be1009600d80010d361a7434f8163017a20d4678400f802a006c00c80010d361a74368869f009e0fec2008897164e0ab40c29023096a003c09d813c803700643688661003600040a68019000219dc339869b0d3e38ac0198dcc8037006400086770ce61a6c34f801b1c5637340128033816219642ec85db0006001c6fe8d810b6a037a012c0190da2198200dc01b00322f3c36886610271006e00d80330e62258c50885030b223f6c01a8019000219cc1d38007009206440124049a0461b443698487003219dc191867b0d361a7434f8103001e28140378df48037006436886610036000434d869f030e05547158dcd0cb205fc00f403982f636f2012c6d1055a1a6c34f80150106102c40789c5134e278405d804900d1006e00c80010d361b4434f8663004a006c27a815502a60f3c04d8039003d009600c86d10cc619cc36986791c56373428d85991c52388432d802480370004369869b0d3a07b42a340198036408c0cd80010d3e1a6c00d9023101e01dc03a869d11fa05ec00a86730cf2011400c81c500a2054c0a281db005a0f7c28e80d10196149c166827c80a3006c00c81c50d361a7c34e902311fa0114000880f00ee05ec36987c500ae0534028859d112e017a028c00100ae053400d8019038a1b4c3e2869b0d3e1a7481188fd008a203c03b879d02f6005433b86750da216440ed802d0196)) (q (ReplayFast.packedGroup 4 0x644e58bd50046009a004c003001e345c004800b001206d400d40098002007c0028003005202640078eef001221947658ee9010626f44d489b5139e27241908525098a3be40aa8e3b007a00842c684fe80430dfc2b5856900f60f1405987830572183c2c7805c8013000400f800f00063ba40028083013200a40a88009024a273a00fc083000a004c4ec401b8a46001c0af400b800206d4009800501060264014800b000e055c08481190032272c5ea802304c1006600289bd036e2492007c005010626a4009800301060c7c03f8577001e3d6200bc00501c900460148010802724f4000401180160eb2007c005139e00142b389d8800f001400380eb001d001e0028191000e046406680b7032d001e0028007001f1d7c0258078800f0004800857f0002003c0748099000a0054014859f0022001c5ea80830012149c4e54007802a00a400583ad000a001a008c0e9001e01cc060801502b605040188392801f03a40a9831302a6005400281910052002c1d687a500060d8404189248007002c0148015000a000a005c029002a0bd4672886502220792003c0030605000604580070016005400780190c5a1984323800119020e641ee8c60801f0064067800f07f20134003801300c20fc401b801080270fe4012400f8172000600385f70076) (q (ReplayFast.packedGroup 3 0x47fd8007171617a45c880078002005405180090632020c0028007025e17a44f14009810600544d440078002001c3dd80a2800f000c041899c8007005400090010022000a002cffb0001000e00e800100520014004800f001a000c0a883171ff62e92001c005010600240038bed0fde002c001801302ae391408c80171dd20abc2be82cd11da3cac78f8f2d03423c0406c84a5017e017479280410ea23c8a007c001000a002401480030026148c0078017018a15f400c81d1060601bc0af40198232019c4fc400f8002001404180990026272c2938bd4801700040da8005010602b400980990052001c0ab81090232) (ReplayFast.packedGroup 0 0x54002812300020d0400280030bd22aca002c001000a000c04b8b188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33173 : (runProg 6 (evenMask 217) (s33173,get4 s33173 0) p33173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h79 h88 h94 h100 h103 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33173 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3914,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z885,Z5204,Z885,Z885⟩,⟨(R (R Z1762 u100 100) u114 114),Z5814,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6618,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4305,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z5345,Z1058,Z1058⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z6888,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4688 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5490,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6168,Z2217,Z2217⟩,⟨Z3378,Z7298,Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R Z5056 u63 63) u127 127),Z652,Z652⟩,⟨(R u62 Z1507 62),(R (R Z5637 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2454,Z6386,Z2454,Z2454⟩,⟨Z3615,Z7772,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4120 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R Z5239 u109 109),Z938,Z938⟩,⟨(R u36 Z1822 36),(R Z5841 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2769,Z6674,Z2769,Z2769⟩⟩,⟨⟨Z294,(R (R Z4368 u63 63) u127 127),Z294,Z294⟩,⟨(R Z1102 u54 54),(R Z5395 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1995 7),Z6016,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4914,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1350 28),(R (R Z5507 u63 63) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2241,Z6208,Z2241,Z2241⟩,⟨Z3445,(R Z7440 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),Z5089,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u63 63),Z5715,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2506 u128 128),Z6440,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4201,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R Z5288 u109 109),Z973,Z973⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z5860 u114 114),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R Z2851 u63 63),Z6766,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4457,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6067,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7010,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4965 u63 63) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1395 28),(R Z5561 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u76 Z2281 76),Z6272,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3506,Z7506,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5147 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u28 Z1617 28),Z5750,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2625,(R Z6506 u88 88),Z2625,Z2625⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4250 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,Z5314,Z999,Z999⟩,⟨Z1924,(R Z5910 u88 88),Z1924,Z1924⟩,⟨(R (R (R Z2926 u88 88) u116 116) u128 128),Z6848,(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R (R Z2926 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4614,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,Z5440,Z1203,Z1203⟩,⟨(R Z2157 u46 46),Z6108,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3322,Z7137,Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5028 u63 63) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1455,(R Z5602 u114 114),Z1455,Z1455⟩,⟨(R u126 Z2394 126),Z6330,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z7654,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R Z5181 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),Z6584,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4060,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z901,Z5215,Z901,Z901⟩,⟨(R u36 Z1770 36),(R (R Z5823 u109 109) u114 114),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2719,Z6632,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4319,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,Z5349,Z1073,Z1073⟩,⟨Z1972,(R Z5988 u88 88),Z1972,Z1972⟩,⟨(R u121 Z2960 121),Z6893,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,Z4704,Z440,Z440⟩,⟨(R u28 Z1299 28),(R Z5494 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2224,Z6180,Z2224,Z2224⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z5067 u114 114),Z663,Z663⟩,⟨(R u62 Z1515 62),(R Z5641 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2472,Z6404,Z2472,Z2472⟩,⟨Z3645,Z7783,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z5243,Z947,Z947⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5848,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u126 Z2806 126),Z6690,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z298,(R Z4392 u109 109),Z298,Z298⟩,⟨(R (R Z1126 u88 88) u94 94),Z5401,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u36 Z2041 36),Z6028,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3047 121),Z6940,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z491,Z4924,Z491,Z491⟩,⟨Z1378,(R Z5515 u114 114),Z1378,Z1378⟩,⟨(R u36 Z2247 36),Z6220,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3456,Z7457,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5101 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1584,Z1584⟩,⟨(R u57 Z2518 57),Z6457,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4221 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),(R (R Z5297 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1879,(R (R Z5865 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2864,Z6802,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z328 71),Z4519,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5423 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z6076,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7037,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4975,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1401 28),(R (R Z5571 u63 63) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2306,Z6292,Z2306,Z2306⟩,⟨Z3522,Z7535,Z3522,Z3522⟩⟩,⟨⟨Z800,(R (R Z5156 u63 63) u127 127),Z800,Z800⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5759,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2632,(R Z6514 u88 88),Z2632,Z2632⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4256,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z5320,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z6852,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4628 u109 109) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1208,Z5462,Z1208,Z1208⟩,⟨Z2177,Z6124,Z2177,Z2177⟩,⟨Z3326,Z7193,Z3326,Z3326⟩⟩,⟨⟨Z615,(R (R Z5041 u63 63) u127 127),Z615,Z615⟩,⟨Z1469,Z5610,Z1469,Z1469⟩,⟨Z2406,Z6340,Z2406,Z2406⟩,⟨Z3583,Z7674,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5186 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6588,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4087,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z911,(R (R Z5221 u63 63) u127 127),Z911,Z911⟩,⟨Z1805,(R Z5829 u109 109),Z1805,Z1805⟩,⟨(R Z2744 u54 54),Z6640,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z267,(R Z4340 u109 109),Z267,Z267⟩,⟨Z1077,(R (R Z5372 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1976,Z6000,Z1976,Z1976⟩,⟨(R u121 Z2964 121),Z6897,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4711,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5498 u63 63) u114 114) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2233,(R Z6190 u88 88),Z2233,Z2233⟩,⟨Z3415,Z7362,Z3415,Z3415⟩⟩,⟨⟨Z680,(R (R Z5072 u63 63) u127 127),Z680,Z680⟩,⟨(R u62 Z1520 62),(R (R Z5646 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2485,Z6416,Z2485,Z2485⟩,⟨Z3666,Z7798,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4177,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,(R (R Z5267 u63 63) u127 127),Z964,Z964⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z5852 u63 63) u127 127),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u126 Z2818 126),Z6713,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4420 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5406 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,Z6032,Z2054,Z2054⟩,⟨(R u121 Z3060 121),Z6955,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4936 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,(R Z5534 u109 109),Z1385,Z1385⟩,⟨(R u36 Z2256 36),Z6240,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3472,Z7465,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),Z5112,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5738 u114 114),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2550 121),Z6472,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4227,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z5305,Z982,Z982⟩,⟨Z1894,Z5869,Z1894,Z1894⟩,⟨(R (R Z2876 u103 103) u127 127),Z6811,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4543,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1177 u88 88),Z5429,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2117 121),Z6084,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z7056,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4985 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1409 28),Z5578,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2316 u46 46),Z6304,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3531,(R Z7584 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R Z808 u79 79),(R Z5167 u109 109),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1659,(R Z5768 u114 114),Z1659,Z1659⟩,⟨Z2656,(R Z6520 u88 88),Z2656,Z2656⟩,Z3808⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4275,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1034,Z5325,Z1034,Z1034⟩,⟨Z1951,Z5962,Z1951,Z1951⟩,⟨(R u57 Z2948 57),Z6864,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3351,Z7223,Z3351,Z3351⟩⟩,⟨⟨Z623,Z5047,Z623,Z623⟩,⟨Z1484,(R Z5619 u114 114),Z1484,Z1484⟩,⟨(R Z2425 u63 63),(R Z6358 u88 88),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3596,(R Z7708 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z864,Z5190,Z864,Z864⟩,⟨(R u36 Z1724 36),Z5800,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2675 52),Z6602,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4104,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u114 114),Z5231,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1817 u103 103),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2761,Z6656,Z2761,Z2761⟩⟩,⟨⟨Z271,Z4352,Z271,Z271⟩,⟨Z1088,(R (R Z5381 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6008,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6917,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4731 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1341,(R (R Z5502 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2237,Z6200,Z2237,Z2237⟩,⟨Z3427,Z7405,Z3427,Z3427⟩⟩,⟨⟨(R Z701 u94 94),Z5085,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1556,Z5650,Z1556,Z1556⟩,⟨(R Z2501 u128 128),Z6428,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3677,Z7822,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4187 u63 63) u127 127),Z35,Z35⟩,⟨Z969,(R Z5277 u109 109),Z969,Z969⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2828,Z6751,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z314 7),Z4444,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z6048,Z2076,Z2076⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7001,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4957,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1390 u92 92),Z5549,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2272 76),(R Z6252 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3500,(R Z7490 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z779 u12 12),(R Z5121 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1608,Z5744,Z1608,Z1608⟩,⟨Z2613,Z6492,Z2613,Z2613⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4240,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z987 28),(R (R Z5309 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5878,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u52 Z2885 52),Z6823,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4572,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5435 u109 109),Z1197,Z1197⟩,⟨(R Z2131 u109 109),Z6092,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3318,Z7073,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z594 76),Z5010,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5584,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u126 Z2388 126),Z6320,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,Z7602,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5177 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5775 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),Z6570,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3822⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4288,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1046,Z5338,Z1046,Z1046⟩,⟨Z1959,Z5972,Z1959,Z1959⟩,⟨(R u121 Z2952 121),Z6884,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4659,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5481 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6152,Z2196,Z2196⟩,⟨Z3357,Z7261,Z3357,Z3357⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5052,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1497 u94 94),(R Z5628 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6374,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3610,(R Z7727 u88 88),Z3610,Z3610⟩⟩,⟨⟨Z877,Z5197,Z877,Z877⟩,⟨Z1756,Z5809,Z1756,Z1756⟩,⟨(R u52 Z2679 52),Z6610,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z891,Z5206,Z891,Z891⟩,⟨(R Z1763 u114 114),(R (R Z5815 u63 63) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u52 Z2684 52),Z6620,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4308,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R Z5346 u114 114),Z1067,Z1067⟩,⟨Z1968,Z5982,Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5491,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6172,Z2220,Z2220⟩,⟨Z3382,Z7301,Z3382,Z3382⟩⟩,⟨⟨Z653,Z5058,Z653,Z653⟩,⟨(R u62 Z1509 62),(R Z5638 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2459,Z6390,Z2459,Z2459⟩,⟨Z3618,Z7773,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,Z5240,Z940,Z940⟩,⟨(R u36 Z1823 36),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2770,Z6680,Z2770,Z2770⟩⟩,⟨⟨Z295,Z4369,Z295,Z295⟩,⟨Z1108,(R (R (R Z5396 u63 63) u109 109) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6018,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6928,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z483,Z4919,Z483,Z483⟩,⟨Z1352,(R (R Z5508 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3446,Z7453,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),Z5093,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u63 63),(R (R Z5716 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,Z6448,Z2507,Z2507⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4203,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z975 28),(R Z5290 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1871,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1871,Z1871⟩,⟨Z2852,Z6775,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z319 71),Z4464,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7016,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4966,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1396 28),(R Z5562 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u76 Z2284 76),Z6276,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3517,(R Z7516 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z796 76),Z5148,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u28 Z1623 28),(R (R Z5752 u63 63) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2626,(R Z6508 u88 88),Z2626,Z2626⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5316,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z1925,Z5926,Z1925,Z1925⟩,⟨(R (R Z2928 u88 88) u128 128),Z6849,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4616,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,Z5441,Z1205,Z1205⟩,⟨(R Z2159 u46 46),Z6110,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3323,Z7142,Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z5031 u109 109),Z599,Z599⟩,⟨Z1459,Z5606,Z1459,Z1459⟩,⟨(R Z2396 u109 109),Z6332,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3570,Z7656,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6585,Z2665,Z2665⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4064,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z902,(R Z5216 u114 114),Z902,Z902⟩,⟨(R u36 Z1771 36),(R (R Z5825 u109 109) u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2731,Z6634,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4320,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,Z5350,Z1074,Z1074⟩,⟨Z1973,Z5994,Z1973,Z1973⟩,⟨(R u121 Z2961 121),Z6894,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z458,(R (R Z4707 u63 63) u127 127),Z458,Z458⟩,⟨(R u28 Z1302 28),(R Z5495 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2226,Z6182,Z2226,Z2226⟩,⟨Z3388,Z7328,Z3388,Z3388⟩⟩,⟨⟨(R Z675 u46 46),Z5068,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1516 62),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6406 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,Z7787,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4139,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,Z5245,Z950,Z950⟩,⟨(R u36 Z1827 36),(R (R Z5849 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2807 126),Z6698,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4399 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),(R (R Z5402 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2042 36),Z6029,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3048 121),Z6951,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z4929 u109 109),Z493,Z493⟩,⟨Z1379,Z5517,Z1379,Z1379⟩,⟨(R u36 Z2250 36),Z6224,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3458,Z7458,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),Z5102,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1600 u79 79),(R Z5732 u114 114),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2544 121),Z6460,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4222 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5298 u114 114),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1885,Z5866,Z1885,Z1885⟩,⟨(R (R Z2872 u103 103) u127 127),Z6806,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4531 u114 114),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u71 Z1172 71),(R Z5425 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),Z6079,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7044,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4977,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1403 28),(R Z5572 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2308,Z6294,Z2308,Z2308⟩,⟨Z3524,Z7536,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z801 76),Z5158,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5760 u63 63) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2651,(R Z6516 u88 88),Z2651,Z2651⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4263,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z5321 u114 114),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5956,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2943 57),Z6856,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4633 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R (R Z5463 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2183,(R Z6126 u88 88),Z2183,Z2183⟩,⟨Z3331,Z7207,Z3331,Z3331⟩⟩,⟨⟨Z618,(R Z5042 u114 114),Z618,Z618⟩,⟨Z1470,(R Z5611 u114 114),Z1470,Z1470⟩,⟨Z2408,Z6348,Z2408,Z2408⟩,⟨Z3585,Z7675,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z853 65),Z5187,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R (R Z5788 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u52 Z2671 52),Z6592,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z912 u114 114),Z5222,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2755,Z6642,Z2755,Z2755⟩⟩,⟨⟨Z268,Z4344,Z268,Z268⟩,⟨Z1078,Z5373,Z1078,Z1078⟩,⟨(R u7 Z1981 7),Z6002,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6898,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4716,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5499,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2234,(R Z6192 u88 88),Z2234,Z2234⟩,⟨Z3422,Z7366,Z3422,Z3422⟩⟩,⟨⟨Z683,Z5073,Z683,Z683⟩,⟨Z1553,Z5647,Z1553,Z1553⟩,⟨Z2487,Z6418,Z2487,Z2487⟩,⟨Z3670,Z7799,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4179,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z5271 u114 114),Z966,Z966⟩,⟨(R u36 Z1831 36),(R Z5853 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2821 u114 114),Z6718,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z308 7),Z4428,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,Z6036,Z2070,Z2070⟩,⟨Z3071,Z6965,Z3071,Z3071⟩⟩,⟨⟨(R Z517 u12 12),(R Z4946 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1386,Z5538,Z1386,Z1386⟩,⟨(R u36 Z2259 36),Z6244,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3473,Z7469,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z725 7),Z5113,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5740 u114 114),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2551 121),Z6476,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4231 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z983 52),(R (R Z5306 u63 63) u127 127),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1895,(R (R Z5870 u63 63) u127 127),Z1895,Z1895⟩,⟨(R (R Z2877 u103 103) u127 127),Z6812,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R (R Z5430 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z6086,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z7059,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4987,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1412 28),(R (R Z5580 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2318 u46 46),(R Z6308 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3533,Z7598,Z3533,Z3533⟩⟩,⟨⟨Z811,(R Z5168 u109 109),Z811,Z811⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,(R Z6522 u88 88),Z2657,Z2657⟩,Z3809⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4276,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1038,(R (R Z5326 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1952,Z5964,Z1952,Z1952⟩,⟨(R u121 Z2949 121),Z6865,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,Z6142,Z2188,Z2188⟩,⟨Z3352,Z7232,Z3352,Z3352⟩⟩,⟨⟨Z624,Z5048,Z624,Z624⟩,⟨Z1487,Z5623,Z1487,Z1487⟩,⟨(R Z2426 u63 63),(R Z6360 u88 88),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3606,(R Z7714 u88 88),Z3606,Z3606⟩⟩,⟨⟨Z871,(R (R Z5191 u63 63) u127 127),Z871,Z871⟩,⟨(R u36 Z1726 36),(R (R Z5801 u63 63) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6604,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z916 u114 114),Z5233,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1819 36),(R Z5835 u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2764,Z6660,Z2764,Z2764⟩⟩,⟨⟨Z284,Z4356,Z284,Z284⟩,⟨(R Z1098 u54 54),Z5388,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1990 7),Z6010,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6919,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4732 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1346 28),Z5504,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2238,Z6202,Z2238,Z2238⟩,⟨Z3428,Z7417,Z3428,Z3428⟩⟩,⟨⟨(R Z702 u94 94),Z5086,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1574,(R (R Z5651 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2503 u128 128),Z6432,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3679,Z7823,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4188 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,Z5283,Z970,Z970⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5857 u114 114),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2837,Z6755,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),(R Z4447 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5413,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6052,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7003,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4960 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1391 u92 92),(R (R Z5550 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2274,Z6260,Z2274,Z2274⟩,⟨Z3501,Z7493,Z3501,Z3501⟩⟩,⟨⟨(R Z780 u12 12),Z5125,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u28 Z1611 28),Z5745,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u52 Z2619 52),(R Z6500 u88 88),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4243,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5310,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R (R Z1921 u103 103) u109 109),Z5886,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z2888,(R Z6833 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),Z4584,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,Z5436,Z1198,Z1198⟩,⟨Z2140,Z6100,Z2140,Z2140⟩,⟨Z3319,Z7089,Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5011 u63 63) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5585 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u126 Z2390 126),Z6322,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z7612,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),(R Z5178 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R Z5776 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),Z6572,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨Z194,(R Z4291 u114 114),Z194,Z194⟩,⟨Z1047,Z5341,Z1047,Z1047⟩,⟨Z1960,Z5974,Z1960,Z1960⟩,⟨(R u121 Z2953 121),Z6885,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4671 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z5483 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨Z3372,Z7268,Z3372,Z3372⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5053 u63 63) u127 127),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1498 u94 94),(R Z5630 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6376,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3611,Z7769,Z3611,Z3611⟩⟩,⟨⟨Z879,(R Z5200 u109 109),Z879,Z879⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5810 u63 63) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6612,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4055,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,(R (R Z5207 u63 63) u127 127),Z892,Z892⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5816 u63 63) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6626,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4311 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,Z5347,Z1070,Z1070⟩,⟨Z1969,Z5984,Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R Z6890 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z5492,Z1282,Z1282⟩,⟨Z2222,Z6176,Z2222,Z2222⟩,⟨Z3384,Z7304,Z3384,Z3384⟩⟩,⟨⟨Z654,Z5060,Z654,Z654⟩,⟨(R u62 Z1510 62),(R Z5639 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2461,Z6392,Z2461,Z2461⟩,⟨Z3619,Z7777,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5241 u114 114),Z942,Z942⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5844,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2771,Z6686,Z2771,Z2771⟩⟩,⟨⟨Z296,Z4372,Z296,Z296⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5397 u114 114),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u7 Z1997 7),Z6020,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6934,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z485,(R (R Z4920 u63 63) u127 127),Z485,Z485⟩,⟨Z1358,Z5510,Z1358,Z1358⟩,⟨Z2243,Z6216,Z2243,Z2243⟩,⟨Z3447,Z7454,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R Z5096 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,(R Z5717 u109 109),Z1580,Z1580⟩,⟨(R u57 Z2509 57),(R Z6450 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R (R (R Z5291 u63 63) u109 109) u127 127),Z976,Z976⟩,⟨Z1873,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1873,Z1873⟩,⟨Z2855,Z6784,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4467 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5418,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7022,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4968,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1398 28),(R Z5564 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2287 76),Z6280,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3519,(R Z7518 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z797 76),(R Z5151 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1630 u64 64),Z5754,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2630,(R Z6510 u88 88),Z2630,Z2630⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4252 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z5318,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z1928,Z5930,Z1928,Z1928⟩,⟨(R (R (R Z2929 u88 88) u116 116) u128 128),Z6850,(R (R (R Z2929 u88 88) u116 116) u128 128),(R (R (R Z2929 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4619 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1206,(R (R Z5442 u63 63) u127 127),Z1206,Z1206⟩,⟨(R Z2161 u46 46),Z6112,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3324,Z7173,Z3324,Z3324⟩⟩,⟨⟨Z602,(R Z5034 u109 109),Z602,Z602⟩,⟨Z1461,(R (R Z5607 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2401,Z6334,Z2401,Z2401⟩,⟨Z3581,Z7661,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z847 65),Z5184,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z5784,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2667 52),Z6586,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4072,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z904,Z5218,Z904,Z904⟩,⟨(R u36 Z1773 36),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2735,Z6636,Z2735,Z2735⟩⟩,⟨⟨Z247,Z4328,Z247,Z247⟩,⟨Z1075,(R (R Z5351 u63 63) u127 127),Z1075,Z1075⟩,⟨Z1974,Z5996,Z1974,Z1974⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R (R Z4708 u63 63) u127 127),Z459,Z459⟩,⟨Z1313,(R Z5496 u114 114),Z1313,Z1313⟩,⟨Z2230,Z6184,Z2230,Z2230⟩,⟨Z3390,Z7337,Z3390,Z3390⟩⟩,⟨⟨(R Z677 u46 46),Z5069,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1518 62),Z5643,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6408 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,Z7788,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4160 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z952,(R (R Z5246 u63 63) u127 127),Z952,Z952⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5850,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u126 Z2812 126),Z6700,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4400 u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5403 u114 114),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2044,Z6030,Z2044,Z2044⟩,⟨(R u121 Z3058 121),Z6953,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z509,Z4933,Z509,Z509⟩,⟨Z1381,Z5519,Z1381,Z1381⟩,⟨(R u36 Z2253 36),Z6232,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3469,Z7460,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z5108,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5736,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),Z6464,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4223 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z980 52),(R Z5301 u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1888,(R (R Z5867 u63 63) u127 127),Z1888,Z1888⟩,⟨(R Z2873 u127 127),(R Z6807 u88 88),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z334,Z4536,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5426,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6080,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),Z7053,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4978 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1405 28),(R Z5575 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2310,Z6296,Z2310,Z2310⟩,⟨Z3525,Z7572,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z803 76),Z5163,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5766 u109 109),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2652,(R Z6518 u88 88),Z2652,Z2652⟩,Z3801⟩⟩,⟨⟨⟨Z141,Z4264,Z141,Z141⟩,⟨Z1023,Z5322,Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),Z5958,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6858,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4636 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z5466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,(R Z6128 u88 88),Z2185,Z2185⟩,⟨Z3335,Z7212,Z3335,Z3335⟩⟩,⟨⟨Z620,(R Z5045 u114 114),Z620,Z620⟩,⟨Z1471,Z5615,Z1471,Z1471⟩,⟨Z2412,Z6352,Z2412,Z2412⟩,⟨Z3586,(R Z7697 u88 88),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z854 65),Z5188,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R Z5790 u109 109) u114 114),Z1712,Z1712⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6598,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4099 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u114 114),Z5224,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5832 u109 109),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2757,Z6644,Z2757,Z2757⟩⟩,⟨⟨Z269,(R Z4347 u114 114),Z269,Z269⟩,⟨Z1079,Z5375,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6004,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6900,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z472,(R (R Z4719 u63 63) u127 127),Z472,Z472⟩,⟨(R Z1339 u94 94),Z5500,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2235,Z6198,Z2235,Z2235⟩,⟨Z3424,Z7367,Z3424,Z3424⟩⟩,⟨⟨Z689,Z5075,Z689,Z689⟩,⟨Z1554,Z5648,Z1554,Z1554⟩,⟨Z2489,Z6420,Z2489,Z2489⟩,⟨Z3671,Z7808,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4184,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z967,Z5275,Z967,Z967⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5854 u114 114),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2825,Z6725,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),Z4432,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),Z5409,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6040,Z2071,Z2071⟩,⟨(R u52 (R u28 Z3080 28) 52),Z6976,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩,⟨⟨(R Z518 u12 12),Z4950,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1388 u92 92),(R (R Z5541 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,Z6248,Z2269,Z2269⟩,⟨Z3488,Z7470,Z3488,Z3488⟩⟩,⟨⟨Z758,(R (R Z5114 u63 63) u127 127),Z758,Z758⟩,⟨Z1606,(R Z5741 u114 114),Z1606,Z1606⟩,⟨(R u52 Z2576 52),Z6480,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z984 28),Z5307,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1897,(R (R Z5871 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2878,Z6814,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),Z4555,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1194,Z5432,Z1194,Z1194⟩,⟨(R u121 Z2123 121),Z6088,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),Z7064,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4989,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5581,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2320 u46 46),Z6316,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3534,Z7599,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R (R Z5773 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z6524 u88 88),Z2658,Z2658⟩,Z3818⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4279,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1041,(R Z5332 u109 109),Z1041,Z1041⟩,⟨Z1954,Z5968,Z1954,Z1954⟩,⟨(R u121 Z2950 121),Z6868,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5474,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨Z3353,(R Z7244 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z625,Z5049,Z625,Z625⟩,⟨(R Z1495 u94 94),(R (R Z5624 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2427 u63 63),Z6368,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3608,(R Z7719 u88 88),Z3608,Z3608⟩⟩,⟨⟨Z873,(R (R Z5192 u63 63) u127 127),Z873,Z873⟩,⟨Z1729,(R Z5805 u114 114),Z1729,Z1729⟩,⟨(R u52 Z2677 52),Z6606,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5234 u63 63) u127 127),Z917,Z917⟩,⟨(R u36 Z1820 36),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2766,Z6664,Z2766,Z2766⟩⟩,⟨⟨Z288,Z4364,Z288,Z288⟩,⟨(R Z1100 u54 54),(R (R Z5389 u63 63) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1992 7),Z6012,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6920,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4906,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1347 28),(R (R Z5505 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2239,Z6204,Z2239,Z2239⟩,⟨Z3430,Z7428,Z3430,Z3430⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5087 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1576 u63 63),(R (R Z5652 u63 63) u127 127),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2504 u128 128),Z6434,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4197,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R Z5284 u63 63) u127 127),Z971,Z971⟩,⟨(R u36 Z1836 36),(R Z5858 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2848,Z6758,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),Z4453,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R Z5414 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6056,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z7005,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4961,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1392 u92 92),(R (R Z5558 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2275 76),Z6264,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3503,Z7495,Z3503,Z3503⟩⟩,⟨⟨Z782,(R (R Z5126 u63 63) u127 127),Z782,Z782⟩,⟨(R u28 Z1612 28),Z5748,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u52 Z2620 52),(R Z6502 u88 88),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z989 52),(R (R Z5311 u63 63) u127 127),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R Z1922 u109 109),Z5890,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u52 Z2897 52),(R Z6835 u88 88),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4587 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1200,(R Z5437 u114 114),Z1200,Z1200⟩,⟨Z2145,Z6102,Z2145,Z2145⟩,⟨Z3320,Z7101,Z3320,Z3320⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5019,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1447,(R (R Z5586 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z6324,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,Z7622,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),(R Z5179 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5777 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),Z6576,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4296,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z5343,Z1049,Z1049⟩,⟨Z1961,Z5976,Z1961,Z1961⟩,⟨(R u121 Z2954 121),Z6886,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4679 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5486 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,⟨Z3373,Z7294,Z3373,Z3373⟩⟩,⟨⟨(R Z650 u109 109),Z5054,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1499,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1499,Z1499⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6380,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3613,Z7770,Z3613,Z3613⟩⟩,⟨⟨Z882,Z5201,Z882,Z882⟩,⟨(R Z1760 u100 100),Z5812,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2681 52),Z6614,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,(R Z5214 u109 109),Z895,Z895⟩,⟨Z1765,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1765,Z1765⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6628,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4316,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,Z5348,Z1072,Z1072⟩,⟨Z1971,(R Z5986 u88 88),Z1971,Z1971⟩,⟨(R u121 Z2959 121),Z6892,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,Z4696,Z436,Z436⟩,⟨Z1288,(R (R Z5493 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2223,Z6178,Z2223,Z2223⟩,⟨Z3385,Z7314,Z3385,Z3385⟩⟩,⟨⟨Z657,Z5066,Z657,Z657⟩,⟨(R u62 Z1513 62),(R Z5640 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2463,Z6400,Z2463,Z2463⟩,⟨Z3620,Z7778,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5242,Z943,Z943⟩,⟨(R u36 Z1825 36),(R (R Z5846 u63 63) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2800 126),Z6688,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z297,Z4383,Z297,Z297⟩,⟨(R (R Z1124 u88 88) u94 94),Z5399,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2030,Z6026,Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6937,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z486,Z4923,Z486,Z486⟩,⟨Z1359,(R Z5513 u109 109),Z1359,Z1359⟩,⟨(R u36 Z2244 36),Z6218,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3451,Z7456,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),Z5100,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,(R (R Z5724 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u57 Z2512 57),(R Z6452 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4215,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z977 52),Z5296,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1874,Z5863,Z1874,Z1874⟩,⟨Z2858,Z6800,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4468 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5420,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6074,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7026,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4971 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1399 28),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2289 u100 100),Z6284,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3521,Z7533,Z3521,Z3521⟩⟩,⟨⟨Z798,Z5155,Z798,Z798⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5757,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2631,(R Z6512 u88 88),Z2631,Z2631⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4255,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5319 u109 109),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1931,Z5942,Z1931,Z1931⟩,⟨(R (R (R Z2930 u88 88) u116 116) u128 128),Z6851,(R (R (R Z2930 u88 88) u116 116) u128 128),(R (R (R Z2930 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4627 u109 109) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1207,Z5457,Z1207,Z1207⟩,⟨(R Z2162 u46 46),Z6120,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3325,Z7179,Z3325,Z3325⟩⟩,⟨⟨Z609,(R (R (R Z5035 u63 63) u109 109) u127 127),Z609,Z609⟩,⟨Z1464,Z5608,Z1464,Z1464⟩,⟨Z2402,Z6336,Z2402,Z2402⟩,⟨Z3582,Z7673,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z849 65),Z5185,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5786,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2668 52),Z6587,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4084,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,Z5220,Z907,Z907⟩,⟨Z1791,(R Z5828 u109 109),Z1791,Z1791⟩,⟨Z2738,Z6638,Z2738,Z2738⟩⟩,⟨⟨Z263,Z4332,Z263,Z263⟩,⟨Z1076,Z5371,Z1076,Z1076⟩,⟨Z1975,Z5998,Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z6896,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4709,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1322,(R Z5497 u114 114),Z1322,Z1322⟩,⟨Z2232,Z6188,Z2232,Z2232⟩,⟨Z3413,(R Z7349 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z679,Z5071,Z679,Z679⟩,⟨(R u62 Z1519 62),Z5645,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6414,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3663,Z7791,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4167 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z5266,Z958,Z958⟩,⟨(R u36 Z1829 36),(R (R Z5851 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2813 126),Z6708,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4416,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5405 u114 114),Z1129,Z1129⟩,⟨(R u36 Z2047 36),Z6031,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3059 121),Z6954,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4935,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,(R (R Z5520 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2254,Z6236,Z2254,Z2254⟩,⟨Z3471,Z7464,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R Z5109 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5737 u63 63) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),Z6468,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4224 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z981 28),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1893,(R (R Z5868 u63 63) u127 127),Z1893,Z1893⟩,⟨(R (R Z2875 u103 103) u127 127),Z6809,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4539,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5427,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z6082,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3198 126),Z7055,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4983 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1407 28),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2313,Z6300,Z2313,Z2313⟩,⟨Z3527,(R Z7582 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z804,(R (R Z5164 u63 63) u127 127),Z804,Z804⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2655,(R Z6519 u88 88),Z2655,Z2655⟩,Z3806⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4272,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1032,Z5324,Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),Z5960,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6859,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4644 u109 109),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5467 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,Z6136,Z2186,Z2186⟩,⟨Z3341,Z7218,Z3341,Z3341⟩⟩,⟨⟨Z621,(R (R (R Z5046 u63 63) u114 114) u127 127),Z621,Z621⟩,⟨Z1472,(R (R Z5616 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2423,Z6356,Z2423,Z2423⟩,⟨Z3589,(R Z7701 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5189 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1723 36),(R Z5794 u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6600,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4100 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z914 u114 114),(R Z5227 u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5833 u109 109),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2758,Z6652,Z2758,Z2758⟩⟩,⟨⟨Z270,(R Z4348 u114 114),Z270,Z270⟩,⟨Z1082,Z5380,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6006,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6901,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z476,(R (R Z4720 u63 63) u127 127),Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),Z5501,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2236,Z6199,Z2236,Z2236⟩,⟨Z3425,Z7384,Z3425,Z3425⟩⟩,⟨⟨(R Z699 u94 94),(R Z5082 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1555,(R (R Z5649 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2498,Z6424,Z2498,Z2498⟩,⟨Z3675,Z7812,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4186 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,(R (R Z5276 u63 63) u127 127),Z968,Z968⟩,⟨(R u36 Z1833 36),(R Z5855 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2826,Z6735,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z311 7),(R Z4440 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1139 7),Z5410,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,Z6044,Z2072,Z2072⟩,⟨(R u52 (R u28 Z3091 28) 52),(R Z6986 u88 88),(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z519,Z4955,Z519,Z519⟩,⟨(R Z1389 u92 92),(R Z5545 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2271,(R Z6250 u88 88),Z2271,Z2271⟩,⟨Z3498,Z7479,Z3498,Z3498⟩⟩,⟨⟨Z774,Z5118,Z774,Z774⟩,⟨(R u28 Z1607 28),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2585 u54 54),Z6484,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4239,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5308,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1903,(R (R Z5872 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u52 Z2884 52),Z6817,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4559 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,Z5434,Z1195,Z1195⟩,⟨(R u121 Z2125 121),Z6090,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7070,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4990 u63 63) u127 127),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R (R Z5583 u63 63) u127 127),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u126 Z2386 126),Z6318,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z7601,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),Z5176,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z5774 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,(R Z6532 u88 88),Z2659,Z2659⟩,Z3821⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4284 u109 109),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1044,(R Z5334 u114 114),Z1044,Z1044⟩,⟨Z1957,Z5970,Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6874,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4651 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5479,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z6150,Z2194,Z2194⟩,⟨Z3355,Z7258,Z3355,Z3355⟩⟩,⟨⟨Z631,(R (R Z5050 u63 63) u127 127),Z631,Z631⟩,⟨(R Z1496 u94 94),(R Z5625 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6370,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3609,(R Z7723 u88 88),Z3609,Z3609⟩⟩,⟨⟨Z875,Z5194,Z875,Z875⟩,⟨Z1743,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1743,Z1743⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6608,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5236,Z932,Z932⟩,⟨(R u52 (R u36 Z1821 36) 52),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2767,Z6672,Z2767,Z2767⟩⟩,⟨⟨Z293,(R (R Z4367 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1101 u54 54),(R Z5390 u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1993 7),Z6014,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6923,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4912,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1349 28),Z5506,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2240,Z6206,Z2240,Z2240⟩,⟨Z3443,(R Z7435 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R Z704 u94 94),Z5088,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1577 u63 63),Z5714,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2505 u128 128),Z6436,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4200,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z972 28),(R Z5287 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R Z2850 u63 63),Z6764,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4456,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z6060 u88 88),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3124,Z7006,Z3124,Z3124⟩⟩,⟨⟨Z535,Z4964,Z535,Z535⟩,⟨Z1393,(R Z5559 u109 109),Z1393,Z1393⟩,⟨(R u76 Z2278 76),Z6268,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3505,Z7498,Z3505,Z3505⟩⟩,⟨⟨(R Z783 u12 12),Z5146,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,(R (R Z5749 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u52 Z2623 52),(R Z6504 u88 88),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4249 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R Z5312 u63 63) u127 127),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R (R Z1923 u103 103) u109 109),Z5902,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6836 u88 88),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4603,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1201,Z5438,Z1201,Z1201⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨Z3321,Z7112,Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5027,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1450,Z5601,Z1450,Z1450⟩,⟨(R u126 Z2393 126),Z6328,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7652,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z5180 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),Z6580,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4300,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5344 u109 109),Z1051,Z1051⟩,⟨Z1962,Z5978,Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z6887,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4683 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6166,Z2212,Z2212⟩,⟨Z3375,Z7295,Z3375,Z3375⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5055 u63 63) u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u62 Z1504 62),Z5636,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6382,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3614,Z7771,Z3614,Z3614⟩⟩,⟨⟨Z884,(R Z5202 u114 114),Z884,Z884⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5813 u63 63) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6616,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33173 ok33173)
