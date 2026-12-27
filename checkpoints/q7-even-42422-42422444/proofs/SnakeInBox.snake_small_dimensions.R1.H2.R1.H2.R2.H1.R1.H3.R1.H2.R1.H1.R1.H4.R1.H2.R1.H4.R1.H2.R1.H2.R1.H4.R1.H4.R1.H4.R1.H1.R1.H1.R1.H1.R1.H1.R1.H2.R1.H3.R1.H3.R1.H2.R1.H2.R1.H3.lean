import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s22133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805692213329948) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 128649974612032) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 52232641372183) (lf 3260721)) (node (node (lf 42333143965709) (lf 100062001020968) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716796102272647188) (lf 126450683084886) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15772459235) (lf 3539297)) (node (node (lf 85771907383428) (lf 1026922976333217844) (lf 85771907383428) (lf 85771907383428)) (node (lf 55530505150531) (lf 118756383326216) (lf 55530505150531) (lf 55530505150531)) (lf 7315742797) (lf 100059182432267)) (node (node (lf 6375596055) (lf 1035927976699068470) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 8191246169420499304480) (lf 44535388921869) (lf 44535388921869)) (lf 1007725) (lf 109960223260744))) (node (node (node (lf 1597603) (lf 837755299040804892) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 1053967664244621376) (lf 129205167022243) (lf 129205167022243)) (lf 1794139) (lf 3277119)) (node (node (lf 1433739) (lf 6442975272) (lf 1433739) (lf 1433739)) (node (lf 1531963) (lf 1035953265466703968) (lf 1531963) (lf 1531963)) (lf 128108474179749) (lf 3408241)) (node (node (lf 5972959253) (lf 109959216431156) (lf 5972959253) (lf 5972959253)) (node (lf 98530627489893313900199942) (lf 7305631310497920057364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911055) (lf 125351036878859)) (node (node (lf 4362346525) (lf 1035927977907241014) (lf 4362346525) (lf 4362346525)) (node (lf 6375989323) (lf 111061815083046) (lf 6375989323) (lf 6375989323)) (lf 3227907) (lf 125351037157387))) (node (node (node (lf 11074117765) (lf 1053928081825824796) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 8634058121173113978952) (lf 7449600047) (lf 7449600047)) (lf 6241869901) (lf 3227975)) (node (node (lf 5435957257) (lf 119852807929896) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244527) (lf 11812167728) (lf 35738356244527) (lf 35738356244527)) (lf 128108608413863) (lf 3539321)) (node (node (lf 120409073885339) (lf 1035947767908483124) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120437257) (lf 8191075027137100775446) (lf 44535120437257) (lf 44535120437257)) (lf 1007667) (lf 900822189384204346)) (node (node (lf 2886000675) (lf 981886979388571706) (lf 2886000675) (lf 2886000675)) (node (lf 5436448841) (lf 114361960628286) (lf 5436448841) (lf 5436448841)) (lf 3260685) (lf 126452897726560))) (node (node (node (lf 79791760605864921497911300) (lf 1053928082765594652) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 119854821228620) (lf 1466419) (lf 1466419)) (lf 53332689952801) (lf 3424599)) (node (node (lf 1812127763) (lf 128650914381864) (lf 1812127763) (lf 1812127763)) (node (lf 1441187619047604256) (lf 8191029983444245594120) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1925227) (lf 837755301926486044)) (node (node (lf 88521223397525) (lf 837769594302578742) (lf 88521223397525) (lf 88521223397525)) (node (lf 128107668906121) (lf 91269800181786) (lf 128107668906121) (lf 128107668906121)) (lf 8121147495) (lf 9060319296)) (node (node (lf 55528894275589) (lf 1035930175722487866) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698569923) (lf 1044949476047454278) (lf 14698569923) (lf 14698569923)) (lf 3473693) (lf 126453166309478)))) (node (node (node (node (lf 548899) (lf 85768349843484) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 125351037157440) (lf 26940786663433) (lf 26940786663433)) (lf 1777753) (lf 3473717)) (node (node (lf 9887797105876965343236) (lf 100063611633704) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578662) (lf 125352379449430) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007363) (lf 3457381)) (node (node (lf 819742003734659206) (lf 109955995140148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681079912863791333380) (lf 7969885227341442498568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 4295393291)) (node (node (lf 12819112095) (lf 1026920777310191670) (lf 12819112095) (lf 12819112095)) (node (lf 59928820162629) (lf 7674737337554715590692) (lf 59928820162629) (lf 59928820162629)) (lf 2023647) (lf 9328918604))) (node (node (node (lf 2483101701) (lf 85767678853148) (lf 2483101701) (lf 2483101701)) (node (lf 11812552868) (lf 109956934762568) (lf 11812552868) (lf 11812552868)) (lf 104576584816600607743361050) (lf 3408193)) (node (node (lf 1695879) (lf 109956263641128) (lf 1695879) (lf 1695879)) (node (lf 11585104749883086422042) (lf 128650914381920) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 127558718357668) (lf 3506545)) (node (node (lf 1261056275651919880) (lf 125351037075508) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8486430125394151096454) (lf 7674593213570546450452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315529777) (lf 837769590141796363)) (node (node (lf 6510092321) (lf 981886979388473402) (lf 6510092321) (lf 6510092321)) (node (lf 7449862223) (lf 15570616358) (lf 7449862223) (lf 7449862223)) (lf 3326211) (lf 128649974693899))) (node (node (node (lf 13221798021) (lf 85769960734748) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 109959216627784) (lf 11745452199) (lf 11745452199)) (lf 6241755165) (lf 3162443)) (node (node (lf 9731940489) (lf 128649974693928) (lf 9731940489) (lf 9731940489)) (node (lf 11732417495893935505438) (lf 1900667) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 9076870068535266394278) (lf 3391869)) (node (node (lf 8043492070650799079562) (lf 126450683084852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128106595147973) (lf 96767089967126) (lf 128106595147973) (lf 128106595147973)) (lf 111830139851395718072385586) (lf 102263641784378)) (node (node (lf 11476967587) (lf 1053944574500241466) (lf 11476967587) (lf 11476967587)) (node (lf 14027440328) (lf 114362497499206) (lf 14027440328) (lf 14027440328)) (lf 3211535) (lf 8053850119))) (node (node (node (lf 109960357789828) (lf 109955995041832) (lf 109960357789828) (lf 109960357789828)) (node (lf 3557187603) (lf 8053850188) (lf 3557187603) (lf 3557187603)) (lf 53332287299617) (lf 3473755)) (node (node (lf 10403111059) (lf 100061329932340) (lf 10403111059) (lf 10403111059)) (node (lf 5033730115) (lf 7969714090555602108424) (lf 5033730115) (lf 5033730115)) (lf 109412288176133265261412394) (lf 3489988619)) (node (node (lf 720662262378037388) (lf 981884780365217846) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 50032947060803) (lf 7305658338692754096160) (lf 50032947060803) (lf 50032947060803)) (lf 7986798647) (lf 119855827861568)) (node (node (lf 125355399856260) (lf 1035930176930496570) (lf 125355399856260) (lf 125355399856260)) (lf 14564237461) (lf 3277089) (lf 819740897712603164)))) (node (node (node (node (lf 1335429) (lf 819740899189112860) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 119853210615872) (lf 1400875) (lf 1400875)) (lf 66526426882121) (lf 3522871)) (node (node (lf 702640716170477700) (lf 981886979388424232) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015642841239) (lf 1026940568519573594) (lf 105015642841239) (lf 105015642841239)) (lf 1876069) (lf 3457383)) (node (node (lf 819742003734659206) (lf 6442975284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15369543875) (lf 93467883945996) (lf 15369543875) (lf 15369543875)) (lf 7449927759) (lf 5771788295)) (node (node (lf 14966579355) (lf 981884780768084022) (lf 14966579355) (lf 14966579355)) (node (lf 100344827939109294114947084) (lf 96768163708966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577847519) (lf 128649974611979))) (node (node (node (lf 4630618117) (lf 1035913683047809052) (lf 4630618117) (lf 4630618117)) (node (lf 11812503692) (lf 109959216463944) (lf 11812503692) (lf 11812503692)) (lf 122610245001371) (lf 3522881)) (node (node (lf 7600842271574581133446) (lf 109959216431144) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816351084699) (lf 720658411603361814) (lf 102816351084699) (lf 102816351084699)) (lf 13208400242012121219142) (lf 3424627)) (node (node (lf 50031738724379) (lf 119852807929908) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 118757188632596) (lf 1646665) (lf 1646665)) (lf 202317387923504) (lf 100064618528822)) (node (node (lf 88521290514576) (lf 1053944574500143162) (lf 88521290514576) (lf 88521290514576)) (node (lf 13893198023) (lf 7969930279830390702118) (lf 13893198023) (lf 13893198023)) (lf 3514795) (lf 119856096346202))) (node (node (node (lf 319495) (lf 981870488727535644) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 125351037157452) (lf 16040452263) (lf 16040452263)) (lf 53332690001951) (lf 3457357)) (node (node (lf 10805715081) (lf 1053962166686400552) (lf 10805715081) (lf 10805715081)) (node (lf 12819325111) (lf 81372987424776) (lf 12819325111) (lf 12819325111)) (lf 9076870067985174806694) (lf 3506557)) (node (node (lf 18143888236565) (lf 126451891093556) (lf 18143888236565) (lf 18143888236565)) (node (lf 128106595147913) (lf 108861718052886) (lf 128106595147913) (lf 128106595147913)) (lf 1859795) (lf 1026922976333217803)) (node (node (lf 12013854883) (lf 1026922976333447226) (lf 12013854883) (lf 12013854883)) (node (lf 14027391120) (lf 118761215164496) (lf 14027391120) (lf 14027391120)) (lf 3326223) (lf 1053967666190827620))) (node (node (node (lf 221195) (lf 6442876968) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 126451891093580) (lf 12282388627) (lf 12282388627)) (lf 12986944728738332016672) (lf 3277151)) (node (node (lf 14161240211) (lf 1035927976698888244) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 7305658325498614562824) (lf 13624713411) (lf 13624713411)) (lf 131407411765419) (lf 9060319272)) (node (node (lf 87971467526284) (lf 100063611715638) (lf 87971467526284) (lf 87971467526284)) (node (lf 99740291179273090748661770) (lf 107762877497376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577781943) (lf 125351036977163)) (node (node (lf 56628540203047) (lf 109957605818432) (lf 56628540203047) (lf 56628540203047)) (lf 14094467220) (lf 3227943) (lf 85767678656540)))) (node (node (node (node (lf 1597575) (lf 819740902141902876) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 125351037239360) (lf 15772016811) (lf 15772016811)) (lf 6510288969) (lf 3473723)) (node (node (lf 1302673) (lf 102262634922024) (lf 1302673) (lf 1302673)) (node (lf 1107989974220161174) (lf 8634103167064992415834) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 107598678076771388835266596) (lf 3457387)) (node (node (lf 2214780937) (lf 8053588020) (lf 2214780937) (lf 2214780937)) (node (lf 15369543813) (lf 15570403340) (lf 15369543813) (lf 15369543813)) (lf 16040943847) (lf 6442876935)) (node (node (lf 35736342749213) (lf 1035927976699232310) (lf 35736342749213) (lf 35736342749213)) (node (lf 5436465223) (lf 8781442903887011250214) (lf 5436465223) (lf 5436465223)) (lf 135255903944894) (lf 9329115212))) (node (node (node (lf 10000343173) (lf 900805693824106524) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1053952271081717832) (lf 3154468903) (lf 3154468903)) (lf 122060489179290) (lf 3227973)) (node (node (lf 3288473613) (lf 125351037075496) (lf 3288473613) (lf 3288473613)) (node (lf 102816283967642) (lf 10738425888) (lf 102816283967642) (lf 102816283967642)) (lf 135805726957799) (lf 3424633)) (node (node (lf 102815008792731) (lf 128649974693940) (lf 102815008792731) (lf 102815008792731)) (node (lf 48933703852103) (lf 6125039690877872898070) (lf 48933703852103) (lf 48933703852103)) (lf 974947) (lf 100064618807350)) (node (node (lf 10805805200) (lf 8043681238323460374586) (lf 10805805200) (lf 10805805200)) (node (lf 16040714439) (lf 114361021104176) (lf 16040714439) (lf 16040714439)) (lf 3227913) (lf 119854821228551))) (node (node (node (lf 1368199) (lf 85769960816668) (lf 1368199) (lf 1368199)) (node (lf 4362477609) (lf 119853210615884) (lf 4362477609) (lf 4362477609)) (lf 14967070927) (lf 3211601)) (node (node (lf 14027071633) (lf 8053850152) (lf 14027071633) (lf 14027071633)) (node (lf 12819292319) (lf 5903633718300100444168) (lf 12819292319) (lf 12819292319)) (lf 128108541542600) (lf 100064618266635)) (node (node (lf 10478164982626875818004) (lf 837769592020877366) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 119310502109321) (lf 15570485270) (lf 119310502109321) (lf 119310502109321)) (lf 991349) (lf 102263642062906)) (node (node (lf 8338730055520019054755) (lf 8412697184591615311930) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151123) (lf 15571026008) (lf 5839151123) (lf 5839151123)) (lf 3195163) (lf 125353654681700))) (node (node (node (lf 1269899) (lf 100059853537320) (lf 1269899) (lf 1269899)) (node (lf 29140480991253) (lf 1035947767908483158) (lf 29140480991253) (lf 29140480991253)) (lf 7181475939) (lf 3408225)) (node (node (lf 3557007381) (lf 102259682132020) (lf 3557007381) (lf 3557007381)) (node (lf 14161633475) (lf 8781442887394336833544) (lf 14161633475) (lf 14161633475)) (lf 129207784521898) (lf 9328918568)) (node (node (lf 6375612447) (lf 100061330112566) (lf 6375612447) (lf 6375612447)) (node (lf 1053955576127045770) (lf 122056528871456) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 206716307144792) (lf 8053587979)) (node (node (lf 100617059360931) (lf 119852807848000) (lf 100617059360931) (lf 100617059360931)) (lf 48934106488855) (lf 3195179) (lf 1053928081825529884))))) (node (node (node (node (node (lf 286725) (lf 85767007666204) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 8053686336) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 65426780905495) (lf 3375413)) (node (node (lf 42333143932933) (lf 1026920777309929512) (lf 42333143932933) (lf 42333143932933)) (node (lf 1387172460461588500) (lf 128649974775894) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15369789635) (lf 3375461)) (node (node (lf 5838659603) (lf 1035930175722176564) (lf 5838659603) (lf 5838659603)) (node (lf 55530505183301) (lf 15570370568) (lf 55530505183301) (lf 55530505183301)) (lf 893029) (lf 102263641554996)) (node (node (lf 6375858207) (lf 100063611813942) (lf 6375858207) (lf 6375858207)) (node (lf 51132458688581) (lf 91270471270436) (lf 51132458688581) (lf 51132458688581)) (lf 893021) (lf 9060401228))) (node (node (node (lf 7158066364012550996100) (lf 8412553052910864777244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 125352379449408) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 52232909840411) (lf 3309887)) (node (node (lf 1695883) (lf 125351036977192) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 1053967664244621408) (lf 34638576050203) (lf 34638576050203)) (lf 127558718603460) (lf 3441009)) (node (node (lf 5972860937) (lf 5771984948) (lf 5972860937) (lf 5972860937)) (node (lf 98531217785703672605851654) (lf 8191075026037589147668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911023) (lf 9060679732)) (node (node (lf 6509830173) (lf 1053942376416755766) (lf 6509830173) (lf 6509830173)) (node (lf 7449731147) (lf 114360350015526) (lf 7449731147) (lf 7449731147)) (lf 3260675) (lf 126452897726550))) (node (node (node (lf 13221601413) (lf 85769960652828) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 981894677983346760) (lf 11879702699) (lf 11879702699)) (lf 6241869853) (lf 3293511)) (node (node (lf 3288604689) (lf 6443155496) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244511) (lf 127555160989744) (lf 35738356244511) (lf 35738356244511)) (lf 131407143526567) (lf 3187075)) (node (node (lf 120409073901723) (lf 1053962166686400564) (lf 120409073901723) (lf 120409073901723)) (node (lf 48933703852041) (lf 6494001593950499291158) (lf 48933703852041) (lf 48933703852041)) (lf 811091) (lf 102263641702458)) (node (node (lf 3422871587) (lf 102261024456762) (lf 3422871587) (lf 3422871587)) (node (lf 6510223437) (lf 108864805060676) (lf 6510223437) (lf 6510223437)) (lf 3293453) (lf 126450683084811))) (node (node (node (lf 79174032212100) (lf 100059182432296) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 125351037239372) (lf 3691421747) (lf 3691421747)) (lf 53332555800657) (lf 3359067)) (node (node (lf 10134659219) (lf 837769590141796404) (lf 10134659219) (lf 10134659219)) (node (lf 175926222913568) (lf 84671522357256) (lf 175926222913568) (lf 175926222913568)) (lf 61030076604459) (lf 1035913683047514123)) (node (node (lf 88521223397517) (lf 900819985864589366) (lf 88521223397517) (lf 88521223397517)) (node (lf 7969930299079227113608) (lf 93468823470106) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8121147479) (lf 5100797963)) (node (node (lf 10773348921001831055364) (lf 102262635233338) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698569875) (lf 8191327255104513048646) (lf 14698569875) (lf 14698569875)) (lf 3490077) (lf 128650914381835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658752028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 126450683002944) (lf 26940786647049) (lf 26940786647049)) (lf 53332287348809) (lf 3506485)) (node (node (lf 9887797112474236461066) (lf 102258876825640) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11437512784544503578646) (lf 1053968763756265558) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007331) (lf 3539301)) (node (node (lf 86871553228934) (lf 5100798004) (lf 86871553228934) (lf 86871553228934)) (node (lf 11953940559313576148996) (lf 7969930263337716285448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449960551) (lf 109960223064116)) (node (node (lf 14966595743) (lf 1035927976699150390) (lf 14966595743) (lf 14966595743)) (node (lf 44535388872717) (lf 7969885242734605287460) (lf 44535388872717) (lf 44535388872717)) (lf 1958111) (lf 125351037075467))) (node (node (node (lf 4630585349) (lf 981870486714056732) (lf 4630585349) (lf 4630585349)) (node (lf 96768433094796) (lf 981894675969966152) (lf 96768433094796) (lf 96768433094796)) (lf 104576584825607806998102042) (lf 3440961)) (node (node (lf 1433759) (lf 109956934729768) (lf 1433759) (lf 1433759)) (node (lf 105015911276715) (lf 1035953266674679908) (lf 105015911276715) (lf 105015911276715)) (lf 1892455) (lf 3539313)) (node (node (lf 1261056276323024904) (lf 126450682921012) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1035937878814244998) (lf 93468420816916) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 202317522370640) (lf 100064618348598)) (node (node (lf 53330676293649) (lf 102261024358458) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027448523) (lf 130853024677926) (lf 14027448523) (lf 14027448523)) (lf 3350935) (lf 8053768199))) (node (node (node (lf 1105927) (lf 981870487116922908) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 1035937873511891016) (lf 12819226795) (lf 12819226795)) (lf 1826911) (lf 3195211)) (node (node (lf 10805715085) (lf 8053768232) (lf 10805715085) (lf 10805715085)) (node (lf 11732412989545260630046) (lf 936856482887630916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 8781695141208057757862) (lf 3416479)) (node (node (lf 8043618172539944263818) (lf 128649974775860) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 110514274869385) (lf 7305703369191469744150) (lf 110514274869385) (lf 110514274869385)) (lf 2023651) (lf 102260353220619)) (node (node (lf 12013838499) (lf 102262635069498) (lf 12013838499) (lf 12013838499)) (node (lf 114912791167120) (lf 118760544075846) (lf 114912791167120) (lf 114912791167120)) (lf 3244303) (lf 9060679776))) (node (node (node (lf 109960827576454) (lf 5100699688) (lf 109960827576454) (lf 109960827576454)) (node (lf 3959873587) (lf 1053967664244621388) (lf 3959873587) (lf 3959873587)) (lf 12986944728738600517712) (lf 3490139)) (node (node (lf 12013723795) (lf 981884780365135924) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 8191075019440519381000) (lf 5033746499) (lf 5033746499)) (lf 109412288167125515646877738) (lf 100064618266664)) (node (node (lf 87971467575444) (lf 100062001102902) (lf 87971467575444) (lf 87971467575444)) (node (lf 58829040083011) (lf 8191102054232423186464) (lf 58829040083011) (lf 58829040083011)) (lf 7986667575) (lf 119852807749643)) (node (node (lf 1368103) (lf 1053944575440011322) (lf 1368103) (lf 1368103)) (lf 14497235140) (lf 3309861) (lf 837755296490520604)))) (node (node (node (node (lf 1597573) (lf 8043600157037493141532) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1026940568519524416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 5973401673) (lf 3359035)) (node (node (lf 81605370723245044590002182) (lf 102261024309288) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322647) (lf 1035947767908532314) (lf 135802505322647) (lf 135802505322647)) (lf 55531981545509) (lf 3359083)) (node (node (lf 2214780949) (lf 125351036977204) (lf 2214780949) (lf 2214780949)) (node (lf 15369576645) (lf 107761535320076) (lf 15369576645) (lf 15369576645)) (lf 7449927727) (lf 9060401204)) (node (node (lf 12819095703) (lf 8412697182392592056374) (lf 12819095703) (lf 12819095703)) (node (lf 100344827939107644646129676) (lf 7305703377987562766374) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577847487) (lf 128652189450316))) (node (node (node (lf 2483200005) (lf 1053928081825726492) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 109957605933128) (lf 3288719403) (lf 3288719403)) (lf 120410684874907) (lf 3547567)) (node (node (lf 1187857) (lf 5771984936) (lf 1187857) (lf 1187857)) (node (lf 104466155454634) (lf 10067337238) (lf 104466155454634) (lf 104466155454634)) (lf 13208400242012121219110) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 6443155508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 7674728321559367811092) (lf 44535120453701) (lf 44535120453701)) (lf 974965) (lf 100061329932299)) (node (node (lf 10805821596) (lf 102262634971194) (lf 10805821596) (lf 10805821596)) (node (lf 14966972619) (lf 114360618450986) (lf 14966972619) (lf 14966972619)) (lf 3547567) (lf 1026940568519524363))) (node (node (node (lf 581639) (lf 1026906483659112476) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 126450683002956) (lf 1450033) (lf 1450033)) (lf 52232909938767) (lf 3490125)) (node (node (lf 11879456905) (lf 119854821228584) (lf 11879456905) (lf 11879456905)) (node (lf 12819325103) (lf 7305577260705321746440) (lf 12819325103) (lf 12819325103)) (lf 128108608659657) (lf 3539325)) (node (node (lf 18143888236557) (lf 128650914381876) (lf 18143888236557) (lf 18143888236557)) (node (lf 119311039013061) (lf 114359276273686) (lf 119311039013061) (lf 119311039013061)) (lf 1859763) (lf 1035930175722176523)) (node (node (lf 15235080355) (lf 1035930175722405946) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 122059750096976) (lf 1728595) (lf 1728595)) (lf 3408153) (lf 1053967664244621323))) (node (node (node (lf 352267) (lf 125351036878888) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 128650914381900) (lf 12550824099) (lf 12550824099)) (lf 12986944727638820388896) (lf 3318163)) (node (node (lf 1220629) (lf 100063611633716) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 93467615510536) (lf 13624729795) (lf 13624729795)) (lf 130857656139978) (lf 9060401192)) (node (node (lf 2214846491) (lf 900819986133090358) (lf 2214846491) (lf 2214846491)) (node (lf 120410416439491) (lf 108862389141536) (lf 120410416439491) (lf 120410416439491)) (lf 1693419988264583256) (lf 126450682822667)) (node (node (lf 88858040197222780681601030) (lf 1053952271081603136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14497120404) (lf 3309863) (lf 981870486713860124)))) (node (node (node (node (lf 1335435) (lf 837755296893321244) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 126450683084864) (lf 12550758563) (lf 12550758563)) (lf 8120967257) (lf 3522875)) (node (node (lf 1433745) (lf 5100797992) (lf 1433745) (lf 1433745)) (node (lf 1107986125593821334) (lf 1026940569861783642) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 13134604257418382180388) (lf 3506539)) (node (node (lf 5972959255) (lf 109956263641140) (lf 5972959255) (lf 5972959255)) (node (lf 1026930679425286276) (lf 82473304375316) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407411994831) (lf 9060483124)) (node (node (lf 4362346527) (lf 1053942375477149750) (lf 4362346527) (lf 4362346527)) (node (lf 6376005711) (lf 104464745218086) (lf 6376005711) (lf 6376005711)) (lf 3162371) (lf 9060483158))) (node (node (node (lf 11074084997) (lf 981870486714155036) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 109959216545864) (lf 4228243499) (lf 4228243499)) (lf 120410617757850) (lf 3342661)) (node (node (lf 5435957261) (lf 126450682921000) (lf 5435957261) (lf 5435957261)) (node (lf 855786745484361882) (lf 936836691678330912) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407277777095) (lf 3449251)) (node (node (lf 120407194837147) (lf 8053768244) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535120453641) (lf 87970996813846) (lf 44535120453641) (lf 44535120453641)) (lf 974931) (lf 100063611633675)) (node (node (lf 1335331) (lf 900822186498523194) (lf 1335331) (lf 1335331)) (node (lf 16040845519) (lf 15570698288) (lf 16040845519) (lf 16040845519)) (lf 3178765) (lf 119854821228555))) (node (node (node (lf 1630343) (lf 8634103132980131954716) (lf 1630343) (lf 1630343)) (node (lf 4362477585) (lf 1026940568519524428) (lf 4362477585) (lf 4362477585)) (lf 14967070879) (lf 3244369)) (node (node (lf 14027202705) (lf 1053967664244621352) (lf 14027202705) (lf 14027202705)) (node (lf 35738356162593) (lf 82472499068936) (lf 35738356162593) (lf 35738356162593)) (lf 128108541542600) (lf 102263641554955)) (node (node (lf 10478164982626875817996) (lf 8043618185729653817398) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 128106595131529) (lf 130851950936086) (lf 128106595131529) (lf 128106595131529)) (lf 958565) (lf 102262634921995)) (node (node (lf 1351717) (lf 8634058113476532584506) (lf 1351717) (lf 1351717)) (node (lf 1794259) (lf 7969930296323065118788) (lf 1794259) (lf 1794259)) (lf 3277083) (lf 1053968763756265483))) (node (node (node (lf 1400971) (lf 100060658843688) (lf 1400971) (lf 1400971)) (node (lf 1387137825643986964) (lf 1053962166686400598) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7181492323) (lf 3440993)) (node (node (lf 3556941829) (lf 102260353220660) (lf 3556941829) (lf 3556941829)) (node (lf 15235375299) (lf 107761266884616) (lf 15235375299) (lf 15235375299)) (lf 1071985919098699946) (lf 125351036780555)) (node (node (lf 2080595991) (lf 981884780365316150) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173398212746) (lf 15570567200) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1007723) (lf 109960223178824)) (node (node (lf 127005875298467) (lf 6443073600) (lf 127005875298467) (lf 127005875298467)) (lf 52232641470535) (lf 3244331) (lf 85769960357916))))) (node (node (node (node (node (lf 548869) (lf 85767678754844) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 119852807929920) (lf 26940786663461) (lf 26940786663461)) (lf 103367511432038939215151174) (lf 3391797)) (node (node (lf 9887580933094851559428) (lf 1035927976698888232) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 8053850198) (lf 1499191) (lf 1499191)) (lf 15369789603) (lf 3391845)) (node (node (lf 5838725143) (lf 1053944574500094004) (lf 5838725143) (lf 5838725143)) (node (lf 55530505150469) (lf 8191237149027105013768) (lf 55530505150469) (lf 55530505150469)) (lf 893005) (lf 102258474123275)) (node (node (lf 10805829787) (lf 981884780365398070) (lf 10805829787) (lf 10805829787)) (node (lf 42336231399437) (lf 96768029491236) (lf 42336231399437) (lf 42336231399437)) (lf 1711434936395595868) (lf 119856096297036))) (node (node (node (lf 872488965) (lf 900805692213428252) (lf 872488965) (lf 872488965)) (node (lf 11879669901) (lf 126451891093568) (lf 11879669901) (lf 11879669901)) (lf 104576584825608357357961290) (lf 3350935)) (node (node (lf 1302663) (lf 128649974513704) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909034) (lf 125352379449440) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 127558718603428) (lf 3457393)) (node (node (lf 5972959241) (lf 119852807847988) (lf 5972959241) (lf 5972959241)) (node (lf 98531217821735768226848774) (lf 7674584206371291693076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1076488969238724782) (lf 8053489675)) (node (node (lf 53330676293661) (lf 102259682181178) (lf 53330676293661) (lf 53330676293661)) (node (lf 6375989319) (lf 118758396592166) (lf 6375989319) (lf 6375989319)) (lf 3293443) (lf 126450683002891))) (node (node (node (lf 11074183301) (lf 1026906483659030556) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 1026930672914923592) (lf 11879702695) (lf 11879702695)) (lf 6510321741) (lf 3342663)) (node (node (lf 5436088337) (lf 125351037157416) (lf 5436088337) (lf 5436088337)) (node (lf 35738356211759) (lf 13959602256) (lf 35738356211759) (lf 35738356211759)) (lf 127008828350631) (lf 3219847)) (node (node (lf 120409073868947) (lf 119854821228596) (lf 120409073868947) (lf 120409073868947)) (node (lf 12101460473106039078920) (lf 91269531746326) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 811059) (lf 102259682131979)) (node (node (lf 6644097059) (lf 1026922976333365306) (lf 6644097059) (lf 6644097059)) (node (lf 6510223433) (lf 111063828348996) (lf 6510223433) (lf 6510223433)) (lf 3326221) (lf 128651921014880))) (node (node (node (lf 900799099506311300) (lf 102258474123304) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959857203) (lf 126450683084876) (lf 3959857203) (lf 3959857203)) (lf 53332555800609) (lf 3391835)) (node (node (lf 10403094675) (lf 100059853537332) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 87970057289736) (lf 1597507) (lf 1597507)) (lf 109412288176133265261609034) (lf 1053928081825431563)) (node (node (lf 86322065875085) (lf 100060658925622) (lf 86322065875085) (lf 86322065875085)) (node (lf 8560226109437932765320) (lf 114359544709146) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121147447) (lf 5771886603)) (node (node (lf 15369281699) (lf 8634103149472806371386) (lf 15369281699) (lf 15369281699)) (node (lf 14564352197) (lf 1044953874094030918) (lf 14564352197) (lf 14564352197)) (lf 3522845) (lf 128652189565034)))) (node (node (node (node (lf 1106053) (lf 1053928081825628188) (lf 1106053) (lf 1106053)) (node (lf 1333091880732508196) (lf 128649974693952) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 66526963769431) (lf 3522869)) (node (node (lf 10537279629) (lf 102259682132008) (lf 10537279629) (lf 10537279629)) (node (lf 11437512780695877238806) (lf 126451891093590) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15772442819) (lf 3359079)) (node (node (lf 100065692762246) (lf 5771886644) (lf 100065692762246) (lf 100065692762246)) (node (lf 13490495683) (lf 8191327221019652587528) (lf 13490495683) (lf 13490495683)) (lf 7449960527) (lf 5100699655)) (node (node (lf 10671579287) (lf 1053942375477067830) (lf 10671579287) (lf 10671579287)) (node (lf 100344827939109294114947140) (lf 7969930278730879074340) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1958079) (lf 125353654517836))) (node (node (node (lf 1409392645) (lf 85768349941788) (lf 1409392645) (lf 1409392645)) (node (lf 11812552844) (lf 109957605851208) (lf 11812552844) (lf 11812552844)) (lf 122610245066955) (lf 3473729)) (node (node (lf 1695903) (lf 981894675969933352) (lf 1695903) (lf 1695903)) (node (lf 105015911276699) (lf 1053967665184194660) (lf 105015911276699) (lf 105015911276699)) (lf 56631493189671) (lf 3359091)) (node (node (lf 1269787) (lf 128649974612020) (lf 1269787) (lf 1269787)) (node (lf 1035941177416278150) (lf 108861583835156) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 202317522370608) (lf 100059853537291)) (node (node (lf 87046201075363972919820304) (lf 1026922976333267002) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027448519) (lf 7674737338654227218470) (lf 14027448519) (lf 14027448519)) (lf 3449251) (lf 9060679766))) (node (node (node (lf 73735) (lf 8412697168098940895260) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 119852807929932) (lf 16040452267) (lf 16040452267)) (lf 53332690034775) (lf 3244363)) (node (node (lf 11879456909) (lf 119853210615848) (lf 11879456909) (lf 11879456909)) (node (lf 105015911309487) (lf 936857581996605510) (lf 105015911309487) (lf 105015911309487)) (lf 9076843046387410583718) (lf 3441021)) (node (node (lf 8043618172539877081226) (lf 8053850164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128107668906183) (lf 8781442895090918227990) (lf 128107668906183) (lf 128107668906183)) (lf 2023635) (lf 981886982677020730)) (node (node (lf 15235063971) (lf 981886979388653626) (lf 15235063971) (lf 15235063971)) (node (lf 14027440272) (lf 122059079008326) (lf 14027440272) (lf 14027440272)) (lf 3260687) (lf 8053850123))) (node (node (node (lf 1138699) (lf 5771788328) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 125352379449420) (lf 12550856883) (lf 12550856883)) (lf 12986944728738600517664) (lf 3539291)) (node (node (lf 14161207443) (lf 100062001020980) (lf 14161207443) (lf 14161207443)) (node (lf 5570650179) (lf 90169080578056) (lf 5570650179) (lf 5570650179)) (lf 131407411962059) (lf 102258474024971)) (node (node (lf 87971467575436) (lf 1026920777310011446) (lf 87971467575436) (lf 87971467575436)) (node (lf 58829979623499) (lf 93469226123296) (lf 58829979623499) (lf 58829979623499)) (lf 2023655) (lf 9060483136)) (node (node (lf 56628540153895) (lf 109956934729792) (lf 56628540153895) (lf 56628540153895)) (lf 14497235092) (lf 3162407) (lf 85766202261532)))) (node (node (node (node (lf 1204359) (lf 819740900531290140) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1053962166686400576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 8120901719) (lf 3391803)) (node (node (lf 1187979) (lf 1026922976333217832) (lf 1187979) (lf 1187979)) (node (lf 855784546461073558) (lf 1053962166686449754) (lf 855784546461073558) (lf 855784546461073558)) (lf 13134604257418382426180) (lf 3391851)) (node (node (lf 1543675913) (lf 126450682822708) (lf 1543675913) (lf 1543675913)) (node (lf 13490495621) (lf 111060070252556) (lf 13490495621) (lf 13490495621)) (lf 61030076833871) (lf 5771788299)) (node (node (lf 14966579351) (lf 981884782378696758) (lf 14966579351) (lf 14966579351)) (node (lf 100344827939109294114897932) (lf 7969786164642314584102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577716415) (lf 9060679756))) (node (node (node (lf 4630814725) (lf 85769960554524) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 1026930672914841672) (lf 4228259887) (lf 4228259887)) (lf 122060489244874) (lf 3178821)) (node (node (lf 1140957193) (lf 119852807847976) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454618) (lf 936831193717538838) (lf 104466155454618) (lf 104466155454618)) (lf 13208400238163494748198) (lf 3375481)) (node (node (lf 85232590957989897477251082) (lf 125351037157428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964805) (lf 7674737328758622568468) (lf 48933166964805) (lf 48933166964805)) (lf 958563) (lf 100064618610742)) (node (node (lf 88521290514576) (lf 900822185156345914) (lf 88521290514576) (lf 88521290514576)) (node (lf 16040714443) (lf 15570649130) (lf 16040714443) (lf 16040714443)) (lf 3178761) (lf 1035947767908483083))) (node (node (node (lf 1122439) (lf 1035913683048071196) (lf 1122439) (lf 1122439)) (node (lf 3288719401) (lf 128649974693964) (lf 3288719401) (lf 3288719401)) (lf 105784551419033653416149022) (lf 3539277)) (node (node (lf 14026940553) (lf 125351037239336) (lf 14026940553) (lf 14026940553)) (node (lf 12819325087) (lf 7969660047360073564168) (lf 12819325087) (lf 12819325087)) (lf 128108541542600) (lf 3383707)) (node (node (lf 15944730714125) (lf 837769590544482358) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912455598217) (lf 118757322850326) (lf 114912455598217) (lf 114912455598217)) (lf 1728691) (lf 1053944574500093963)) (node (node (lf 12013887651) (lf 102262635151418) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 130855843250256) (lf 6107619411) (lf 6107619411)) (lf 3490073) (lf 125353386246244))) (node (node (node (lf 614411) (lf 126450682724392) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 119853210615894) (lf 12550824083) (lf 12550824083)) (lf 1859683) (lf 3342687)) (node (node (lf 3556941843) (lf 102258876825652) (lf 3556941843) (lf 3556941843)) (node (lf 14161600707) (lf 96766150443016) (lf 14161600707) (lf 14161600707)) (lf 130857656139946) (lf 5771689995)) (node (node (lf 2214846487) (lf 900819986804178998) (lf 2214846487) (lf 2214846487)) (node (lf 129207314768067) (lf 114359947362336) (lf 129207314768067) (lf 129207314768067)) (lf 206716307161204) (lf 128649974513675)) (node (node (lf 88859811084653856798556166) (lf 109959216431168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 52232775721031) (lf 3457321) (lf 85768349745180)))) (node (node (node (node (lf 1335443) (lf 837755297698627612) (lf 1335443) (lf 1335443)) (node (lf 15771984035) (lf 128649974775872) (lf 15771984035) (lf 15771984035)) (lf 8120901705) (lf 3211583)) (node (node (lf 1695889) (lf 5771886632) (lf 1695889) (lf 1695889)) (node (lf 1107989974220062870) (lf 1035947769116541018) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 128108474425541) (lf 3285391)) (node (node (lf 5972877321) (lf 109956934729780) (lf 5972877321) (lf 5972877321)) (node (lf 56630687899719) (lf 8191029990041315360788) (lf 56630687899719) (lf 56630687899719)) (lf 16040943823) (lf 9328918580)) (node (node (lf 6509830175) (lf 100063611977782) (lf 6509830175) (lf 6509830175)) (node (lf 7449747535) (lf 107763280150566) (lf 7449747535) (lf 7449747535)) (lf 3187075) (lf 6443155467))) (node (node (node (lf 13221568645) (lf 85768350040092) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 981894676372734024) (lf 7449468971) (lf 7449468971)) (lf 999919527894007962) (lf 3162439)) (node (node (lf 2214731785) (lf 128649974612008) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 972865488697360416) (lf 1564735) (lf 1564735)) (lf 131407277777063) (lf 3473785)) (node (node (lf 102814874558611) (lf 119853210615860) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933166964745) (lf 7305631311597431685142) (lf 48933166964745) (lf 48933166964745)) (lf 974899) (lf 102263641604154)) (node (node (lf 2617548835) (lf 900822188109135930) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 1044943977012838448) (lf 1712209) (lf 1712209)) (lf 3195149) (lf 125351037239303))) (node (node (node (lf 1122313) (lf 1026906485001322524) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681310224) (lf 1035947767908483148) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 122610177917086) (lf 3342673)) (node (node (lf 1204243) (lf 125352379449384) (lf 1204243) (lf 1204243)) (node (lf 175926223028272) (lf 7674521149379438624776) (lf 175926223028272) (lf 175926223028272)) (lf 15638249672) (lf 9060679691)) (node (node (lf 10478164980977407000588) (lf 837769592691966006) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107668971721) (lf 7674728322658879438870) (lf 128107668971721) (lf 128107668971721)) (lf 958517) (lf 109960223064128)) (node (node (lf 55528894275619) (lf 981886981401952314) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728707) (lf 1044953873959813188) (lf 1728707) (lf 1728707)) (lf 3391773) (lf 126452897874022))) (node (node (node (lf 1663115) (lf 100061329932328) (lf 1663115) (lf 1663115)) (node (lf 1387172460461703204) (lf 119854821228630) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 7181459523) (lf 3490145)) (node (node (lf 10537312403) (lf 981886979388424244) (lf 10537312403) (lf 10537312403)) (node (lf 8338874188302428700867) (lf 108860778528776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 893035) (lf 9060679720)) (node (node (lf 4228112411) (lf 100062001201206) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 7305793446681575456800) (lf 44535388921925) (lf 44535388921925)) (lf 1007707) (lf 981894675969933319)) (node (node (lf 819750800901554310) (lf 125351037075520) (lf 819750800901554310) (lf 819750800901554310)) (lf 47834326425623) (lf 3260715) (lf 837755296490618908))))) (node (node (node (node (node (lf 548875) (lf 981870486713958428) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 6443155520) (lf 22542605918217) (lf 22542605918217)) (lf 103367511432038939215151126) (lf 3424565)) (node (node (lf 81000833945388945089052676) (lf 1053942375476805672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 1035953265466703958) (lf 34638307581975) (lf 34638307581975)) (lf 15772475619) (lf 3424613)) (node (node (lf 5838921751) (lf 102262634922036) (lf 5838921751) (lf 5838921751)) (node (lf 11953832472922519257092) (lf 7674737322161552801800) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7315693645) (lf 9060220980)) (node (node (lf 10805829783) (lf 100062001283126) (lf 10805829783) (lf 10805829783)) (node (lf 51132727140421) (lf 15570599972) (lf 51132727140421) (lf 51132727140421)) (lf 2023663) (lf 9060483148))) (node (node (node (lf 1409359877) (lf 85767007764508) (lf 1409359877) (lf 1409359877)) (node (lf 11476967565) (lf 128650914381888) (lf 11476967565) (lf 11476967565)) (lf 104576584825608357357961242) (lf 3375425)) (node (node (lf 1433735) (lf 8053588008) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957909018) (lf 126451891093600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 125909249589412) (lf 3482023)) (node (node (lf 1261056276323024916) (lf 6443073588) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 927851487757353094) (lf 91269397528596) (lf 927851487757353094) (lf 927851487757353094)) (lf 7449747505) (lf 9329115188)) (node (node (lf 6509830161) (lf 102260353269818) (lf 6509830161) (lf 6509830161)) (node (lf 7449731143) (lf 122056931524646) (lf 7449731143) (lf 7449731143)) (lf 3318163) (lf 126453166162006))) (node (node (node (lf 13221666949) (lf 1035913683047989276) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 1053952271081799752) (lf 16040468655) (lf 16040468655)) (lf 6510321693) (lf 3457353)) (node (node (lf 5436219409) (lf 126450683002920) (lf 5436219409) (lf 5436219409)) (node (lf 35738356211743) (lf 13959651408) (lf 35738356211743) (lf 35738356211743)) (lf 9076870068535266394310) (lf 3375485)) (node (node (lf 6862900449933387776138) (lf 125351037239348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 119310502125765) (lf 93468555034646) (lf 119310502125765) (lf 119310502125765)) (lf 679987) (lf 102263910137914)) (node (node (lf 11208532131) (lf 1035930175722324026) (lf 11208532131) (lf 11208532131)) (node (lf 101553310987325458780586000) (lf 114362363281476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162383) (lf 128649974775819))) (node (node (node (lf 900799099506311300) (lf 4295393320) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3557187619) (lf 128649974775884) (lf 3557187619) (lf 3557187619)) (lf 53332555735073) (lf 3440987)) (node (node (lf 12013707411) (lf 100060658843700) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 7305631303900850290696) (lf 4765294659) (lf 4765294659)) (lf 109412288176133265261609002) (lf 85769960259595)) (node (node (lf 88521223348365) (lf 100061330014262) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 91270202834976) (lf 1663051) (lf 1663051)) (lf 7986798679) (lf 9328836672)) (node (node (lf 15369281669) (lf 1026922977675739194) (lf 15369281669) (lf 15369281669)) (node (lf 14161584277) (lf 1044953874765119568) (lf 14161584277) (lf 14161584277)) (lf 3178785) (lf 85765396955164)))) (node (node (node (node (lf 1204357) (lf 85769960456220) (lf 1204357) (lf 1204357)) (node (lf 1333091880732491784) (lf 8053768256) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 6510288983) (lf 3359031)) (node (node (lf 10537246853) (lf 102260353220648) (lf 10537246853) (lf 10537246853)) (node (lf 105015642841255) (lf 128650914381910) (lf 105015642841255) (lf 105015642841255)) (lf 15772442787) (lf 3424615)) (node (node (lf 100066162565254) (lf 119852807749684) (lf 100066162565254) (lf 100066162565254)) (node (lf 125907571876035) (lf 91268860657676) (lf 125907571876035) (lf 125907571876035)) (lf 7449960495) (lf 9060319284)) (node (node (lf 12819095707) (lf 100063611895862) (lf 12819095707) (lf 12819095707)) (node (lf 100344827885064449117683724) (lf 93469628776486) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1827007) (lf 126450682920971))) (node (node (node (lf 2483134469) (lf 1026906483658850332) (lf 2483134469) (lf 2483134469)) (node (lf 11409850508) (lf 1053952271081635912) (lf 11409850508) (lf 11409850508)) (lf 122610245066907) (lf 3506497)) (node (node (lf 1695919) (lf 109957605818408) (lf 1695919) (lf 1695919)) (node (lf 105015911211163) (lf 1053968764695822438) (lf 105015911211163) (lf 105015911211163)) (lf 61029808136231) (lf 3391859)) (node (node (lf 50029725442067) (lf 8053686324) (lf 50029725442067) (lf 50029725442067)) (node (lf 1035941177349128326) (lf 114359142055956) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1657385143260282928) (lf 100064618446902)) (node (node (lf 88521290514576) (lf 1035930175722225722) (lf 88521290514576) (lf 88521290514576)) (node (lf 14966989007) (lf 7969885243834116915238) (lf 14966989007) (lf 14966989007)) (lf 3482023) (lf 8053768203))) (node (node (node (lf 188423) (lf 8634058096983858167836) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 6443155532) (lf 12819226791) (lf 12819226791)) (lf 53332690001999) (lf 3391821)) (node (node (lf 14026940557) (lf 1026940568519524392) (lf 14026940557) (lf 14026940557)) (node (lf 105015911309471) (lf 972891876573773904) (lf 105015911309471) (lf 105015911309471)) (lf 9076870068535266164902) (lf 3473789)) (node (node (lf 1286173) (lf 125352379449396) (lf 1286173) (lf 1286173)) (node (lf 119310502125705) (lf 107762206408726) (lf 119310502125705) (lf 119310502125705)) (lf 2023603) (lf 102263641866298)) (node (node (lf 11476983971) (lf 102261024538682) (lf 11476983971) (lf 11476983971)) (node (lf 114912791167120) (lf 114362765934666) (lf 114912791167120) (lf 114912791167120)) (lf 3293455) (lf 9329115232))) (node (node (node (lf 106507) (lf 119852807651368) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 1053968763756265548) (lf 12282388643) (lf 12282388643)) (lf 12986944728738600452128) (lf 3162463)) (node (node (lf 12013756563) (lf 1026920777309929524) (lf 12013756563) (lf 12013756563)) (node (lf 13356277955) (lf 91268592222216) (lf 13356277955) (lf 13356277955)) (lf 131407411962027) (lf 4295294987)) (node (node (lf 86321998758028) (lf 1053942375476887606) (lf 86321998758028) (lf 86321998758028)) (node (lf 99739700883462732043010058) (lf 7305703374689027883040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023607) (lf 125353386082368)) (node (node (lf 56628540137507) (lf 981894675969933376) (lf 56628540137507) (lf 56628540137507)) (lf 118761350267028) (lf 3211559) (lf 85767007567900)))) (node (node (node (node (lf 1335431) (lf 8412535038512355262492) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 119854821228608) (lf 12550791339) (lf 12550791339)) (lf 66526963769417) (lf 3440955)) (node (node (lf 1187975) (lf 1053944574500093992) (lf 1187975) (lf 1187975)) (node (lf 1107989974220161190) (lf 119854821277786) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 13134604257418382426148) (lf 3441003)) (node (node (lf 5972877333) (lf 128649974513716) (lf 5972877333) (lf 5972877333)) (node (lf 125907571875973) (lf 114358605185036) (lf 125907571875973) (lf 125907571875973)) (lf 61030076833839) (lf 119852807651339)) (node (node (lf 1318945) (lf 1026920777310273590) (lf 1318945) (lf 1318945)) (node (lf 5436465227) (lf 1044931881713664038) (lf 5436465227) (lf 5436465227)) (lf 16040845503) (lf 8053686283))) (node (node (node (lf 9463472261) (lf 900805692481929244) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 1035937872303800392) (lf 7449485359) (lf 7449485359)) (lf 122060489244826) (lf 3195205)) (node (node (lf 2214731789) (lf 6443073576) (lf 2214731789) (lf 2214731789)) (node (lf 104466155389082) (lf 972859991139221526) (lf 104466155389082) (lf 104466155389082)) (lf 128108608643271) (lf 3408249)) (node (node (lf 85232590957989897410068490) (lf 126450683002932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 40136939708425) (lf 1044949472692011028) (lf 40136939708425) (lf 40136939708425)) (lf 1007735) (lf 1035927976698888203)) (node (node (lf 10805821584) (lf 900822185827434554) (lf 10805821584) (lf 10805821584)) (node (lf 14966972615) (lf 111062486171696) (lf 14966972615) (lf 14966972615)) (lf 3211529) (lf 1053962166686400523))) (node (node (node (lf 1237127) (lf 1053928081825988636) (lf 1237127) (lf 1237127)) (node (lf 4362477615) (lf 8053768268) (lf 4362477615) (lf 4362477615)) (lf 12913153249393756454942) (lf 3178833)) (node (node (lf 11879587985) (lf 128649974775848) (lf 11879587985) (lf 11879587985)) (node (lf 12819292335) (lf 8191020976244990836744) (lf 12819292335) (lf 12819292335)) (lf 15638249700) (lf 9060122635)) (node (node (lf 18143888187405) (lf 837769591349788726) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107668906181) (lf 122055857782806) (lf 128107668906181) (lf 128107668906181)) (lf 135255098540210) (lf 1053944576715079738)) (node (node (lf 15235113123) (lf 981886979791339578) (lf 15235113123) (lf 15235113123)) (node (lf 5839151171) (lf 122060286967896) (lf 5839151171) (lf 5839151171)) (lf 3162395) (lf 125352379449355))) (node (node (node (lf 1155211) (lf 8053489704) (lf 1155211) (lf 1155211)) (node (lf 837769598262853778) (lf 1026940568519524438) (lf 837769598262853778) (lf 837769598262853778)) (lf 6913040483) (lf 3375457)) (node (node (lf 29139004465171) (lf 900822184887795764) (lf 29139004465171) (lf 29139004465171)) (node (lf 15235342531) (lf 7305703361494888349704) (lf 15235342531) (lf 15235342531)) (lf 130857655943338) (lf 9060483112)) (node (node (lf 4228128799) (lf 900819987475267638) (lf 4228128799) (lf 4228128799)) (node (lf 981897982089117834) (lf 118757993938976) (lf 981897982089117834) (lf 981897982089117834)) (lf 1693419988264583256) (lf 9060679744)) (node (node (lf 88859811120685952352403462) (lf 5771984960) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 52232775720983) (lf 3522857) (lf 1026906483658653724)))) (node (node (node (node (lf 1597587) (lf 8043618171436002656284) (lf 1597587) (lf 1597587)) (node (lf 15772115115) (lf 8053850176) (lf 15772115115) (lf 15772115115)) (lf 1777864) (lf 3244351)) (node (node (lf 1302667) (lf 119852807749672) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 1053962167626055770) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 125909316706469) (lf 3375473)) (node (node (lf 2214764553) (lf 109957605818420) (lf 2214764553) (lf 2214764553)) (node (lf 56630687948871) (lf 87970862596116) (lf 56630687948871) (lf 56630687948871)) (lf 16040943791) (lf 125353386082356)) (node (node (lf 53330676293663) (lf 1026920778652483638) (lf 53330676293663) (lf 53330676293663)) (node (lf 5302214727) (lf 108862791794726) (lf 5302214727) (lf 5302214727)) (lf 3195139) (lf 125353386082390))) (node (node (node (lf 10000375941) (lf 1026906483658948636) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 8486484168583169130568) (lf 4228243495) (lf 4228243495)) (lf 6510321755) (lf 3211591)) (node (node (lf 3288473609) (lf 8053686312) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244535) (lf 127554489901094) (lf 35738356244535) (lf 35738356244535)) (lf 135805324288199) (lf 3506553)) (node (node (lf 120407060603027) (lf 1026940568519524404) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852101) (lf 7969714098252183502870) (lf 48933703852101) (lf 48933703852101)) (lf 1007715) (lf 102258876825611)) (node (node (lf 2885984291) (lf 102260353368122) (lf 2885984291) (lf 2885984291)) (node (lf 6510223439) (lf 1071984266475061296) (lf 6510223439) (lf 6510223439)) (lf 3244301) (lf 125353386082400))) (node (node (node (lf 4899282953) (lf 1035913684256079900) (lf 4899282953) (lf 4899282953)) (node (lf 11879694480) (lf 1053962166686400588) (lf 11879694480) (lf 11879694480)) (lf 53332690018385) (lf 3359063)) (node (node (lf 5570207763) (lf 126451891093544) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028256) (lf 7969669054559328321544) (lf 175926223028256) (lf 175926223028256)) (lf 15638233288) (lf 85765396856843)) (node (node (lf 10478164982626875768844) (lf 8412553067204515938358) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 119311039013001) (lf 7969930271034297679894) (lf 119311039013001) (lf 119311039013001)) (lf 2023543) (lf 109955995140107)) (node (node (lf 55528894308389) (lf 1026922976333529146) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728659) (lf 7969930297422576746566) (lf 1728659) (lf 1728659)) (lf 3440925) (lf 126451891093515))) (node (node (node (lf 1155085) (lf 981884780365135912) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703188) (lf 125351037239382) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15504023779) (lf 3514795)) (node (node (lf 10537312389) (lf 102261024309300) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 114358336749576) (lf 1613893) (lf 1613893)) (lf 7315742821) (lf 100064618266676)) (node (node (lf 6375596059) (lf 1026920777310109750) (lf 6375596059) (lf 6375596059)) (node (lf 51132727140427) (lf 8191237162221244547104) (lf 51132727140427) (lf 51132727140427)) (lf 1007675) (lf 981894675969933323)) (node (node (lf 1035923583015338118) (lf 126450682921024) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 65427317907527) (lf 3309867) (lf 85766202359836))))))
set_option maxRecDepth 524288 in
private def p22133 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84a35dc0c119011ace06b8c088d6327c45f646a7873231ea34ec06f18fd1a6611c8c4a80c3013403044e98af613a2275c57b09d5139e2bd84e689cb15ec272442b8afa10aa212c57d084912662ad849883e701440f9408980de022210ac073042904ce0388132826f01c409b432380a60c8a042c06f01090dc603a83708643014c190432580a60c9209ac071026907de02881f683eb01440fa436f80ea0dba043c06f010d022e037808a8d270f0c5f742818aba0a0213fc55d04fd0a0e2ae828284fb157413e45758ab215d2152c57f054910a62be8428884f15f421342a98afe0aa2153c57f054d15e62ac85788937156c24d44958ab6125224bc55b092d018e02b80628d1f1aec35846878d761a3a330c6bb0cc119fe35d86868c9f1b2c36446498d96193a2eec6cb0bb9168635985a08b8f1b0c2e3459b8d86166a319c6c30c9118c631986308c3718cc30d460d8c6618322fbc6330bed179631985e48cfb19fc33e466b8cfe19aa329c67f0ca5178e33f85e28d231a9c34c468d8d4e1a42328c6a70ca1191e35386468d131a9c34445498daa152233ac6d50d2519ce36a868c8c4b189433a463b8c4a18ea2f5c6730bd519c634e86708bd31a742f4459f8d8a167a31bc6c50c6d161636985848d9b1b442c246c98d921612356c6cf0b0916a636685848a931ab42a4400b8b52002a2d2c5a50015168e2d1800a8b431684005459f8b3e002a2cdc59b001531462ae8c5098db15f46364c17808a305a1bbc07d06ed07f602c81fc86f301f41bc420180b208020ffc05903fd080e02c8202844701ec111432980b60ca2088c057022101ae02a806a8217015c085406780aa019a0a4c0790291051e03c81468657016c195432d80b60cb2605c2f31815325624182fc9927061c084c057021131e6246802298cf032c048c0770121043e02b810e84bb08d406182db04b900de01b80c90cdd114e2298c5f98f20b2a197c05b065d176e63385da8c4719cc31145f18be21acc30f45d78d86175a2f9c00b18be17ca648c22f191f033412f4c8d83be2ffa645c1870161173602a803b00cd024e2e68092991316ac0444c87848e097a642cc450b69320e02680750b4e18f2355c6ab0c6618c4171464b8d8a192a1bdc07d06f532061a083c698ff00940444c7d813a097a31ec397009a0bac31e4c7b809a18f619d83228b97024c2e585b900c117462e880928b8f171c04946358c7a1b0c31a830698f331e404946af8d961abc2a44c798b9a188634e86209887002c0498c430b3d17fe33985fe988f01ec6234c7781c631d2086c057021931d602b8195021531ce02b80e318e518e6359863898e7061c08546458c4a19122d5c5ab012517262e4809298e331841714c6f8b7216fa109c2a3042531b621f83d5089a109a620c059188131960558c6498d701cc1094c69841a17d435e46158d961852633c69d0bf9319604c825e98c7035c12f465d8cba18942e245c38bfe19cc2e14c618d7218aa1b4c21506d217fc0058c5f8ce6169262ec57518b7161435b86cb0d9117d635385f498b3015c071810c988309146204c5787a211b2332c6cb0cc9315612c82dc8d731aec35c45cf8b9e024a629c55d04ca09fa628c26504f917e610a8093188617e260cc03b183116e635985b88c271b543094c4d8aba09f461e85748b7b1b142de4c018a92161460086ac989701cc02881c1189a0854321c5ef0bdb1b142fc45ab8b8e1b0c2dd45a78c8a024c2d585d08b3b17b42f9859d0b4e16d43218c4a989f172c0494c4b98960182320c6b30c8131360e081f480c700e40314c4b800a0c8a624c69d0bb5176636285d8988f07241114c458d8618f2621c6c50b91052e03c814a8213038c08446958d961a520a6c07901d20532620c1c703f901a602a80688d4b14b42d7c5af0d4930be02d82ef0655019601e80648d8f1b1c2c2461180f205322d9c5b30c21074e617861283a307440e9855684f703cc0ed827a987f04c40ac4c27984e184a61ec6b70c0b1b2c30245ad8d7216b431582dc9877094c16e4c3987b60fb2619c58508de30cc36445b18cfa16c431782de986f30340114c3583520b7a313c6270c1f1b543074c338d9619e2618c1a505bd181e30382df0b5a18aa617c6d50c0530b613f8c0f8b0a303c3034c2b820e0a2a358c6b10a9117562d885d48cc71b543314c298cc6309e36a86b48cbf1b5432f4c258bbe308e35d8606880f15ac2078107080d3086183800b0c6a1b0c2cd4c1f8ae6307623583d18d721aec33d43c9879202741e84c1b80aa034c0314c1980aa0d840344c1781ce04021aac2f306a9305604c809d08b90c9e02d8326896f12dc25f85568147028c05480229827140c2ad849b182316143438c0f8d761b32606c1cb039a155a605c05b07620c9a337c05500c506e6361866e836706e404c81b29813097c603c0ab03690d5603e83b106ed019602a80d506aa0192602c58505ba1b2436586288aef159420d8576980710942c2866318031b543634bff8ab215d424b8bfd8d6e1a16365868497f715f4220836d08512fe62ac8563082a15da5fbc5590aca15da5fac3dd07be008a5f9c57f04d60afc1524bf1887e15f422683d508492fbe2828445071927c65f7840d082227c25f7c9ed082e281a5f6ca0f143e102c4fa4beb83da08322b9c5590ae52fa61e083c514d1) (ReplayFast.packedGroup 6 0x15e42228c1c801b12840064dc7882e102c3d64dc585d60dba6e1c6b71b83181413e4d659aca15e2191c0a5012e06dc58f40038012000c19146378c6e16da58fc05700aa2c7a375c2870dd536fe12c82e295e3016c02c805506720d0c5784dbd87b611726ddc1df1b7334146dbcd5b04f936d617383069b6736cc3cd84190ef536ce20784130f0136c639a87c103da1bda58fcae1163e2b4402b80551b5f044c56d4b1f80ae2b8402a8ae495c32b8408c811f16352b8658f811516752b5e02b805515c22bac0898ad69b5b05040b5475d8f0206a43ae4dab984619ea6d4c05900ae0b44136829e96a3016c02b805516a22bf408c8b72970b08241038b849b4f016c02c8da588fe1332006c00d002e07a26d1c0a9012e0f3a2cec59d03e9189e31382de9b4309b415a4d9f831a042a6cec2e7066a0c826cdc3c718f6196a641c03d190519361cb837d07730dbc18386390c990ca61dc832889f7121c27d4d99815a02740db4d978a36121c2634d9585e20dda217c42f0c21364e0c182410595173e02781810b9d364617d85569b1f08e40fb4d8d863201142534d8b83523626673857889db0ed427682fb06f11a46356869109c919a634886689b0f19d43014d858d6e1a1424a4d7f8a0e35fa6c1c03900d1360623c84949aff0c0c24a4d7d9afa1a2424b85390a8a15d461e82809afb182435e82811af714f42ba4d138312344a6b7c47f1add0e56356865107291b2e22286cb0d2535e6285847b09c90c5e1878317004535de03e807b1941303e2ae8c0e9aeb2bbc5ce8337173d35ce33f86a29ae303cc1404d6f89a6128a6b6c56908f630026b5c4770ab630026b4c07d00f210e213bc2770aad359e68a846c9acb1adc3028c529ac709fc6b0c60d0d8215ca6afc4fd1a9d357603b807b0459356e34486089ab3098c07c827e9aaf098c13f4d5584c63132607cc0f18a1354e35b860518a135462b28d4f8ab231726a6c36d09c9352e23c84969a930db42124c2b8ad630aa6a3c07d00f20bda6a2c07700f205b26a1c6ad0b5e14aa6a0c6a50d5934fe35686890929028611680a1012a097a69ecce509cd1e4e14585b30ae91e3603e807b09fa14142818793192e1e3269dc57f0c9d34de2b28d369a7314143664d318c1a34c269bc28b0ae616ce2d986c09a6b09946164d338d0a193c29f84969a631b042ba45a78b4e0c82697c249039e07fa0ebc2451a5507560ea81d70aad34b603982330b9d34ae0e381fe9a5302641e640db81b60f322cdc051037a166a693c0750742171a692c0d7031602c2691c3b9065934162818d049a43126c68fcbfd0ae9347668980b100f20ae2668ccd109cd346e2968d198b5e1af268bc42306dd345633e86cc9a2701ec12580b09a23167c2db4d0f8ae2155a686c233037e0852685c0af013a07fc00880669a13063407481109a0f308c3154d0588ee125a681c6730d053406072814699ff0f6c1f54cfd819e0f3267dc6ad0b5e14c267cc2630c1a09f267bc43f08d9335627f8cd499eb0f6c1f84cf38a0a16a2678c14102dd33be18983f299bf1ab434884ea99a7087c15c4ccb889610da3efc48109e51f6e2f186cc8f8719e423547b585fe0faa3d2c141086d1e3e31b86588cab06a423946198f8601d403786550c321944677878f0ee70f0c28283908ea703fc1f846558f86334c32a46e3890a120c01146558f861b8c35f867d0fbe19543d2840d089611ac1e1878e8e6f111c66546e38fbe1e942b187c3081a15ca32ac6550f6a1f7c3e187370d6e1b8c20687a48e6f1f0c038866518da1e92371c6550f6a1b8c3e1843f0afa1f7c2ac8bf70e6e15bc3b9855719be1d4c16885990566142427787db09fa33942744cdf80e201cc154853d0ae51dce038807304c209b466f46e38f8610fc2be87df0ab201c403a83d3085219ac36685050f1d19561ed8cef0fbe15643e1877300ea01bc21b878f078614141c886550ca217943568ccb0afe1b8a677ccd30f8533b61ed843499d70504674c3db086d13a603a807309fa13a2673cc6105bd1b8e3a981410dc5339634886ac99c70af416f4ce1843e13d266fc2a90ea5337636382650c260aa266dc21f056533663658ccc99af09941544ccd80ea01bc6664cd580ea01cc6634cd3888a1e3a668c6b90d2d333e62d8572999b0f0c1c84ccb80e201bc664c1a502b5199e63686670d7215ca663c47909d5331603b80cb0161330e1778347064d330615182ca997f01140f44323864632140304cbd890e13ca65dc4a106360d5c1f64cb9817600c41c58088996f16d40304cb586be01aa659c193021531e62478c789963108422e42f787b610ea17ac2f705ea155a2f5c5eb0b4932be05783cc995b061c0854cab81b6097a654c39b0b8d329e007866e994b12042514ca3887e16a2645c0571915328624384f8993f11a41e34c9d85ce0c8264dc2e70b3d0a4e14982910aad32661db832c992f120427c4bed804a02d45f642a584ca0a92644c38b010d320e1ac8068875b0eb41934c8185de0c9a63fc021063531ee2dc806098cf0b9c1914c4b8a06193a604c657078d2fbe0c9810e97db02142e1821493e3161431882de8dab05fc2e346d381a21b4601c866e8d9f1b3433e846a8d97194c36646c981c6042a14ec03f02ce319a14ac2950a9e0a72362c06f19111b0e1cf8c828b3b014c2ce421380e6)) (q (ReplayFast.packedGroup 6 0x370e6e18bf682bf01fc0af4c5d8ad2156c62e4e378ac215d271ac26304f9364617c8d90964b2c942c24cf999f21612719c041012138c61318e2a9c5f06944f84e2d84a608a26c3cd8709d538ae0ed827c9c53141c5d74e278aba333a712c5071acd388e17983b106f1388615c8e1f8566063c0a44e1d9822125a6e1c2631b851a462bd847909fe1a4270dc6b70cca2fc270cc40d14f5385e6f885729c2b01f45fa83eb07da0bc407e80229c27068c59a4e11834620ba522c41b083a29123dac4090f69383e2ac855b129d2e3615f8de889532e342544e0d8ab215743914dd18ac6374257ecafd05c51f0e33287c29c17140c6e94e0981e609fa638cc710ae5331e27f8cc69c0f15942ba4e0585a215bc2cc4e038ada11fc2684d358afe157469a4e018ada13426ffc2991bfb063407481489bf7076c2534df98cfa11ca6fbcdc30af12ca632785a90d6e308c59485749beb11dc2818d3e9be711e46b043cf879e0b8a6f8c4cf0d6d37be68382e298c30b8c63085748cef198c33b4ded802607a26bec1df1af90f4623983d10af1074e66b81d318a137ae306827e960f2c1c5fb4de999ce2fda6f3c1e7094d3796611827e9bc7076c1414cdf8af6337a6f0c5030b091c2e006870a9bbf096467d4ddd8486097a6ebc55b1bad376e0d281589bb3073c12482229baf15ec27f8dd699bb15fc66e4dd788f2337a6eac5031559374e62d85788fa313f428187d0920b15fc2bd89049ba310346674dcf834a2cd26cdc0c11b35362e20d8d8a9977012465d464d85d219326bec5031af9330611d8cc08d8703043614d618a0635826e6c02f0111322605d8c88999b141466642138476084a3c7c3970f1d372e0c88b32879700b41e54d9f81d2367a6bcc4fd1af11a7605a869c8aef15642bb40f1832203c26e4c37b06f20f6c17883f09b8f05046dec4370aaa0ae26d9c07100e6335a1dbc3b7198536a61e1846a8f6f03cc1f847a980ea1ea45f887b69b4715742bf86ac9b3b1ae42ba4d8f838e07f26b9c55d19c935860ef84969a5b09141014d15803a003c0f44c3f838e080261ec5030929300624084a497cf14c468c85788b3b0ed412684f10a49000e001859c97cb07046c74be389fa14142818a6a97bf15c423f84c697bb034c12f442f9ae614b2078c0f1085d07ce0de823f03e52f6e0c88d0097a3110c61f4bc38916008a3c7c2e906fa0dba194c4bb065118d610f8228860f0cfc1c5803107320b9c18386351b390c1e19f838b006202ec20783070f1e0f1a082c2e707320e2c0188cb90d8a16fc082864106412ec62838494975f158423b8d850ae92eb61318c0097170f341b14b898b7a02125aec5030a552cde2d68578966b34542394b3388620522597cc6b0bfe34b2596c2e308e62bf633e862e95f703cc1f9400d801a2b560798322879f31842bc43cb82ae02dc043434385fe33d219ec55107e1003619880a9012e0f3c006833d00b6015457e8afb06662bfa006cad506860d04006805b17910d0e006833d00b62f0a19bc6bd0af10036198833d066e0cec054809700ae00341e58b5c801b017c1a1800c964b1834141433d95aa0cf402d805507d22b44596833b165d2bc62b185728de715d461e827e86871004379433d8662368c02d8af106860cf419d8bd086872f2c1a18bc89613356c24d4af180b6015457e8b0106722bfa569cd311aad1bf60a08da08de315bc6d4449d9ac2314a19ac1df0e35003637e800d0de21f2c02d8059066a0cec19e8ad315e21f0459b879b0ac615cc35b86bd0d0a16bc24e856d09a2142428c87c509fa14aa19ac00d0de21f2c02b8055164a2b7c19a879b080615cc17f86bd0c8e0d141e0878695e30c743cd4ad3866e0cec19880a9012e0f3c5ed400d8dfa003405480a500b62c945f18dbd07d50036378800d00b6015400b8ad3077a0fa45788b2516112b4e378800d0152025c19883cf15a52ca629e827e964b1bc459287ca960f1adc3028d5695a7016c02c8055002e2eb458383e915a52c96208879a96132c24569cad317ce2ec45924af180b601645d78af117592c965c5834317112b4e5f0834317c90036006805b00aa2b4c3788b2495ab0cc46d1400d866202a404b8ad506762cd456a86f10662368c19b833b001a2cca592c05f0ded0036594800d16492ca602c8b291763081c37b4ad580aa0cc46d9841f15a907160e281c30a9112b62568b0b8ae6152435a449d85fe11d424e84870f7e1f1427f84948de3371c1e286f1066202a404b8055079e107c5854b0d88f213fc24b4b0588fe129219ac0a9014a01541f583db08ba2c3419a8b04971b137c26e8b5f88fe129a378c6f10dfb0cc420f46f1878a0cc45ef833d0de215e435f867d08e202a404b8057079e04645af46f197be0cf419b8bdd0de20f1419880a9012e016400b83cf17622f6c5f38b8d040e1bf25f3c4a1197d2f7e6e383c506622f7a59bc3310152025c19e8b3697bf02a404b805b17bd2f765ee8be697bf0f3c5ef4be78662371c02d841f17c92f761988337067a2f9c20f8bdc97cf0cf437883c5066202a404b83e9166f0f3c5f346f1878a0cc405480970de22cd61e78b36899f181414144cb899e152c26546f1878a0cc4054809700b61bc41e78b348de30f141988337067a368c59986f109bd30760528097036d1bc602c8b2909422c9410386fd0de2) (q (ReplayFast.packedGroup 6 0x18425c2cb8500453d1e24281e509493d160c286109e87008c09e8ea681e303c41f64daf888a21aa570cae115ca36bc5684e8f887e3a3a7a0c31107ba0fc279fcf3f13ae11044e14f3f887e11144e04f3d84220a92574c07d15d136f609f8dbc8487090c12384f4991301242514b3f80623222574c2f100452b7e5748adf023e2cfa574c113022a2ba279dc2f906ed32ce14d8cb3052d181e303827c9e73093c0ff40a387c604fc0518f379d9610ea051c435086e0de409f80a29e6b04ec21b4b8581fa04f40c44af58ae23cbc2ab4aed95ea2bb45c28b829d4b106c7524f3385363cc607685569e5f09bc7984af59e5e2bd2798c27100453cbe105820515dd3cb65818bbb1e5708245d44f2997ea008c07e83ec9e4f155414b4cdd8aba337257acb91170a2bd2790c26504c6257278fc3c117d53c7646c81ed154d36f61f1843697d7141467d4bdd8a0a333a465c1ed11c51f0e2828d4e8033120410f84f5003205046de8597056d0066240821f09ea13e41da837705f20bc42518f23094e00640108f1f06aa01f41b3851f0a323c7479081fd011a0984116825317ba036c06b81db02da05c409680f31cda13741b184091e4e1f0c14086090c0617d4331842907aa263c4658beb15191f0e497893b0f862532793ca6111a62a5c4ca8a9d078607b45d14d4184b23502792c91904b221da78fcf1f1e47087c73f4f1f8902087c27c84f5076a0ddc17884a70946076c17c801906aa142478f809b011a08b412980db17ba146426e8363081215e435b86bd0c0a17d42d78f2104c214b4282827d11ce21ac5f5892a9e430acc2c985569e3f120410f84f509f20ed403e8f1d8a3e02c416a8f1b82720ada584cb0904f93c664f6810712c53c5e23c8d7e9e2b050421d4f1394e20db454e4f1188f21392787c10716a939f62208e7c9e1b0b5409c82b49e17105453f4f0384c63c0c73e4dd18ab23742784c10715653c0e2048f0307d93c1e15e8d369b6f13fc6db4f058882299a749c57b08823a4a781c0f3185939d673a8496978712245e14f0182820ad277fc0f31df13bf67758c6c9df70cdc24b44998cfe308c141827d01e6151424c83f09df30bfc1f94ef78352041c59d4667881a199a77ac65d078d3bce31985ba866f1a2419b4bfd97fa15e2705c44b0a121662597c233165d2c2e2b28b0a9a97156c7054bfd97fa352a778c05f041d10be27f8259085e352a777c8b708822332776c67f1a091a3e131856b0d1d3bae096816a9dd30f0c59a449985fe1262773c47909cd356e0ef8d5a982315ec608462d8c5a14c26adce351ab6352a6dbcdb71a953b962d48c230cfe09f42a284968d571aac2984ee38afa15ec54c4ee1835237e2683cc351a0e09fa2e9c6050ba53b7e23d85690a163b760f684b29db70ecc22e46698cd2139217bc14105ed3b661b6838c8f870f0c3e14ed7878a2f9a316c5af0c59199e2b186669dab09645f34d199a3214c2769c57d0af6297a768c04302dd101e1ea844d080d14be1e1852e9d9f0c5c2514e2b84c238aa34fc4b30ce719cc34f4ecd89a61322765c3b306f13b2612881fc9d8f098c6164ec5837e16842fd8c6a8517098c1454ec383520b8a760c57d0af62a52687c47f1a1d3afe2a0827c99a333442ba4ebd84c615941444ebb9d460aca75cc43f0f850a5608582949d6f0f0c1e2891a9d6b103448e47c398da11343e14eb38aca158c4744eb1883e0faa757c925089a248a756c41b082a24ca0c4ce9b056a06240b54eab8ab2374a754c445087e2492753c2b5056e01ec7514d45812a027c0db8d449d4b105420e8a329d4709cc13a80229d4312140ec4da9888a36a274fc5731d3b15942b18966985b15746164e9b82d605bc06581b69d3315f42bd8a9e9bef15e435c8df70a8216a274bc445087e25ea74ac5630aca261a749c6c70cc62fea748c3c3088a1b3a747c44d0f862fc2746c0f31bc93a2e20483f29c130f4c2a38e089d1303cc6b14e099c120fc2743c991088225f2742c12d08513a0e13682d105693a061088e7f84da0b441594e7d8aca389a73dc64f0c520b8a73cc447088a21026f2cde50a6e15046b14e7797fe1adc6e0c5451b8139d629e8db69ce703cc2048df19be215e2738c445087e297a2efc55d0bbe179461185850a8209fa6edc4471bb539be222843f14b539b67368441087e29a2736ca97088a2982735c5710916155a734ca9b087e2a92733c927088224f2732ce651012110c49e4e65887e111c4034de58ab23792731cba304122bfa730ce6113f611045084e61887e11144fc4e5f94c61104548482d905610fc4164ccf8ab2333a630c1a518c139762a982b29cb70f6c1f58c3905e2011c18d4e5981e6355a72bc44510a9379671385a90a7a379272ac2ff0f6d394e13682cd056539467288843088a2162728c449088e29a2727c4091c9e355a725ce4b088a111c41f4e4f81e630e2413c82713f611244164827888a111c4134e4d88921fd2725ca630892214a724ce49124e11244044e49888a111c4014e4787b63916024804507e1390e2ae8cf88b5b16b42ba4e4184da0aea68fc4ff1a3e360270dce1b0ae530466088d809c7f183471f4b0b84c62c2a71fc53d04f938ee18e84111c7615ca71ec6730d6938ee35e868d0961338e0cb8ce29c7311dc2b08bfe91e315844784c3b857a30ea219c4330aad) (ReplayFast.packedGroup 6 0xe7c1758320802b120427a400d878630ca001c0030e261eb4053841b0af21adc3028ad518a61d243788b070e61000e0068003014e015c2078f0e801b000c0838409050a003405380a5012e016402b8055036e2c7c3c18b3b15b62d1407983e904c606a40ce81a7169e1ddc0158bf91a6e0d9435b823f0c0a0b24140861f040e31ea001c00d014e02a4052809700b2015c02a8003089611740db804b0812005437f86d90e561ce458f8b5103522fe42b180f307d22cec5728b67018e31c470b8b71020611c200ac0a50152000c22e844b014e025c0db804b07b6107c37880150e0e1ddc39e85630afe0c8c1898761095e1dba00ac0a500b200540d4805b0e462fe436086310f0e0b7a02dc1a9081238340528059002a016c3ac857f04ca07141f880f30f0e341a0e2c3130f2a1f542228e2480b72fe436086310f0e30d2025c05700aa103c56f8cff00961bc402d870b0e461c0c189857f0e1e12bc38f405b881e016c3bb87590352314c30587950cfa1114236405b881e2fe41b286bf0cfa1cf40d4874308d9012e39581a916ed000e0e283fd014e103c226800d050e029404b805700aa06dc001804b08c206a43ae87690e561bc439e87770ac60d94191811f02260d4c56e404b838a025c05281b7009610045a8404b812e02940db80571675000e207844f001a016c02c805700aa1bfc38386f103521c0c2bf849d00962ac459e8ad908060ffc1fd82df05c60af41608209017e0a7c001872304c212b2025c1a9093a1b5c2278451001a016c02a804b08022b9c08a840316420b7c17183e90582082405f8b7d189e00ac63d449d80b6016402b8b3908022da2201c62b0d722fe439143fd814e103c37543658ac61272191c409093a0b0e0798cf4838b0c8c706800d014e029404b805b00b2015c02a804b0586166c39c86dd0de21ddc0db877b0eb206a407983e90afe37bc5a08aeb16d62e045bf8c53041202fc1fe8103080600ac1738603038a0d922cdc2c3014e103c57885630d7e19f439786b70c0a029c00680a5012e016c02c80550de206dc3cd80f307d2127439e86db0352031c13f828318e22bac5b58b8116fe09a4238c20b05ce166a161c0a7081e3834052809700b6016402b805500961c8c36b86ff15e2158c37886b50d7e1b0438381b70e0619f431881a90f3615fc63882df168211c45758b6b17020fa411a80bf05860ff4081839916fe17240e2802b19351e7e2438ce08f37015c56b879b1646046458e479b822a047c5a0477b814e029404b8057036e1ddc56b81a9164604545a046cb8a0a1b2a191c05b00ae2d5c5eb83f917990a1e191877b050d0c8e19187770f3e15bc39c80a7014a025c02b879a8f3f0c8c3d6479b836e3bda375c05b00ae2f2c2008b5486471bac383855f0ade1cac1318e8906451bae2b7855f014e15cc3608631014a025c02c805700aa06a461a81b705c62b945b38b3b04121baa0d5c4450c9d031e36086310d7e19f40d58471018e0b8a0f8c1f109651e1e15e82948f07015c3838ef70dfd1e0627883788e5f36a43974743888a1d0a3bdc56d014e10343d1800d0ef602a404b805b00aa10243c18b8b001a1dec17f83131c521e7a3b6c2630e691d3e13282a68e6b106c7a944af888a141c6e8428984d60a22143c56f0e7215b43ee80a70152025c02d805900ae1e541e683c317922e8c5a98287095e2f042c98bd48e3715fc13285488def18142bf82651c1215222cdc0290b3632da266c35707e10ef606080c502550d966888060814f029c37b436384d60afc14440a786ca1c6c00687810f960ef41b184d30f7e140c0ef80a70f8a11e45868c8d0d161594306873518a21bc43a740a786ca146405343bd8ada0d921b1c7cb0e360d9402d8059099a369c23a84870f7e1f143e881df06c63bea1b2c7cb0f82029c28485610aea1af42d7876d04b214b42828786867b0cf4253433599c2087c72e40a780b2016c0538e031c02121c3e287bf0f960d8c6d883350e690d8e00687810152025c02d805508121e6c2b183cd1a3e0bfc1b140a78eda025c053825f0f820d943e585610aea1b043188af686cb1f2c3e08097014e097c02c876d04b22e6428587c500b62e4c02b8b4306ca0fe43cd43658eda1f042b085750d8218c435e85f5001a1e0404b80a704be09641de805906ca1efc2408af7172a08341ab8dfa95ef096402d805700aa2be457b8b4b183a04645b74af980ae01542578b4d15f2046417143bd80b601645df8bbd095e2e5a1b2c05b00aa12442818baf09ae3b5417f83bd06c936c63b68259012e029c12f849100b20a147af87c51ec236c426b8b969ec3016c02c84871c013d7e2b2850308f2323438d433580b6016402b8571066a13442a9829f057a15e4360863118aa1db219ac5030a321f1423c83351df517ce1898d6e83e706f42f981f2998305f46604f1189fe3c42773c4ff1dcd360627f8d809b9b02e46e64ccd888a3332707c55d1c1d04160278104975b15745d64d6d8af635b26f7cdef18a534ce2ad8d329ebb11042d44f5b84b2346668c8574884f0f5409884269eb311046674f57842e0ada7aacbd1184b30946294ce799ce15d27a9c0f91ac53d460d2844708d93d3e27e850514e53d365988b01022a2d52754c03d00d1399e7548e669e97120c18884a2970b3a8c5c24f49888a3742308c3db07be)))) (q (q (ReplayFast.packedGroup 6 0x1cc00d4cf3831606da051c01d014533262238cc8873f0e7c6e2437186fa0dc2596c3991659187e243861e895f00942574ce7875633f22e9c1610ba505360c6814c820b0ccc0824cd18aba37da65fc5631c75028e00780a28d1f15743474773888a1dca65ac26f1cd5315e2ac855d128906462188190986f011461b4bc38202011c67f4adf80860bc418d41b988ae06e42f3495381fe03f45e14833834606a4419494b8af21adc34286b90ab2379472a8c16928715642d48ccf0cfe14e46bf49398d0a15642228d7f0a0e14fc327492d8ac22f72289c2570a2614b248bc1a515bd203640689388577111415d480d92a6252c20685630ae61afc33e8917101a24b42228505128632d248bc94b12a6103448b8447034a315c239494392a6158c4a5840d0ae61afc33e84450786182c2358943089633aa65bc2bf195112d62b5831d08ee07b425a4c57878624b25dec10717792bc662b8af0996b24146674cb3999e15cc29f8d8497a314145e841d983f60762654c26b1855327e2b78e8304da0b446ff4c9b9a3615d2645c0f31dd531fe20a8f0e98f72ebc17f8e370d6e1bdc35a4c678a3232f22fcc56f19650a6603985f8849f035c0db4127820e049a0e8c2990536093c0e84c5b96ce2d1408c8aee977709645dd4beb888a0f0c5f54c0783be301a61ac57f04d61aba385c6a30d0f1a1c3854c278b5e1822603c55d1dc92c262068af0864f099458441c5897a071217ac2f5064d18de04d8c06861718dc18543a18742345a60fc0ad1a5130760b6803f02d5305e2d4853f0929304e10f8777003238820a4c0e50291174e07281850291049e07c81270ba6355a608c4f9076a36525edc03b00d12f5e10f822e97a30f0c2954bcd8aba30125e5c57504b231a25e4c53f17fd2f060d080f91bdd2efe2b18a74977b15e409385d50d7d2e662248cf2972f140c36b4b9581f230b2348cd430d220df46084b938ac6158453c4b8b803e004c0804b1b8a0a140c52d419183223b6a568cf4d15a22c6c0918ada95a3047408b8ad089ab121c24084d4970f367c14c4b8184c63d4a5bfc50b0a552df610f84f8852f154c2a5829696df0e6c0c185c696d703146544b6980560d042384b55867611c20e8c1d103fd2d4601e866e86530d44194801300d113061a884c11a160cb25a6c3990666319a5a5c481094d2bde1778af6968705e4693424d89e209325a0c09d064d16462c88556967b0ad41114b3989760a1a596c33319392c8e0ea82229643121c27884c88183030402a4b1f8326044258ec0d719150dc61cb82e906e12c2e0758f3095fb05dc11a85c695f303a408544718182018212ec25d05b605dc2384af786920ca2575c08d02e1276e2bd89da95cf38dc71e84770969276e2be857f13b52b7e2238b2c840f2e1c5d4820716052b7615c818f05652b660ed8634914322840d481a30fd9228645081a10fe92b5e077814688db06a457e846c95ab14047494ab1834a2f4242ac4451dd120b62bf857b0ead0aee1e1847280f301f403d80790576155421d48218d9a178c0ac47b197ee309c5f9478981f237923c2c7b10f1210fc3c247b1888211143d846698ab239ea212c36d0a0219a421247dd8ab61a4227dc07d00f613ea3eac4471c5d1f46223857f034a39ea3e5c4471b9d1f1603d807905a239023e0c07b00f20ada263c56d090e131a378c47f0de11efe2bd85010892193a3d6c4ff1ab51e8e6c08d1f0d1614f46f543fd88760ff421a479b8ffe35843f647958b061b5a3c3c82d088e110c50847838f06086c75d478380460514753477b888a112441047778902007c10f827519c2325c15c83b5028a0dda3b7ce711e0a2a523b4c07b00fa325a3b0c3191bcd024610f8635045e0334048475d8af613f4667426984d203dc13f47598a0614b23a4c507034d070e0de81c304f91d0e2b28d548e7b140c69047398a8a09f2398c50309361a2c3068ebf18251cbe28181a68e57316c71b472381ae08c238fc4ff18211c4e2b28ce68e1f121c27a470b8ad23b72383c47b0a163342053c50b014e35e2381c4870a3213d237fc2bf17e60b741088e2c851f0a3c2ab46f1839e1342375c2970536064c799810a8dbb10ec5ed84348db3155c26881d10db11b6e10d82b8898f14642634011802231fa36cc24f051e07f236bc1df034d18ee1e0853087770eec1d98cbc8c3f15b428c84c8851307b4144426784ce09fa05fc4610359006e02680bf0466024a00bc0210036005c0088eba8c17158c2268c1e8c03011c1f545cb87aa3522219c433057117160228c170202051415a459b8a9a3c9a257c0b500c109361268222895b15a40f68362893b2e1c5dd8205175111c60d685e90c0111766068cbe889f0384099440388420ffe1d98d9487f7003c1fd42a784d60a9a1fec191028d06560ca810e87f7007c18d43658c7617121a9c0d519690cbe01d84a303d1092642a81a91061073e0e7824903f90c8e6c7803b013619ba160ce9b030e05aa033c10f021a02640078066850f0ec4179832e84a30ce464f420985e23b2a101c04f00a20a320e2c2510405069e0d385391ce9069e73b8574833b113467b41038aba2c2a063c551086e10ec17d8eca81530ecc1bb40a786fa14aa052cbf507d5025e1ba843480b715642248dd28093012457440598afe384a02bc1db0461015602685ca8097) (q (ReplayFast.packedGroup 6 0x29be0798002852f13f42828a6e83a3152c2a9855103a2038c08580ab03260a5a122c1ff048a08a2657c09b195d0b3e23f8319059d0a5e24281ff052d0c8e1a583231b493b96719822c96630c643714b0196022cc408f8b7699c7338c37e4edd861a384a0d5c50703553a6e2bf8e9a9db733a41d986dd87b61b72768c3db0aad36b60988ad4859f2fd457a42cd859a0b3c0584b8784da2e1c15a40418452010411646018c020fb2671cce31b592ade21f8ab69d9f15547018753862a1d4a75dc5051a550a7e1368e8305a2367c14f4ea785a21bf2291c3db196a0fc418a830d00462bd424380a28a43148c29080b090ab141442a4ea3881a23125b7c23516dd3a6e2bd89e48537038c14d4d979c06155a65ec37509e526d64da89ba8763146c6cb83b1197929065208cbc9d2708b460680409bfb37f414f4e898ab634fa55bc40d156d31ee23b85610ab231ea73dc41f16ed049e0d1840f024d2f1e17f80f31d152f160f5861e8d071a0c33a8ee697832fd41f64a2d84b22f0241bc8370892111c51648398786350a41bc839088a20da58ac56d0a3216620d7c09d015a06ba589cbc7162a0e041be8b12962b2f141c58b14978f2c5c5e78385178d170e2e1816e9b931134619467382820bdc3398b431b9132a617f8e09020526d622289b48c4f0afc0d486271951182e21f860a9cef247c222891a97fb069c5fe880c9ceb26f472ec41f09be2f62648cc9104510b066cf82c09cb734241604df78aa215546fb417d857a2f32001c00302f9130600184c0865f000c1974c37800630da693c0031a4d254e00189528093000c024478380061e0a57ac00315e91b8e00186e2814b000c0524e1580063d0a5c2c00317092ba60018ae89c27000c7944e0380063cba6c6c0031d4534960018ea6862f000c18b4d138006344a68ec0031a4933160018d1c98f3000c66240b1800602c2011c00300452fd60018bf498bf06946df4af184b237aa561c259157f06841714abd8efa338255bc44d15e1291e0d482ba9483302c2684a3f87862f3a4dcc21f1cba2df2456c00302820bdc1ba8ea690670c646c683f08f3f06941e185b0812f000c197809700450e760218bd683ab0e740ea8c5e8eff069415d459584ea04020eac0030efe0e746a383db1372107c1f5804705e23a8c2ca814119d6075470a459580060e746a383db083e0fac02389b90efe0bc475189bd0af606cc55e8d110b2a396c24085570ade316455b81a11e311dfe1ce83db13723c5421d8145083e2f0a3bec00318f116564198a4683ab000c75382b90b2a075226ac5190f3d0e76701857d0af629044dc8a43073a1354670439d8a6e15d436086310afa27bc3bf877d0afe16047098a3f115a096416e82e315860e7414281ed1a5a2afa709ce030afa15ec520879f1371380e2be8a430a1214dc2be89ef0b02326c12c88ac937b384c70149b98afe23dc2bf89bd0afa15fc4dc85410a6e26ec20d8d6301e6317e20f8c388b6316c42394c038006371c3d2821b065d170e7a28170873b05dc64d8d1904820e740628c5e842715f4601414b855e052a017c02f037e02142e182129bbb035c6ee4b0b9616042a5dec415177939c61898b4a9cd7141c6954e4d89fa3aaa6a6c5011a99390668f880c9c0315f46a74df58ac237d239cc6850c0a1ce46b04df589fa142c64d4d2b8afa3d72660c40d15e12dfe27e8b7e96b7121c5a9c5191c012d260238ed09687087c66982b70aa616346704b418ab637d2339c45919d1092e1258d0a8cbb09ac13288ec8b673b7c339852c8713142c1c4852a838f12140e384a485130afc14485b31c6d18761c0869c8bb304c466e44e585de0d2c5a0432386462f6a216c42d07663cea262c46109c9130e1cb8381078e1974044417d97ea0fc209ac17d19820a8c30e85d9026912f65a984bd169113062ab832f87c60cba25ec52716b50cbe1f08022864700ec337809b1a5639040e38323097a130c1974323864613042624323864600ec337809b1a56071c5a181e8898b00ec337809b1a5639040e384c5065d390601d81c7062607a26f5c5051bd538f62be84411be938ee2bd86850d2a193c6c083831af11c1e2b08706876b2df41da8ce0808301040f44e2f84a62b62716c4451c9938960e0823904293026247821d09e92f7e10f822c9687134c5ef4781876a1e0236ac0710da913961cb80c516863022156c18f055a2b5a1c4c38906fa13926a9cd530ae5136e26d8bd89c4301cc1198c4e9c273a942078a489c1b087c00a47db9bb6111c3ed4e039d4a28ec20c8a849bff076c628432783be0c9a6fdc5050d8d37de17a84d0906b20d40d48858956303e45584299837e0a626b5c5031ad530962be857f11f91c7e2ad871e956330945584deb878614c2594c5591651250e28389429ba711d46e94b0589a62c126c2c0bb1b09379e115807f1991374e17f84a69b9f0f143e54dc585fe37ea6dbc3b506ed36c627e880c9b4f140c28289c49b1f140c6034d8587020e5c3624ae78ac22b9a6adc9c3088e20726aac2bf054d35262a981d09a5309940ef8db69a4f154c1388ece9a43140c45c4d1b928e202c0d289129a2f08fc11d8b8e943b20cc50e81a110ad344641281a91071332e0968cca9a17153c2aa8b22963f03ac58f4d0786da3a3a67ec2ff07e133de1e283c114b1172e22085ca8037) (ReplayFast.packedGroup 6 0x1adc3028e3503b604a42388d56825315942b986b70c0a01a46ab80f30d6a183c35c801d0ab22f8c0948205004e0afc4f28a6b1a5619cc54c41298aca15cc00e8be30d72156446d88bd1a5623441ed894b021f111446b4069803a22942b285730d7a191c35b860500d220346ab8e3501e6076c19e82ff062628041a289f280d322942b285730d6e1814510880d004f077c71a401d80d2043c00e84fd0af21b0431886b70af61564327802710f604ac4be40278af21af42d784451102096476a8df50a5a0f044cc8509004e25da034c10f003a04a42bc86bf0cfa01a447681a90576239a034c5790d8218c40348997025706a46df41298af6220c6a5887b088a2202087c01d0af21adc2ac896b09fa15ec327844512c901a623c84ff03be3bea013c4d31ade2c145ec8bbb068e132a00ec02703de007427e85650ae61b0431886bd0d1a01a408782591daa2afc6df81a91a220f0441e410f836623f2034c4910be60c4c03482591dbe2afc1248dbe80d30cc40d988a116ee2dec5b88361069a0d745728b7316ea00ac173830b16a900760f780270aca15cc35f85d50d6a183c35e868d0d6e18144048edf05c211fc2f9876100d200746ac890900be12c4083812902562b6c0a88d0915c500763ff882504c6017c414810718562b6c684801d021a043c5718af301d62b74151881a85c320c46ac8914840b159471a85ad040a3af20cdc2c703360b820f7c1ef004e15942b986c10c621af434686b70c0a13f43ae85171dbe3b5412c82e303520e244a485f3124e0f0473b43899c6a355c0ed80f30711145e2b2875d1b5e15942b980270d6e181471a8d5703b611c6079833d1cb60c4c754841f15a10e2619e8e5b06263aa4570819705c6094c57681cf04510d1602f83c1068907be01385650ae61adc302875d1dd6355c0798e6119ea30e40cac313083d009e01385650af607bc0ca8e4b1abd06561c485650ae61adc34284ff161a360436b82ff03290e260d988a116f62ddc26f84d706c20d741ab834d09562b945ba8b7116e62da46428b4c83df15942b986b70c0a1a142bd81ef101213f423c879b0a2e0e22013c0271cb906f62338dbe804f009c0de85650ae61b0431886b70c0a1a142bd84fd04b23b543ae82e305ba06a415f8471128e277c2cf8d5701e619ca238cd810dae0e1c49340278aca06f4198875d08e215942b985590df6231443980270a9111c66548dae837b06f42b285730d6e1a141c4857b08e2282427e8f4913fa37cc4854389943237cc48841bd8aca15cc35b86850d7a16bc34a86b50dde228c43384fd08f22c346c081e111360e240de48fd914239ea404c8671ab21fb231bc0ff01fa1b8a2fdc1ed122906562b285730d8218c40d9851516f62e345bb841f06c206545724517888e3aaa0cac515032a2014436820b157d06560838bbd167603cc0868d0917de065467a80eb056a2de447e844d11fd11c62b285730d72145a0dec4790c1e15942bd855904c6040c6468203037a22721bfc50b17a10c7e724864e83e335e41bf8b7e83df244c6ac882e803b04340878d0917de03ac00e80ab1679014631b8c78804f041c5fb86b50c1e32dc35f85d50d7a16bc346856508f607c418f82510a1637d45bf84b304b601440f78b2f18d6066c2fd8bbd025616e4013847080cf20240338c7e901331fc0878c59030e2c0228bc4ff0af615646548eeb0b5114560d08808896324346ac8828863f11ec28a831f096107c623d851703e1152635b86050d6a38d42a48d5690773d1441d4c039cbe06847088a188e37157438d47079ad2300a144c5610511160629b85808c171034305425189fa1c1a0c7c0c504a102fe06280be8297063c0a54c178af62032155c0d919e5028e00f80a284970aac1254b1f85222c7a37bc55d0ded1cae2ae872a982315ec69e4bff982213d25e4c55b182d07ce02881f280b3111c02c4b818a062ffa082c0bb020916062c08bc895fb15945c040c381862bf25b5c17916d50976061825c884b110421242518732094205fc179017d303e2bf8c0e8f071f043c145498066183c13182030af6152272fc82f0352214a404c1a9101132a62bc86b70c0a1a142bd8479195236026fbcef91b0115362a68df69a031dbc6c08cc59cde397a36ec6dd06f202b46808eda87cf0f9c2ab485785fe36020dec3d9037919fe16a82d3198917be73c88570892299a24ac5590b52353c33f85390ac6159424a89888b3f251c5318e7d1521152607a81bc88fb106c78541f5820e3c1a0dec60f020e30ac14681bd047e07d42f7859f08fa0f5c2a44daf9b5e21c2260c56d098131c60868c5907be0fb20afc57318e21adc12985dd02be08c2799cf331e861fba7a2c43f10793d0e22087f29e67112422188b49e63265c22388168fef1fdc22488b89e5f10544c44d998ac615944c4430d8202008c1868002912f15fc2bd889691e315944784c418ac23662408c8111b863922265cc41099520464088447089225f2716ce2d116e111c3f74f29882a273a408c811088a205242bce7910ad3c9e0968ad49caf112472b4d998ac615944c54d13827a38540b782b902d602346cc8d129e3311042228a929dcb3b941144f0f819608b2782c6dd1871033e0678e329def277c22289c49dd72444222890a9dd30c447094da58ac6158449b42459a5e0912167c311059d))) (q (ReplayFast.packedGroup 6 0x1bca245c50512510ff61ed83fc87c3167c41d41d9891607621b9c3e106e50ee621f83b8917b141c71d48418a0a3a42053c505014d209e2ad8e3c86470d6c19145239a8e148a40ac56f053d025e6b48096864f140c19347f984de349a197c5751a9e1af42bf85af13be2f444e240919a7623e2009c21f01220e74197800f002633d43bf85531c3e334a3bfcb7d076a0dda323c1a3098715e4208c6bf0cfa0aea1f7c41b14b90a5e2c087f91a9d092642b88bc83f7057c1a2847f094e2b943b083111c0615c423f81fb059d091665a82ce82bf057c12283131a8a0cf2122c15f1a8a0cf418c831109ba3d1c65941f986220c646a38e0301461b8c76841d183f2091205dc0bb0985057e0e884091d4a0c4c67f8add03a20a5c0af8249104e17bc3238b771c590a5e2be857b1c323b02124c5590b0a353c31885630ac2145c4238a8118be231a0e8c15f15ba15e412481d10dba06545f442498af2057c56e8ae5049207460e883ee849309b42b78cbd1da1074635e85af0d6e1a542ac841103a22f54189880d0bde3a3467a41d18d7e19f435c82491a562a5450a877f109d057e56e81d115ba36c414b85610a0a13f40af441197aa2ecc0d983c90bde287475583c115750fbe76985590af23aac40a86b682bf160c50e8a01108203e40af41d188122b942088313094e15440e883ee8823141427e8a55082228ba5eac57b17aa3aaa65ec0c71b3e32f240ac81510751c6e1ea871a8c6f154431b83f0997b15446a446dd9e0a30e467f82f10db9170e00780ff0b852fa65f48cf483b309bc0ec4cb3883e384a657c44519f5235e46b83c3117932ae6c68e1300460fa468948d18af62342638c4fd18e132a60a080c700d2129a110c221170932363b08ee8867b129c31b833c990b11146a74c718a0a2722635ceb31a9d125624a880c97ef0f0475b891e97df24c4098880497d32e2c36e4bd98a0a255a124c6b91a561adc2bd87bf0492193a40aced3102a193a5eac1f11cad2eee5dd84171d692f2610f8bfe873b0e740484bbb9266104448f4bb383aa20dc755439388920e4a572c01d1776300425f8ae496a712045d98b52977b14dc6ce4bbb95ba00725c6c367171907e669781f919212ece25d83550fbd2e3628487de96f337f415a4b7784b237d224ec4490fd9081e1038c1b09391dee3bd8d5a8b972a2454d8aad0b9629b25bac51900292dce3b4851c96e332bc65546438c863892520c48714812b96240856d0a322b9452046838d062c3228fc25f1dc9147628f851d01612d567a488c4967b14145314ad195a23bba3c9c4870ada146459d8c6706aa1342135c56504d61e4a59dc5191643073c3874b178a0a348211ec367192d04be097823c9603106c7944ae5802a1f7c26981cf16412b8e571898f0ace2682571c5690ad62a32100c201097e071a56ecc0116960c4c26e4adb883610544614ad1887e111445a4abf954a21740d28a22950711341094a5d882a2a0a4f9c5190879279627e8dd4933713f42858c10931b21742238aa492df3bb42d44059883201624adc85f1297112453848fd85fa008a46dc57f0af627aa452ccf518720d5c20f48a3862a33d2450c45b1e690cbe048803f17ad00a60148b5485fb0cbc17e443d887a01ec3be8cbd004522066a388808ff314e43fc488788ee12ca441c3c30f9520d613582bf1a6d207e40f883491031df4768483d8a6e32ca418cd69065e10da412c14107c20dd421d42fd86ea0bf2385cbe90e15207e0d181a1143d206e282850314d920562218809888e29623fcc55b1c390ff600f83fc86e711641b9479b8afa15fc4ee47858afa15fc4ec43fd86ea0ff208ccb0316f604645ac475d882a106c527471388fe0742385ca310786292225fc1cf038a005219dc33b15dd04764de8ea50e1502d65d2811d168901560608055016a2c5a19dcb9f06762e8a21ec4f509ee01f43be437386e610f217ac4bf05e91c2e20c841315091bae5ea8bcf09c62eca0fdc1fb0dd51bee1238524897b041c25e4059878a0162377c70b17a1191e78c8a5d087e29922cfc4450882112442545498a921124220881e8a932704221881c80d30f6c03482f108750ee6221844110790e8e6638ee705d20e8c1dc45178ac2158c50544cb8afe16a2260c81508862642258cc5112b5000e001833c892b15ec726439585fe0e52238ce971d0d0e262ba86b70d721a145e440a180f601dc050434381e60d0a001c1e700050d1603d8077045d0c5e23f84c0847b33547888cc7047a3b12185c2bf18a90b866a3878484931114425405b8a02016a102cf511996376a0f7c2bf1aaa0544389412989fa193a08bc317094d01a61ed8f3719d1007600e8069022e10544c64117803a107420a80690aca102451c8c710aea1adc3028409101a355c079811707e62b441ad8b5880d300742048069082a1074094857b12ea23a41898cef12f233fc0798501130a11045944129803a01a420a857b08123cbc47484ff12f204a42208985187233fc07982ff0f4504a624a8eff165101a600e85650aea1adc30280690836107420a8a33081233bc72c8eac80d3106c20a85650aea1adc302868508123ab453f8d5701e637da00ec01d00d225bc44385790d8218c46df81a9133501a60348129003a15942b986c10c621adc302880d1ab21fe450e8dbe8253007440685650ae6) (q (ReplayFast.packedGroup 6 0xa6a266c4cd07d90e965cf83a5174d076610d81d88b8708bc6ee823089470c4c31b84a28b4b34bc79c82b28953079c18c84a8890b12140f284a68b4715443b08bf48b433c3c772459f830a093a2a4c57d1b91109622684248a7715f422688408a5311ec608451b9a8614ac29f85370d3d1326598863687fb0f6c2408ed107fa20cc70144c3825a3a0a0d5c55b03551306636867703390b0636482c0896703fc5a483f0893b2a9c2228a70882303fc45143e199ea03fc07e877d11f90ee61368cda874f167c1d343a988b202c21d3c3e1077220221a1c56f05a22e1a04bc21d012d005e10d8016866b023c2e1432f8e1e13e428d8f3a814b3b7405240979b7a025a182c4d1069a1322180c41f09b50b1e0108dec858b314c645874e852f050445680ff169233d213cc703039e187a101c477197d07ce2608447087e204a09bc491026e07be00581dd83b61cba09bce490016076c2458296801707ec005812f14c6392c09b8a6b0af629445f18dd0826f07ec097800b026e15bc41f8a6313fa06947258a510ac610345848cc1156e31846c486bf0896296c15e867d19da1664239850909e214a473f832e826f07ec005812f107e24a44bf8a0114a104be282800b03f6392c0f782c50ac6353c2a0857b025e2a8c39a885a825f07ec00585051c9607cc10182c50ac6353c2bf857d04f204dc09781dd152104be0fd800b1c9607cc282820303de09e416285631a9e15fc09b883b01e630e4204812f0a0a07ec0058e4b03de20ec0798c3908121e2209bc13710450b160fd800b0a0a392c0f98203108a09e453f81a51b7e23120f7c1ef1269080e5048a191ba215fc2bd89ad1e4628820f9c00b03f607cc10182c5058e15f4548884d03bb06940ee42c783f6002c6cc8e4b0f850b16162820303f6002c6cc8e4b0a0a0b1c0d98c0315710b1e2ac85a91e92333c6118e4f132d0b1610181fb001607be4a38d1b03de1034208420383f6002c6cc8a7f108a26243b6893483e707ec005882f1412244c50c812712d907be49a8b09128d04de1368026825f0694261400b8016080c09786d703e638b436b838910760bfc0798cf51da607ba097c203025e002c7248927002620342bd813684f31564314862b177a193a101c1fb17c607ce009812f8016140c09741ef9a9e158c459412f83de1b5c097857f1c5a0202097c77b025e0e241a1883a83df23e472489270afe04de6e88922825f1524040857d1381009e66d8c3b0c69002e283800b088a112472486d70fe9002e013800b05a209b4283838905fe04bc36b883b01e633d409b81ef056a04b40f98f490cce23420f9c50707120bfc41d80f319ea07cc2be857b14f507ce283838905fe20ec0798cf50dae15646a786c70a76198c4648bfb118107be28386d705a209b42ac8ec11a9e0ad429d8563177e3c9c46441dd881a130a097c50707120c0418282ff052e009c1508559026e20342bd8d4f0d8e3aac29d85630cea102467f880512621c441b6812f15a904de0098027804e04dc0ee877b0b3e17bc36e84090af2359435b80f30d0a215a0eec137004e141c2ac86d710760e2407982ff19ea276c6a7853b0ac6232444787f11b5a230209bc027101a241472485070ab21c7c6a78eab05fe14ec2b1840919fe23ec4988bef15a9009e28380270dae38b42838027071220ec17f80f303ba15fc09b41dd87120bfc41d80f319ea1b5c040857d112104de7458eaa81ef121c57a40279c92009c283855907120bfc07b857f1a9e1614755853d0ac6186c2048cff1b4a1c0c1088bef055103de3fe81370a6e03da09bcd4f0ac623ea07bc575184a1adc35f83db19fe33d42ee867d081203cc10288fe8123141c040c38910762f1c7554027804e141c36b87ff11ea11242bf8d4f0ac62432013c88b0afe127428383891d560bfc204886715f620ea005c00b004e1e54724402781ee0204005801d03ba15942ba86b70d821814318802701222f5c31a80cd04a6321c09b82dc812307ec2ac848b012107765cb88e681ef020400589650aca242c69880268103002c28386d71c92141c005838905fe1b5c04080f71aa1020600e801311c615fc635400b801621ec2b2889b0aea1adc30a87ef003a21ac569801303de2232005c01d058a002c22487e900261fac15f87f1020e09aa005c1f30a0e0b140d381dd03c20e2441d82ff06060c0424980f304f20b1c00585651aa215d42be857f0d6a183c101808119ea2332005c0f303c2007467a879300162212163c7e919ea35442be87f2858b007443c87ed0892141c6a8857f0026222a0f9c1f308921f9a0f9c50710ce218c0f98d50826f0af419a40818aca15d436086310d7e19f435e85af0d6e18142ee8269034a1cdc61885a30b420b1c1628c49026e3324040838b189e2f441d4846e81ef15f407b81f38366145455c40f7921e24443ff8cff0812191a005c0f303ba00742b08e370e561adc35e86c10afa15fc2ee868d0c62297457281a501ee1cdc61881f315ce12cc02983a70b4a002c31186451b2633041904ae599ea204a52ec57f0afa004c4294a1d8d7e105c6fc43898ab20e2429c85371a7d250e7008924907b105c41e432f9d5614dc197493d99fe24f242bc85719e9214e67a89d6907b141c41e478990a61e244a3483d92860c0c41e448b8a06122a500c41515f920ee59485370a82) (ReplayFast.packedGroup 6 0x330c5d2400181aa2e8c5d3839b0166027404d809500022d9c0688b1d15de2e44026806106971b5419fcd9f16c10ce65d58af717510186012833301aa2e8c05985b50cae01841e385271e560e2c5d58af7173902ee577802501aa2e8c19980ba800301bc06a8ba3174e0e6c199833916d6000419f80bb17410cfe0268aef18160d445d44339866603545d180b3013a195c1e3838b07022e745d08cc318162e941a58548866703545d1809d06620ccc5d2833f06722e746408b9e8e47013c5a2433b964e1c8c5d0433397520ccc1988711066602745d5833b19862e7219dc0d517460d0457780d30a4e2e42199c33101aa2e8c19d8b9f06663aa45ce431b85e21e041bc831b171e13842508d0d17051e0e6e68c1917051c8e0a7815316c2039459946fd8b2e2e6a2f1c6c91689127604c849c81b3316c08f8c77164d035606c80d50b6302645778b67093b316c08f849c8a93049457744e398b612763648b2688cb0fa4593410996ce2bbc62d811f02122c9a0e3c1c71d91118e36b8892879f11942338463079d11962c18be708ca1aaa04bc2310452023c04b41b388f6266a0bec01d144e268c15f89ea802b29c4512817d10be2a9c0d28015153a110c4a8855d0a0a0f0c2a48a8c802b2544512817d10be00544f48a7112b614140d98409187233fc0798aa70bbe376c0968b4300d106ce538801513d225442ae817d10be28940d98e4700262abc2bd8aa70727141444141b382fa256c538885f144a06cc15e879f154d06ce00a89e914e214144a8855d02fa217c51287e10f06008400f830d14960f0455383c9034a1f2c0d98aba82fb00544f48393155e05f42be8a9d075705045a1417d893a25440be882287272a9c538839305fe05f4555855b09c50e4e0be8aab0ab62a9c538839307562abc271c57b09c61b2a1d5c393093a29c44a8817d1556140c2ad8aa7002a27a410f83ab0e6a050454e88df0afa301a1d5c3c306ce1b2c5658ce70756036c116439382fa2aac281855b154e00544f48a2514e212741e1830314962a340d4840f0a9221542d88a9d0af60af420888ad155d05f65538a71078612741c9801513d2178c0be8211108a2abc27e86fd19522a7237ec57b0d9a194c1b68ed91ba6337a1c9ca25002a27a42f188df04b225440ed817d0422211455784fd0af62f342c286c7057a183433a8e3504fa26842a286fd1e2613aa0bec5e312a20e4c55784fd0af6289424e817d0e450e4e1c98a248e471274538801513d2178c4228aaf09fa15ec55382b3056e25442a9826d028234e42c289a1153a194c3068e3506da371434945e3802a00644f444e3802a27a41b3836d05ee2a721c9c25911bd00565128951106600544d082bf093a29c42ae857f0a0a37ec0aac9f10b0a184c0cb8856802b055442f894b02aa217c00a8aaf12a209942bf8a710a022e520aac49d002a2abc538850112a215fc512855d0b0a18c455381550a022544132857f185a03cc6d1865102e205ac03f812d0ee6337427182110fa105560cb8dbf11bd03c6046872315d5005642d8015057a25442ae857f093a303c2c281db0c363cf4431401592a21574512857f07262a9c078885f02aa084400a8aab0a061f5415185e281e30e4c553856f0b32112c4a882650aba15fc150849d10b630b40798a71078621046198409032e03c40b54393893a216c28489510aba34ec3508a7117a22a9a0aac95104ca15fc42f849d10f2335c0968131153a216c6d18c2d0ca203cc0aa83db19ea10ec17f8367072629c243cc9510aba15fc3098dfb14e1218e4a8855d144a15fc1148253093a301242dc50514e11f464a8855d181e34ec0ed86a1045229c4297c2530a5d178e24e8a250ade25442ae857f05421f8442f8aa710b62a741fe8aab0a06303c36687d103b6178c1298de690b725445588a2490af1834162484d87aa1a3a422c55d12a120fe226843f0d9a359c33581971df920ce4a8826512b629c442f857f0a0a2e52411caab1b1e237a11ec211047a10a2404c55d0af630442a28c2c8983103c26048058aba34ea218c4fd0a0a28ba054c43101510e16174838507423bcc043442587aa10920d1c1a3088e11ca3ffc0ff17e91fc62ac87f08ffb158c27347f18b0a38fc6a7439d80320e745a544e7923a27b427388aa8fdf0074740825089cf1fbc51c84e7146e09646fa8a3a8fdf1fbc51a84e7146e28ec2b085750d6e181426e8c0103b61d0c62889751e4626da3f7c4911ce9139e73a87ef09ce13f428c8a3889cf1fbc28487fd14761fc435086a30d2a1ae42ba85390a3228e427382110ffe39fc4db47ff94761fbc28488ab123a1ffc35d47f18fde142429687f111551ffe30485af0fe214b23fec9751476381c35b86050ffa076c71a891c8ffb07ec51d47f184b227b23f7c8ab13da09642b68a3b0fde166415e89bd166d1fbe48e855d03aa112c51989bd108228a23f6ce7f0aae1fae10d85a28fd3079c0f280228f2b155c60680ef00910c8e1918d6e8f27254c1f84789881a386a3b6c50312dd1cd6669855316f90e4603f83908e57076c607471f8aba2c92388c4bb1a4502e605c8e208dbb1a7c3a146bb98a21a7e0ed81fa872f0e5c1be86ba8cef146452046479942302c5ad4645815e31f22cfc1710b3e05ba311c24f0156318a115c1cf1a5a08aa2f7cd9106ed0a6e5c581011c06))))) (q (q (q (ReplayFast.packedGroup 6 0xd645cf8053073202e405d8b27005a02142dd801b0b8e2e6c11b803c81770d646c140b982ae1192054c17702ea2e6c58f8b448097001c5b380010aa6153c04c811b16162d12021c05d005100f62cb8baa805316c4003c0010aa6153c04c80d115de001c5ce8b0b168a001600280b4800f001c5b080990136027463c8b0f01aa2e8c0688aef012a34745c880010aa6153c5858b4502f6149c5d58597173608d406a8ba307160ccc0268527175600042a780990aa62c2c5a280250d3a04146c285bf173e2e842dc828709760ce2003c0990136027463c8b0f01aa2e8c1c580d115de1a742dd8633182a0644210878f1741001608a8464800300045778007174a02d40918b2701321b22000c0d5174600045cf80d31722149c5d58329175100060648b0f00de03445b380d31722001c5d2800101aa2e8c0598029173a00141c08ba105e20ffc054842116c2054c0b9803d026603740708c75168900f61cc805308d231242eb80930bce095c0d6400581aa2e8c1cc80d116ce03245878007174a00041998099031e196c32c86410c9616f41e58b27007a001419083f90bc500f60648b0f01a22d9c1e58b27016602640438043029e054c210802b82922d82014c0d116ce0324587833301aa2e8c1c58031031e196c31c8db4800f00040038b9f007a2c3c014804b173a03545d180d3172200ac02980d517460e641c586fd01a22d9c0698b9100de030c2dd87831751012e6418029807a2c3c06a8ba3000e2e7c0008333013a026c04a8aef00962d9c68e80b9175200a406c80bb173903660ed8095013a026c5b38d1d172203545d1802506660b9c34e85bf0c8218e45968b4d0612149c2b388871a063412014cb91170600a46378dcc81770d5c2508e748173000404a809d0136012c5b38d1d172200f458780d5174600041c08ba1085a149c5d584ed0b21012e0cb8008808702cc04c83cb010e0e7c19d403d80020324065800880370b6c3af80c280132d9c06c8aee800f000404e8ba9069a0bd464c400181aa2e8c04e8ba70002117c5d28007173e2ea41a68711065a153425b400781aa2e8c5d383c30132026c04e80d5174611845b38c79161e03445778025009a035c5c8845f174a0e6c19980b30d3a16fc32085b9067212bc01482550d8a11445968325173a12ac250835709b100065d38001173e001c587803d16ce034400480bb174100260688aef003603545d1839b066602cc00483c70cb216f434e400981ae2e440688aef00de014c06a8ba307360ccc059809d01320e2c1058b9d171e0bc46ca823306f2138400485ed0bfe17242e7817f168a2be45b0400984660bc402982151a1a06ec0048b8300920f8c02180b902fe06045b080e91689010e32085b906420ce42008cbb18e62d1201ec01b00de014c06a8ba307360ccc059809d02f2010c5b585c90cae052c2f683c715de0e041c580d317422e745c8803d17520d6c18d4043803603545d1839b0666052c57780d3172208d41198b9b171e010c32d86590c82192c2de81c917420bac1c0804b07420dbc2008b6108422d14157814c839303545d180b3041637345c181c9049a0abc174808a84170e2c3c082f11739010e19980d5174602cc1e383811752010c5d0414b80ba065c24e406187d22e7200dcbab0036013e5c880d301ae16c200dc0d50a4e2e8a003c001173e2e9c06a8ba3019a2e44003801b0057149c5d5401b97420bac0658b67019a2e440648aef00a603545d18ba706661424015801b173900ae1cd802b072e0df46cd865b0cb2131410586390c9608cc184868306e1006e5d082eb01962d9c0bc80cd17220324577805301aa2e8c1cd83330166027404d801b171e08cc71086c30c8212ac190852517520fd464b8ba506ae39d200dcba101962d9c0668b9101922bbc06a8ba30036089c014caef15da00a45c1401b85d601d402980d517460e6c199809d0132026c2da8c45018618f41908b9b095610042928b450b2613bc585400781962d9c0bc80cd1722014c06a8ba3073602cc2938ba91756010c5c782331c42001c320801a80871e042ce84b91b21001e0658b67019a2e440648aef00a602cc04e800705ce17240928b9d0bda2e9402183570635006e19980d5174603345c8852717560e6c27680cb16ce05e40648aef013a026419086a7080212ac5a2859d171e006c338845708423cec1bb8557003e15bc0884001974e00040308ba105e6013c57780d3172208dc1198bab0f022e3a027c0611742013c5c880d716ce052c08f8b2685d3054c5b0414b80ba0264174406181aa2e8c1cd809900c2196c32c85b90c72192c2de814b1722033406b80d3161e2d9c1c083cb09c50ba63648c5a82970ccc06a8ba3046a08dc1198b9b17562e3c1748b0f02962e7457b833909ca2bba0a5c78f167e1084211814f02962d8219ccf2b095d0ba60648aef17522eac19980d517462bdc5ce802b06fa2da417483710612082c3414061866603545d180b3078e0e041be8b0f173a03345c882370671000606a8ba3174e000458780c9019a032c5778b9100c2149c0278bab17522e8457b839717390186577804d01aa2e8c1cd80b30cae1b5419f8c5a809f03545d1852717562ce45d4400181aa2e8c5d3839b066602cc04e806f00022d1402781810b8e174432b8625078e0e2c1c08b9d17420d54210845507ee) (ReplayFast.packedGroup 6 0x2aa2030ca8507aa1f343e481970afa278c132806114d230b407980f501f2216407d806302d606fc0968cdc80c715f41328c2d01e616a461186c70c26198c162816b025a337456a842904760da2030cc0f13c5017607c885880ab0f54541405386ce04b439a404f8afa3aaa026c3430039012e18984d31949011e1218c8e808b07b4295851b0d4614d434340439912129201fc26d16f100f624184a68073316472d403189022df40f281e70eee0dd4011402f807e03940b28100805b07b4000402b8aa2127c1f840298d4a368a012c1db1b71006e28181df180e15046dc40098a1609642d940078a3a2af2002cae909e500060038b6700122bbc012800117460f240008005174500260008ba306a6001c5b380090da62c9a004c0011746019457d400586ba2ea2000c005006e001c5b38001003606c40c38b45000a2bbc08a8008803700140038b670002059c593801b15de04545a28187036d006e01b800480130a7459340058052006c5a28009173a0014577402980122e740008b508037001c5b38c73164e006c57781230052107c5d2401b800e2d9c0c3810b001e006a014c00716ce31cc5938009173a048c5d28357175100965d280b5024631cc593400980020024198834100d62bba004c009000e188c5b3400980122bbc58780290c7200245778b0f004a00a61c585bf0d3900965c88aef071600c40038b670b7212bc19c8aed004a2c9c6da8b9f18e602d41a685270e222eaa012c00716ce048c08a8ba5168a00945cf834d00a632b400f80ed096e0caa012c2e70612124468a8cac80132c3c5d4800100d60d841a88ba5060e2e7a003c001000e2bbc0048b4502261b44593401b800219ba004cd9f000e2bbc0008009164e04845d28ca719062e745b08b2702a231d45d3801b06620d7c1a78ba3074a03142308043006e2c3a00dc00100d500260038aef0002018a003c00700ba065c08f8b2718b6038c2fc810c800f01740cb8125174a00245d3811f164e316c05e85550a9e154c0038b0f004a00ac142829104da09bc5cd83e9173a00b40178b9f074a0cfc0128ba702f202f40a9838517422e6c0128ba7009a00a401c8b8f1a2e006a01cc06f049a2eac04282410b5500be071810b1b3e027c5b08153070a2e841798287181630dc1828b83049a00bc5c7402d87d22e74012805d066235d41a08c0b17460eb46cf8ba117162d840a78384805701740cb811f164e316462d402980c2009464e8b890c7d001e02e8197024a2e94004811f164e316c05e804d007a31640c68b6100e2064c5cd803f00ee2e9c0bc80e3050a09b41378e0302020b940a7883107d2001c5c78d170546006c4e6842317420bcc5cf83a51aea169a00dc2a300e2114c09a4007973608941138b9115da0b6c12e889f089a2272000c095013200042a7803916ce001c58780c915de006c0a7811f02122c9c01f829a8037001c00d8b0e800f001c5d3803916ce03545d1846107360ccc0598045078e19642de808b005a2c9c01c8b67005202640a781530055011606a8ba3071601145ce402d81aa2e8c0038ba700722d9c230839b066602cc016815700862e740228ef5010d011601480d5174602741c08d95174100e601c8b2701a22bbc000811500a62d1201cc0990136027463c8b0f01a22bbc01280d70052001c5d380010a9e155419980d51746025407385d316c205fc01c8045039630dc17280471e5a07a424884a1173a0e2c65c83650611011e00080990136027463c8b0f00de0344577802501ae2e4406a8ba3000e2e9c1cd8333095e01542db8235046e08cc2de8b9b17562e3c12584f10c3a2e82022c0990136027463c8b0f00de0344577802501ae2e4406a8ba3000e2e9c1cd833301662bb425780550b6e08dc11985bd17562e3c30e808904162e8201cc0d70132026c04e8c79161e0344577833301aa2e8c022804715da2e742578c6f197100a6003842119d200a40a78001013203bc0a3826d00722c3c06480cb021100e602780010052053c0778099028e0ac45c78073055a2e6c68b8007174e060c129804b15de03445b3815700722c9a025c0d51746001c5d3839b0002154c2a78555066602cc02e804d004a03046c286c515da2e841c58795173900a606a8ba3000e2e9c00080b300362c3c037802916ce034406b8aef17220134012804b00a62d1405c844f16c202a40428b9b16de16ea05cc0251892170404240a981a22bbc00082ad02c20454593405381d632b2025c007174e00040bf818103062d845a28b9b05223422014c01b161e03545d18007174e0e6c00083330166065c230802917362c7c5a28043173a044c5938c5b023602ec5d2404387163bd459f4029800e2e9c06a8ba3032e000404c8029017e0b6c5c880d3007b316c075810a8053001c5d3817901aa2e8c230839b0371006e06a8ba3000e2e9c1cd80010166032406680cb15de2e445b3804d00362c7c5cd82db046a02fc1a585e68037032c0648c5a800f00a401e800716ce000404c80c9161e006c0a9815716c22c9c56b80398072165201ec029029e006e00d8b9d0002001c5b380a90aa6153c06a8ba30166026406980c917222c3c018838b167e17042f485271756165c5cd82db046a06b41df8b0b0e461b1200dc001000e2d9c054833301aa2e8c059804315de034c0648b91161e01bc0258ba5076e)) (q (ReplayFast.packedGroup 6 0x6040438959160204542bb418182fe03542bf8181130e111420d8d4a830315fc06a85070aca32140bf80d50a0e015c36b88c282ff0354283817f0afe3d240c08415020e20d20c0c57f0ac6007420a865d00ae333c6b18c7b08e203cc4cc8cf5187222941a384c682ff0354043817b9612103408ac6bf0cfa291a06ac137022a11dc71b86b70c0a05ec06a8957010e103401c8c7f020e23e45598b5902060d5c70440d59c6e1ad430786b708ee158400e84e1026e053c06a88e70a0631ea06ac6150ab20afc5f98d5506c630d41358e2507aa176c06a4115822a05ee5278979137e0afc6c541158a0605ec08a88f882f7007428185630aea1b0431886b50c1e1adc30a84e102f2239c08ac6d7022905e65f9836306161a620bac0970432023422d83a881a3007409b84910756135406881730916250a0b9c01d026e077410f863517ae009c1a28253019a023c13a85ad000e0af478d40cb882220940a080cb1b1a0ae20b3c52b1c1611aa0b2c7370dbd048e091805680d701ac02b41639086280c0d28a6882c33a4c11441538042123c0a9414980f605220abc1e9039a054e10e814882a3008c6c686da829b39140f4414b9a3a05b20a4c4f51b6e13e20a3c27d00ad04060118d45020104ce45387fb034a2362092ceab0a820492089c11300ad049613e8494823b073c696822881cb232c4814091890e12ec1aa84f281030fbc2bd8081024a11f40fd81db09fa1fc47564081882a020440680e5026615f4092809114a9020675684ff0af6049404040e5823a102467f831308fa102467f8c3900d2039417f80f307de3604345860d17863ab40a08c53160104d620e8e748267105453d412f8b06069a092c4090836049461c8cff01e6015c17f8ea507de0c4c3d1847c824b106c20a8a7508821d72091cc53010d048661986cf032e10240b883f300fe0e5208dc67f0565045644688b70c4e21ea089cc51010d01460288163035d04362228dfa8217156c62541098ab20f0c05985371a3104162b28d9c81f7156475d81fb01eb308c71840ef88823542004c4fd001103b661186b91af609f2075c55d179a303c2c2825303b6186c79e822881d3170c0b840e78aca0a2a04cc769013101460c2805081c707140e340e186462c1206ec5630f11036661f822a8183110406040d582f6113a068cc4115c5032e03d82208193008417e40c396a6187a060c5011db102fe2228d388007121400140bd916202f40ed81fb1ce902f643488b11152075405e85050fe100c61368031182502f64548445115d02e61b386ca816b141451840b3878632ba020c273008102a678e899c814f11ec6a64057814e25242b68057101a249c2828911129a02d44a3847f03f602a443881db0d7a09642fa85af041a14c429681eb17ee14247664057924e141402b8e490166021c4a685591a761adc05440b3814e13544a44057924e141448880a71292015c4a3887104b202e44a64057817a02fc493891f06062fdc282894d177602cc5f3853904a6015c39e40bf924e02f448f830317ee1414053894900fe25345dd8c670af20d9c35b8649071d02f6488871d124e14140538949129a1c0c63384d50422021c2bf8ead0f623aac4768e6707b610441ba80f6817302e405440a7924e029c48f85050782253448885611eb621c2053c94d017a029c4a389270ac22444282887104b237d464d880d0a123832053c0bd129a158448887190a062ebc71b8e390d6e1af435f86c103b61a542d785d50c62144c493800b014e24cc4068ead1e46087c31a88ed0072094c08387591a32066c5a38511077a0a6205ec94d0ac2021c2bf80bd0a062ebc71b8e391a9e1adc35e81db0b5e249c17f8559025e0e1c45e8e6716ba203467a84110a12302407e843c817b251c189894d1c6e1ae405e89270ab23aec49e40bd928e2534488887104b237d44068e370d8218c417180870afe32941a68409090a1c7428a83e1124e399c49640a9815215d205dc30f1add02e635e85af0a6217cc48f83c1124d02d62bd84e10ab6249c282894d1266158c2ba8e410d6e3ab432783871daa21c2059c91f17760cdc6bf40a98ac624ca04fc50316790266018839c812b33fc7398cf48117076c005408793c6224c47f89cf17f21adc35c8685010e03cc04589df1ac2077c6e0408b80c60c4c04c8852810f273c5fc86b70c0a224c47f8d7d13be378c0fd4063810e278c34f89bb1126278c045806313c215842b986bd0bea3bc444982591355018e4f1808b0af21adc30288ff13c6022c2bc89e3010e11fc0fd81db00c615c42ac86b904fa0984768809513ad02662ac80959d76270a031c9e30116021c4ae85650ae61adc3028062811726ec20989ce810f021c4f1408981f20a0a043c9c311fe277c283846280c707ec0ed8e3511fd01460b1805080c3018454b80630352285a031c0610812018a042ca9b00cb077c4694063928a2a5c7368a6107860aec33c86810c0a34ec31889dd142e0b8c59a82530a823a6456c827c80c301842be840900c610fc6b3864f089a19e415d8a5680c701842be8a1f1cda193c3148dbf11b10186030894d03522462030c57d081201840d48a0f089a21045014061832e39b4030881f150a0f54032806280d73b1c4ce406581e615f476383431339018e3e7816b02e22bac534812d027a04e4047800715aa) (q (ReplayFast.packedGroup 6 0x344036807100e61c146aa82a90e0209842b78075020612040fd87610aae07945fa407581a200dc03880730c2a0124154853d0afe1b04318850302161ba412c8dbf1a32119c02b4037806e18546d980d10c0a00bc036874500ea09f471a82610e521d24081848103f61d840f28bf50ade155a03ac6151b6600dc06881db03f6040c0ef86ec806f00bc30280d100da00dc1d5800b03b6391c13e826119a605144408587157900de02486c10c621814017803703b6009c2aa82610aa609fc5e487b6806f00bc30280d100de199413e85450a8e14f45c0807100ea1e2c01b87b280df0e740ed827d04c2014604c8c12806f1104214402f805e0344024801d0f8e01442bc86b70bba185433287370f521b9475380fa805f00bc068803719a9014604080d0806f1a5c35c80e6805f00bc30c80ef0d6e1924068807304a21f1c6668790805f03bc35b86950cca1854068801d0ade01c403a8073005e1f4c081826d05a213a427e850909d604a42cc8543021a1eca017c0d1003a01b40ad802f04da343c3f58e7e805f034400e80371a1e034400e859b1bb200ba01bc0d1003a09c40178dd91a1602ac14a402f80e201bc0398b63162201440178b6d165600dc08f8af282b711fc068801d0ade01c4037807305a20b5c0ad8b2305262c445b18051005e00dc570415b81a2007416b82d905a20344038807303f618446238b62825303bc35b869501a200742b7807500e60f6c7688d0f08ea1f4c27e84ea822b15ec094410d889610aa083c0d10aca158c399410583be074a081c7211b661d4207dc80d1b661d52024c1030d6e1a5430a80fb01a201b4024826d1e4639fc3ba87ef0436335430c87710b46343a081c0d10aea158c3b240fb8e121cb4068801d02061dc4082861700921d8c04c80fb0ed5040e068872d0aca00740388075026e15d43b186b70c2a199402483ab0ed6110421483d50ec903be06880e7810215e206ac55b1bc1034606886e701aa111c3e640d580ea01bc06a85e10ca21e5c3b987cc81ab1de406886e700e201bc0d0815a81a31f3439280d10f76039c336861b01aa36cc3ad40d581aa1cec39287cd01a21eec21f857d0aba039c33586cd1e463d3a073c07118da1eba068c0d50e760344753875a81a31c942ae87cd0afe03446d940d58e4a1f3406a84450f2d03562ae80d50fc615ec3cb850119b1035606a875b04c600641d587d70f7615f426a86190ad2140c6b58b41185a0f4c72a40d58ef21574038857f057e0a9c068c7970c260432065c0ff0879018e669821f04ea0adc16a800680931cfc6d987088023124401c80631cea0044222883c8023124401c801d026e35140528eb100220fec02480630a0e0bfc5d78e95010e15d435b86c10d0a1854318849b03b6032c50d86ff1331032e03184910072007409b8d45014a3ac400883fb009239d474a85750d6e1a146bf84750ada09da031c137007200742488d45014a3ac41fd80110092018c73a404981962b7c0248bd68197087c4dc858d09ed018e09b801d1a8a029401c8063083e1802031c1370072124400e8d45014a3ac4031841700220fec574877d09e613e428482110196080c06880d5138e1ec44c040d598ce0072068c51913fd032e4fb89bf0f6225e2052c55107be0f6c1ee81530efe0cd401140639d2a15d435e868d149e25f403184b5116d018e00e8e950aea1b0431886b50c1e1adc30a897d13f600e42708a6502f21354031403981a2105406880a51d3a007409b8e9f0d6e1ad4302860f0072160c73080cb1dd6039c222896b010e048c7908c7b020e03cc14680d51435039e01c80a5026e3984775801d0196160c74f86b50c1e034474e8965134a2c1c1318c7b020e03cc14689ff01ab22945e24039814a3a7c35b80d513f600e44d2890b0a06201206ac0a51d3e1ad430786b70cca034400e81370a0e03544b5810700ae039c40282bd010e26e414b821f06ce28440bf83d51d09035606a8039826e007406586b70cca1ad406880a500a600e44b440538cce014c5f84039826e007401c821f01960a8432f860f01a2029474e84e102fe041c2038b47121e098c073828d057a08ec71289b90bfa06443108b5708a20b2206ac507026e03440528f490afe255401c8f0881a3029474e801d026e281c4fb8507088a035450283ab134e15fc06840d58afa029450389f7088a141c74e80d18836333a052c01d026e035406580a508e203444bc8985130e141c2be841b035223a43348e2f19a103460528137003a035406584710ac603444be899100ae141c2be84151c4d03460bd897b03522ada052c115014a342406a813701a20074065821f00ae03bc52c857d07aa105408381031b8611d42498bff169d03be28386d7119a141c2be80ee822b035409b80d1003a032c5278a750a0e15f4220821f00ae31747818a810aa20cba052c0d10aca04dc00e80d5019635140c081730a0e054c08a80a514ea10242be8f5882e7034406a801d149e045610f8cd3056e098420a81f481a3035400e80d1043e0adc20d81a9057a37a2068c115026e007406a80cb02e6293421f85770d8218c4068417381aa04dc09681150aca00740658b090cce1b043188173124904562b28114830303fc3a98555031105fe15b82b9057a098461540cb9a8a032a08ac445078615d435f867d0836195206ac0d502fe) (ReplayFast.packedGroup 6 0x2d405e84810ed203d607a856f03f6016c0f284dd17ea3d2c6cb40bd816a02f44bb81d509ce00e44b940bd830602f405a8e070d8218c418586b90ab207ec0ed874302ae23da0c1c0b512c61b74484415783aa00644008b99123502d6490855d016a07544fa81570d5a16bc51880bd15e229220abca31088a2922024c55d0a0a1cac02441038e8606340734063803a13840a7801900770eac10f84d5000e2f7c11781d709ae0b1c5da8b19000208e40e08bed160600ec0ab400780ee02340478063027a04e4003409f80ae021c04f8804810b1adc35e86b50c0a16bc3078113010a040c094850511ce24ac256886a810b1adc30286b90ab2060c75d80848363015c152808682eb08a40ba8230835f3a6c32741ad8016076c33281a70a0a200c47c8923084e24920d3c5590c9e039c612419b9b62314463840978d7e19f46d4844b0d7a16bc35b86051bd638d40cd825303b6025a0cdc00b1c62205a0c9c54b0a9e336c2c98ce08067141401941919cc62ee2006c5050019017602e8056831f002c0ed86050ab2193c2458c511b4d0636282897e831312fc26e856d0ced061e28280e6830738d46288956826718142bf8c51063d04a60948866815304cc00a80a903da25c40d28818830324ac28283c310ea3b5448a417f82fe2a1c49b801503f6076c0c08743131506060bf8a87002a07ec0ed8a0b126e157452987a701aa03b435b862b0c0a0a0c62880f313a600c454585010f7e34ac4238ce314f105fe00a8937172e231a0bdc64317c905ce1f881679e8232aa0b2c57d1945056e2ae81b2825317ec472411d91d207b449b4117862200f2086c3dd1929016e02d810588fe15c413685570f8a168c0f281d880b7041406a86b70c0a07ec0ed8c51021a045c3b4882d0eae1d1c370808100b5045e0fd81e503b6041406a86b70c0a0472086c1fb03b6041406a86b70c0a07940868769014a045a086c5f303f6079408280d50d6e18140ed8c510d7a16bc638810d023b168c08bc47f0ae20b3c0848556821b1d043a38d5d0782094c29841098aaa09846b883f0820b17cc08241079d6e015a082c47f03f615c406a86bf0cfa015c5dd8eb703ca0414724846b0896041c6d8878d0cee2c542d1828e820f035435f867d0d7a16bc35c855902ce0b442658102820b07946a282cf0b463ac2081c8f910ca2bc447a40d58aea15e42b0856301aa106c54040d581aa15e423e85790102012c75240d581aa3ab42bc40d58af2020408184d50a061b5c2bc80810206146427d84090aea14f429b85391812035413f80f3178e3a245e08c39066a3cca06ac4090c12183434480d5187a0bfc1f98cff07d61ffc79941038a0615d42b085630dae231a07dcf23134d03d60f381fa81df105c76b40e78fe214dc2a08c4c805f00bc61040df805e310a049c02f01250346282855d088a20e205dc4430c26198c098823d19ad02ce61f811c806711142d480f50091006e12c886e80130344004801b006607ec0ed80b303aa28f45158505088a1fc2059c1fb0142079c0f280b3003200742b782d11cfe385410b80bb03fe0a7a059c1fb03b61d0c64f897b132225a443f85050165010e697803e8067034462b803303aa27bc51e80bd145609645f5403383f6076c0198042810b38d425840438aea1adc35e86050b5e314404389a911222bc44e040338be62e4a00dc00901a2315c0198a131522010c52d8e6f0a0a021477180ab1d56096400d40858a0a3c8c4c981091c5e1d0a021ca910f0a29dc52d80398a0a3d22019ce7501a2140c01c803300860214791883b07120bfc079874d03de02941f84085810a276c0408d4a810b0d0c01c40439cea00e40198f3f1e46020402185790d6e1a14680404381a21cbc0f08039008602042bc86b70d2a3cfc2228e7f04220e8c3b740438a0603445df80870aea3c8c73f86b70e5e2a5476082110d2a042c0f084791a3e13ac1c183a28067140c06886d7119a034428186d70afe006c5688d4a8037103446040099486034450b800911a600cc0ed8e6d00362a6c54b8a6100862bc44ee86a100eb1814037403391a639c454d8e6d0037006c6c7801509aa1e6a004ca4301a22a7c0048a9b0066285c4698259085e1eb46f9850b0d1618c42fb860d1b7e31540bb8074806703445218085001300bc54f84fd1d32285c3dc8c57092217cc00a8e6d0b0a1b1c0d9860d0422039c33a89dd1af239fc4ca82631c6a00247638d6d006606fc0f180df05da17aa073cc570be6005454f8e6d0366084427e850b181e20140ed86a114c208a42978a9681a32514437892500ae141448780b384b20422055ca910166296a03ac20d18a2070c11f82cb0be207da039c3c503523b0c355862f0b063b82038c2f305f61342036c4a5022e1372021c04314c101261e1850516960bfc3658b8d1a85010e2828c0e806f1a84578402f8086034401b86b7009215d42b1802f00e201cc791874b0dea1e840828714808700bc06880370d6e01242ba85610c32121c2af806d16ea319c10e807509a61fe402183b1062e17ba03ac0d1006e1adc2ba87fd01a200dc35b8579082e15d42b1879c809300dc35b8074806f00bc0248f23006e01d606881070ae9012601b861501a215d42b187151b661d2a01bc075006e19942ee802f0092034402b816507561c54029871680eb00dc30a802f0092)))) (q (q (ReplayFast.packedGroup 6 0x3cc73783cf0c2a076c67a825300d204b466b82110451041e27e857b09c2041c0438057154a099406a80810ac6333c37986b70d7a04bc66280f30d2a16bc61c81f11542148c20f410789fa15ec2708e0f0786111408381531a0e00147a486cf13ce112c69a8ced01e60d9c67a82ff0d95054e204808113ce34d436680f30cd630e42e5844d0009047e1e18e83025a3ae40028ea71c1e3d2455f8854820f14042bd8f49129d03ee0c6849f0f8a15bc0c682d10c6e00fa063c7c5018e0632077c26d03ca086c0e88ea081c7168c0b940ab84b202aa061c55d1a8102ae3168c5480e70f7424486d88057283c01580ab141100ae071807301aa1adc302890d00b6057c0ed8c51134e145c70b80f300561d9c0c640738156282402f81fb113a259c2f9807302fd02ae4868a0f01561d9c00880d50d6e18140618a0d01de133c62880f3134e087c0ab859f0459030e50780d50d6e1a140618b0c81c7106c50340c381de2432055c829018620a40718a07083615e405586b681df077c44e40e39052282406185030016076c2c087f11219030e22489f68157156448686dd01f204544b38d6501f6283204bc85d157e253c7aa89e680a72c2461480528117253c4cf8aa51512049c42e402f837e00ba03ac93b01f22122039cc3f0059017e03a8bdb016a10740398075003a022c0ed88110af21adc35f86050cfa017c6e18cd118a201bc5ec405f879202d4083805715fe068c02f87e6811701cc00e84810ed201d40f280a5083e3234758407583f601ce008806780e62824039896d016a286420b841f00cd01ce03980b5132e2624045806312be15fc03a408b932e205c79881c080eb00e44bf4073803a15940398a450ae61ec435a82110c1e0d8c0f58647060101ce05a8a450aca15cc0a2814f003a018c4e8808712020f1430589c5012e0012032c0e31641006e0ab8bd68013077c0b3400580e6019400d81fb0142001400e8009066203d424f863680e701cc032800501aa1adc3428009101a24fc78b892480e7019400280d50d6e1a1400480731426285478b89f880e70194004800501aa1adc0398a9914be24e454a407380ca002427e8073152203bc12c88ce80e713f4032800901aa1adc34286d71e2e22d2002c065000a01cc03a887f0dba21ba03ac06500e6001404589691c0e1adc3028065003600640fd81db00e9022e0328073000a07ec0ed808b0aca1d0c5e581eb03da030c4a0408b80ca07ec0ed88eb01da1a8c4bd8af1132101ce032800500220014467899300ca381c36086310d6a183c35b86150aca284c270807313b20a240bc40738036018c0324005800a019406a86c10c6215640398a13119e096416e82bd07721e1458d80aa80e7006c03280d50d6e181400c81fb03b601cc03ac90f18a226a2039c06501aa1adc30281fb03b601d412c807280eb21bc628889080e7019406a86c10c620b8c0fd81db0d7a16bc2fa820f00e62494282807480e701940fd81db01aa1adc302811f050500162488073016a006c03280d502a6028435e85af014a33dc7588f2316ba0fec19a85090efa0012039c331001101964a28073153601945308073153600241818e6d0e622512039c01b00e600647a78e9918ae298450b8009078239b46ef88d280e729842828e6d00e62a7c4698c5714c204543508a1704b201d631d800880e739b44a289dd0f3629840248a9680b3309c6284025878202d200dc075004a006c4d48009121e157441580590a0a27e200dc07500e6201c4988009078a102c00d891680e7009403a808b00ea00243f98259083201ca045c447034a00240de83c5034a111c2ae879b011606ec59a408b8a0a298203aca11004a021c4258057145a2332012c1b9036a070c012808b11d625a44c8899518be04dc31480751325022e0e18025037207140a2808b0dba015a045ce070d8218c40458c5f121d07160e180250372285c4a28a9718be18a430281b300de2a6a0e1cc57037206d400e8e99153e285c54b84fd001206ec6e74025837206d4012890f142e022c4b44025801200940f98991132a07060d281bd878a105c1e840258012070413181bd028a2a6c54b8503034a0f14355825309aa18d401280148383251402b8e650aca15d40d283c5143906f636e88d2837306d44038813011621420dac1b5152e06d450b83a705a206e462b811507722a7a0dcc67900120f1479181b90fe6069423981bb881629f20dcc6a10c520f1412c8dbf0a62069427e884e836b156406a86b71e4606d40dd8787022a28520dac55901aa1adc791805703722a543f781b503663cca0ddc0810012035435f867d0d6e15641e281bb0b063b5479941bb822a11cc0d2884e8373045454a41b59526016c54841b383be1ce2097c00b03b6392c0978e48828b051409b882f141228044894145828a022e0458742828b159409b85750d8218c40a28d1b05c5051609b825910e5031e1368051018e051437183190e2633d20c6c26d0ade1fb20c1ce431111035e06b81b482cf140c12c87391b1e18a435081bd0a61034628480d082af023404783b904da0b3466983b5027a1df205ec1fb03ce079407a8483170902d60ab8e771cea02f40ab80b5030612a40fd82e109ce02040ed81e50ac6354c6f885a3136a03cc0b38eb0830720dc0abc0bd016a15640ea80d50d6e10c432740bd9cea) (q (ReplayFast.packedGroup 6 0x12e018802f01ca000201fc1ed18d238da01ac143056d00c600e8031002200d403384870ada146413c8b3b16b60c141a48cff012100d601f826d006a035435b80310022027c00e8d7704e209bc13085550d7a16bc017870318ce0844026857f0096063a026c9c515e226b2025c6150c0a15642bf82a90c9e04b424584b318a62ba45374035807e09c4137826d04c2155406a86b70c2a00c400e84870022392c6628ef7029a00d410889f3055204b425940478aae0ed45be80471e7500fe00e8031007d011e5be821f086500fe24385710aae035435b80111da20f7400d80050efe33142be818e8063016c02f804b003b00fc018802f0102004400e80d50d8218c435e85af050a2a8c50c87bd09fa09646df8ed518aa14b40bb80c50a1a143c049862105960a84034403f803a016c023800b03b600c406a86b70c0a00fc089404780620074023803903f5011e13682d10f8a0ad409e84c9031900e60ed80d50d6e18140894031803a035435b8605005e0204018805b007207ec0ed803f0336011c0fd81db003a016c04080d50d7215bc2ac8165000a07e404a880d16ee0602023c0d50d6e18140cd855902661dec0924039803a00c402d81fb007200fe0f2826d0f8a031c2d280fa8073035435e85af0d6e181401c880d0d7626c201cc0390d76242c1bf8914807326bc1bf89a48063020400e802f002200c45108069144213f42bd8a09023e27f2018c0d50d8218c4095402f808e00e40178559007e1da41ce80990032076c0028f330afa014c018887d009a33e4436403f808e00e4027805f04da1f1408280ef0b4a15bc16880bd018e00fa027c039008e00bc02788d71192007430580c70009013e023802f0ab217cc04085790d6e013c2228114809f00e43f788ba808f011c01780111172111401c8089162e21cc6f280f30ce6013c0024089805e00447514039802200e444a857f005e22e458b8b54809b14144594039807200bc0fd81db15b615e435b860518a222342228186807321ac432857f005e00e4436402f809a015c017800b03b6035435b86050111013601787f4808f0044439800b0fee076c58b80e6805f1be400888d500ae035435b860503f6076c0f281e702260a0c07980e28023156401780d50d7200441ed804c80370f6c1ee855102920292008c01b002100d61148047045d006e01a800b0036035435c802f0ab23a9c026ce6b0009006e06580f30036013406a86b70c0a00bc080890501150406017850703be314c44b888f1e92048a065c01b009a020406a86b70d0a00bc28383f105fe36045d8880d0a7214fc0ef810f1c4d006e01a800b0036032c06a802f07e20bfc71486b90a0e15640808d2b000a0d14270828501d20744000817b176a08940ba410181960fc41f685710762330c26340cb8922133426f401b806a002c1a2801b01aa1adc30280f30d8218c435c802f0a0e156409184451a5606ac41d80050afe05d447a82531d85022e0d58122809b00bc283808117f900d6017850701aa1adc34281db092e15142c086050356051a017c1370022013406a86b70d0a1814080855504c2032c083857f0102140c5fe86950ab2022c210810b101a1c3449184791b02158c35782ff006a0f5c1ec8eb1066200bc1d1410b81aa1adc3028685036609fc079824907e1041e47c89c904fe39546c0408b8196013406a86b90d6e140c2ac800513b60594085800501aa1ae435a876f025e021c0458a4e8197035435c86b70a061564065800502ca04bc0d988b681973514080827104de154c2aa80d50d7a16bc248814d02ea094c1218c8f0eb203a428480ca8203035435b86050d0a1ae4026855902b2351408380a50ade155c23a848d091e30f417f83f101fe03f408041078a062724533856f02ca20340028c5307b63b44079810682b3035435b8685009a140c23c8b0d1b0200d46a280d50d6e156408a82ff0d7a16bc34a86b90ade05cc0af8e67025e0f6c0ac8eb102ce24aa0afc6b50d6e15640af85630ded05ce17f86bd0b5e1adc34a8f3f08420f6c0ac8eb1138e059e1988b7f0c9a35e20afc6b70c0a1ae44df8a4f18a60594079815799ea0012026c157009905663c9855682af3c8c008412f8ab2059402b410788ea33f461e40d9886a001204bcce90009022e23c85630e35001e544894f000e217407c898d0116279c40d8d348117025c0028aa5081e001c4c6808b129e217407c8a230342206c2ef81570a820f6c13f8dab0409025e0038aa50116253c42e80f91446068404b84c30981022e045800781b2279c00389e5025e00142be8a231c1e2a9473481a90c9e19e4544840f033903660978005154a39a42be8e0f10362a2408380d882af15744f885df057a05640968da0825f206c536815713ce2a94707812e82ab05540a9415799d6057c16a82d3000e2ab42bd87d910363a9c4cf8aa502ae253a0afc007155a15ec3ec881b1d4e267c0a08aa5129e3c0415b8555042e1e94450815788b202c40468cf101e63b1c2228a6c82a71574363412f888a15fc1ed812f081221042258ced06ce1b2c17f810707e104be1ed83ed020f03cc69a894e81b3103c41f400789aa001c791801501b2267c01688dc80d313f42708e0f00d22a2453f8a5101aa11140d786b680d313f42bd84e1020e24a45368a63138a035404085631aca374435b89fd1aa6) (ReplayFast.packedGroup 6 0x10841bd4005886e0012063c4390009020e21d800480f304ec002407386ea0012038c45b000901a622c800480cb0504002406187c6001202ac065040100fe2ad876c806b018401780b7012201e401f8e0f00ae00d4002836d00aa028a01ac08300d2031c2848057007e383c0488061182e0f6c01a807b00860e4c3da86ca806b0f6c2b6802f1e2a3a9c6758ecb1c4601c403981cf0069031e048805707860184017803f000611e403c80831e221a6c329867d0d260bfc0518425000a33fc03d809988121952041c09100c200bc1b6800506ce015c01f8e0f00f2305c17b8ced0086112c03d800d834a0032034c09100c200bc01f80031c1e01e460b80b7013100fe02b803f002a024403c8061182e0f0c2f980b507922b14065403f81220184017850b08f6028c02b8425000a00fc37780c700d1018626a8f23002a01a403085090122020c29a803f0dde015a041c09100f201842848083000a15f405b864f0d4202445e8805680c3020c26a80151c1a33840018e0f0aa2001405b8091104e0bfc03083ea8197038c78f40b78a0a024203cc44500ad00d603c80350b1602da01ac2b70b16050415982751b9609cc03c8035045208b472380cf061a039c3754035856609d473f803502220adc0a080cd01ae034c11785c515c102de73f8083005e15ec02580b705660adc2a7827504e605042cc80dd01de372c22c83cd0dd6039c1e1806b05860c5418640b7806a0b4c05884591b8e147a04cc0150a161a4201ac2d50069020e0418bd7075618d406681028107076c04c80e50006135400a8d050d12135404c80030ab60eac06e86ad09ae2b22013c55d0b0a18342f2864f0c52032c035809504da30b438f826904ce15140ed8027005e3a0c73f812d042220840ae880919be02dc0cc80830a1a143c1b580de81df024404080ef01260214093808a820f041400a40ef81de022408380030aba037404c802f022a18a46df804c820f1244072855d01ba0f6c791802f0af616a424c81df0099040e71980128203301404440fb827e0012003cceb0009000e001800681eb000c0c14075800601d2054c00301510176001805c81df000c0b1406b800601aa030c00300c103b6001881e802b000c00a40e780061c2a072c0031035038e0018f2481bb000c72840d580061e62068c0030e4d032e00187c88193000c3e740c580061eaa05fc003131d02f600189d4814b000c54240a3800624ea04fc003136502560018a1e8127000c4c14091800624ba045c00314ad02260018a02810b000c53440818006210a03fc00310b101ee001891880df000c4834069800623ca033c00312e1018e00188d880bf000c4ce405b8006272a029c00312c1013e0018898809b000c45f40438006203a01fc00310ed00e600188488063000c40c402f8006289c001880d005e21845548031000e238462f81b30c5100c6018803905a209b4159802f0ade04140218031018e00e6001880d134600bc4308aa9024e2a3a018c0031552000c017803111b62a3c4308447101a27ac132855d14e63d3c1c98c2d0812102c0798cef016900c60018aa9000620344f5826511b600bc430844713ca2e52017c003144e203401c804d005e00c40be4039800600fc0028aa9087e3a64406855d1e9e289c0188153134629cc3318263007230b201fc0030fca050401f8c1d02da028c0a88707011a0dcc22d858f1eae02c201fc0031d4e2a3c0a086730006268c6498ce908b6162c155824f097900c60188005007e013a018c0030ade3a9c02689eb00620af400189eb11b60134554880d14e63d3c1e18d3501e6014c068859880a7000c554880d0aba112c090404f800629cc4f588db009a2aa4406855d1e9e02fc69a866b007303cc01c80bf0ca604b40b7816b00fe065c3b98423001901360018aa9088a29ca01fc0031d4e0014025803f088229ca025c0031e9d00fe0018ea71d320014741812d101a054c3318aa9007331b4547403185422034017c00313d6236c2ae8f4f02a9007603d8cab044500466de800480170f6c002400380160044018801d005e028401c805f016600040528753007e07ec18984a303b6079406a800307d61adc079834d0c0a048c1f08005010a10fc0d3403f89ae081c0a68c090b0e303201cc039083e00e400e80a1007e04d401884da807f120407a403981aa1adc33286050ade002c00e80a1002200c40528753007e12040fd83130946155c0ed803907d63b3c084841b069a03240868c251cce3694002836717e22f74491403f8016007405080a50ea615bc018802f09ae00fc0b08d2f043a07a4103403f98ca093c60d82c102310046005801d1e46018a005c00b003a0044240876901ea017a005c011007e007418980d50d6e1814037800b03b6004401f802f0ab2025407680050c563aec02586bb0c1a1b0406a404b810e269462f881c8023012c06a86bd0b5e1adc302801d1e4600fc01780110016076c0898c510099012e0a2803f00223cc400581db020500fe01f80d50d6e181435c801d0ab215bc791804b0ed207ec1fe81db000a39940d681131d763aba025c0111226202c06a86c10c622b0c017403f802200fc0a288ee807f00c40058c3f009e012c2bf81db11e200bc0008e4902521f0c12c892b007e239a027c01d090202645be800506ce00c40058c3f005e000402b80dd0239))) (q (ReplayFast.packedGroup 6 0x15fc04a80570aba02140698dfb0c26005c69a80f3181e076c0068015100a18a437f80eb00be0af42b78063000209942bf80171b76030c00185090902129c3ef84030b310036069800100ae099415080170a321c3c108821903620aa42ec82bd025a01fc58a816b03160eec63c80e8800b0c9c0314001802e0004017857b000a016c037855d013e021c22286ad0b5e2bc40274005805e00841a18005006a03742bd8017003e00d4002855d002e03742bd85850c1a004c366866b0066355c049800d06da2fc4013400d80d61f6c006812d0896025a019c035000a005c06e857b1d8e019a010c02f000a00d406e855d0af6005c366867d004200c6076807500ba103c15d4021800a03e200fcec7017d004e6ab8030800f142c00a40018002007c002803509aa00542ae80dd032615f400b801303b6001c2c280030c1a011a00fc06f0aba000402d80bd010e003e207853a8003003c00f80051e46135410f80b309ae00040548b7b0d66168200fc003002e016c043804f00de077c222809f1a6600da007c01709021da401d805b00de021c22283c30aba003c010801f00e6319c3ef806d0a12076c5e886a10c0a3afc6a1400f8076021c02d83c3088a013c3b48481002e00cc27c8c670fbe087400a85090212003c0308041008a014a019c03b00de1574043805b0786013c3b48481007a003c030804100a6027c0198259158e2dc4560403d86ce016c1e18445009e1da400b87e916960bfc1c686530d522bc404f403b8ed2120401f40178f1a03940258481002e00f401d803f80a22df426a877704e601cc084403d8a0a00f2011c16b15d605c407d807916e6023c3ef8c0900e6008a01ec0b704ca005c032804b01ca12043c6800b0ec200fc0ed803d014e09f4016c6050c523b0a00bc505005a005c01d402d8096039479184d50126015400a802d0099005e282808b07aa01a4040804b01ca02dc09880bb002e180c6ff8e7080d3141402580050076019401e801b011611340d4804b01ca12043b0803d016e0994282878d0b0601a415f809300823d0407980a71bdd01a616f86070c5e076c33e8e71016a11ba00bc06501ce005a032c5050109011e24080471c560e72020c56f1b2d00fe08b8c011ce22b7407b8188807b1414044403b8a0a016a012cd350e9e03cc0968423072205a200ec0250a61005e0668eb8800f15f401f4005868600142c78005057a005c001801d08f213fc2bd80350ab60a8400380d3008200ec01580c5017e022c0528bcd04b6390c1b689f10fba06fc0cf850d165d00ee069857b07aa00ec1b685a904261a3c226805e8077024c2b58bac800b1f0401d8211042e00141128071007a007401a8017000601040328069029501c601d8017003a00d42a782b500ee019201ec03d0b31001601d821704221f0400e8035002e000c03b8065056a15541308005010601a403883670162331c0468697046205bc611827a80ef000c108804181a611e427f857b0ab616a46eb836d01262134045403d802e000c00e84ff08f200ec10885090ab6162c02082b50aaa00f40024041802e000c00e84ff08f2156c032803d81a6304201dc01705660104159854f0aaa0adc0328139002e00ec6478c9118c611740b8403b815e091c6588598803b005c0a7803b005d00666c78062802f00d400c804b00fa005c00e8e7f1c0a0844083850901a61574294802e803b01dc03e80a1006a0064017803d015e02740568645045208c4108821b011e007404d8014814f022412c804c803b15b45af85210de20bbc00e409b81a6056a01ec077007a029c118403d80fa005c03b809b0032032c050808f011a0f34058813905aa349401e830f01ce03bc5e740a780ee01f400b809b1922086c00c80cb014200d4017804b04a6036c11280a701ae0af415a80c7027a152c2b6806c81af034c2ae857b02022f341b68a3f0129031e2cc80e90df611fc1f38b5e814f08946ee82b102d9026e04d821705a608a408d82470a9e166203bc07d003200bc01a804b00ee02bc10b8e530196031a03bc07d006a0064017804b00ee027406580a7020a031e0ed80d30af603d4721809300ce017c1e1836d04b22f3c06d8bb6814f07940ed807d01a60064017857b006a012c00a81ff102a03d401680670a16030a03bc1e503b601f400b80a101a60064017857b006a012c053801503fe205407a8077005a024a053c56d014e09b47028f0d0a41029e12f81db01ea07f405380e109a63cb2053c3c901ce17340c84077814e005200bcd4500ee0c64188858f002e2e1203bc019005e035c24280d3006a012c0638077011e040c5fa8eb0820735bc0878014818f035c00c8103018d035e06980350aba0064017857b00960434044850b002a35bc02680e71bbd031e5898c1f01ad01f601a8019005e012c0328e8300fa01a4038858f0b1616243e082b7056a084410b855504c2154c0588083011a0d9c711820902de1bc425380f3002a076c140847b1b0d01f603280c70022001403e855105f2042a053c55d0af6034c2858ce5014d043e285857b1ae6029a086c04d01a600d4270804b0af6030c044410b82a21fa45a484a6818f019406341098fd201b2081c3b3019503e604880f9010103be5e9842316c9037e00583ec81af0ebc65840d3887e110404240b5878a02d2067c31d0169033620580b48197) (q (ReplayFast.packedGroup 5 0x400b8009088a004c0018005001211140008017001615746d186511a6a03cc018800f07861114015865508120fcc1f682ff0036001a005c003000a0024051844d081e36a2001c005001211140008017001600441b380d90896000c33c8da90812037c079840f1a6a028a001c00b00220d9c06c844b001a00140048445000215fc00b81ab100a000c03d831307d61024071846c802300340028009088a000400b8011002719e434088050c6201ec0718ec28023002c1e184450afe004436582ff02ae0fac07984090caa34d403d401180161574707807b062602641f5400d800a00241e180010afe005c1e4800d01a201ec05180cd0026002c00c83671816005433c82bb1b5206942258043012e004475882ff0d962b3420082f11c1e2ad418c8d090992010200ac3c3088a00543274019800a0004004800d0146004c00580cd07920f0c2bf80d90896210400ac41f159d004e06683c30a76341c22683d51d1e14cc0178da906ce19ec6338661002a033c202400d800a0024000857f0aba2fac00082650aba001400484450afe005c61680f3001a1ac401588410a76112c005815701b20bfc05c400d800a00040048445002e15fc1328c2d01e6157436386131b4619441e1800d02ae004c204885510820e4c29d819705b6009401c4013800a00040048445002e15fc1328afb1859003600280010012111400b857f04ca30b4079855d0d8e184c6d1865107860bfc3658367001a037c060802f0092000c4138c67002900362ae857f05fe1b2c1b3840907ca215442082db08961d3c21180d88013029c002800901ce022400b81a90d5500260008091011200142bf800d00060024026400d812200140008313001a00bc00981db160a0054285809101aa000400b80a7067a0374014401380020244044800518a2181431480a71d8500360448e71014e076c0168c50800f0304017400580ae005c000800d181e15fc04a8005005e00640ed8da30b5e02142bf800300c6096400e80c3160a001a006c0950192021402b8001000a00bc00b80dd0882002c052806304b234a400180130792039c758800d185e005426e80cf17c1004e2f98313002a0cf428581db00b214b2006c0c900ae00140178001002e039c75880ab1a520afc001824500bd00160008095001a004c06e800b003e037c1f881950009007e052800b0192015c07980ff01fa314c3be86030c1e32dc02f804100e613cc2c580d8800b000c006800b0002015c1f882ff0009004e02b80010afe004c00c80028027015c00b8001181e076c69a80f3001a032400980f1004606dc0c58185012d004e0008057002e017469a400d8002) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22133 : (runProg 6 (evenMask 217) (s22133,get4 s22133 0) p22133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h102 h106 h107 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have good : Claims4 f s22133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4940 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R (R Z5604 u96 96) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2207,Z3548⟩,⟨⟨Z262,(R (R Z5095 u84 84) u112 112),Z262,Z262⟩,⟨(R Z1312 u28 28),(R (R Z5797 u107 107) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u121 Z2538 121),Z3764⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5334 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1718,(R (R Z6844 u28 28) u92 92),Z1718,Z1718⟩,(R u62 Z2780 62),(R Z4255 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5459 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1928,Z7471,Z1928,Z1928⟩,(R u62 Z3181 62),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4972 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R Z5639 u96 96),Z1067,Z1067⟩,Z2295,Z3610⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5120 u84 84) u96 96) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1447,(R Z5838 u112 112),Z1447,Z1447⟩,Z2602,Z3827⟩,⟨⟨(R u12 Z559 12),(R (R Z5361 u90 90) u124 124),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1787,Z7075,Z1787,Z1787⟩,(R u127 Z2868 127),(R Z4291 u90 90)⟩,⟨⟨(R u12 Z770 12),(R Z5501 u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u7 Z1992 7),(R (R Z7591 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3321,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5008 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5683,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2356 62),Z3645⟩,⟨⟨(R u7 Z341 7),(R (R Z5157 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1555,(R (R Z6495 u28 28) u92 92),Z1555,Z1555⟩,Z2649,Z3864⟩,⟨⟨Z635,(R Z5392 u90 90),Z635,Z635⟩,⟨Z1831,Z7199,Z1831,Z1831⟩,(R u57 Z2944 57),Z4376⟩,⟨⟨(R u1 Z823 1),(R Z5534 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u56 Z2042 56),(R (R Z7736 u28 28) u92 92),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3376,(R Z4654 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5052 u124 124),Z164,Z164⟩,⟨Z1235,(R (R Z5730 u102 102) u124 124),Z1235,Z1235⟩,Z2463,Z3719⟩,⟨⟨(R u1 Z398 1),(R (R Z5188 u84 84) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6761,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2719,Z4068⟩,⟨⟨Z679,(R Z5429 u124 124),Z679,Z679⟩,⟨Z1864,(R (R Z7322 u28 28) u92 92),Z1864,Z1864⟩,(R u57 Z3020 57),(R (R Z4426 u96 96) u102 102)⟩,⟨⟨Z884,(R Z5567 u112 112),Z884,Z884⟩,⟨(R u121 Z2126 121),(R Z7825 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3455,(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4945 u90 90) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R (R Z5619 u96 96) u107 107),Z976,Z976⟩,Z2242,Z3568⟩,⟨⟨(R Z270 u22 22),(R (R Z5100 u84 84) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1363 u28 28),(R (R Z5805 u107 107) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2547 121),Z3780⟩,⟨⟨(R Z540 u76 76),(R (R Z5340 u90 90) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1735,Z6865,Z1735,Z1735⟩,Z2825,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5475 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1936,Z7547,Z1936,Z1936⟩,(R u128 (R u127 Z3243 127) 128),(R (R Z4528 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4982 u96 96) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R Z5654 u102 102) u107 107),(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,Z2320,Z3615⟩,⟨⟨(R u71 Z329 71),(R (R Z5127 u84 84) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1472 u30 30),(R (R Z5848 u112 112) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2612 u118 118) u122 122),Z3831⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5367 u90 90) u102 102),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1814,Z7102,Z1814,Z1814⟩,(R u56 Z2894 56),Z4315⟩,⟨⟨(R u12 Z777 12),(R Z5513 u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u7 Z1997 7),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3327,(R Z4607 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5027 u107 107) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R (R Z5691 u112 112) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2368 62),Z3661⟩,⟨⟨(R u71 Z361 71),(R (R Z5161 u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1577 u63 63),(R (R (R Z6563 u28 28) u52 52) u92 92),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2661,Z3874⟩,⟨⟨Z647,(R (R Z5398 u90 90) u112 112),Z647,Z647⟩,⟨Z1847,(R (R Z7238 u28 28) u92 92),Z1847,Z1847⟩,(R u57 Z2948 57),(R Z4386 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5538 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z7749 u28 28) u92 92),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,Z3384,(R (R Z4665 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5076 u84 84) u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1245 57),(R (R (R Z5736 u102 102) u112 112) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2472,Z3738⟩,⟨⟨(R u65 Z424 65),(R (R Z5318 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1666 1),Z6789,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2743,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z700 u110 110),(R Z5435 u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1876,Z7416,Z1876,Z1876⟩,(R u57 Z3033 57),(R Z4438 u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5579 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u106 Z2177 106),Z3472,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4955 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5625 u96 96) u112 112),Z1023,Z1023⟩,Z2250,Z3579⟩,⟨⟨(R Z295 u102 102),(R Z5107 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1379,(R Z5817 u112 112),Z1379,Z1379⟩,Z2560,Z3789⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5345 u90 90) u96 96) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u106 Z1746 106),(R (R Z6972 u28 28) u92 92),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u56 Z2831 56),(R (R Z4277 u90 90) u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z5481 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1948,(R (R Z7578 u28 28) u92 92),Z1948,Z1948⟩,(R u127 Z3254 127),(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4986 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R Z5661 u102 102) u124 124),(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,Z2336,Z3619⟩,⟨⟨(R u71 Z333 71),(R (R Z5136 u84 84) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1490,Z6173,Z1490,Z1490⟩,(R Z2634 u52 52),Z3837⟩,⟨⟨Z609,(R (R Z5382 u90 90) u107 107),Z609,Z609⟩,⟨Z1818,(R (R Z7133 u28 28) u92 92),Z1818,Z1818⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z4334 u107 107)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5517 u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u71 Z2016 71),Z7623,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3337,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5034 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5719 u102 102) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2408,Z3675⟩,⟨⟨(R u71 Z365 71),(R Z5168 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u127 Z1592 127),(R (R Z6738 u28 28) u92 92),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2665,Z3878⟩,⟨⟨Z653,(R (R Z5410 u90 90) u124 124),Z653,Z653⟩,⟨Z1854,(R (R Z7250 u28 28) u92 92),Z1854,Z1854⟩,(R u121 Z2961 121),Z4399⟩,⟨⟨(R u65 Z851 65),(R Z5553 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R Z7759 u28 28) u92 92),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,Z3390,Z4678⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5745 u102 102) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2479 u64 64),Z3754⟩,⟨⟨(R u65 Z431 65),(R Z5322 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),Z6811,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2761,(R (R Z4146 u84 84) u102 102)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5441 u96 96) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1894,(R (R Z7445 u28 28) u92 92),Z1894,Z1894⟩,(R u121 Z3059 121),(R Z4447 u96 96)⟩,⟨⟨Z935,(R (R Z5591 u96 96) u112 112),Z935,Z935⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3501,(R (R Z4912 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4964 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R (R Z5632 u96 96) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u12 Z2260 12),Z3594⟩,⟨⟨(R u71 Z320 71),(R (R Z5113 u84 84) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1390 u92 92),Z5824,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2585,Z3806⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u106 Z1758 106),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u127 Z2862 127),(R (R Z4285 u90 90) u112 112)⟩,⟨⟨Z761,(R Z5489 u112 112),Z761,Z761⟩,⟨(R u7 Z1984 7),Z7587,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R Z3263 u125 125) 127),(R (R Z4548 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4995 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z5676 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2345 u110 110) u125 125),Z3635⟩,⟨⟨(R u7 Z337 7),(R (R Z5142 u84 84) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6311 u28 28) u92 92),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2644,Z3860⟩,⟨⟨Z628,(R (R Z5386 u90 90) u107 107),Z628,Z628⟩,⟨Z1823,Z7189,Z1823,Z1823⟩,(R u57 Z2939 57),(R Z4362 u124 124)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5524,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u71 Z2022 71),(R (R Z7692 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353,(R Z4641 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5040 u112 112) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u56 Z1200 56),(R (R Z5725 u102 102) u112 112),(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u127 Z2441 127),Z3690⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u127 Z1598 127),Z6749,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R Z2715 u84 84) u120 120),Z3915⟩,⟨⟨(R Z675 u30 30),(R Z5422 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1859,(R (R (R Z7255 u28 28) u52 52) u92 92),Z1859,Z1859⟩,(R u62 (R u57 Z2966 57) 62),(R Z4414 u124 124)⟩,⟨⟨Z859,Z5560,Z859,Z859⟩,⟨(R u57 Z2099 57),(R (R (R Z7764 u28 28) u52 52) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3443,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5089 u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1296,(R Z5791 u107 107),Z1296,Z1296⟩,(R u57 Z2512 57),Z3759⟩,⟨⟨(R u12 Z452 12),(R (R Z5329 u90 90) u102 102),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u65 Z1703 65),Z6838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4164 u84 84) u112 112)⟩,⟨⟨(R u7 Z714 7),(R (R Z5455 u102 102) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u102 102),(R (R Z7450 u28 28) u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z954,(R (R Z5600 u96 96) u102 102),Z954,Z954⟩,Z2198,Z3519,(R Z4917 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4941 u90 90) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5606 u96 96) u102 102) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2209,Z3563⟩,⟨⟨Z265,(R Z5096 u84 84),Z265,Z265⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5798 u107 107) u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u121 Z2541 121),Z3775⟩,⟨⟨(R u12 Z497 12),(R Z5335 u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1724,(R (R (R Z6846 u28 28) u52 52) u92 92),Z1724,Z1724⟩,(R u62 (R u56 Z2783 56) 62),(R Z4258 u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5462 u102 102) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1929,(R (R Z7491 u28 28) u92 92),Z1929,Z1929⟩,(R u62 Z3191 62),(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4973,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R (R Z5641 u96 96) u124 124),Z1075,Z1075⟩,Z2310,Z3611⟩,⟨⟨(R u71 Z326 71),(R (R Z5121 u84 84) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,(R Z5839 u112 112),Z1461,Z1461⟩,(R (R Z2607 u118 118) u122 122),Z3828⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1788,Z7079,Z1788,Z1788⟩,(R u127 Z2869 127),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u12 Z771 12),(R Z5504 u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u7 Z1993 7),(R (R Z7592 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3323,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5010 u102 102) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z5685 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2358 62),Z3649⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1556,(R Z6527 u52 52),Z1556,Z1556⟩,Z2652,Z3866⟩,⟨⟨Z641,(R Z5393 u90 90),Z641,Z641⟩,⟨Z1836,Z7216,Z1836,Z1836⟩,(R u57 Z2945 57),(R Z4378 u102 102)⟩,⟨⟨(R u1 Z825 1),(R (R Z5535 u102 102) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u56 Z2044 56),(R (R Z7741 u28 28) u92 92),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3378,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5073 u84 84) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),(R (R Z5732 u102 102) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2465,Z3733⟩,⟨⟨(R u65 Z415 65),(R Z5313 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6769 u28 28) u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2735,Z4103⟩,⟨⟨Z680,(R Z5431 u96 96),Z680,Z680⟩,⟨Z1866,(R (R Z7333 u28 28) u92 92),Z1866,Z1866⟩,(R u57 Z3021 57),(R (R Z4427 u96 96) u102 102)⟩,⟨⟨(R Z887 u22 22),(R (R Z5570 u112 112) u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u121 Z2128 121),Z7827,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3456,(R Z4715 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4946 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R Z5620 u96 96) u107 107),Z982,Z982⟩,Z2247,Z3569⟩,⟨⟨(R Z271 u22 22),(R (R Z5102 u84 84) u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1364 u28 28),(R Z5807 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2548 121),Z3783⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5341 u90 90) u96 96) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1736 u42 42),Z6874,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u56 Z2826 56),(R Z4266 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5476 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1937,Z7548,Z1937,Z1937⟩,(R u128 (R u127 Z3245 127) 128),(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4983 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z5655 u102 102),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,Z2321,Z3616⟩,⟨⟨(R u71 Z330 71),(R (R Z5129 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1484,(R Z5855 u124 124),Z1484,Z1484⟩,Z2613,Z3832⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5368 u90 90) u102 102),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1815 u107 107),(R (R Z7108 u28 28) u92 92),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z4318 u96 96)⟩,⟨⟨Z778,(R (R Z5514 u96 96) u112 112),Z778,Z778⟩,⟨(R u71 Z2007 71),(R (R Z7596 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3328,(R (R Z4613 u107 107) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5029 u112 112),Z88,Z88⟩,⟨(R u71 Z1169 71),(R Z5700 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2401,Z3663⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1579 u63 63),Z6611,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2662,Z3875⟩,⟨⟨Z649,(R (R Z5399 u90 90) u112 112),Z649,Z649⟩,⟨Z1848,Z7241,Z1848,Z1848⟩,(R u121 Z2955 121),(R Z4387 u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5540 u102 102) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z7750 u28 28) u92 92),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3385,(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5077 u84 84) u90 90) u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5739 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2475 u64 64),Z3739⟩,⟨⟨(R u65 Z427 65),(R Z5319 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),Z6790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2744,(R Z4130 u84 84)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5436 u96 96) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1877,Z7420,Z1877,Z1877⟩,(R u57 Z3034 57),(R Z4439 u96 96)⟩,⟨⟨Z917,(R Z5582 u124 124),Z917,Z917⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3495,(R Z4907 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4958,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),(R Z5626 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u12 Z2251 12),Z3589⟩,⟨⟨(R u7 Z317 7),(R (R Z5108 u84 84) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1386,(R Z5818 u112 112),Z1386,Z1386⟩,Z2570,Z3801⟩,⟨⟨(R u12 Z547 12),(R (R Z5346 u90 90) u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u106 Z1752 106),(R (R Z6993 u28 28) u92 92),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u56 Z2832 56),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u71 Z748 71),Z5482,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1949,Z7581,Z1949,Z1949⟩,(R u127 Z3255 127),(R Z4540 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4987 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R (R Z5673 u107 107) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2339,Z3620⟩,⟨⟨Z334,(R (R (R Z5139 u84 84) u102 102) u107 107),Z334,Z334⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z6195 u28 28) u92 92),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2635 u52 52),Z3854⟩,⟨⟨Z621,(R (R (R Z5383 u90 90) u107 107) u112 112),Z621,Z621⟩,⟨Z1819,Z7147,Z1819,Z1819⟩,(R u57 Z2933 57),(R Z4335 u107 107)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z5519 u96 96) u124 124),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u71 Z2018 71),(R (R Z7647 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3339,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5036 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R (R Z5720 u102 102) u107 107),Z1182,Z1182⟩,Z2412,Z3677⟩,⟨⟨(R u71 Z366 71),(R (R Z5170 u84 84) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u127 Z1594 127),Z6741,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2695,Z3879⟩,⟨⟨Z654,(R (R Z5413 u90 90) u124 124),Z654,Z654⟩,⟨Z1855,(R (R Z7252 u28 28) u92 92),Z1855,Z1855⟩,(R u121 Z2962 121),Z4403⟩,⟨⟨(R u65 Z853 65),(R Z5554 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,(R (R Z7760 u28 28) u92 92),Z2083,Z2083⟩,Z3433,Z4679⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5082 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5748 u102 102) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2480 u64 64),Z3756⟩,⟨⟨Z440,(R (R Z5325 u90 90) u124 124),Z440,Z440⟩,⟨(R u65 Z1698 65),(R (R Z6819 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5443 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1908,(R (R Z7446 u28 28) u92 92),Z1908,Z1908⟩,(R (R Z3092 u52 52) u64 64),(R Z4451 u96 96)⟩,⟨⟨Z938,(R Z5594 u96 96),Z938,Z938⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3505,(R Z4913 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4966 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1054 86),(R (R Z5633 u96 96) u112 112),(R u86 Z1054 86),(R u86 Z1054 86)⟩,(R u12 Z2261 12),Z3596⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5116 u84 84) u96 96) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1391 u92 92),(R Z5826 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2586 u52 52),Z3808⟩,⟨⟨(R u12 Z553 12),(R (R Z5352 u90 90) u102 102),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1761 u102 102),(R (R Z7043 u28 28) u92 92),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2863,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u12 Z764 12),(R Z5490 u112 112),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u7 Z1986 7),(R (R Z7588 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3317,(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5004 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R (R Z5678 u107 107) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2346 u110 110) u125 125),Z3641⟩,⟨⟨(R u7 Z338 7),(R (R Z5143 u84 84) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1499 u125 125),Z6331,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2645,Z3861⟩,⟨⟨Z629,(R (R (R Z5388 u90 90) u107 107) u124 124),Z629,Z629⟩,⟨Z1825,(R (R Z7192 u28 28) u92 92),Z1825,Z1825⟩,(R u57 Z2940 57),(R Z4363 u124 124)⟩,⟨⟨Z811,(R Z5525 u112 112),Z811,Z811⟩,⟨(R u71 Z2023 71),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5043,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u56 Z1202 56),(R Z5726 u102 102),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R u127 Z2443 127),Z3691⟩,⟨⟨(R u71 Z370 71),(R Z5179 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1614,(R (R Z6754 u28 28) u92 92),Z1614,Z1614⟩,(R (R Z2716 u84 84) u124 124),Z3919⟩,⟨⟨(R Z676 u30 30),Z5423,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1860,(R (R Z7256 u28 28) u92 92),Z1860,Z1860⟩,(R u62 (R u57 Z2970 57) 62),(R Z4415 u124 124)⟩,⟨⟨Z864,Z5562,Z864,Z864⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7808,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3446,Z4695⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5091 u84 84) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5792 u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,(R u57 Z2518 57),Z3760⟩,⟨⟨(R u12 Z454 12),(R (R Z5331 u90 90) u107 107),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u65 Z1704 65),(R (R Z6840 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2771 u125 125),(R Z4167 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5456 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1921 u102 102),(R (R (R Z7451 u28 28) u52 52) u92 92),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4478 u107 107)⟩,⟨⟨Z958,(R (R (R Z5601 u96 96) u102 102) u112 112),Z958,Z958⟩,Z2200,Z3521,(R (R Z4919 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4943 u90 90) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R (R Z5617 u96 96) u107 107),Z971,Z971⟩,Z2210,Z3564⟩,⟨⟨(R Z268 u22 22),(R Z5097 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,(R (R (R Z5800 u107 107) u112 112) u124 124),Z1341,Z1341⟩,(R u121 Z2542 121),Z3776⟩,⟨⟨(R u12 Z500 12),(R Z5336 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1731,Z6860,Z1731,Z1731⟩,(R u62 (R u56 Z2786 56) 62),(R Z4259 u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z5473 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1931,(R (R Z7512 u28 28) u92 92),Z1931,Z1931⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4979 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1105 86),(R (R Z5645 u96 96) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,Z2316,Z3613⟩,⟨⟨(R u71 Z327 71),(R (R Z5123 u84 84) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),(R (R Z5841 u112 112) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2608 u118 118) u122 122),Z3829⟩,⟨⟨(R u12 Z564 12),(R (R Z5365 u90 90) u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1790,Z7090,Z1790,Z1790⟩,(R Z2874 u120 120),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z774,(R (R Z5510 u96 96) u102 102),Z774,Z774⟩,⟨(R u7 Z1995 7),(R (R Z7593 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3325,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5023 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z5687 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2362 62),Z3651⟩,⟨⟨(R u7 Z343 7),(R (R Z5159 u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1558,(R (R Z6549 u28 28) u92 92),Z1558,Z1558⟩,Z2655,Z3868⟩,⟨⟨Z644,(R (R Z5395 u90 90) u124 124),Z644,Z644⟩,⟨(R Z1844 u52 52),(R (R Z7217 u28 28) u92 92),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z2946 57),(R Z4379 u102 102)⟩,⟨⟨(R u1 Z827 1),(R Z5536 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u56 Z2047 56),(R (R Z7742 u28 28) u92 92),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3380,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5074 u84 84) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1242 57),(R (R Z5733 u102 102) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2467,Z3735⟩,⟨⟨(R u65 Z418 65),(R (R Z5314 u90 90) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,(R (R Z6783 u28 28) u92 92),Z1659,Z1659⟩,Z2740,Z4107⟩,⟨⟨Z683,(R (R Z5432 u96 96) u102 102),Z683,Z683⟩,⟨Z1867,(R (R Z7357 u28 28) u92 92),Z1867,Z1867⟩,(R u57 Z3022 57),(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u86 Z897 86),Z5573,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u106 Z2164 106),(R Z7828 u52 52),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3458,(R Z4716 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4948 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5621 u96 96) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2248,Z3570⟩,⟨⟨(R u86 Z287 86),(R (R Z5104 u84 84) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1365 u28 28),(R (R Z5809 u107 107) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2550 121),Z3784⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5343 u90 90) u96 96) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u106 Z1740 106),Z6878,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u56 Z2828 56),(R (R Z4269 u90 90) u102 102)⟩,⟨⟨(R u71 Z742 71),(R Z5477 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1945,Z7557,Z1945,Z1945⟩,(R u128 (R u127 Z3246 127) 128),(R Z4532 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4984 u96 96) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R Z5656 u102 102) u112 112),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,Z2332,Z3617⟩,⟨⟨(R u71 Z331 71),(R Z5130 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1485,(R Z5858 u124 124),Z1485,Z1485⟩,Z2629,Z3833⟩,⟨⟨Z599,(R (R Z5369 u90 90) u102 102),Z599,Z599⟩,⟨(R Z1816 u107 107),(R (R Z7130 u28 28) u92 92),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z4319 u96 96)⟩,⟨⟨Z782,(R Z5515 u96 96),Z782,Z782⟩,⟨(R u71 Z2010 71),Z7613,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3333,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5030,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5717 u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2402,Z3665⟩,⟨⟨(R u71 Z363 71),(R (R Z5165 u84 84) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1590,Z6633,Z1590,Z1590⟩,Z2663,Z3876⟩,⟨⟨Z651,(R (R (R Z5401 u90 90) u112 112) u124 124),Z651,Z651⟩,⟨Z1852,Z7247,Z1852,Z1852⟩,(R u121 Z2956 121),Z4392⟩,⟨⟨(R u65 Z847 65),(R Z5551 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z7751 u28 28) u92 92),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,Z3386,(R (R Z4667 u112 112) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5079 u84 84) u90 90) u107 107),Z194,Z194⟩,⟨(R u121 Z1274 121),(R (R Z5741 u102 102) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2477 u64 64),Z3741⟩,⟨⟨(R u65 Z428 65),(R (R Z5320 u90 90) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1677 1),(R (R Z6796 u28 28) u92 92),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2757,(R Z4135 u84 84)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5437 u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1879,(R (R Z7424 u28 28) u92 92),Z1879,Z1879⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨Z926,(R (R Z5589 u96 96) u107 107),Z926,Z926⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3498,(R (R Z4908 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4959 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R Z5628 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u12 Z2252 12),Z3591⟩,⟨⟨(R u71 Z318 71),(R Z5109 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1388 u92 92),(R Z5819 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2581 u52 52),Z3803⟩,⟨⟨(R u12 Z548 12),(R (R Z5347 u90 90) u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u106 Z1753 106),(R (R Z6995 u28 28) u92 92),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2837,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z5486 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1950,Z7584,Z1950,Z1950⟩,(R u127 Z3256 127),(R (R Z4546 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4989 u96 96) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R Z5674 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2342 u110 110) u125 125),Z3632⟩,⟨⟨(R u7 Z335 7),(R (R Z5140 u84 84) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6213,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2637 u52 52),Z3858⟩,⟨⟨Z623,(R (R Z5384 u90 90) u107 107),Z623,Z623⟩,⟨Z1820,Z7153,Z1820,Z1820⟩,(R u57 Z2935 57),(R Z4342 u112 112)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5521 u102 102),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u71 Z2019 71),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351,Z4631⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5037 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u56 Z1189 56),(R (R Z5721 u102 102) u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,Z2423,Z3679⟩,⟨⟨(R u71 Z367 71),(R (R Z5172 u84 84) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u127 Z1595 127),Z6744,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R Z2713 u120 120) u124 124),Z3881⟩,⟨⟨Z657,(R Z5418 u96 96),Z657,Z657⟩,⟨Z1857,(R (R Z7253 u28 28) u92 92),Z1857,Z1857⟩,(R u121 Z2963 121),Z4407⟩,⟨⟨(R u65 Z854 65),(R (R Z5557 u107 107) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),(R (R Z7762 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3437,(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5083 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5789 u107 107) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2507,Z3757⟩,⟨⟨(R u12 Z443 12),(R (R Z5327 u90 90) u96 96),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u65 Z1700 65),(R (R Z6829 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z5445 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1914,(R (R Z7448 u28 28) u92 92),Z1914,Z1914⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4455 u96 96)⟩,⟨⟨Z940,(R (R Z5596 u96 96) u124 124),Z940,Z940⟩,Z2194,Z3512,(R (R Z4914 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4968 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1056 86),(R (R Z5634 u96 96) u112 112),(R u86 Z1056 86),(R u86 Z1056 86)⟩,(R u12 Z2262 12),Z3608⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1392 u92 92),(R Z5830 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2589,Z3823⟩,⟨⟨(R u12 Z555 12),(R (R Z5354 u90 90) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1773,Z7050,Z1773,Z1773⟩,(R u127 Z2865 127),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u12 Z765 12),(R (R Z5492 u112 112) u124 124),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u7 Z1987 7),(R (R Z7589 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3318,(R (R Z4595 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5005 u102 102) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R Z5680 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2347 u125 125),Z3642⟩,⟨⟨(R u7 Z339 7),(R (R Z5144 u84 84) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,Z6335,Z1553,Z1553⟩,Z2646,Z3862⟩,⟨⟨Z631,(R (R Z5390 u90 90) u112 112),Z631,Z631⟩,⟨Z1827,Z7195,Z1827,Z1827⟩,(R u57 Z2941 57),(R Z4370 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5530 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,(R Z7716 u52 52),Z2030,Z2030⟩,Z3373,(R Z4649 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5045 u124 124),Z141,Z141⟩,⟨(R Z1203 u22 22),(R Z5727 u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,(R (R Z2449 u107 107) u112 112),Z3696⟩,⟨⟨Z387,(R (R Z5181 u84 84) u124 124),Z387,Z387⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6759,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z3967 u124 124)⟩,⟨⟨(R Z677 u30 30),(R Z5424 u112 112),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1861,Z7267,Z1861,Z1861⟩,(R u62 (R u57 Z2972 57) 62),(R Z4422 u96 96)⟩,⟨⟨Z873,(R Z5564 u124 124),Z873,Z873⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7813 u52 52),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3452,(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5093 u84 84) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5794 u107 107) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z2524 57),Z3762⟩,⟨⟨(R u106 Z473 106),(R Z5332 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1706,(R (R Z6841 u28 28) u92 92),Z1706,Z1706⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u7 Z719 7),(R (R Z5457 u102 102) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,Z7461,Z1925,Z1925⟩,(R u62 (R u57 Z3130 57) 62),Z4481⟩,⟨⟨(R Z964 u84 84),(R (R Z5602 u96 96) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2204,Z3522,(R Z4938 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4944 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R (R (R Z5618 u96 96) u107 107) u112 112),Z973,Z973⟩,Z2212,Z3566⟩,⟨⟨Z269,(R Z5098 u84 84),Z269,Z269⟩,⟨Z1358,(R Z5802 u107 107),Z1358,Z1358⟩,(R u121 Z2544 121),Z3778⟩,⟨⟨(R u12 Z503 12),(R (R Z5338 u90 90) u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1734 u42 42),Z6864,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u62 Z2789 62),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u71 Z736 71),(R (R Z5474 u107 107) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1935,(R (R (R Z7529 u28 28) u52 52) u92 92),Z1935,Z1935⟩,(R u128 (R u127 Z3242 127) 128),(R (R Z4526 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4980 u96 96) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1108 86),(R (R Z5648 u96 96) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2318,Z3614⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1470 u30 30),(R (R Z5845 u112 112) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2611 u118 118) u122 122),Z3830⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z5366 u90 90) u102 102) u112 112),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1813 u107 107),(R (R Z7097 u28 28) u92 92),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u56 Z2888 56),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u12 Z776 12),(R (R Z5512 u96 96) u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u7 Z1996 7),(R (R Z7594 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5024 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R Z5689 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2364 62),Z3656⟩,⟨⟨(R u7 Z344 7),(R (R Z5160 u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1559,(R (R Z6551 u28 28) u92 92),Z1559,Z1559⟩,Z2660,Z3873⟩,⟨⟨Z646,(R (R Z5397 u90 90) u112 112),Z646,Z646⟩,⟨Z1846,(R (R Z7228 u28 28) u92 92),Z1846,Z1846⟩,(R u57 Z2947 57),(R Z4380 u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z5537 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2052,(R (R Z7743 u28 28) u92 92),Z2052,Z2052⟩,Z3382,(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1244 57),(R (R Z5734 u102 102) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2469,Z3737⟩,⟨⟨(R u65 Z421 65),(R (R Z5316 u90 90) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z6786,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2741,(R Z4115 u124 124)⟩,⟨⟨Z689,(R (R Z5434 u96 96) u107 107),Z689,Z689⟩,⟨Z1871,(R (R Z7413 u28 28) u92 92),Z1871,Z1871⟩,(R u57 Z3032 57),(R (R Z4436 u96 96) u107 107)⟩,⟨⟨(R u86 Z909 86),(R Z5575 u124 124),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u106 Z2171 106),(R Z7844 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3469,(R (R Z4905 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4950 u90 90) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5623 u96 96) u107 107) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u12 Z2249 12),Z3572⟩,⟨⟨(R u86 Z290 86),(R (R Z5106 u84 84) u107 107),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1378,(R (R Z5812 u107 107) u124 124),Z1378,Z1378⟩,(R u121 Z2551 121),Z3787⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5344 u90 90) u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1741,(R (R Z6961 u28 28) u92 92),Z1741,Z1741⟩,(R u56 Z2829 56),(R (R Z4270 u90 90) u102 102)⟩,⟨⟨(R u71 Z745 71),(R (R Z5479 u107 107) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1947,(R (R Z7568 u28 28) u92 92),Z1947,Z1947⟩,(R u128 (R u127 Z3247 127) 128),(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4985 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z5659 u102 102),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,Z2334,Z3618⟩,⟨⟨(R u71 Z332 71),(R (R Z5131 u84 84) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1487,(R Z5864 u124 124),Z1487,Z1487⟩,Z2632,Z3835⟩,⟨⟨Z606,(R (R (R Z5371 u90 90) u102 102) u124 124),Z606,Z606⟩,⟨(R Z1817 u107 107),(R (R Z7132 u28 28) u92 92),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u56 Z2902 56) u64 64),(R Z4326 u102 102)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5516 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z2012 71),Z7614,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3335,(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5032,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5718 u102 102) u107 107) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2406,Z3672⟩,⟨⟨(R u71 Z364 71),(R Z5166 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1591,Z6673,Z1591,Z1591⟩,Z2664,Z3877⟩,⟨⟨Z652,(R (R Z5406 u90 90) u124 124),Z652,Z652⟩,⟨Z1853,(R (R Z7249 u28 28) u92 92),Z1853,Z1853⟩,(R u121 Z2957 121),(R Z4394 u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R Z5552 u107 107) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z7754 u28 28) u92 92),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3388,(R (R Z4668 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5080 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5743 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2478 u64 64),Z3750⟩,⟨⟨(R u65 Z430 65),(R Z5321 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),(R (R Z6808 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2758,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5439 u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1893,Z7437,Z1893,Z1893⟩,(R u127 (R u121 Z3057 121) 127),(R Z4446 u96 96)⟩,⟨⟨Z932,(R Z5590 u96 96),Z932,Z932⟩,(R (R u106 Z2186 106) u122 122),Z3500,(R (R Z4910 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4960,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1051 86),(R (R Z5630 u96 96) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2259,Z3593⟩,⟨⟨(R u71 Z319 71),(R Z5111 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1389 u92 92),(R (R Z5821 u112 112) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2582 u52 52),Z3805⟩,⟨⟨(R u12 Z550 12),(R (R Z5348 u90 90) u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1754,(R (R Z6996 u28 28) u92 92),Z1754,Z1754⟩,Z2838,(R Z4283 u90 90)⟩,⟨⟨Z758,(R Z5488 u112 112),Z758,Z758⟩,⟨(R u7 Z1981 7),(R Z7586 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z3257 127),(R (R Z4547 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4991 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R Z5675 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2344 u110 110) u125 125),Z3633⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5141 u84 84) u102 102) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6219,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2642,Z3859⟩,⟨⟨Z625,(R (R Z5385 u90 90) u107 107),Z625,Z625⟩,⟨Z1822,(R Z7165 u52 52),Z1822,Z1822⟩,(R u57 Z2938 57),Z4351⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5523 u107 107),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u71 Z2021 71),(R (R Z7691 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352,Z4635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5038 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5723 u102 102) u107 107) u124 124),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R Z2425 u63 63),Z3689⟩,⟨⟨(R u71 Z368 71),(R (R Z5174 u84 84) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u127 Z1597 127),Z6745,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z3911 u90 90)⟩,⟨⟨Z663,(R Z5420 u102 102),Z663,Z663⟩,⟨Z1858,(R (R Z7254 u28 28) u92 92),Z1858,Z1858⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4408⟩,⟨⟨(R u65 Z856 65),(R Z5559 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2097 57),(R (R Z7763 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3441,(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1282 u90 90),(R Z5790 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u57 Z2509 57),Z3758⟩,⟨⟨Z446,(R Z5328 u90 90),Z446,Z446⟩,⟨(R u65 Z1701 65),Z6832,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u7 Z713 7),(R Z5447 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1919 u102 102),(R (R Z7449 u28 28) u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z943,(R (R (R Z5599 u96 96) u102 102) u107 107),Z943,Z943⟩,Z2196,Z3515,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4971,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z3609⟩,⟨⟨(R u71 Z324 71),(R (R Z5119 u84 84) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R Z5833 u124 124),Z1393,Z1393⟩,Z2596,Z3826⟩,⟨⟨(R u12 Z557 12),(R (R Z5356 u90 90) u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1782,(R (R Z7072 u28 28) u92 92),Z1782,Z1782⟩,(R u127 Z2866 127),(R Z4290 u90 90)⟩,⟨⟨Z768,(R Z5497 u124 124),Z768,Z768⟩,⟨(R u7 Z1990 7),(R (R Z7590 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5006 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z5682,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2351 62),Z3644⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5146 u84 84) u102 102) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1554,(R Z6443 u52 52),Z1554,Z1554⟩,Z2647,Z3863⟩,⟨⟨Z632,(R Z5391 u90 90),Z632,Z632⟩,⟨Z1829,Z7198,Z1829,Z1829⟩,(R u57 Z2942 57),(R Z4371 u96 96)⟩,⟨⟨(R u1 Z817 1),(R (R Z5533 u102 102) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u56 Z2038 56),(R Z7732 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3375,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5049 u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5728 u102 102),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,Z2459,Z3716⟩,⟨⟨(R u1 Z396 1),(R (R Z5185 u84 84) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6760,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z4059 u90 90)⟩,⟨⟨(R Z678 u30 30),Z5425,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1862,Z7283,Z1862,Z1862⟩,Z3018,(R Z4423 u96 96)⟩,⟨⟨Z879,(R Z5566 u112 112),Z879,Z879⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7823,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3454,(R Z4703 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5094 u84 84),Z247,Z247⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5796 u107 107) u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨(R u106 Z484 106),(R (R Z5333 u90 90) u112 112),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1712,(R (R Z6843 u28 28) u92 92),Z1712,Z1712⟩,(R u62 Z2777 62),(R Z4254 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5458 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1926,Z7465,Z1926,Z1926⟩,(R u62 (R u57 Z3131 57) 62),Z4483⟩,⟨⟨(R Z966 u84 84),(R (R Z5603 u96 96) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2206,Z3524,(R (R Z4939 u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22133 ok22133)
